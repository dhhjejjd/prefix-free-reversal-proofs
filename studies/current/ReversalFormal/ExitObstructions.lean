import ReversalFormal.PairOrbits
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith

namespace ReversalFormal
namespace ExitObstructions

variable {A : Type u} [Fintype A] [DecidableEq A]

def occupied (X : Mask A) : Finset A := Finset.univ.filter (fun x => X x=true)
def holes (X : Mask A) : Finset A := Finset.univ.filter (fun x => X x=false)

@[simp] theorem mem_occupied {X : Mask A} {x : A} : x∈occupied X ↔ X x=true := by
  simp [occupied]
@[simp] theorem mem_holes {X : Mask A} {x : A} : x∈holes X ↔ X x=false := by
  simp [holes]

theorem holes_comp (X : Mask A) : holes X = (occupied X)ᶜ := by
  ext x
  simp only [mem_holes,Finset.mem_compl,mem_occupied]
  cases X x <;> simp

theorem occupied_card_comp_perm (X : Mask A) (p : Equiv.Perm A) :
    (occupied (fun x => X (p x))).card = (occupied X).card := by
  have e : occupied (fun x => X (p x)) = (occupied X).map p.symm.toEmbedding := by
    ext x
    rw [mem_occupied,Finset.mem_map]
    constructor
    · intro h
      exact ⟨p x,mem_occupied.2 h,p.symm_apply_apply x⟩
    · rintro ⟨z,hz,h⟩
      change p.symm z=x at h
      rw [←h,p.apply_symm_apply]
      exact mem_occupied.1 hz
  rw [e,Finset.card_map]

theorem holes_card_comp_perm (X : Mask A) (p : Equiv.Perm A) :
    (holes (fun x => X (p x))).card = (holes X).card := by
  simp only [holes_comp,Finset.card_compl,occupied_card_comp_perm]

def fromHoles (s : Finset A) : Mask A := fun x => decide (x∉s)
def fromOccupied (s : Finset A) : Mask A := fun x => decide (x∈s)

@[simp] theorem holes_fromHoles (s : Finset A) : holes (fromHoles s) = s := by
  ext x
  by_cases h : x∈s <;> simp [fromHoles,h]
@[simp] theorem occupied_fromOccupied (s : Finset A) : occupied (fromOccupied s) = s := by
  ext x
  simp [fromOccupied]


private theorem product_bound (x y k : Nat) (hk : x+y ≤ k) :
    4*(x*y) ≤ k*k := by
  have h1 : 2*(x*y) ≤ x*x+y*y := by
    have hZ : 2*((x : ℤ)*(y : ℤ)) ≤ (x : ℤ)*x + (y : ℤ)*y := by
      nlinarith [sq_nonneg ((x : ℤ)-(y : ℤ))]
    exact_mod_cast hZ
  have h2 := Nat.mul_le_mul hk hk
  nlinarith only [h1,h2]

private theorem pair_budget (p : Equiv.Perm A) (x y : A)
    (hk : 17 ≤ Nat.card A) :
    Nat.card A+11 + Nat.card (PairOrbits.Pairs p x y) < (Nat.card A).choose 2 := by
  set k := Nat.card A
  let q := Nat.card (PairOrbits.Pairs p x y)
  have hq : 4*q ≤ k*k := by
    by_cases hc : y ∈ PairOrbits.Points p x
    · have hq := PairOrbits.pair_same_cycle p x y hc
      have hp := Nat.mul_le_mul_right k (show 4≤k by omega)
      omega
    · have hp := product_bound _ _ k (PairOrbits.disjoint_cycles_card p x y hc)
      have he := Nat.mul_le_mul_left 4 (PairOrbits.pair_card_prod p x y)
      exact he.trans hp
  have hc : k*(k-1) ≤ 2*k.choose 2+1 := by
    rw [Nat.choose_two_right]
    have h := Nat.mod_add_div (k*(k-1)) 2
    have r := Nat.mod_lt (k*(k-1)) (by decide : 0<2)
    omega
  have he : k*k=k*(k-1)+k := by
    conv_rhs => rw [←Nat.mul_succ,show (k-1).succ=k by omega]
  have h17 := Nat.mul_le_mul_right k hk
  change k+11+q < k.choose 2
  nlinarith only [hq,hc,he,h17,hk]

private theorem triples_budget (k : Nat) (hk : 17 ≤ k) :
    k+11 < k.choose 3 := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : 17 ≤ k
    · have hn := ih h
      have p := Nat.choose_pos (show 2≤k by omega)
      rw [Nat.choose_succ_succ]
      change k+1+11 < k.choose 2 + k.choose 3
      omega
    · have h' : k=16 := by omega
      subst k
      decide

section Machine
variable {Q : Type u} [Fintype Q] (D : DFA Q) (F : PrefixNormalForm D)
noncomputable local instance : DecidableEq (F.CoreState D) := Classical.decEq _

noncomputable def exits (b : Bool) : Finset (F.CoreState D) := by
  classical
  exact Finset.univ.filter (fun x => D.step x.val b = F.acceptState ∨ D.step x.val b = F.sink)

noncomputable def entrySeed (b : Bool) : Mask (F.CoreState D) :=
  F.coreRead D (pre D b D.final)

theorem seed_subset_exits (b : Bool) :
    occupied (entrySeed D F b) ⊆ exits D F b := by
  classical
  intro x hx
  have ex := mem_occupied.1 hx
  have e : D.final (D.step x.val b) = true := ex
  simp [exits, (F.uniqueFinal _).1 e]

theorem pre_subset_nonexits (b : Bool) (Y : Mask Q)
    (hf : Y F.acceptState=false) (hz : Y F.sink=false) :
    occupied (F.coreRead D (pre D b Y)) ⊆ (exits D F b)ᶜ := by
  classical
  intro x hx
  rw [Finset.mem_compl]
  intro h
  have g : D.step x.val b=F.acceptState ∨ D.step x.val b=F.sink := by
    simpa [exits] using h
  have e := F.pre_exit D b Y hf hz x.val g
  have tx := mem_occupied.1 hx
  have t : pre D b Y x.val = true := tx
  rw [e] at t
  contradiction

theorem core_read_pow (a : Bool) (p : Equiv.Perm (F.CoreState D))
    (hp : ∀ x, (p x).val=D.step x.val a) (j : Nat) (Y : Mask Q) :
    F.coreRead D (play D Y (List.replicate j a)) =
      fun x => F.coreRead D Y ((p^j) x) := by
  funext x
  change play D Y (List.replicate j a) x.val = _
  rw [play_spec,List.reverse_replicate,run_core_pow D F a p hp]
  rfl

theorem hit_from_last_gate (a : Bool) (p : Equiv.Perm (F.CoreState D))
    (hp : ∀ x, (p x).val=D.step x.val a) {X : Mask (F.CoreState D)}
    (hX : F.CoreHit D X) :
    X = (fun _ => false) ∨
    (∃ j : Nat, X = fun x => entrySeed D F (!a) ((p^j) x)) ∨
    ∃ (Y : Reached D) (j : Nat),
      Y.val F.acceptState=false ∧ Y.val F.sink=false ∧
      X = fun x => F.coreRead D (pre D (!a) Y.val) ((p^j) x) := by
  have hkeep : SpinKeepsCore D F a := fun x hx => (p x).prop.1 ((hp x).trans hx)
  obtain ⟨w,hw,e⟩ := hX
  rcases F.suffix_summary D a hkeep w with H|H|⟨j,H⟩|⟨Y,j,hf,hz,H⟩
  · have h := (F.reverse_core D w hw).1
    rw [H,(F.uniqueFinal F.acceptState).2 rfl] at h
    contradiction
  · exact Or.inl (e.symm.trans (congrArg (F.coreRead D) H))
  · exact Or.inr (Or.inl ⟨j,e.symm.trans ((congrArg (F.coreRead D) H).trans
        (core_read_pow D F a p hp j _))⟩)
  · exact Or.inr (Or.inr ⟨Y,j,hf,hz,e.symm.trans ((congrArg (F.coreRead D) H).trans
        (core_read_pow D F a p hp j _))⟩)

theorem inverse_shift (p : Equiv.Perm A) (j : Nat) (x : A) :
    (p^j) ((p^(-(j : ℤ))) x) = x := by
  change (p^j*p^(-(j : ℤ))) x=x
  rw [←zpow_natCast,←zpow_add,add_neg_cancel,zpow_zero]
  rfl

theorem hit_two_holes (a : Bool) (p : Equiv.Perm (F.CoreState D))
    (hp : ∀ x, (p x).val=D.step x.val a) {X : Mask (F.CoreState D)}
    (hX : F.CoreHit D X) (hsize : 2 < Nat.card (F.CoreState D))
    (hh : (holes X).card=2) (hs : (holes (entrySeed D F (!a))).card ≠ 2)
    {x y : F.CoreState D} (hne : x≠y) (hx : x ∈ exits D F (!a)) (hy : y ∈ exits D F (!a)) :
    holes X ∈ PairOrbits.Pairs p x y := by
  classical
  rcases hit_from_last_gate D F a p hp hX with e|⟨j,e⟩|⟨Y,j,hf,hz,e⟩
  · have H : holes X = Finset.univ := by rw [e]; simp [holes]
    rw [H,Finset.card_univ,←Nat.card_eq_fintype_card] at hh
    omega
  · rw [e,holes_card_comp_perm] at hh
    exact (hs hh).elim
  · let i := (p^(-(j : ℤ))) x
    let k := (p^(-(j : ℤ))) y
    have ni : i≠k := fun h => hne ((p^(-(j : ℤ))).injective h)
    have step {s : F.CoreState D} (h : s ∈ exits D F (!a)) :
        pre D (!a) Y.val s.val = false :=
      F.pre_exit D (!a) Y.val hf hz s.val (by simpa [exits] using h)
    have hi : i ∈ holes X := by
      rw [mem_holes,e]
      change pre D (!a) Y.val ((p^j) ((p^(-(j : ℤ))) x)).val = false
      rw [inverse_shift]; exact step hx
    have hk : k ∈ holes X := by
      rw [mem_holes,e]
      change pre D (!a) Y.val ((p^j) ((p^(-(j : ℤ))) y)).val = false
      rw [inverse_shift]; exact step hy
    have sub : ({i,k} : Finset (F.CoreState D)) ⊆ holes X := by
      simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff] using And.intro hi hk
    have he := Finset.eq_of_subset_of_card_le sub (by simpa [ni] using hh.le)
    exact ⟨-(j : ℤ),he⟩

theorem large_seed_forbids_triples (a : Bool) (p : Equiv.Perm (F.CoreState D))
    (hp : ∀ x, (p x).val=D.step x.val a) (hsize : 5 < Nat.card (F.CoreState D))
    (hs : (holes (entrySeed D F (!a))).card = 2) {X : Mask (F.CoreState D)}
    (hX : (occupied X).card=3) :
    ¬ F.CoreHit D X := by
  classical
  have hseed : (occupied (entrySeed D F (!a))).card =
      Nat.card (F.CoreState D)-2 := by
    rw [holes_comp,Finset.card_compl,←Nat.card_eq_fintype_card] at hs
    have hle := Finset.card_le_univ (occupied (entrySeed D F (!a)))
    rw [←Nat.card_eq_fintype_card] at hle
    omega
  have he : Nat.card (F.CoreState D)-2 ≤ (exits D F (!a)).card := by
    rw [←hseed]
    exact Finset.card_le_card (seed_subset_exits D F (!a))
  intro H
  rcases hit_from_last_gate D F a p hp H with e|⟨j,e⟩|⟨Y,j,hf,hz,e⟩
  · simp [e,occupied] at hX
  · rw [e,occupied_card_comp_perm,hseed] at hX
    omega
  · have hh := Finset.card_le_card (pre_subset_nonexits D F (!a) Y.val hf hz)
    rw [e,occupied_card_comp_perm] at hX
    rw [hX,Finset.card_compl,←Nat.card_eq_fintype_card] at hh
    omega


/-- Two distinct exits alone exceed the top-band deficit budget, including
the exceptional case where the first nonempty seed has exactly two holes. -/
theorem two_exits_exceed_budget (a : Bool) (p : Equiv.Perm (F.CoreState D))
    (hp : ∀ x, (p x).val=D.step x.val a)
    (hk : 17 ≤ Nat.card (F.CoreState D))
    {x y : F.CoreState D} (hne : x≠y) (hx : x∈exits D F (!a)) (hy : y∈exits D F (!a)) :
    Nat.card (F.CoreState D)+11 < F.deficit D := by
  classical
  let C := F.CoreState D
  by_cases hs : (holes (entrySeed D F (!a))).card = 2
  · let U : Finset (Finset C) := Finset.univ.powersetCard 3
    have hU : U.card = (Nat.card C).choose 3 := by
      rw [Finset.card_powersetCard,Finset.card_univ,←Nat.card_eq_fintype_card]
    have htx (s : ↥U) : ¬F.CoreHit D (fromOccupied s.val) := by
      apply large_seed_forbids_triples D F a p hp (by omega) hs
      rw [occupied_fromOccupied]
      exact (Finset.mem_powersetCard.1 s.prop).2
    let f (s : ↥U) : F.Missing D := ⟨fromOccupied s.val,htx s⟩
    have finj : Function.Injective f := by
      intro s t e
      have c := congrArg (fun z : F.Missing D => occupied z.val) e
      apply Subtype.ext
      change occupied (fromOccupied s.val) = occupied (fromOccupied t.val) at c
      simpa using c
    have hcard := Nat.card_le_card_of_injective f finj
    have hc : Nat.card ↥U = U.card := by simp
    rw [hc,hU] at hcard
    exact (triples_budget _ hk).trans_le hcard
  · let O := PairOrbits.Pairs p x y
    let U : Finset (Finset C) := Finset.univ.powersetCard 2
    let V := U.filter (fun s => s ∉ O)
    let W := U.filter (fun s => s ∈ O)
    have hU : U.card = (Nat.card C).choose 2 := by
      rw [Finset.card_powersetCard,Finset.card_univ,←Nat.card_eq_fintype_card]
    have hsplit : W.card+V.card=U.card :=
      Finset.card_filter_add_card_filter_not (s:=U) (fun s => s∈O)
    let f (s : ↥W) : O := ⟨s.val,(Finset.mem_filter.1 s.prop).2⟩
    have finj : Function.Injective f := by
      intro s t e
      exact Subtype.ext (congrArg (fun z : O => z.val) e)
    have hW := Nat.card_le_card_of_injective f finj
    have hCW : Nat.card ↥W = W.card := by simp
    rw [hCW] at hW
    have hv : Nat.card C+11 < V.card := by
      have h := pair_budget p x y hk
      change Nat.card C+11 + Nat.card O < (Nat.card C).choose 2 at h
      omega
    have htx (s : ↥V) : ¬F.CoreHit D (fromHoles s.val) := by
      intro h
      have hh : (holes (fromHoles s.val)).card = 2 := by
        rw [holes_fromHoles]
        exact (Finset.mem_powersetCard.1 (Finset.mem_filter.1 s.prop).1).2
      have he := hit_two_holes D F a p hp h (by omega) hh hs hne hx hy
      rw [holes_fromHoles] at he
      exact (Finset.mem_filter.1 s.prop).2 he
    let g (s : ↥V) : F.Missing D := ⟨fromHoles s.val,htx s⟩
    have ginj : Function.Injective g := by
      intro s t e
      have c := congrArg (fun z : F.Missing D => holes z.val) e
      apply Subtype.ext
      change holes (fromHoles s.val) = holes (fromHoles t.val) at c
      simpa using c
    have hV := Nat.card_le_card_of_injective g ginj
    have hCV : Nat.card ↥V = V.card := by simp
    rw [hCV] at hV
    exact hv.trans_le hV


theorem exit_to_final_exists (acc : accessible D) (hn : Nonempty (F.CoreState D))
    (a : Bool) (p : Equiv.Perm (F.CoreState D))
    (hp : ∀ x, (p x).val=D.step x.val a) :
    ∃ x : F.CoreState D, D.step x.val (!a) = F.acceptState := by
  obtain ⟨z⟩ := hn
  obtain ⟨v,hv⟩ := acc z.val
  have hstart : D.start ≠ F.acceptState ∧ D.start ≠ F.sink := by
    constructor
    · intro e
      rw [e] at hv
      cases v with
      | nil => exact z.prop.1 hv.symm
      | cons b w =>
        rw [run_cons,F.afterFinal,F.run_sink D] at hv
        exact z.prop.2 hv.symm
    · intro e
      rw [e,F.run_sink D] at hv
      exact z.prop.2 hv.symm
  have walk (w : Word) (x : F.CoreState D)
      (h : run D x.val w = F.acceptState) :
      ∃ y : F.CoreState D, ∃ b, D.step y.val b = F.acceptState := by
    induction w generalizing x with
    | nil => exact (x.prop.1 h).elim
    | cons b w ih =>
      by_cases hF : D.step x.val b = F.acceptState
      · exact ⟨x,b,hF⟩
      by_cases hS : D.step x.val b = F.sink
      · rw [run_cons,hS,F.run_sink D] at h
        exact (F.different h.symm).elim
      · exact ih ⟨D.step x.val b,hF,hS⟩ h
  obtain ⟨w,hw⟩ := acc F.acceptState
  obtain ⟨x,b,hx⟩ := walk w ⟨D.start,hstart⟩ hw
  have ne : b≠a := by
    rintro rfl
    exact (p x).prop.1 ((hp x).trans hx)
  have e : b=(!a) := by cases b <;> cases a <;> simp_all
  exact ⟨x,e ▸ hx⟩

/-- First structural reduction: for the top band, the non-permutation
letter has exactly one exit, and it goes to the accepting state. -/
theorem single_exit_of_small_deficit (acc : accessible D)
    (hk : 17 ≤ Nat.card (F.CoreState D))
    (hd : F.deficit D ≤ Nat.card (F.CoreState D)+11) :
    ∃ a : Bool, ∃ p : Equiv.Perm (F.CoreState D), ∃ h : F.CoreState D,
      (∀ x, (p x).val = D.step x.val a) ∧
      D.step h.val (!a) = F.acceptState ∧
      exits D F (!a) = {h} := by
  classical
  obtain ⟨a,⟨p,hp⟩,_⟩ := F.unique_perm_of_small_deficit D acc hk hd
  have ne : Nonempty (F.CoreState D) := (Nat.card_pos_iff.mp (by omega)).1
  obtain ⟨h,hh⟩ := exit_to_final_exists D F acc ne a p hp
  have he : h ∈ exits D F (!a) := by simp [exits,hh]
  refine ⟨a,p,h,hp,hh,?_⟩
  ext x
  simp only [Finset.mem_singleton]
  constructor
  · intro hx
    by_contra hne
    exact (not_lt_of_ge hd) (two_exits_exceed_budget D F a p hp hk hne hx he)
  · rintro rfl
    exact he


/-- Without a merger, inverse images of core masks cannot increase their
weight. Even the first nonempty seed has weight at most one. -/
theorem no_merge_weight (a : Bool) (p : Equiv.Perm (F.CoreState D))
    (hp : ∀ x, (p x).val=D.step x.val a)
    (h : F.CoreState D) (he : exits D F (!a) = {h})
    (hn : ∀ x y : F.CoreState D, D.step x.val (!a) = D.step y.val (!a) → x=y)
    (w : Word) : (occupied (play D D.final w)).card ≤ 1 := by
  classical
  induction w using List.reverseRecOn with
  | nil =>
    change (occupied D.final).card ≤ 1
    have sub : occupied D.final ⊆ {F.acceptState} := by
      intro x hx
      exact Finset.mem_singleton.2 ((F.uniqueFinal x).1 (mem_occupied.1 hx))
    exact (Finset.card_le_card sub).trans (by simp)
  | append_singleton v b ih =>
    rw [play_append]
    change (occupied (pre D b (play D D.final v))).card ≤ 1
    by_cases hv : v=[]
    · subst v
      change (occupied (pre D b D.final)).card ≤ 1
      have sub : occupied (pre D b D.final) ⊆ {h.val} := by
        intro z hz
        have ht := mem_occupied.1 hz
        have e := (F.uniqueFinal (D.step z b)).1 ht
        have core : z ≠ F.acceptState ∧ z ≠ F.sink := by
          constructor
          · intro hz
            rw [hz,F.afterFinal] at e
            exact F.different e.symm
          · intro hz
            rw [hz,F.sinkLoop] at e
            exact F.different e.symm
        let x : F.CoreState D := ⟨z,core⟩
        by_cases hb : b=a
        · rw [hb] at e
          exact ((p x).prop.1 ((hp x).trans e)).elim
        · have be : b=(!a) := by cases b <;> cases a <;> simp_all
          rw [be] at e
          have ex : x∈exits D F (!a) := by
            simp [exits,show D.step x.val (!a) = F.acceptState from e]
          rw [he,Finset.mem_singleton] at ex
          exact Finset.mem_singleton.2 (congrArg Subtype.val ex)
      exact (Finset.card_le_card sub).trans (by simp)
    · let Y := play D D.final v
      obtain ⟨hF,hS⟩ := F.reverse_core D v hv
      change Y F.sink = false at hS
      have core (z : Q) (hz : z ∈ occupied (pre D b Y)) :
          z ≠ F.acceptState ∧ z ≠ F.sink := by
        have e := mem_occupied.1 hz
        change Y (D.step z b) = true at e
        constructor
        · intro h
          rw [h,F.afterFinal,hS] at e
          contradiction
        · intro h
          rw [h,F.sinkLoop,hS] at e
          contradiction
      have hb : (occupied (pre D b Y)).card ≤ (occupied Y).card := by
        apply Finset.card_le_card_of_injOn (fun x => D.step x b)
        · intro z hz
          have t := mem_occupied.1 hz
          exact mem_occupied.2 t
        · intro x hx y hy eq
          let x' : F.CoreState D := ⟨x,core x hx⟩
          let y' : F.CoreState D := ⟨y,core y hy⟩
          by_cases hb : b=a
          · rw [hb] at eq
            have H : p x' = p y' :=
              Subtype.ext ((hp x').trans (eq.trans (hp y').symm))
            exact congrArg Subtype.val (p.injective H)
          · have be : b=(!a) := by cases b <;> cases a <;> simp_all
            rw [be] at eq
            exact congrArg Subtype.val (hn x' y' eq)
      exact hb.trans ih

theorem merger_of_small_deficit (a : Bool) (p : Equiv.Perm (F.CoreState D))
    (hp : ∀ x, (p x).val=D.step x.val a)
    (h : F.CoreState D) (he : exits D F (!a) = {h})
    (hk : 17 ≤ Nat.card (F.CoreState D)) (hd : F.deficit D ≤ Nat.card (F.CoreState D)+11) :
    ∃ x y : F.CoreState D, x ≠ y ∧ D.step x.val (!a) = D.step y.val (!a) := by
  classical
  by_contra hn
  push Not at hn
  let U : Finset (Finset (F.CoreState D)) := Finset.univ.powersetCard 2
  have hU : U.card = (Nat.card (F.CoreState D)).choose 2 := by
    rw [Finset.card_powersetCard,Finset.card_univ,←Nat.card_eq_fintype_card]
  have htx (s : ↥U) : ¬F.CoreHit D (fromOccupied s.val) := by
    rintro ⟨w,_,e⟩
    have H := no_merge_weight D F a p hp h he (fun x y eq => by
      by_contra hn'
      exact hn x y hn' eq) w
    have hsz := (Finset.mem_powersetCard.1 s.prop).2
    have hh : (occupied (F.coreRead D (play D D.final w))).card ≤
        (occupied (play D D.final w)).card := by
      apply Finset.card_le_card_of_injOn (fun x : F.CoreState D => x.val)
      · intro x hx
        have t := mem_occupied.1 hx
        exact mem_occupied.2 t
      · intro x _ y _ q
        exact Subtype.ext q
    rw [e,occupied_fromOccupied,hsz] at hh
    omega
  let f (s : ↥U) : F.Missing D := ⟨fromOccupied s.val,htx s⟩
  have finj : Function.Injective f := by
    intro s t e
    have c := congrArg (fun z : F.Missing D => occupied z.val) e
    apply Subtype.ext
    change occupied (fromOccupied s.val) = occupied (fromOccupied t.val) at c
    simpa using c
  have hcard := Nat.card_le_card_of_injective f finj
  have hc : Nat.card ↥U = U.card := by simp
  rw [hc,hU] at hcard
  have pp := pair_budget p h h hk
  unfold PrefixNormalForm.deficit at hd
  omega

end Machine
end ExitObstructions
end ReversalFormal
