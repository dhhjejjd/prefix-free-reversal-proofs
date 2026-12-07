import ReversalFormal.RestrictionCount

namespace ReversalFormal
section Core
variable {Q : Type u} (D : DFA Q) (F : PrefixNormalForm D)

def PrefixNormalForm.coreRead (X : Mask Q) : Mask (F.CoreState D) :=
  fun x => X x.val

def PrefixNormalForm.CoreHit (X : Mask (F.CoreState D)) : Prop :=
  ∃ w : Word, w ≠ [] ∧ F.coreRead D (play D D.final w) = X

def PrefixNormalForm.Missing :=
  { X : Mask (F.CoreState D) // ¬ F.CoreHit D X }

noncomputable instance missingFintype [Fintype Q] : Fintype (F.Missing D) := by
  classical
  unfold PrefixNormalForm.Missing
  infer_instance

noncomputable def PrefixNormalForm.deficit : Nat := Nat.card (F.Missing D)

private theorem nonfinal_hit (X : Reached D) (h : X.val ≠ D.final) :
    F.CoreHit D (F.coreRead D X.val) := by
  obtain ⟨w,hw⟩ := X.prop
  exact ⟨w,fun e => h (by simpa [e] using hw.symm),congrArg (F.coreRead D) hw⟩

noncomputable def PrefixNormalForm.splitReached :
    Reached D → Unit ⊕ {X // F.CoreHit D X} := by
  classical
  exact fun X => if h : X.val = D.final then .inl () else
    .inr ⟨F.coreRead D X.val,nonfinal_hit D F X h⟩

theorem PrefixNormalForm.splitReached_bijective :
    Function.Bijective (F.splitReached D) := by
  classical
  constructor
  · intro X Y e
    apply F.code_injective D
    have eq (Z : Reached D) : Sum.map id (fun z : {X // F.CoreHit D X} => z.val)
        (F.splitReached D Z) = F.code D Z := by
      by_cases h : Z.val=D.final <;> simp [PrefixNormalForm.splitReached,PrefixNormalForm.code,h] <;> rfl
    rw [←eq X,←eq Y,e]
  · rintro (u|⟨Z,hZ⟩)
    · cases u
      let X : Reached D := ⟨D.final,⟨[],rfl⟩⟩
      refine ⟨X,?_⟩
      have hx : X.val=D.final := rfl
      simp [PrefixNormalForm.splitReached,hx]
    · obtain ⟨w,hw,e⟩ := hZ
      let X : Reached D := ⟨play D D.final w,⟨w,rfl⟩⟩
      have hx : X.val ≠ D.final := by
        intro e
        have t := congrFun e F.acceptState
        have c := (F.reverse_core D w hw).1
        have z := (F.uniqueFinal F.acceptState).2 rfl
        change play D D.final w F.acceptState = D.final F.acceptState at t
        rw [c,z] at t
        contradiction
      refine ⟨X,?_⟩
      rw [PrefixNormalForm.splitReached,dif_neg hx]
      exact congrArg Sum.inr (Subtype.ext e)

theorem PrefixNormalForm.reached_add_deficit [Fintype Q] :
    Nat.card (Reached D) + F.deficit D = 1 + 2 ^ Nat.card (F.CoreState D) := by
  classical
  rw [Nat.card_congr (Equiv.ofBijective _ (F.splitReached_bijective D)),Nat.card_sum]
  unfold PrefixNormalForm.deficit PrefixNormalForm.Missing
  have h := Nat.card_congr (Equiv.sumCompl (F.CoreHit D))
  rw [Nat.card_sum,Nat.card_fun] at h
  simp at h ⊢
  omega

theorem PrefixNormalForm.two_bad_letters_deficit [Fintype Q]
    (hk : 2 ≤ Nat.card (F.CoreState D))
    (h0 : ¬ F.PermutesCore D false) (h1 : ¬ F.PermutesCore D true) :
    2 ^ (Nat.card (F.CoreState D)-2)-2 ≤ F.deficit D := by
  classical
  obtain ⟨c0,c1,H⟩ := F.two_bad_letters_restrict D h0 h1
  let U : Finset (Mask (F.CoreState D)) :=
    Finset.univ.filter (fun X => ¬c0.Allows X ∧ ¬c1.Allows X)
  let S : Finset (Mask (F.CoreState D)) :=
    {F.coreRead D (play D D.final [false]), F.coreRead D (play D D.final [true])}
  let T := U \ S
  have hU : 2 ^ (Nat.card (F.CoreState D)-2) ≤ U.card := by
    have er : Nat.card (Restriction.ViolatesBoth c0 c1) = U.card := by
      unfold Restriction.ViolatesBoth
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_of_subtype U (by intro x; simp [U])
    exact er ▸ Restriction.both_count c0 c1 hk
  have hS : S.card ≤ 2 := by
    exact (Finset.card_insert_le _ _).trans (by simp)
  have hIS : (U ∩ S).card ≤ S.card := Finset.card_le_card Finset.inter_subset_right
  have hT : 2 ^ (Nat.card (F.CoreState D)-2)-2 ≤ T.card := by
    have e := Finset.card_sdiff_add_card_inter U S
    change _ ≤ (U \ S).card
    omega
  have tx (X : ↥T) : ¬ F.CoreHit D X.val := by
    intro hX
    have hmem := Finset.mem_sdiff.mp X.prop
    have hh : ¬c0.Allows X.val ∧ ¬c1.Allows X.val := by simpa [U] using hmem.1
    obtain ⟨w,hw,e⟩ := hX
    cases w with
    | nil => exact hw rfl
    | cons a v =>
      cases v with
      | nil =>
        apply hmem.2
        rw [←e]
        cases a <;> simp [S]
      | cons b v =>
        have z := H (a::b::v) (by simp)
        change c0.Allows (F.coreRead D (play D D.final (a::b::v))) ∨
          c1.Allows (F.coreRead D (play D D.final (a::b::v))) at z
        rw [e] at z
        exact z.elim hh.1 hh.2
  let f (X : ↥T) : F.Missing D := ⟨X.val,tx X⟩
  have hinj : Function.Injective f := fun x y e => Subtype.ext
    (congrArg (fun z : F.Missing D => z.val) e)
  have h := Nat.card_le_card_of_injective f hinj
  have hc : Nat.card ↥T = T.card := by simp
  rw [hc] at h
  exact hT.trans h

private theorem power_gap (k : Nat) (hk : 17 ≤ k) : k+11 < 2^(k-2)-2 := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : 17 ≤ k
    · have p := ih h
      rw [show k+1-2=(k-2)+1 by omega,pow_succ]
      omega
    · have e : k=16 := by omega
      subst k
      decide

theorem PrefixNormalForm.permutation_of_small_deficit [Fintype Q]
    (hk : 17 ≤ Nat.card (F.CoreState D))
    (hd : F.deficit D ≤ Nat.card (F.CoreState D)+11) :
    ∃ a : Bool, F.PermutesCore D a := by
  by_contra nh
  push Not at nh
  have e := F.two_bad_letters_deficit D (by omega) (nh false) (nh true)
  have p := power_gap _ hk
  omega


theorem PrefixNormalForm.not_both_permute [Fintype Q]
    (acc : accessible D) (hn : Nonempty (F.CoreState D)) :
    ¬ (F.PermutesCore D false ∧ F.PermutesCore D true) := by
  have inside (x : Q) (hx : x ≠ F.acceptState ∧ x ≠ F.sink) (w : Word)
      (h : ∀ (a : Bool) (y : F.CoreState D),
        D.step y.val a ≠ F.acceptState ∧ D.step y.val a ≠ F.sink) :
      run D x w ≠ F.acceptState ∧ run D x w ≠ F.sink := by
    induction w generalizing x with
    | nil => exact hx
    | cons a w ih => exact ih _ (h a ⟨x,hx⟩)
  intro ⟨h0,h1⟩
  have h (a : Bool) (x : F.CoreState D) :
      D.step x.val a ≠ F.acceptState ∧ D.step x.val a ≠ F.sink := by
    have e : F.PermutesCore D a := by cases a <;> assumption
    obtain ⟨p,hp⟩ := e
    rw [←hp x]
    exact (p x).prop
  obtain ⟨x⟩ := hn
  obtain ⟨v,hv⟩ := acc x.val
  have s : D.start ≠ F.acceptState ∧ D.start ≠ F.sink := by
    constructor
    · intro e
      rw [e] at hv
      cases v with
      | nil => exact x.prop.1 hv.symm
      | cons a w =>
        rw [run_cons,F.afterFinal,F.run_sink D] at hv
        exact x.prop.2 hv.symm
    · intro e
      rw [e,F.run_sink D] at hv
      exact x.prop.2 hv.symm
  obtain ⟨w,hw⟩ := acc F.acceptState
  exact (inside _ s w h).1 hw

theorem PrefixNormalForm.unique_perm_of_small_deficit [Fintype Q] (acc : accessible D)
    (hk : 17 ≤ Nat.card (F.CoreState D))
    (hd : F.deficit D ≤ Nat.card (F.CoreState D)+11) :
    ∃ a : Bool, F.PermutesCore D a ∧ ¬ F.PermutesCore D (!a) := by
  obtain ⟨a,ha⟩ := F.permutation_of_small_deficit D hk hd
  have hn : Nonempty (F.CoreState D) := (Nat.card_pos_iff.mp (by omega)).1
  refine ⟨a,ha,fun hb => F.not_both_permute D acc hn ?_⟩
  cases a
  · exact ⟨ha,hb⟩
  · exact ⟨hb,ha⟩

end Core

/-- The computed deficit is exactly the deficit from the reversal bound,
not an abstract count that might include the accepting seed. -/
theorem PrefixNormalForm.residual_add_deficit {Q : Type} [Fintype Q]
    (D : DFA Q) (F : PrefixNormalForm D) (acc : accessible D) :
    Nat.card (Residuals (reverseLang (accepts D))) + F.deficit D =
      1 + 2 ^ (Nat.card Q - 2) := by
  let e := reversedEquiv D acc
  rw [←Nat.card_congr (Equiv.mk e.toFun e.invFun e.left_inv e.right_inv),←F.card_core D]
  exact F.reached_add_deficit D

/-- Language-level front door to the arbitrary-DFA top-band necessity
proof. The numerical assumptions refer to the two minimal state counts;
no hypothesis about the form of either transition is assumed. -/
theorem small_reversal_deficit_unique_permutation {Q : Type} [Fintype Q]
    (D : DFA Q) (acc : accessible D) (sep : separation D)
    (pf : prefixFree (accepts D)) (ne : ∃ w, accepts D w = true)
    (hn : 19 ≤ Nat.card (Residuals (accepts D)))
    (hb : let k := Nat.card (Residuals (accepts D))-2
          1 + 2^k ≤ Nat.card (Residuals (reverseLang (accepts D))) + (k+11)) :
    let F := prefixNormalForm D acc sep pf ne
    ∃ a : Bool, F.PermutesCore D a ∧ ¬ F.PermutesCore D (!a) := by
  let F := prefixNormalForm D acc sep pf ne
  let e := originalEquiv D acc sep
  have hD := Nat.card_congr (Equiv.mk e.toFun e.invFun e.left_inv e.right_inv)
  rw [←hD] at hn hb
  have hc := F.card_core D
  have hr := F.residual_add_deficit D acc
  change 1 + 2^(Nat.card Q-2) ≤
    Nat.card (Residuals (reverseLang (accepts D))) + (Nat.card Q-2+11) at hb
  exact F.unique_perm_of_small_deficit D acc (by omega) (by omega)

end ReversalFormal
