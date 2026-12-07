import ReversalFormal.BalancedBoundary

namespace ReversalFormal.ShortestCircular
open ReversalFormal.ExitObstructions ReversalFormal.TopBand
open scoped Pointwise

def oneBlock {m : Nat} [NeZero m] (a : Nat) : Finset (ZMod m) :=
  Finset.univ.filter (fun x => x.val≤a)
def twoBlocks {m : Nat} [NeZero m] (a : Nat) : Finset (ZMod m) :=
  Finset.univ.filter (fun x => x.val≤a ∨ (2*a+1≤x.val ∧ x.val≤3*a+1))

private theorem val_back {m : Nat} [NeZero m] (a : Nat) (ha : a≤m) (x : ZMod m) :
    (x-(a : ZMod m)).val=(x.val+m-a)%m := by
  have e : x-(a : ZMod m) = ((x.val+m-a : Nat) : ZMod m) := by
    rw [Nat.cast_sub (by omega),Nat.cast_add,ZMod.natCast_zmod_val,ZMod.natCast_self,add_zero]
  rw [e,ZMod.val_natCast]

private theorem lift_negative {m : Nat} [NeZero m] (a : Nat) (ha : a≤m)
    (S : Nat → Prop) [DecidablePred S] (h : NegativeValid m a S) :
    CircularValid (1 : ZMod m) (-(a : ZMod m)) (Finset.univ.filter (fun x : ZMod m => S x.val)) := by
  intro x hx
  have p : (x+1).val=(x.val+1)%m := by
    rw [←ZMod.natCast_zmod_val x,←Nat.cast_one,←Nat.cast_add,ZMod.val_natCast,
      ZMod.val_natCast_of_lt (ZMod.val_lt x)]
  have q : (x+ -(a : ZMod m)).val=(x.val+m-a)%m := by
    rw [←sub_eq_add_neg,val_back a ha x]
  simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hx ⊢
  rw [p,q]
  rcases h x.val (ZMod.val_lt x) hx with ⟨h1,h2⟩|⟨h1,h2⟩
  · exact ⟨fun _ => h2,fun _ => h1⟩
  · exact ⟨fun e => (h1 e).elim,fun e => (e h2).elim⟩

theorem one_block_valid {m : Nat} [NeZero m] (a : Nat) (ha : 0<a) (hm : 2*a+1≤m) :
    CircularValid (1 : ZMod m) (-(a : ZMod m)) (oneBlock a) :=
  lift_negative _ (by omega) _ (one_interval_valid m a ha hm)

theorem two_blocks_valid {m : Nat} [NeZero m] (a : Nat) (ha : 0<a) (hm : 4*a+2≤m) :
    CircularValid (1 : ZMod m) (-(a : ZMod m)) (twoBlocks a) :=
  lift_negative _ (by omega) _ (two_interval_valid m a ha hm)

/-- Starts of occupied runs in the unit-step cyclic order. Unlike the
color-switch markers, these distinguish two separated induced cycles. -/
def starts {m : Nat} (H : Finset (ZMod m)) : Finset (ZMod m) :=
  H.filter (fun x => x-1∉H)

theorem starts_translate {m : Nat} (a : ZMod m) (H : Finset (ZMod m)) :
    starts (a +ᵥ H) = a +ᵥ starts H := by
  classical
  ext z
  have eq : a+(z-a)=z := by rw [add_comm]; exact sub_add_cancel z a
  have mem (T : Finset (ZMod m)) (u : ZMod m) : a+u ∈ a +ᵥ T ↔ u∈T :=
    Finset.add_mem_vadd_finset_iff a
  set u := z-a
  rw [←eq,mem]
  simp only [starts,Finset.mem_filter,add_sub_assoc,mem]

private theorem predecessor_nonzero {m : Nat} [NeZero m] (x : ZMod m) (h : x≠0) :
    (x-1).val=x.val-1 := by
  have hp : 1≤x.val := by
    by_contra! H
    have v : x.val=0 := by omega
    apply h
    rw [←ZMod.natCast_zmod_val x,v,Nat.cast_zero]
  have e : x-1 = ((x.val-1 : Nat) : ZMod m) := by
    rw [Nat.cast_sub hp,ZMod.natCast_zmod_val,Nat.cast_one]
  rw [e,ZMod.val_natCast_of_lt (by have := ZMod.val_lt x; omega)]

private theorem predecessor_zero {m : Nat} [NeZero m] :
    ((0 : ZMod m)-1).val=m-1 := by
  have hm : 0<m := Nat.pos_of_ne_zero (NeZero.ne m)
  have e : (0 : ZMod m)-1 = ((m-1 : Nat) : ZMod m) := by
    rw [Nat.cast_sub (by omega),ZMod.natCast_self,Nat.cast_one]
  rw [e,ZMod.val_natCast_of_lt (by omega)]

theorem one_start {m : Nat} [NeZero m] (a : Nat) (hm : 2*a+1≤m)
    (ha : 0<a) : starts (oneBlock (m:=m) a) = {0} := by
  ext z
  simp only [starts,oneBlock,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
  by_cases h : z=0
  · rw [h,ZMod.val_zero,predecessor_zero]
    simp <;> omega
  · rw [predecessor_nonzero z h]
    simp [h]
    omega

theorem two_starts {m : Nat} [NeZero m] (a : Nat) (hm : 4*a+2≤m)
    (ha : 0<a) :
    starts (twoBlocks (m:=m) a) = {0,((2*a+1 : Nat) : ZMod m)} := by
  ext z
  have hb : (2*a+1)<m := by omega
  have char : z=((2*a+1 : Nat) : ZMod m) ↔ z.val=2*a+1 := by
    constructor
    · intro e
      rw [e,ZMod.val_natCast_of_lt hb]
    · intro e
      rw [←ZMod.natCast_zmod_val z,e]
  simp only [starts,twoBlocks,Finset.mem_filter,Finset.mem_univ,true_and,
    Finset.mem_insert,Finset.mem_singleton,char]
  by_cases h : z=0
  · rw [h,ZMod.val_zero,predecessor_zero]
    simp <;> omega
  · rw [predecessor_nonzero z h]
    simp [h]
    omega

private theorem start_mem_shift {m : Nat} (H : Finset (ZMod m)) (z b : ZMod m)
    (e : z +ᵥ H=H) (hz : b∈starts H) : z+b∈starts H := by
  have h := (Finset.add_mem_vadd_finset_iff z).2 hz
  rwa [←starts_translate,e] at h

theorem one_block_free {m : Nat} [NeZero m] (a : Nat) (hm : 2*a+1≤m) (ha : 0<a)
    (z : ZMod m) (e : z +ᵥ oneBlock (m:=m) a = oneBlock a) : z=0 := by
  have H := one_start a hm ha
  have K := start_mem_shift (oneBlock a) z 0 e (by simp [H])
  simpa [H] using K

theorem two_blocks_free {m : Nat} [NeZero m] (a : Nat) (hm : 4*a+2<m) (ha : 0<a)
    (z : ZMod m) (e : z +ᵥ twoBlocks (m:=m) a = twoBlocks a) : z=0 := by
  let b : ZMod m := ((2*a+1 : Nat) : ZMod m)
  have H : starts (twoBlocks (m:=m) a) = {0,b} := two_starts a hm.le ha
  have Z := start_mem_shift (twoBlocks a) z 0 e (by simp [H])
  simp only [add_zero,H,Finset.mem_insert,Finset.mem_singleton] at Z
  rcases Z with rfl|rfl
  · rfl
  · have B := start_mem_shift (twoBlocks a) b b e (by simp [H])
    simp only [H,Finset.mem_insert,Finset.mem_singleton] at B
    have hn : b≠0 := by
      intro g
      have g' := congrArg ZMod.val g
      change (((2*a+1 : Nat) : ZMod m)).val = (0 : ZMod m).val at g'
      rw [ZMod.val_natCast_of_lt (by omega),ZMod.val_zero] at g'
      omega
    rcases B with B|B
    · have V := congrArg ZMod.val B
      have eq : b+b=((4*a+2 : Nat) : ZMod m) := by
        unfold b
        rw [←Nat.cast_add,show 2*a+1+(2*a+1)=4*a+2 by omega]
      rw [eq,ZMod.val_natCast_of_lt hm,ZMod.val_zero] at V
      omega
    · exact (hn (add_left_cancel (B.trans (add_zero b).symm))).elim

/-- When the two omitted gaps are unequal, the two-interval code
has no nontrivial rotation. The two full orbits and empty set give 2m+1. -/
theorem rare_unequal_gap_count {m : Nat} [NeZero m] (a : Nat)
    (ha : 0<a) (hm : 4*a+2<m) :
    2*m+1 ≤ Nat.card (CircularCuts (1 : ZMod m) (-(a : ZMod m))) := by
  classical
  let H := oneBlock (m:=m) a
  let K := twoBlocks (m:=m) a
  have hH : H.Nonempty := ⟨0,by simp [H,oneBlock]⟩
  have s : H⊆K := by
    intro x h
    have t : x.val≤a := by simpa [H,oneBlock] using h
    simp [K,twoBlocks,t]
  have ne : H≠K := by
    intro e
    let b : ZMod m := ((2*a+1 : Nat) : ZMod m)
    have hb : b.val=2*a+1 := ZMod.val_natCast_of_lt (by omega)
    have hK : b∈K := by simp [K,twoBlocks,hb] <;> omega
    have h : b∈H := e.symm ▸ hK
    have t : b.val≤a := by simpa [H,oneBlock] using h
    omega
  exact two_certified_orbits 1 (-(a : ZMod m)) H K
    (one_block_valid a ha (by omega)) (two_blocks_valid a ha hm.le)
    hH (hH.mono s) (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨s,ne⟩)).ne
    (one_block_free a (by omega) ha) (two_blocks_free a hm ha)


theorem two_blocks_inject_starts {m : Nat} [NeZero m] (a : Nat) (hm : 4*a+2≤m)
    (ha : 0<a) : m ≤ 2*translationCount (twoBlocks (m:=m) a) := by
  classical
  let H := twoBlocks (m:=m) a
  let A := AddAction.stabilizer (ZMod m) H
  letI : Fintype A := Fintype.ofFinite _
  letI : Fintype (AddAction.orbit (ZMod m) H) := Fintype.ofFinite _
  have T := AddAction.card_orbit_mul_card_stabilizer_eq_card_addGroup H (G:=ZMod m)
  have eq : translationCount H * Nat.card A = m := by
    simpa [translationCount,Nat.card_eq_fintype_card,ZMod.card,A] using T
  have zeroH : 0∈starts H := by simp [H,two_starts a hm ha]
  let f (x : A) : ↥(starts H) := ⟨x.val,by
    have e : x.val +ᵥ H = H := AddAction.mem_stabilizer_iff.1 x.prop
    simpa using start_mem_shift H x.val 0 e zeroH⟩
  have inj : Function.Injective f := fun x y e => Subtype.ext
    (congrArg (fun z : ↥(starts H) => z.val) e)
  have hN := Nat.card_le_card_of_injective f inj
  have R : Nat.card ↥(starts H) = 2 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_coe]
    change (starts (twoBlocks (m:=m) a)).card=2
    rw [two_starts a hm ha]
    apply Finset.card_pair
    intro e
    have E := congrArg ZMod.val e
    rw [ZMod.val_zero,ZMod.val_natCast_of_lt (by omega)] at E
    omega
  rw [R] at hN
  calc
    m = translationCount H * Nat.card A := eq.symm
    _ ≤ translationCount H * 2 := Nat.mul_le_mul_left _ hN
    _ = _ := Nat.mul_comm _ _

theorem rare_large_gap_count {m : Nat} [NeZero m] (a : Nat) (hm : 4*a+2≤m)
    (ha : 0<a) : m+1+(m+1)/2 ≤ Nat.card (CircularCuts (1 : ZMod m) (-(a : ZMod m))) := by
  classical
  let H := oneBlock (m:=m) a
  let K := twoBlocks (m:=m) a
  have hH : H.Nonempty := ⟨0,by simp [H,oneBlock]⟩
  have hK : K.Nonempty := ⟨0,by simp [K,twoBlocks]⟩
  have h1 := full_orbit H (one_block_free a (by omega) ha)
  have h2 := two_blocks_inject_starts (m:=m) a hm ha
  have dh : Disjoint (AddAction.orbit (ZMod m) H) (AddAction.orbit (ZMod m) K) := by
    apply Set.disjoint_left.2
    intro X hx hy
    obtain ⟨u,eu⟩ := AddAction.mem_orbit_iff.1 hx
    obtain ⟨v,ev⟩ := AddAction.mem_orbit_iff.1 hy
    change u +ᵥ H = X at eu
    change v +ᵥ K = X at ev
    have e : (starts H).card = (starts K).card := by
      calc
        _ = (starts (u +ᵥ H)).card := by rw [starts_translate,Finset.card_vadd_finset]
        _ = (starts (v +ᵥ K)).card := by rw [eu,ev]
        _ = _ := by rw [starts_translate,Finset.card_vadd_finset]
    have he : (starts K).card=2 := by
      change (starts (twoBlocks (m:=m) a)).card=2
      rw [two_starts a hm ha]
      apply Finset.card_pair
      intro e
      have E := congrArg ZMod.val e
      rw [ZMod.val_zero,ZMod.val_natCast_of_lt (by omega)] at E
      omega
    rw [he] at e
    change (starts (oneBlock (m:=m) a)).card = 2 at e
    rw [one_start a (by omega) ha,Finset.card_singleton] at e
    omega
  have HN := count_from_two_translation_orbits 1 (-(a : ZMod m)) H K
    (one_block_valid a ha (by omega)) (two_blocks_valid a ha hm) hH hK dh
  change m≤translationCount H at h1
  change m≤2*translationCount K at h2
  omega

-- When a=4 and m=18, the long return 1,1,(-4)^5 gives this
-- seven-site induced cycle, quite distinct from the five-site interval.
def longRare18 : Finset (ZMod 18) := {0,1,2,16,12,8,4}

theorem rare_eighteen : 37 ≤ Nat.card (CircularCuts (1 : ZMod 18) 14) := by
  letI (H : Finset (ZMod 18)) := valid_decision 1 14 H
  letI (H : Finset (ZMod 18)) := free_decision H
  exact two_certified_orbits 1 14 {0,1,2,3,4} longRare18
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem rare_normalized_large_top {m : Nat} [NeZero m] (a : Nat)
    (ha : 0<a) (hm : 17≤m) (hb : 4*a+2≤m) :
    m+12 ≤ Nat.card (CircularCuts (1 : ZMod m) (-(a : ZMod m))) := by
  by_cases H : 4*a+2<m
  · have q := rare_unequal_gap_count (m:=m) a ha H
    omega
  by_cases B : 21≤m
  · have q := rare_large_gap_count (m:=m) a hb ha
    omega
  have e : m=18 := by omega
  have e' : a=4 := by omega
  subst m a
  have eq : -((4 : Nat) : ZMod 18)=14 := by decide
  rw [eq]
  exact (by decide : 18+12≤37).trans rare_eighteen

end ReversalFormal.ShortestCircular
