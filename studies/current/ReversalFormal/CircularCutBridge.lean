import ReversalFormal.InternalMergerCuts

namespace ReversalFormal
namespace PairOrbits
variable {A : Type u} (p : Equiv.Perm A) (h : A)

theorem points_eq_cycle : Points p h = Cycle p h := by
  ext z
  constructor
  · rintro ⟨n,e⟩
    exact MulAction.mem_orbit_iff.2 ⟨⟨p^n,⟨n,rfl⟩⟩,e⟩
  · intro he
    obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.1 he
    obtain ⟨n,hn⟩ := g.prop
    refine ⟨n,?_⟩
    change (p^n) h=z
    change p^n=g.val at hn
    rw [hn]
    exact hg

noncomputable def pointCoordinates : Points p h ≃ ZMod (cyclePeriod p h) :=
  (Equiv.setCongr (points_eq_cycle p h)).trans (cycleCoordinates p h)

theorem point_period_card [Finite A] : cyclePeriod p h = Nat.card (Points p h) := by
  classical
  letI : Fintype (Cycle p h) := Fintype.ofFinite _
  rw [cycle_period_card,←Nat.card_eq_fintype_card,points_eq_cycle]

theorem point_origin : ((pointCoordinates p h).symm 0).val = h := by
  change ((cycleCoordinates p h).symm 0).val=h
  rw [←Int.cast_zero]
  unfold cycleCoordinates
  rw [MulAction.orbitZPowersEquiv_symm_apply']
  change (p^(0:ℤ)) h=h
  simp

theorem point_integer_shift (z : ZMod (cyclePeriod p h)) (n : ℤ) :
    ((pointCoordinates p h).symm (z+n)).val = (p^n) ((pointCoordinates p h).symm z).val := by
  change ((cycleCoordinates p h).symm (z+n)).val = (p^n) ((cycleCoordinates p h).symm z).val
  obtain ⟨j,rfl⟩ := ZMod.intCast_surjective z
  rw [add_comm,←Int.cast_add]
  unfold cycleCoordinates
  rw [MulAction.orbitZPowersEquiv_symm_apply',MulAction.orbitZPowersEquiv_symm_apply']
  change (p^(n+j)) h = (p^n) ((p^j) h)
  rw [zpow_add]
  rfl

end PairOrbits

namespace ExitObstructions
variable {Q : Type u} [Fintype Q] (D : DFA Q) (F : PrefixNormalForm D)

noncomputable local instance : DecidableEq (F.CoreState D) := Classical.decEq _

def CircularCuts {l : Nat} (s t : ZMod l) :=
  { H : Finset (ZMod l) // ∀ u∈H, u+s ∈ H ↔ u+t ∉ H }

theorem circular_cuts_inject (p : Equiv.Perm (F.CoreState D)) (h x y : F.CoreState D)
    (hx : x∈PairOrbits.Points p h) (hy : y∈PairOrbits.Points p h) :
    Nat.card (CircularCuts (PairOrbits.pointCoordinates p h ⟨x,hx⟩)
      (PairOrbits.pointCoordinates p h ⟨y,hy⟩)) ≤ Nat.card (InternalCuts D F p h x y) := by
  classical
  let e := PairOrbits.pointCoordinates p h
  let s := e ⟨x,hx⟩
  let t := e ⟨y,hy⟩
  let f : ZMod (cyclePeriod p h) ↪ F.CoreState D :=
    ⟨fun z => (e.symm z).val, fun _ _ h => e.symm.injective (Subtype.ext h)⟩
  have h0 : f 0 = h := PairOrbits.point_origin p h
  have hS : f s = x := congrArg Subtype.val (e.symm_apply_apply ⟨x,hx⟩)
  have hT : f t = y := congrArg Subtype.val (e.symm_apply_apply ⟨y,hy⟩)
  have sh (z : ZMod (cyclePeriod p h)) (n : ℤ) :
      f (z+n)=(p^n) (f z) := PairOrbits.point_integer_shift p h z n
  have hm (H : Finset (ZMod (cyclePeriod p h))) (z : ZMod (cyclePeriod p h)) :
      f z ∈ H.map f ↔ z∈H := by
    rw [Finset.mem_map]
    constructor
    · rintro ⟨u,hu,hzu⟩; exact f.injective hzu ▸ hu
    · exact fun hz => ⟨z,hz,rfl⟩
  have conv (H : CircularCuts s t) : H.val.map f ⊆ cycleSites D F p h ∧
      ∀ n : ℤ, (p^n) h ∈ H.val.map f → ((p^n) x ∈ H.val.map f ↔ (p^n) y ∉ H.val.map f) := by
    refine ⟨?_,?_⟩
    · intro z hz
      obtain ⟨j,_,rfl⟩ := Finset.mem_map.1 hz
      exact (mem_cycleSites D F p h _).2 (e.symm j).prop
    · intro n hn
      have a : (p^n) h=f (n : ZMod (cyclePeriod p h)) := by
        have q := sh 0 n
        rw [zero_add,h0] at q
        exact q.symm
      have b : (p^n) x=f ((n : ZMod (cyclePeriod p h))+s) := by
        rw [add_comm,sh,hS]
      have c : (p^n) y=f ((n : ZMod (cyclePeriod p h))+t) := by
        rw [add_comm,sh,hT]
      rw [a,hm] at hn
      rw [b,c,hm,hm]
      exact H.prop _ hn
  let map (H : CircularCuts s t) : InternalCuts D F p h x y :=
    ⟨H.val.map f,conv H⟩
  have hi : Function.Injective map := by
    intro X Y e
    have ee := congrArg (fun v : InternalCuts D F p h x y => v.val) e
    change X.val.map f = Y.val.map f at ee
    exact Subtype.ext (Finset.map_injective f ee)
  letI : Fintype (InternalCuts D F p h x y) := by
    unfold InternalCuts
    infer_instance
  exact Nat.card_le_card_of_injective map hi

theorem circular_deficit_lower (a : Bool) (p : Equiv.Perm (F.CoreState D))
    (hp : ∀ z, (p z).val = D.step z.val a)
    (h x y : F.CoreState D) (he : exits D F (!a) = {h})
    (hm : D.step x.val (!a)=D.step y.val (!a))
    (hx : x∈PairOrbits.Points p h) (hy : y∈PairOrbits.Points p h)
    (hl : 13 ≤ Nat.card (PairOrbits.Points p h)) :
    Nat.card (CircularCuts (PairOrbits.pointCoordinates p h ⟨x,hx⟩)
      (PairOrbits.pointCoordinates p h ⟨y,hy⟩)) *
      2 ^ Nat.card {z // z∉PairOrbits.Points p h} ≤ F.deficit D :=
  (Nat.mul_le_mul_right _ (circular_cuts_inject D F p h x y hx hy)).trans
    (internal_cut_deficit_lower D F a p hp h x y he hm hx hy hl)


/-- Exactly the combinatorial obligations still needed by the internal
merger exclusion. No cyclic-count bound is assumed elsewhere. -/
def CircularCountObligation : Prop :=
  (∀ (l : Nat) (s t : ZMod l), 13 ≤ l → s ≠ 0 → t ≠ 0 → s ≠ t →
    l+1 ≤ Nat.card (CircularCuts s t)) ∧
  (∀ (l : Nat) (s t : ZMod l), 17 ≤ l → s ≠ 0 → t ≠ 0 → s ≠ t →
    l+12 ≤ Nat.card (CircularCuts s t))

private theorem pow_two_ge_incr (r : Nat) : r+1 ≤ 2^r := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [pow_succ]
    omega

theorem no_internal_merge_from_circular_count (count : CircularCountObligation)
    (a : Bool) (p : Equiv.Perm (F.CoreState D))
    (hp : ∀ z, (p z).val = D.step z.val a)
    (h x y : F.CoreState D) (he : exits D F (!a) = {h})
    (hne : x≠y) (hm : D.step x.val (!a)=D.step y.val (!a))
    (hx : x∈PairOrbits.Points p h) (hy : y∈PairOrbits.Points p h)
    (hk : 17 ≤ Nat.card (F.CoreState D))
    (hd : F.deficit D ≤ Nat.card (F.CoreState D)+11) : False := by
  classical
  let L := cyclePeriod p h
  let r := Nat.card {z // z∉PairOrbits.Points p h}
  let k := Nat.card (F.CoreState D)
  let c := PairOrbits.pointCoordinates p h
  let s := c ⟨x,hx⟩
  let t := c ⟨y,hy⟩
  have ll : L=Nat.card (PairOrbits.Points p h) := PairOrbits.point_period_card p h
  have eq : L+r=k := by
    rw [ll]
    have E := Nat.card_congr (Equiv.sumCompl (fun z => z∈PairOrbits.Points p h))
    rwa [Nat.card_sum] at E
  have hneq := merge_not_exit D F (!a) he hne hm
  have hs : s≠0 := by
    intro e
    apply hneq.1
    have e' := congrArg (fun j => (c.symm j).val) e
    change (c.symm (c ⟨x,hx⟩)).val = (c.symm 0).val at e'
    rw [c.symm_apply_apply,show (c.symm 0).val=h from PairOrbits.point_origin p h] at e'
    exact e'
  have ht : t≠0 := by
    intro e
    apply hneq.2
    have e' := congrArg (fun j => (c.symm j).val) e
    change (c.symm (c ⟨y,hy⟩)).val = (c.symm 0).val at e'
    rw [c.symm_apply_apply,show (c.symm 0).val=h from PairOrbits.point_origin p h] at e'
    exact e'
  have hst : s≠t := fun e => hne (congrArg Subtype.val (c.injective e))
  obtain ⟨hl,_⟩ := exit_cycle_length_and_budget D F a p hp h he hk hd
  have L13 : 13 ≤ L := by omega
  have low : Nat.card (CircularCuts s t) * 2^r ≤ F.deficit D :=
    circular_deficit_lower D F a p hp h x y he hm hx hy hl
  by_cases hr : r=0
  · have h17 : 17 ≤ L := by omega
    have w := count.2 L s t h17 hs ht hst
    rw [hr,pow_zero,Nat.mul_one] at low
    omega
  · have b := count.1 L s t L13 hs ht hst
    have e := Nat.mul_le_mul b (pow_two_ge_incr r)
    have hprod := e.trans low
    have lower := Nat.mul_le_mul_left L (show 1≤r by omega)
    rw [Nat.mul_one] at lower
    rw [Nat.mul_add,Nat.mul_one,Nat.add_mul,Nat.one_mul] at hprod
    omega

theorem all_mergers_outside_from_circular_count (count : CircularCountObligation)
    (a : Bool) (p : Equiv.Perm (F.CoreState D))
    (hp : ∀ z, (p z).val = D.step z.val a)
    (h x y : F.CoreState D) (he : exits D F (!a) = {h})
    (hne : x≠y) (hm : D.step x.val (!a)=D.step y.val (!a))
    (hk : 17 ≤ Nat.card (F.CoreState D))
    (hd : F.deficit D ≤ Nat.card (F.CoreState D)+11) :
    x∉PairOrbits.Points p h ∧ y∉PairOrbits.Points p h := by
  have e := no_cross_merge_of_small_deficit D F a p hp h he hk hd hne hm
  have hn : x∉PairOrbits.Points p h := fun hX =>
    no_internal_merge_from_circular_count D F count a p hp h x y he hne hm hX (e.mp hX) hk hd
  exact ⟨hn,fun hY => hn (e.mpr hY)⟩

end ExitObstructions
end ReversalFormal
