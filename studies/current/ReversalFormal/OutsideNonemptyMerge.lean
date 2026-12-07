import ReversalFormal.GeneratedWeak

namespace ReversalFormal.ShortestCircular
open ReversalFormal.ExitObstructions

theorem circular_weaker_all {m : Nat} (hm : 13≤m) (s t : ZMod m)
    (hs : s≠0) (ht : t≠0) (hne : s≠t) : m+1≤Nat.card (CircularCuts s t) := by
  letI : NeZero m := ⟨by omega⟩
  by_cases h : AddSubgroup.closure ({s,t} : Set (ZMod m))=⊤
  · exact generated_weaker (by omega) s t hs ht hne h
  · exact (by omega : m+1≤m+12).trans (nonGenerating_sharp hm s t hs ht hne h)

private theorem pow_ge_succ (r : Nat) : r+1≤2^r := by
  induction r with
  | zero => decide
  | succ r ih => rw [pow_succ]; omega

end ReversalFormal.ShortestCircular

namespace ReversalFormal.ExitObstructions
open ReversalFormal.ShortestCircular
variable {Q : Type u} [Fintype Q] (D : DFA Q) (F : PrefixNormalForm D)
noncomputable local instance : DecidableEq (F.CoreState D) := Classical.decEq _

theorem internal_merge_excluded_if_outside_nonempty
    (a : Bool) (p : Equiv.Perm (F.CoreState D))
    (hp : ∀ z, (p z).val=D.step z.val a) (h x y : F.CoreState D)
    (he : exits D F (!a)={h}) (hne : x≠y)
    (hm : D.step x.val (!a)=D.step y.val (!a))
    (hx : x∈PairOrbits.Points p h) (hy : y∈PairOrbits.Points p h)
    (hk : 17≤Nat.card (F.CoreState D))
    (hd : F.deficit D≤Nat.card (F.CoreState D)+11)
    (hr : 0<Nat.card {z // z∉PairOrbits.Points p h}) : False := by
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
    have e := Nat.card_congr (Equiv.sumCompl (fun z => z∈PairOrbits.Points p h))
    rwa [Nat.card_sum] at e
  have hneq := merge_not_exit D F (!a) he hne hm
  have hzero (z : PairOrbits.Points p h) (e : c z=0) : z.val=h := by
    have e' := congrArg (fun j => (c.symm j).val) e
    rw [c.symm_apply_apply,show (c.symm 0).val=h from PairOrbits.point_origin p h] at e'
    exact e'
  have hs : s≠0 := fun e => hneq.1 (hzero ⟨x,hx⟩ e)
  have ht : t≠0 := fun e => hneq.2 (hzero ⟨y,hy⟩ e)
  have hst : s≠t := fun e => hne (congrArg Subtype.val (c.injective e))
  obtain ⟨hl,_⟩ := exit_cycle_length_and_budget D F a p hp h he hk hd
  have L13 : 13≤L := by omega
  have low : Nat.card (CircularCuts s t)*2^r ≤ F.deficit D :=
    circular_deficit_lower D F a p hp h x y he hm hx hy hl
  have b := circular_weaker_all L13 s t hs ht hst
  have e := Nat.mul_le_mul b (pow_ge_succ r)
  have hprod := e.trans low
  have lower := Nat.mul_le_mul_left L (show 1≤r by omega)
  rw [Nat.mul_one] at lower
  rw [Nat.mul_add,Nat.mul_one,Nat.add_mul,Nat.one_mul] at hprod
  omega

theorem all_mergers_outside_if_outside_nonempty
    (a : Bool) (p : Equiv.Perm (F.CoreState D))
    (hp : ∀ z, (p z).val=D.step z.val a)
    (h x y : F.CoreState D) (he : exits D F (!a)={h})
    (hne : x≠y) (hm : D.step x.val (!a)=D.step y.val (!a))
    (hk : 17≤Nat.card (F.CoreState D))
    (hd : F.deficit D≤Nat.card (F.CoreState D)+11)
    (hr : 0<Nat.card {z // z∉PairOrbits.Points p h}) :
    x∉PairOrbits.Points p h ∧ y∉PairOrbits.Points p h := by
  have e := no_cross_merge_of_small_deficit D F a p hp h he hk hd hne hm
  have H : x∉PairOrbits.Points p h := fun hx =>
    internal_merge_excluded_if_outside_nonempty D F a p hp h x y he hne hm hx (e.1 hx) hk hd hr
  exact ⟨H,fun hy => H (e.2 hy)⟩

end ReversalFormal.ExitObstructions
