import ReversalFormal.PureReturnStructure
import ReversalFormal.AntipodalTransversals

namespace ReversalFormal.ShortestCircular
open ReversalFormal.ExitObstructions

/-- At quotient index two the shorter-return obstruction leaves
exactly three possibilities for the doubled other step. -/
theorem pure_index_two_types {m : Nat} [NeZero m] (s t : ZMod m) (n : Nat)
    (h : Shortest (stepPair s t) (grouped n 0))
    (gen : AddSubgroup.closure ({s,t} : Set (ZMod m))=⊤)
    (idx : (AddSubgroup.zmultiples s).index=2) :
    (2 : Nat) • t=0 ∨ (2 : Nat) • t=s ∨ (2 : Nat) • t=(2 : Nat) • s := by
  let H := AddSubgroup.zmultiples s
  have hG := quotient_generator s t gen
  have order : addOrderOf (qMap H t) = 2 :=
    (addOrderOf_eq_card_of_zmultiples_eq_top hG).trans idx
  have zero : (2 : Nat) • qMap H t=0 :=
    addOrderOf_dvd_iff_nsmul_eq_zero.1 (by rw [order])
  have memH : (2 : Nat) • t ∈ fullFiber H 0 := by
    rw [mem_fullFiber,map_nsmul]
    exact zero
  rw [←pure_visited_is_subgroup s t n h] at memH
  obtain ⟨i,hi⟩ := (mem_visited _ _ _).1 memH
  have ilt : i.val<n := by simpa using i.isLt
  have eq : i.val • s=(2 : Nat) • t := by
    simpa [pos,weight,grouped,List.take_replicate,List.map_replicate,stepPair,min_eq_left ilt.le] using hi
  have full : n • s=0 := by
    have T := h.returns
    rwa [grouped_weight,zero_nsmul,add_zero] at T
  have ret : weight (stepPair s t) (grouped (n-i.val) 2)=0 := by
    rw [grouped_weight,←eq,←add_nsmul,Nat.sub_add_cancel ilt.le,full]
  have short := h.minimal _ (List.ne_nil_of_length_pos (by simp)) ret
  simp only [grouped_len,Nat.add_zero] at short
  have small : i.val=0 ∨ i.val=1 ∨ i.val=2 := by omega
  rcases small with C|C|C
  · exact Or.inl (by simpa [C] using eq.symm)
  · exact Or.inr (Or.inl (by simpa [C] using eq.symm))
  · exact Or.inr (Or.inr (by simpa [C] using eq.symm))

private theorem antipodal_power (q : Nat) (HQ : 9≤q) : 2*q+11≤2^q := by
  induction q with
  | zero => omega
  | succ q ih =>
    by_cases H : 9≤q
    · have P := ih H
      rw [pow_succ]
      omega
    · have eq : q=8 := by omega
      subst q
      decide

theorem pure_antipodal_sharp {m : Nat} [NeZero m] (s t : ZMod m)
    (hm : 17≤m) (hne : s≠t) (half : (2 : Nat) • t=(2 : Nat) • s)
    (even : 2 ∣ m) : m+12≤Nat.card (CircularCuts s t) := by
  have hδ : (t-s)+(t-s)=0 := by
    rw [sub_add_sub_comm,←two_nsmul,←two_nsmul,half,sub_self]
  have N := antipodal_count s t hne hδ
  obtain ⟨q,e⟩ := even
  have HQ : 9≤q := by omega
  have po := antipodal_power q HQ
  have Q : m/2=q := by omega
  rw [Q] at N
  omega

end ReversalFormal.ShortestCircular
