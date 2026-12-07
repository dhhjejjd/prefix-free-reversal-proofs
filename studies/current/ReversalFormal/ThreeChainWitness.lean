import ReversalFormal.ThreeChainDescent

namespace ReversalFormal
open ReversalFormal.GeneralGates
open ReversalFormal.TopBand

/-- A short circle of length three with any fixed-point chain realizes the
power of two exactly whenever the long circle is prime to three. -/
theorem three_chain_witness (k r : ℕ)
    (three : 3≤r) (long : 3≤k-r) (cop : ¬3∣k-r) :
    RealizesDeficit (k+2) (2^r) := by
  let l := k-r-1
  let m := r-3
  have ll : l+1=k-r := by omega
  have hl : 0<l := by omega
  have big : 2<l+1 := by omega
  have c : ¬3∣l+1 := fun x => cop (ll ▸ x)
  have hd : 3*q l 2≤3 := by rw [three_q l c]
  let P := standardSpec l 2 hl
  refine ⟨Pos l 2 m,inferInstance,machine P m,source_accessible P m hd,source_separated P m hd,
    isPrefixFree P m,?_,?_⟩
  · have C := source_card P m hd
    change Nat.card (Residuals (accepts (machine P m)))=(l+1)+3+m+2 at C
    omega
  · have C := standard_reverse_count_of_complete hl m hd (three_chain_complete big hl c m)
    change Nat.card (Residuals (reverseLang (accepts (machine P m))))+2^(3+m)=1+2^((l+1)+3+m) at C
    have sum : (l+1)+3+m=k := by omega
    have rr : 3+m=r := by omega
    rw [rr,sum] at C
    simpa using C

theorem top_band_three_sufficient (k r : ℕ) (hk : 17≤k)
    (r3 : 3≤r) (hb : 2^r≤k+11) (cop : ¬3∣k-r) :
    RealizesDeficit (k+2) (2^r) := by
  have L := witness_budget_eleven k r hk hb
  exact three_chain_witness k r r3 (by omega) cop

end ReversalFormal
