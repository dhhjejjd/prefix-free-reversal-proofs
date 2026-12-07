import ReversalFormal.PureFibersExtra

namespace ReversalFormal.ShortestCircular
open ReversalFormal.ExitObstructions

section Fibers
variable {m : Nat} [NeZero m] (H : AddSubgroup (ZMod m))

private noncomputable def twoFull (t : ZMod m) (c : ZMod m ⧸ H) : Finset (ZMod m) := by
  classical exact fullFiber H c ∪ fullFiber H (c+(qMap H t+qMap H t))

private theorem mem_twoFull (t : ZMod m) (c : ZMod m ⧸ H) (z : ZMod m) :
    z∈twoFull H t c ↔ qMap H z=c ∨ qMap H z=c+(qMap H t+qMap H t) := by
  classical simp [twoFull]

theorem pure_two_full (s t : ZMod m) (hs : s≠0) (hS : qMap H s=0)
    (hord : addOrderOf (qMap H t)=H.index)
    (hg : 6≤H.index) (hH : 2≤Nat.card H) :
    m+12 ≤ Nat.card (CircularCuts s t) := by
  classical
  let Q := ZMod m ⧸ H
  let d := qMap H t
  have hn (j : Nat) (hj : 0<j) (hj' : j≤4) : j • d ≠ 0 := by
    intro E
    have B := Nat.le_of_dvd hj (addOrderOf_dvd_of_nsmul_eq_zero E)
    change addOrderOf (qMap H t)≤j at B
    omega
  have b1 : d≠0 := by simpa using hn 1 (by decide) (by decide)
  have b2 : d+d≠0 := by simpa [two_nsmul] using hn 2 (by decide) (by decide)
  have b3 : (d+d)+d≠0 := by simpa [succ_nsmul,two_nsmul] using hn 3 (by decide) (by decide)
  have b4 : (d+d)+(d+d)≠0 := by
    have E : (4 : Nat) • d=(d+d)+(d+d) := by rw [show (4 : Nat)=2+2 by decide,add_nsmul,two_nsmul]
    rw [←E]
    exact hn 4 (by decide) (by decide)
  have V (c : Q) : CircularValid s t (twoFull H t c) := by
    intro z hz
    have en : qMap H (z+s)=qMap H z := by rw [map_add,hS,add_zero]
    have ps : z+s∈twoFull H t c := (mem_twoFull H t c _).2
      (en.symm ▸ (mem_twoFull H t c z).1 hz)
    have pt : z+t∉twoFull H t c := by
      intro J
      have E := (mem_twoFull H t c z).1 hz
      have F := (mem_twoFull H t c (z+t)).1 J
      change qMap H (z+t)=c ∨ qMap H (z+t)=c+(d+d) at F
      rw [map_add] at F
      change qMap H z+d=c ∨ qMap H z+d=c+(d+d) at F
      rcases E with E|E <;> rw [E] at F <;> rcases F with F|F
      · exact b1 (add_left_cancel (F.trans (add_zero _).symm))
      · have FF : d=d+d := add_left_cancel F
        exact b1 (add_left_cancel (FF.symm.trans (add_zero _).symm))
      · apply b3
        apply add_left_cancel (a:=c)
        calc
          c+((d+d)+d) = c+(d+d)+d := by simp only [add_assoc]
          _ = c := F
          _ = c+0 := (add_zero c).symm
      · exact b1 (add_left_cancel (F.trans (add_zero _).symm))
    exact ⟨fun _ => pt,fun _ => ps⟩
  have I : Function.Injective (twoFull H t) := by
    intro c e E
    have eq (x : Q) : (x=c ∨ x=c+(d+d)) ↔ (x=e ∨ x=e+(d+d)) := by
      have X : rep H x ∈ twoFull H t c ↔ rep H x ∈ twoFull H t e := by rw [E]
      have P := (mem_twoFull H t c (rep H x)).symm.trans
        (X.trans (mem_twoFull H t e (rep H x)))
      simpa only [qRep] using P
    rcases (eq c).1 (Or.inl rfl) with ec|ec
    · exact ec
    · rcases (eq e).2 (Or.inl rfl) with ce|ce
      · exact ce.symm
      · apply (b4 ?_).elim
        apply add_left_cancel (a:=c)
        calc
          c+((d+d)+(d+d)) = (c+(d+d))+(d+d) := by simp only [add_assoc]
          _ = e+(d+d) := by rw [←ce]
          _ = c := ec.symm
          _ = c+0 := (add_zero c).symm
  have W (c : Q) : (twoFull H t c).card=Nat.card H+Nat.card H := by
    have D : Disjoint (fullFiber H c) (fullFiber H (c+(d+d))) := by
      apply Finset.disjoint_left.2
      intro z e f
      rw [mem_fullFiber] at e f
      exact b2 (add_left_cancel ((f.symm.trans e).trans (add_zero _).symm))
    rw [twoFull,Finset.card_union_of_disjoint D,fullFiber_card,fullFiber_card]
  have B := pure_additional_family H s t hs hS b1 b2 (twoFull H t) I V
    (fun c => by rw [W]; omega)
  have e : Nat.card Q=H.index := rfl
  change 1+(m+H.index)+Nat.card Q≤_ at B
  rw [e] at B
  omega

end Fibers
end ReversalFormal.ShortestCircular
