import Synchrony
namespace Exceptional
open CanonicalReversal FiniteResidual BinaryReduction ExitOrbit UniqueExit NearStructure CollisionOrbit CycleCoordinates InnerCollision OuterCollision Maximum Synchrony
attribute [local instance] Classical.propDecidable

theorem seventeen (L : Lang Bool) (free : PrefixFree L) (D : Catalog (State L))
    (size : D.size=17) : 16≤missing L (cores L D) := by
  let C := cores L D
  change 16≤missing L C
  apply Nat.le_of_not_gt; intro low
  have word := nonempty_of_size L D (by omega)
  have sz : C.size+2=D.size := core_size L free word D
  have budget : missing L C≤D.size-2 := by omega
  obtain ⟨a,B,h,maps,_,acc,sole,⟨u,v,z,ne,cu,cv⟩,moved,ob⟩ := normal L free D word (by omega) budget
  let r := (restrict C (fun x => ¬orbit B.fromFun h x)).size
  let l := period C B h
  have partition : l+r=C.size := by have p := filter_partition C (orbit B.fromFun h); rw [cycle_size] at p; exact p
  change 2^r≤missing L C at ob
  have r3 : r≤3 := by
    apply Nat.le_of_not_gt; intro four
    have e : 2^4≤2^r := Nat.pow_le_pow_right (by decide) four; omega
  have three : 3≤(restrict C (orbit B.fromFun h)).size := by rw [cycle_size]; change 3≤l; omega
  have power : 16≤2^(l-2) := (show 2^4≤2^(l-2) from Nat.pow_le_pow_right (by decide) (by omega))
  by_cases iu : orbit B.fromFun h u <;> by_cases iv : orbit B.fromFun h v
  · have b := small_inner L free C a B maps h acc sole u v z ne cu cv iu iv
      (by change 7≤l; omega) (by change l≤15; omega)
    change CycleAudit.target l≤_ at b
    have e : CycleAudit.target l=17 := by simp [CycleAudit.target,show ¬l<7 by omega,show ¬l<10 by omega]
    omega
  · have := mixed_bound L free C a B maps h acc sole moved three u v z iu iv cu cv; omega
  · have := mixed_bound L free C a B maps h acc sole moved three v u z iv iu cv cu; omega
  · by_cases r2 : r≤2
    · have b := two_outside L free C a B maps h acc sole u v z cu cv ne iu iv r2 (by change 2≤l; omega)
      change 2^(l-2)≤_ at b; omega
    · have b := three_outside L free C a B maps h acc sole moved u v z ne cu cv iu iv r3
        (by change 3≤l; omega) (by change l%3=0; omega)
      change 2^r+l≤missing L C ∨ 2^(l-2)≤missing L C at b
      have rr : r=3 := by omega
      rw [rr] at b; omega

theorem exact_seventeen :
    (∀ L : Lang Bool,PrefixFree L → Bijection (State L) (Fin 17) → AtMost (rev L) 32753) ∧
    (∃ L : Lang Bool,PrefixFree L ∧ Nonempty (Bijection (State L) (Fin 17)) ∧
      Nonempty (Bijection (State (rev L)) (Fin 32753))) := by
  refine ⟨?_,BinaryWitness.attained 17 (by decide)⟩
  intro L free B
  have sz := fin_size B
  have u := upper_of_missing L free (ofFin B) (by omega) (seventeen L free _ sz)
  rw [sz] at u; exact u
#print axioms exact_seventeen
end Exceptional
