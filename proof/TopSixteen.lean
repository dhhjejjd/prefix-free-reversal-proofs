import GapBridge
namespace TopSixteen
open CanonicalReversal FiniteResidual BinaryReduction ExitOrbit UniqueExit NearStructure CollisionOrbit CycleCoordinates InnerCollision OuterCollision Maximum Synchrony TwoExits FiberCount ExactUpper ExtremalOrbit GapBridge
attribute [local instance] Classical.propDecidable
theorem necessary (L : Lang Bool) (free : PrefixFree L) (D : Catalog (State L))
    (big : 19≤D.size) (mb : missing L (cores L D)≤16) :
    (missing L (cores L D)=8 ∧ D.size%3≠2) ∨ (missing L (cores L D)=16 ∧ D.size%3≠0) := by
  let C := cores L D
  change missing L C≤16 at mb
  have word := nonempty_of_size L D (by omega)
  have sz : C.size+2=D.size := core_size L free word D
  obtain ⟨a,B,h,maps,_,acc,sole,⟨u,v,z,ne,cu,cv⟩,moved,ob⟩ := normal L free D word (by omega) (show missing L C≤_ by omega)
  let r := (restrict C (fun x => ¬orbit B.fromFun h x)).size
  let l := period C B h
  have part : l+r=C.size := by have p := filter_partition C (orbit B.fromFun h); rw [cycle_size] at p; exact p
  change 2^r≤missing L C at ob
  have r4 : r≤4 := by
    apply Nat.le_of_not_gt; intro five; have p : 2^5≤2^r := Nat.pow_le_pow_right (by decide) five; omega
  have three : 3≤(restrict C (orbit B.fromFun h)).size := by rw [cycle_size]; change 3≤l; omega
  have pw : 2^5≤2^(l-2) := Nat.pow_le_pow_right (by decide) (by omega)
  have sep (x y t) (ix : orbit B.fromFun h x) (cx : tag L (!a) x=some t) (cy : tag L (!a) y=some t) : x=y := by
    apply Classical.byContradiction; intro neq
    by_cases iy : orbit B.fromFun h y
    · by_cases bounded : l≤15
      · have b := small_inner L free C a B maps h acc sole x y t neq cx cy ix iy (by change 7≤l; omega) bounded
        change CycleAudit.target l≤missing L C at b
        simp [CycleAudit.target,show ¬l<7 by omega,show ¬l<10 by omega] at b; omega
      · have enough : Enough l := by
          by_cases sm : l≤252
          · exact AllParameters.covered l (by omega) sm
          · exact LongCycles.large l (by omega)
        have := exclude_inner L free C a B maps h acc sole x y t neq cx cy ix iy (by change 4≤l; omega) enough
        omega
    · have := mixed_bound L free C a B maps h acc sole moved three x y t ix iy cx cy; omega
  have sameCount : missing L C=2^r := exact_missing L free C a B maps h acc sole moved (by change 3≤l; omega) (by omega) sep
  have ou := fun ix => ne (sep _ _ _ ix cu cv)
  have ov := fun iy => ne (sep _ _ _ iy cv cu).symm
  rcases color_or_three C B h u v ou ne r4 with ⟨color,diff⟩|⟨d,same⟩
  · have b := colored L free C a B maps h acc sole u v z cu cv ou ov color diff (by change 2≤l; omega)
    change 2^(l-2)≤_ at b; omega
  have rr : 3≤r := by have p := other_orbit C B h u ou; rwa [d] at p
  have cop : l%3≠0 := by
    intro div
    have ret := reduceIndex C B u l; rw [d,div] at ret
    have rv : iterate B.fromFun l v=v := by
      obtain ⟨j,rfl⟩ := same; rw [←iterate_add,Nat.add_comm,iterate_add,←ret]; rfl
    have b := one_hole_bound L free C a B maps h acc sole moved u v z ne cu cv ou ov
      (by change 3≤l; omega) ret.symm rv
    change 2^r+l≤missing L C at b; omega
  change (missing L C=8 ∧ _) ∨ (missing L C=16 ∧ _)
  by_cases three : r=3
  · rw [three] at sameCount; exact Or.inl ⟨sameCount,by omega⟩
  · have four : r=4 := by omega
    rw [four] at sameCount; exact Or.inr ⟨sameCount,by omega⟩

def Attain (n M : Nat) := ∃ L : Lang Bool,PrefixFree L ∧
  Nonempty (Bijection (State L) (Fin n)) ∧ Nonempty (Bijection (State (rev L)) (Fin (1+2^(n-2)-M)))

theorem spectrum (n M : Nat) (big : 19≤n) (cap : M≤16) :
    Attain n M ↔ (M=8 ∧ n%3≠2) ∨ (M=16 ∧ n%3≠0) := by
  constructor
  · rintro ⟨L,free,⟨B⟩,⟨R⟩⟩
    let D := ofFin B; have sz : D.size=n := fin_size B
    have E := exact_count L free (nonempty_of_size L D (by omega)) D
    have le := size_le (ofFin R) (ofFin E) id (fun _ _ e => e)
    have ge := size_le (ofFin E) (ofFin R) id (fun _ _ e => e)
    rw [fin_size R,fin_size E,sz] at le ge
    have large : 2^10≤2^(n-2) := Nat.pow_le_pow_right (by decide) (by omega)
    have eq : missing L (cores L D)=M := by omega
    have p := necessary L free D (by omega) (by omega)
    rwa [sz,eq] at p
  · intro yes
    rcases yes with ⟨rfl,res⟩|⟨rfl,res⟩
    · obtain ⟨L,f,b,R⟩ := BinaryWitness.attained n (by omega)
      have e : BinaryWitness.claimed n=1+2^(n-2)-8 := by simp [BinaryWitness.claimed,res]; omega
      exact ⟨L,f,b,e ▸ R⟩
    · have e : 2^(n-2)-15=1+2^(n-2)-16 := by omega
      by_cases two : n%3=2
      · obtain ⟨L,f,b,R⟩ := BinaryWitness.attained n (by omega)
        simp only [BinaryWitness.claimed,if_pos two,e] at R
        exact ⟨L,f,b,R⟩
      · obtain ⟨_,K,_,f,_,b,_,R⟩ := BinaryWitness.simultaneous n (by omega) (by omega)
        exact ⟨K,f,b,e ▸ R⟩
#print axioms spectrum
end TopSixteen
