import AllParameters
import ExtremalOrbit
namespace ExtremalStructure
open CanonicalReversal FiniteResidual BinaryReduction ExitOrbit UniqueExit NearStructure CollisionOrbit CycleCoordinates InnerCollision OuterCollision Maximum Synchrony TwoExits FiberCount ExactUpper ExtremalOrbit
attribute [local instance] Classical.propDecidable

theorem outside_fixed (C : Catalog X) (B : Bijection X X) (h u : X) (ou : ¬orbit B.fromFun h u)
    (third : period C B u=3) (bound : (restrict C (fun x => ¬orbit B.fromFun h x)).size≤4)
    (x : X) (out : ¬orbit B.fromFun h x) (other : ¬orbit B.fromFun u x) : B.fromFun x=x := by
  let O := restrict C (fun x => ¬orbit B.fromFun h x)
  let f (y : {y // orbit B.fromFun u y}) : {x // ¬orbit B.fromFun h x} := ⟨y.val,by
    obtain ⟨j,e⟩ := y.property; intro hit; exact ou ((orbit_shift C B h u j).mp (e.symm ▸ hit))⟩
  let g (y : {y // orbit B.fromFun x y}) : {x // ¬orbit B.fromFun h x} := ⟨y.val,by
    obtain ⟨j,e⟩ := y.property; intro hit; exact out ((orbit_shift C B h x j).mp (e.symm ▸ hit))⟩
  have dis y z (e : f y=g z) : False := by
    have eq : (f y).val=(g z).val := congrArg Subtype.val e
    obtain ⟨j,ej⟩ := z.property
    exact other ((orbit_shift C B u x j).mp ((eq.trans ej.symm) ▸ y.property))
  have le := two_families (restrict C (orbit B.fromFun u)) (restrict C (orbit B.fromFun x)) O f g
    (fun {_ _} e => Subtype.ext (congrArg (fun z : {x // ¬orbit B.fromFun h x} => z.val) e))
    (fun {_ _} e => Subtype.ext (congrArg (fun z : {x // ¬orbit B.fromFun h x} => z.val) e)) dis
  rw [cycle_size,cycle_size,third] at le
  have spec := (period_spec C B x).1
  change O.size≤4 at bound
  have one : period C B x=1 := by omega
  have e := spec.2; rw [one] at e; exact e

def outsideSize (n : Nat) := if n%3=2 then 4 else 3

theorem classify (L : Lang Bool) (free : PrefixFree L) (D : Catalog (State L)) (big : 12≤D.size)
    (best : missing L (cores L D)≤deficit D.size) :
    let C := cores L D
    ∃ (a : Bool) (B : Bijection (Core L) (Core L)) (h u : Core L),
      (∀ x,tag L a x=some (B.toFun x)) ∧ (∀ x,tag L (!a) x=none ↔ x=h) ∧
      ¬orbit B.fromFun h u ∧ period C B u=3 ∧ (period C B h)%3≠0 ∧
      period C B h=D.size-2-outsideSize D.size ∧
      (∀ x,¬orbit B.fromFun h x → ¬orbit B.fromFun u x → B.fromFun x=x) ∧
      (∀ S,¬Appears L S ↔ ∀ x,orbit B.fromFun h x → S x) := by
  classical
  let C := cores L D
  change missing L C≤_ at best
  have mb : missing L C≤16 := by unfold deficit at best; split at best <;> omega
  have word := nonempty_of_size L D (by omega)
  have sz : C.size+2=D.size := core_size L free word D
  have branch : (D.size%3=2 ∧ 12≤C.size) ∨ (D.size%3≠2 ∧ missing L C≤8) := by
    by_cases e : D.size%3=2
    · exact Or.inl ⟨e,by omega⟩
    · exact Or.inr ⟨e,by simpa [deficit,e] using best⟩
  have pow : 2^10≤2^C.size := Nat.pow_le_pow_right (by decide) (by omega)
  have pow' : 2^6≤2^(C.size-4) := Nat.pow_le_pow_right (by decide) (by omega)
  let q := C.index.fromFun ⟨0,by omega⟩
  obtain ⟨a,⟨B,maps⟩,_⟩ := unique_permutation L free C q (by omega)
  obtain ⟨h,acc⟩ := has_exit L free q a ⟨B,maps⟩
  have out := seed_exits L free _ h acc
  have sole (x) : tag L (!a) x=none ↔ x=h := by
    refine ⟨fun ex => ?_,fun e => e ▸ out⟩
    apply Classical.byContradiction; intro ne
    rcases strong L free C (by omega) a B maps x h ne ex out with b|b <;> omega
  have moved := moved_needed L free C (by omega) (by omega) a B maps h acc sole
  obtain ⟨u,v,z,ne,cu,cv⟩ := collision_needed L free C (by omega) (by omega) a B maps h acc sole
  let r := (restrict C (fun x => ¬orbit B.fromFun h x)).size
  let l := period C B h
  have part : l+r=C.size := by have p := filter_partition C (orbit B.fromFun h); rw [cycle_size] at p; exact p
  have ob : 2^r≤missing L C := outside_bound L free C a B maps h out moved
  have r4 : r≤4 := by
    apply Nat.le_of_not_gt; intro v; have e : 2^5≤2^r := Nat.pow_le_pow_right (by decide) v; omega
  have alt : (D.size%3=2 ∧ 8≤l) ∨ (D.size%3≠2 ∧ r≤3 ∧ 7≤l ∧ missing L C≤8) := by
    rcases branch with ⟨e,hi⟩|⟨e,low⟩
    · exact Or.inl ⟨e,by omega⟩
    · have r3 : r≤3 := by
        apply Nat.le_of_not_gt; intro v; have e : 2^4≤2^r := Nat.pow_le_pow_right (by decide) v; omega
      exact Or.inr ⟨e,r3,by omega,low⟩
  have three : 3≤(restrict C (orbit B.fromFun h)).size := by rw [cycle_size]; change 3≤l; omega
  have pw : 2^5≤2^(l-2) := Nat.pow_le_pow_right (by decide) (by omega)
  have mix (p q) (cp : tag L (!a) p=some z) (cq : tag L (!a) q=some z)
      (ip : orbit B.fromFun h p) (oq : ¬orbit B.fromFun h q) : False := by
    by_cases large : 10≤l
    · have b := MixedCube.seventeen L free C a B maps h acc sole p q z cp cq ip oq large; omega
    · have b := mixed_count L free C a B maps h acc sole moved three p q z ip oq cp cq
      rw [cycle_size] at b; change 2^r+l≤missing L C at b
      have rg := exp_gt r
      rcases branch with ⟨_,hi⟩|⟨_,low⟩
      · have r3 : 3≤r := by omega
        by_cases rEq : r=3
        · rw [rEq] at b; omega
        · have e : r=4 := by omega
          rw [e] at b; omega
      · omega
  have inner (iu : orbit B.fromFun h u) (iv : orbit B.fromFun h v) : False := by
    by_cases short : l≤15
    · have b := small_product L free C a B maps h acc sole u v z ne cu cv iu iv (by change 7≤l; omega) short
      change 2^r*CycleAudit.target l≤_ at b
      by_cases large : 10≤l
      · have t : CycleAudit.target l=17 := by simp [CycleAudit.target,show ¬l<7 by omega,show ¬l<10 by omega]
        rw [t] at b; have := Nat.two_pow_pos r; omega
      · have t : CycleAudit.target l=8 := by simp [CycleAudit.target,show ¬l<7 by omega,show l<10 by omega]
        rw [t] at b
        rcases branch with ⟨_,hi⟩|⟨_,low⟩
        · have p : 2^3≤2^r := Nat.pow_le_pow_right (by decide) (by omega); omega
        · have p : 2^1≤2^r := Nat.pow_le_pow_right (by decide) (by omega); omega
    · have enough : Enough l := by
        by_cases small : l≤252
        · exact AllParameters.covered l (by omega) small
        · exact LongCycles.large l (by omega)
      have := exclude_inner L free C a B maps h acc sole u v z ne cu cv iu iv (by change 4≤l; omega) enough; omega
  have ou : ¬orbit B.fromFun h u := fun iu => by
    by_cases iv : orbit B.fromFun h v
    · exact inner iu iv
    · exact mix u v cu cv iu iv
  have ov : ¬orbit B.fromFun h v := fun iv => mix v u cv cu iv ou
  rcases color_or_three C B h u v ou ne r4 with ⟨color,diff⟩|⟨su,same⟩
  · have b := colored L free C a B maps h acc sole u v z cu cv ou ov color diff (by change 2≤l; omega)
    change 2^(l-2)≤_ at b; omega
  have rr : 3≤r := by have p := other_orbit C B h u ou; rwa [su] at p
  have cop : l%3≠0 := by
    intro div
    have ret := reduceIndex C B u l
    rw [su,div] at ret
    have rv : iterate B.fromFun l v=v := by
      obtain ⟨j,rfl⟩ := same; rw [←iterate_add,Nat.add_comm,iterate_add,←ret]; rfl
    have b := one_hole_bound L free C a B maps h acc sole moved u v z ne cu cv ou ov
      (by change 3≤l; omega) ret.symm rv
    change 2^r+l≤missing L C at b
    by_cases four : r=4
    · rw [four] at b; omega
    · have e : r=3 := by omega
      rw [e] at b
      rcases branch with ⟨_,hi⟩|⟨_,lo⟩ <;> omega
  have re : r=outsideSize D.size := by unfold outsideSize; split <;> omega
  have tight : missing L C≤2^r := by
    rw [re]; unfold outsideSize; unfold deficit at best; split <;> simp_all
  exact ⟨a,B,h,u,maps,sole,ou,su,cop,by change l=_; omega,
    outside_fixed C B h u ou su r4,all_missing L free C a B maps h out moved tight⟩
#print axioms classify
end ExtremalStructure
