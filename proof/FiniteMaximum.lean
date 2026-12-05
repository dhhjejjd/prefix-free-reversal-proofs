import MixedCube
namespace FiniteMaximum
open CanonicalReversal FiniteResidual BinaryReduction ExitOrbit UniqueExit NearStructure CollisionOrbit CycleCoordinates InnerCollision OuterCollision Maximum Synchrony TwoExits
attribute [local instance] Classical.propDecidable
theorem small_inner_double (L : Lang Bool) (free : PrefixFree L) (C : Catalog (Core L))
    (a) (B : Bijection (Core L) (Core L)) (maps : ∀ x,tag L a x=some (B.toFun x))
    (h) (acc : exit L (!a) h) (sole : ∀ x,tag L (!a) x=none ↔ x=h)
    (u v z : Core L) (ne : u≠v) (cu : tag L (!a) u=some z) (cv : tag L (!a) v=some z)
    (iu : orbit B.fromFun h u) (iv : orbit B.fromFun h v)
    (outside : ∃ x,¬orbit B.fromFun h x) (lo : 7≤period C B h) (hi : period C B h≤15) :
    2*CycleAudit.target (period C B h)≤missing L C := by
  let E := coordinates C B h
  let s := E.fromFun ⟨u,iu⟩
  let t := E.fromFun ⟨v,iv⟩
  have su : (point B h s).val=u := congrArg Subtype.val (E.right_inv ⟨u,iu⟩)
  have tv : (point B h t).val=v := congrArg Subtype.val (E.right_inv ⟨v,iv⟩)
  have pos (r : Fin (period C B h)) (hz : tag L (!a) (point B h r).val=some z) : 0<r.val := by
    apply Nat.pos_of_ne_zero; intro eq
    have eh : (point B h r).val=h := by change iterate _ r.val h=h; rw [eq]; rfl
    rw [eh,(sole h).mpr rfl] at hz; contradiction
  rw [← su] at cu; rw [← tv] at cv
  have bound (x y : Fin (period C B h)) (xy : x.val<y.val)
      (cx : tag L (!a) (point B h x).val=some z) (cy : tag L (!a) (point B h y).val=some z) :
      2*CycleAudit.target (period C B h)≤missing L C := by
    obtain ⟨nd,len,ok⟩ := CycleAudit.small _ (by omega) hi x y (pos x cx) xy
    exact Nat.le_trans (Nat.mul_le_mul_left 2 len) (double_list L free C a B maps h acc sole x y z cx cy (by omega) _ nd ok outside)
  by_cases lt : s.val<t.val
  · exact bound s t lt cu cv
  have n : s.val≠t.val := fun e => ne (su.symm.trans ((congrArg (fun i => (point B h i).val) (Fin.ext e)).trans tv))
  exact bound t s (by omega) cv cu


theorem fourteen (L : Lang Bool) (free : PrefixFree L) (D : Catalog (State L)) (size : D.size=14) :
    16≤missing L (cores L D) := by
  let C := cores L D
  change 16≤missing L C
  apply Nat.le_of_not_gt; intro low
  have word := nonempty_of_size L D (by omega)
  have sz : C.size+2=D.size := core_size L free word D
  have sk : C.size=12 := by omega
  let q := C.index.fromFun ⟨0,by omega⟩
  obtain ⟨a,⟨B,maps⟩,other⟩ := unique_permutation L free C q (by rw [sk]; omega)
  obtain ⟨h,acc⟩ := has_exit L free q a ⟨B,maps⟩
  have out := seed_exits L free _ h acc
  have sole (x) : tag L (!a) x=none ↔ x=h := by
    refine ⟨fun ex => ?_,fun e => e ▸ out⟩
    apply Classical.byContradiction; intro ne
    have b := strong L free C (by omega) a B maps x h ne ex out
    rw [sk] at b; omega
  have bud : missing L C<2^(C.size-4) := by rw [sk]; omega
  have moved := moved_needed L free C (by omega) bud a B maps h acc sole
  obtain ⟨u,v,z,ne,cu,cv⟩ := collision_needed L free C (by omega) bud a B maps h acc sole
  let O := restrict C (fun x => ¬orbit B.fromFun h x)
  let r := O.size
  let l := period C B h
  have partition : l+r=C.size := by have p := filter_partition C (orbit B.fromFun h); rw [cycle_size] at p; exact p
  have ob : 2^r≤missing L C := outside_bound L free C a B maps h out moved
  have r3 : r≤3 := by
    apply Nat.le_of_not_gt; intro four
    have e : 2^4≤2^r := Nat.pow_le_pow_right (by decide) four; omega
  have three : 3≤(restrict C (orbit B.fromFun h)).size := by rw [cycle_size]; change 3≤l; omega
  have mix (p q) (cp : tag L (!a) p=some z) (cq : tag L (!a) q=some z)
      (ip : orbit B.fromFun h p) (oq : ¬orbit B.fromFun h q) : False := by
    by_cases large : 10≤l
    · have := MixedCube.sixteen L free C a B maps h acc sole p q z cp cq ip oq large; omega
    · have b := mixed_count L free C a B maps h acc sole moved three p q z ip oq cp cq
      rw [cycle_size] at b; change 2^r+l≤missing L C at b
      have eq : r=3 := by omega
      rw [eq] at b; omega
  by_cases iu : orbit B.fromFun h u <;> by_cases iv : orbit B.fromFun h v
  · by_cases large : 10≤l
    · have b := small_inner L free C a B maps h acc sole u v z ne cu cv iu iv (by change 7≤l; omega) (by change l≤15; omega)
      change CycleAudit.target l≤_ at b
      simp [CycleAudit.target,show ¬l<7 by omega,show ¬l<10 by omega] at b; omega
    · let x := O.index.fromFun ⟨0,show 0<r by omega⟩
      have b := small_inner_double L free C a B maps h acc sole u v z ne cu cv iu iv ⟨x.val,x.property⟩
        (by change 7≤l; omega) (by change l≤15; omega)
      change 2*CycleAudit.target l≤_ at b
      simp [CycleAudit.target,show ¬l<7 by omega,show l<10 by omega] at b; omega
  · exact mix u v cu cv iu iv
  · exact mix v u cv cu iv iu
  · have power : 2^4≤2^(l-2) := Nat.pow_le_pow_right (by decide) (by omega)
    by_cases r2 : r≤2
    · have b := two_outside L free C a B maps h acc sole u v z cu cv ne iu iv r2 (by change 2≤l; omega)
      change 2^(l-2)≤_ at b; omega
    · have b := three_outside L free C a B maps h acc sole moved u v z ne cu cv iu iv r3
        (by change 3≤l; omega) (by change l%3=0; omega)
      change 2^r+l≤missing L C ∨ 2^(l-2)≤missing L C at b
      have eq : r=3 := by omega
      rw [eq] at b; omega

theorem exact_range (n : Nat) (lo : 12≤n) (hi : n≤17) :
    (∀ L : Lang Bool,PrefixFree L → Bijection (State L) (Fin n) → AtMost (rev L) (BinaryWitness.claimed n)) ∧
    (∃ L : Lang Bool,PrefixFree L ∧ Nonempty (Bijection (State L) (Fin n)) ∧
      Nonempty (Bijection (State (rev L)) (Fin (BinaryWitness.claimed n)))) := by
  by_cases ex : n%3=2
  · refine ⟨?_,BinaryWitness.attained n (by omega)⟩
    intro L free B
    by_cases eq : n=17
    · subst n; exact Exceptional.exact_seventeen.1 L free B
    · have e : n=14 := by omega
      subst n
      have sz := fin_size B
      have u := upper_of_missing L free (ofFin B) (by omega) (fourteen L free _ sz)
      rw [sz] at u; exact u
  · exact exact_nonexceptional n lo hi ex
#print axioms exact_range
end FiniteMaximum
