import OuterCollision
import BinaryWitness
namespace Maximum
open CanonicalReversal FiniteResidual BinaryReduction ExitOrbit UniqueExit NearStructure CollisionOrbit CycleCoordinates InnerCollision OuterCollision
attribute [local instance] Classical.propDecidable

theorem nonempty_of_size (L : Lang Bool) (D : Catalog (State L)) (big : 2≤D.size) : ∃ w,L w := by
  apply Classical.byContradiction; intro no
  have same (q : State L) : q=state L [] := by
    apply Subtype.ext; rw [← represents q]; funext w
    exact propext ⟨fun h => False.elim (no ⟨_,h⟩),fun h => False.elim (no ⟨_,h⟩)⟩
  have le := D.distinct.length_le_of_subset (l₂:=[state L []]) (fun x _ => by simp [same x])
  change D.size≤1 at le; omega

theorem small_inner (L : Lang Bool) (free : PrefixFree L) (C : Catalog (Core L))
    (a) (B : Bijection (Core L) (Core L)) (maps : ∀ x,tag L a x=some (B.toFun x))
    (h) (acc : exit L (!a) h) (sole : ∀ x,tag L (!a) x=none ↔ x=h)
    (u v z : Core L) (ne : u≠v) (cu : tag L (!a) u=some z) (cv : tag L (!a) v=some z)
    (iu : orbit B.fromFun h u) (iv : orbit B.fromFun h v)
    (lo : 7≤period C B h) (hi : period C B h≤15) :
    CycleAudit.target (period C B h)≤missing L C := by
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
      CycleAudit.target (period C B h)≤missing L C := by
    obtain ⟨nd,len,ok⟩ := CycleAudit.small _ (by omega) hi x y (pos x cx) xy
    exact Nat.le_trans len (inner_list_bound L free C a B maps h acc sole x y z cx cy (by omega) _ nd ok)
  by_cases lt : s.val<t.val
  · exact bound s t lt cu cv
  have n : s.val≠t.val := fun e => ne (su.symm.trans ((congrArg (fun i => (point B h i).val) (Fin.ext e)).trans tv))
  exact bound t s (by omega) cv cu

theorem eight (L : Lang Bool) (free : PrefixFree L) (D : Catalog (State L))
    (lo : 12≤D.size) (hi : D.size≤17) : 8≤missing L (cores L D) := by
  classical
  let C := cores L D
  change 8≤missing L C
  apply Nat.le_of_not_gt; intro low
  have word := nonempty_of_size L D (by omega)
  have sz : C.size+2=D.size := core_size L free word D
  have budget : missing L C≤D.size-2 := by omega
  obtain ⟨a,B,h,maps,_,acc,sole,⟨u,v,z,ne,cu,cv⟩,moved,ob⟩ := normal L free D word (by omega) budget
  let r := (restrict C (fun x => ¬orbit B.fromFun h x)).size
  let l := period C B h
  have partition : l+r=C.size := by have p := filter_partition C (orbit B.fromFun h); rw [cycle_size] at p; exact p
  change 2^r≤missing L C at ob
  have r2 : r≤2 := by
    apply Nat.le_of_not_gt; intro three
    have e : 2^3≤2^r := Nat.pow_le_pow_right (by decide) three; omega
  have three : 3≤(restrict C (orbit B.fromFun h)).size := by rw [cycle_size]; change 3≤l; omega
  by_cases iu : orbit B.fromFun h u <;> by_cases iv : orbit B.fromFun h v
  · have b := small_inner L free C a B maps h acc sole u v z ne cu cv iu iv
      (by change 7≤l; omega) (by change l≤15; omega)
    change CycleAudit.target l≤_ at b
    have large : ¬l<7 := by omega
    simp only [CycleAudit.target,if_neg large] at b; split at b <;> omega
  · have b := mixed_bound L free C a B maps h acc sole moved three u v z iu iv cu cv; omega
  · have b := mixed_bound L free C a B maps h acc sole moved three v u z iv iu cv cu; omega
  · have b := two_outside L free C a B maps h acc sole u v z cu cv ne iu iv r2 (by change 2≤l; omega)
    change 2^(l-2)≤missing L C at b
    have e : 2^3≤2^(l-2) := Nat.pow_le_pow_right (by decide) (by omega); omega

def AtMost (L : Lang Bool) (n : Nat) := ∃ f : State L → Fin n, Function.Injective f
theorem upper_of_missing (L : Lang Bool) (free : PrefixFree L) (D : Catalog (State L))
    (big : 2≤D.size) (lb : m≤missing L (cores L D)) :
    AtMost (rev L) (1+2^(D.size-2)-m) := by
  let B := exact_count L free (nonempty_of_size L D big) D
  let f (x : State (rev L)) : Fin (1+2^(D.size-2)-m) := ⟨(B.toFun x).val,by have := (B.toFun x).isLt; omega⟩
  refine ⟨f,fun {x y} e => ?_⟩
  have ev := congrArg (fun i : Fin (1+2^(D.size-2)-m) => i.val) e
  exact (B.left_inv x).symm.trans ((congrArg B.fromFun (Fin.ext ev)).trans (B.left_inv y))

theorem exact_nonexceptional (n : Nat) (lo : 12≤n) (hi : n≤17) (res : n%3≠2) :
    (∀ L : Lang Bool,PrefixFree L → Bijection (State L) (Fin n) → AtMost (rev L) (BinaryWitness.claimed n)) ∧
    (∃ L : Lang Bool,PrefixFree L ∧ Nonempty (Bijection (State L) (Fin n)) ∧
      Nonempty (Bijection (State (rev L)) (Fin (BinaryWitness.claimed n)))) := by
  refine ⟨?_,BinaryWitness.attained n (by omega)⟩
  intro L free B
  have sz := fin_size B
  have u := upper_of_missing L free (ofFin B) (by omega) (eight L free (ofFin B) (by omega) (by omega))
  rw [sz] at u
  have e : 1+2^(n-2)-8=BinaryWitness.claimed n := by simp [BinaryWitness.claimed,res]; omega
  exact e ▸ u
#print axioms eight
#print axioms exact_nonexceptional
end Maximum
