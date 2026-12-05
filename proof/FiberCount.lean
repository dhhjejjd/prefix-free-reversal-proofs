import FiniteMaximum
namespace FiberCount
open CanonicalReversal FiniteResidual BinaryReduction ExitOrbit UniqueExit NearStructure CollisionOrbit CycleCoordinates InnerCollision OuterCollision Maximum
attribute [local instance] Classical.propDecidable
def product (C : Catalog X) (D : Catalog Y) : Catalog (X × Y) where
  items := C.items.flatMap (fun x => D.items.map (Prod.mk x))
  distinct := by
    apply List.pairwise_flatMap.mpr; constructor
    · intro x _; exact List.Pairwise.map _ (fun _ _ ne e => ne (congrArg Prod.snd e)) D.distinct
    · apply List.Pairwise.imp _ C.distinct
      intro x y ne u hu v hv eq
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hu
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp hv
      exact ne (congrArg Prod.fst eq)
  covers p := List.mem_flatMap.mpr ⟨p.1,C.covers _,List.mem_map.mpr ⟨p.2,D.covers _,rfl⟩⟩
theorem product_size (C : Catalog X) (D : Catalog Y) : (product C D).size=C.size*D.size := by
  change (C.items.flatMap _).length=C.items.length*D.items.length
  generalize C.items=xs; induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.succ_mul,Nat.add_comm]
theorem product_bound (L : Lang Bool) (free : PrefixFree L) (C : Catalog (Core L))
    (a) (B : Bijection (Core L) (Core L)) (maps : ∀ x,tag L a x=some (B.toFun x))
    (h) (acc : exit L (!a) h) (sole : ∀ x,tag L (!a) x=none ↔ x=h)
    (s t : Fin (period C B h)) (z : Core L)
    (cu : tag L (!a) (point B h s).val=some z) (cv : tag L (!a) (point B h t).val=some z)
    (four : 4≤period C B h) (ds : List Nat) (nd : ds.Nodup)
    (good : ∀ d,d∈ds → CycleAudit.Good (period C B h) s.val t.val d) :
    2^(restrict C (fun x => ¬orbit B.fromFun h x)).size*ds.length≤missing L C := by
  classical
  let O := restrict C (fun x => ¬orbit B.fromFun h x)
  let ext (U : Mask {x // ¬orbit B.fromFun h x}) x := if p : orbit B.fromFun h x then False else U ⟨x,p⟩
  let make U := lift_masks L free C a B maps h acc sole s t z cu cv four ds nd good (ext U)
  let f U := Classical.choose (make U)
  have spec U := Classical.choose_spec (make U)
  let M := restrict (ofFin (masks C)) (fun S => ¬Appears L S)
  let g (ij : Mask {x // ¬orbit B.fromFun h x} × {d // d∈ds}) := f ij.1 ij.2
  have inj : Function.Injective g := by
    rintro ⟨U,d⟩ ⟨V,e⟩ eq
    change f U d=f V e at eq
    have same : U=V := by
      funext x
      have r := (spec U).2 d x.val x.property
      have w := (spec V).2 e x.val x.property
      change (f U d).val _ ↔ _ at r; change (f V e).val _ ↔ _ at w
      rw [eq] at r
      exact propext (by simpa only [ext,dif_neg x.property] using r.symm.trans w)
    subst V
    have de := (spec U).1 eq; rw [de]
  have le := size_le (product (ofFin (masks O)) (memberCatalog ds nd)) M g inj
  rw [product_size,fin_size,show (memberCatalog ds nd).size=ds.length by simp [Catalog.size,memberCatalog]] at le
  exact le

theorem small_product (L : Lang Bool) (free : PrefixFree L) (C : Catalog (Core L))
    (a) (B : Bijection (Core L) (Core L)) (maps : ∀ x,tag L a x=some (B.toFun x))
    (h) (acc : exit L (!a) h) (sole : ∀ x,tag L (!a) x=none ↔ x=h)
    (u v z : Core L) (ne : u≠v) (cu : tag L (!a) u=some z) (cv : tag L (!a) v=some z)
    (iu : orbit B.fromFun h u) (iv : orbit B.fromFun h v)
    (lo : 7≤period C B h) (hi : period C B h≤15) :
    2^(restrict C (fun x => ¬orbit B.fromFun h x)).size*CycleAudit.target (period C B h)≤missing L C := by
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
      2^(restrict C (fun x => ¬orbit B.fromFun h x)).size*CycleAudit.target (period C B h)≤missing L C := by
    obtain ⟨nd,len,ok⟩ := CycleAudit.small _ (by omega) hi x y (pos x cx) xy
    exact Nat.le_trans (Nat.mul_le_mul_left _ len) (product_bound L free C a B maps h acc sole x y z cx cy (by omega) _ nd ok)
  by_cases lt : s.val<t.val
  · exact bound s t lt cu cv
  have n : s.val≠t.val := fun e => ne (su.symm.trans ((congrArg (fun i => (point B h i).val) (Fin.ext e)).trans tv))
  exact bound t s (by omega) cv cu



#print axioms small_product
end FiberCount
