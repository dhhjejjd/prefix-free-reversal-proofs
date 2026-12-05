import InnerCollision
namespace OuterCollision
open CanonicalReversal FiniteResidual BinaryReduction ExitOrbit UniqueExit NearStructure CollisionOrbit CycleCoordinates
attribute [local instance] Classical.propDecidable

theorem three_size (C : Catalog X) (x y z : X) (xy : x≠y) (xz : x≠z) (yz : y≠z) : 3≤C.size := by
  have nd : [x,y,z].Nodup := by simp [xy,xz,yz]
  exact nd.length_le_of_subset (fun _ _ => C.covers _)

theorem colored (L : Lang Bool) (free : PrefixFree L) (C : Catalog (Core L))
    (a) (B : Bijection (Core L) (Core L)) (maps : ∀ x,tag L a x=some (B.toFun x))
    (h) (acc : exit L (!a) h) (sole : ∀ x,tag L (!a) x=none ↔ x=h)
    (u v z : Core L) (cu : tag L (!a) u=some z) (cv : tag L (!a) v=some z)
    (ou : ¬orbit B.fromFun h u) (ov : ¬orbit B.fromFun h v)
    (color : Core L → Prop)
    (diff : ∀ j,¬(color (iterate B.fromFun j u) ↔ color (iterate B.fromFun j v)))
    (two : 2≤period C B h) : 2^(period C B h-2)≤missing L C := by
  classical
  let l := period C B h
  let E := coordinates C B h
  let fill (t : Mask (Fin (l-2))) (x : Core L) : Prop :=
    if hx : orbit B.fromFun h x then
      let i := E.fromFun ⟨x,hx⟩
      if e : i.val<2 then True else t ⟨i.val-2,by have hi : i.val<l := i.isLt; omega⟩
    else color x
  have atPt t (i : Fin l) : fill t (point B h i).val ↔
      (if e : i.val<2 then True else t ⟨i.val-2,by have := i.isLt; omega⟩) := by
    have eq : E.fromFun (point B h i)=i := E.left_inv i
    simp only [fill,dif_pos (point B h i).property,eq]
  let M := restrict (ofFin (masks C)) (fun s => ¬Appears L s)
  have miss t : ¬Appears L (fill t) := by
    apply CollisionOrbit.obstruction L free a B maps h acc sole _ _ z cu cv
    · intro thin
      let i : Fin l := ⟨0,by omega⟩
      let j : Fin l := ⟨1,by omega⟩
      have p := thin _ _ ((atPt t i).mpr (by simp [i])) ((atPt t j).mpr (by simp [j]))
      have q := point_inj C B h (Subtype.ext p)
      have := congrArg Fin.val q
      contradiction
    · intro j _
      have noU := fun hit => ou ((orbit_shift C B h u j).mp hit)
      have noV := fun hit => ov ((orbit_shift C B h v j).mp hit)
      simpa only [fill,dif_neg noU,dif_neg noV] using diff j
  let f (t) : {s // ¬Appears L s} := ⟨fill t,miss t⟩
  have inj : Function.Injective f := by
    intro t s e; funext i
    let j : Fin l := ⟨i.val+2,by have := i.isLt; omega⟩
    have eq := congrFun (congrArg Subtype.val e) (point B h j).val
    have iff := ((atPt _ j).symm.trans (Iff.of_eq eq)).trans (atPt _ j)
    apply propext; simpa [j] using iff
  let I : Bijection (Fin (l-2)) (Fin (l-2)) := ⟨id,id,fun _ => rfl,fun _ => rfl⟩
  have le := size_le (ofFin (masks (ofFin I))) M f inj
  rw [fin_size,fin_size] at le; exact le

theorem two_outside (L : Lang Bool) (free : PrefixFree L) (C : Catalog (Core L))
    (a) (B : Bijection (Core L) (Core L)) (maps : ∀ x,tag L a x=some (B.toFun x))
    (h) (acc : exit L (!a) h) (sole : ∀ x,tag L (!a) x=none ↔ x=h)
    (u v z : Core L) (cu : tag L (!a) u=some z) (cv : tag L (!a) v=some z)
    (ne : u≠v) (ou : ¬orbit B.fromFun h u) (ov : ¬orbit B.fromFun h v)
    (small : (restrict C (fun x => ¬orbit B.fromFun h x)).size≤2)
    (two : 2≤period C B h) : 2^(period C B h-2)≤missing L C := by
  classical
  let O := restrict C (fun x => ¬orbit B.fromFun h x)
  have either (x) (no : ¬orbit B.fromFun h x) : x=u ∨ x=v := by
    by_cases e : x=u
    · exact Or.inl e
    right; apply Classical.byContradiction; intro nv
    have bound := three_size O ⟨u,ou⟩ ⟨v,ov⟩ ⟨x,no⟩ (fun eq => ne (congrArg Subtype.val eq))
      (fun eq => e (congrArg Subtype.val eq).symm) (fun eq => nv (congrArg Subtype.val eq).symm)
    change O.size≤2 at small; omega
  apply colored L free C a B maps h acc sole u v z cu cv ou ov (fun x => x=u) _ two
  intro j eq
  have un := either _ (fun hit => ou ((orbit_shift C B h u j).mp hit))
  have vn := either _ (fun hit => ov ((orbit_shift C B h v j).mp hit))
  have neq : iterate B.fromFun j u≠iterate B.fromFun j v := fun e => ne (iter_inj (flip B) j e)
  rcases un with e|e
  · exact neq (e.trans (eq.mp e).symm)
  · rcases vn with f|f
    · exact ne ((eq.mpr f).symm.trans e)
    · exact neq (e.trans f.symm)
#print axioms two_outside
#print axioms colored
end OuterCollision
