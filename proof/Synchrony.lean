import AnalyticUpper
namespace Synchrony
open CanonicalReversal FiniteResidual BinaryReduction ExitOrbit UniqueExit NearStructure CollisionOrbit CycleCoordinates InnerCollision OuterCollision Maximum
attribute [local instance] Classical.propDecidable

theorem reduce_other (B : Bijection X X) (l) (x : X) (returns : iterate B.fromFun l x=x) (t) :
    iterate B.fromFun (t%l) x=iterate B.fromFun t x := by
  have multiple (j) : iterate B.fromFun (l*j) x=x := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Nat.mul_succ,iterate_add,returns,ih]
  conv => rhs; rw [← Nat.mod_add_div t l,iterate_add,multiple]

theorem one_hole_bound (L : Lang Bool) (free : PrefixFree L) (C : Catalog (Core L))
    (a) (B : Bijection (Core L) (Core L)) (maps : ∀ x,tag L a x=some (B.toFun x))
    (h) (acc : exit L (!a) h) (sole : ∀ x,tag L (!a) x=none ↔ x=h) (moved : B.fromFun h≠h)
    (u v z : Core L) (ne : u≠v) (cu : tag L (!a) u=some z) (cv : tag L (!a) v=some z)
    (ou : ¬orbit B.fromFun h u) (ov : ¬orbit B.fromFun h v)
    (_three : 3≤period C B h)
    (ru : iterate B.fromFun (period C B h) u=u) (rv : iterate B.fromFun (period C B h) v=v) :
    2^(restrict C (fun x => ¬orbit B.fromFun h x)).size+period C B h≤missing L C := by
  classical
  let l := period C B h
  let circ := orbit B.fromFun h
  let I := restrict C circ
  let O := restrict C (fun x => ¬circ x)
  let M := restrict (ofFin (masks C)) (fun s => ¬Appears L s)
  let E := coordinates C B h
  let full (t : Mask {x // ¬circ x}) (x : Core L) : Prop :=
    if p : circ x then True else t ⟨x,p⟩
  have hh t x (hx : circ x) : full t x := by simp [full,hx]
  let f (t) : {s // ¬Appears L s} := ⟨full t,missing_full_cycle L free C a B maps h
    ((sole h).mpr rfl) moved _ (hh t)⟩
  have fi : Function.Injective f := by
    intro t s e; funext x
    have eq := congrFun (congrArg Subtype.val e) x.val
    change full t x.val=full s x.val at eq; simpa only [full,dif_neg x.property] using eq
  let one (i : Fin l) (x : Core L) : Prop :=
    if circ x then x≠(point B h i).val else x=iterate B.fromFun i.val u
  have large i : ¬Thin (one i) := by
    intro thin
    let x := iterate B.fromFun i.val u
    have ox : ¬circ x := fun hit => ou ((orbit_shift C B h u i.val).mp hit)
    have sx : one i x := by simp [one,ox,x]
    let y := if (point B h i).val=h then B.fromFun h else h
    have yy : circ y ∧ y≠(point B h i).val := by
      unfold y; split
      · rename_i e; exact ⟨⟨1,rfl⟩,e.symm ▸ moved⟩
      · rename_i e; exact ⟨⟨0,rfl⟩,Ne.symm e⟩
    have sy : one i y := by simpa only [one,if_pos yy.1] using yy.2
    exact ox ((thin _ _ sy sx) ▸ yy.1)
  have miss i : ¬Appears L (one i) := by
    apply CollisionOrbit.obstruction L free a B maps h acc sole u v z cu cv _ (large i)
    intro j no
    have anchor : circ (iterate B.fromFun j h) := ⟨j,rfl⟩
    have eq : iterate B.fromFun j h=(point B h i).val := by
      apply Classical.byContradiction; intro ne; apply no; simpa only [one,if_pos anchor] using ne
    let q : Fin l := ⟨j%l,Nat.mod_lt _ (period_spec C B h).1.1⟩
    have qi : q=i := point_inj C B h (Subtype.ext ((reduceIndex C B h j).trans eq))
    have phase : j%l=i.val := congrArg Fin.val qi
    have outU := fun hit => ou ((orbit_shift C B h u j).mp hit)
    have outV := fun hit => ov ((orbit_shift C B h v j).mp hit)
    have qu := reduce_other B l u ru j
    have qv := reduce_other B l v rv j
    rw [phase] at qu qv
    change ¬circ (iterate B.fromFun j u) at outU
    change ¬circ (iterate B.fromFun j v) at outV
    simp only [one,if_neg outU,if_neg outV]
    intro iff
    exact ne (iter_inj (flip B) i.val ((qv.trans (iff.mp qu.symm)).symm))
  let g (i : Fin l) : {s // ¬Appears L s} := ⟨one i,miss i⟩
  have gi : Function.Injective g := by
    intro i j eq
    have e := congrFun (congrArg Subtype.val eq) (point B h i).val
    have ci : circ (point B h i).val := (point B h i).property
    change one i _=one j _ at e
    by_cases same : (point B h i).val=(point B h j).val
    · exact point_inj C B h (Subtype.ext same)
    · simp [one,ci,same] at e
  have dis t i (e : f t=g i) : False := by
    have ci : circ (point B h i).val := (point B h i).property
    have eq := congrFun (congrArg Subtype.val e) (point B h i).val
    have bad := Eq.mp eq (hh t _ ci); simpa [g,one,ci] using bad
  let F : Bijection (Fin l) (Fin l) := ⟨id,id,fun _ => rfl,fun _ => rfl⟩
  have le := two_families (ofFin (masks O)) (ofFin F) M f g fi gi dis
  rw [fin_size,fin_size] at le
  have sm : M.size=missing L C := rfl
  have sum : l+O.size=C.size := by have p := filter_partition C circ; rw [show (restrict C circ).size=l from cycle_size C B h] at p; exact p
  rw [sm] at le; exact le

theorem other_orbit (C : Catalog X) (B : Bijection X X) (h u : X) (outside : ¬orbit B.fromFun h u) :
    period C B u≤(restrict C (fun x => ¬orbit B.fromFun h x)).size := by
  let f (x : {x // orbit B.fromFun u x}) : {x // ¬orbit B.fromFun h x} :=
    ⟨x.val,by obtain ⟨t,e⟩ := x.property; exact fun hit => outside ((orbit_shift C B h u t).mp (e.symm ▸ hit))⟩
  have le := size_le (restrict C (orbit B.fromFun u)) (restrict C (fun x => ¬orbit B.fromFun h x))
    f (fun {_ _} eq => Subtype.ext (congrArg (fun t : {x // ¬orbit B.fromFun h x} => t.val) eq))
  rwa [cycle_size] at le

theorem three_outside (L : Lang Bool) (free : PrefixFree L) (C : Catalog (Core L))
    (a) (B : Bijection (Core L) (Core L)) (maps : ∀ x,tag L a x=some (B.toFun x))
    (h) (acc : exit L (!a) h) (sole : ∀ x,tag L (!a) x=none ↔ x=h) (moved : B.fromFun h≠h)
    (u v z : Core L) (ne : u≠v) (cu : tag L (!a) u=some z) (cv : tag L (!a) v=some z)
    (ou : ¬orbit B.fromFun h u) (ov : ¬orbit B.fromFun h v)
    (small : (restrict C (fun x => ¬orbit B.fromFun h x)).size≤3)
    (three : 3≤period C B h) (div : (period C B h)%3=0) :
    2^(restrict C (fun x => ¬orbit B.fromFun h x)).size+period C B h≤missing L C ∨ 2^(period C B h-2)≤missing L C := by
  classical
  by_cases same : orbit B.fromFun u v
  · have upper := Nat.le_trans (other_orbit C B h u ou) small
    by_cases two : period C B u≤2
    · right
      have either (x) (hx : orbit B.fromFun u x) : x=u ∨ x=v := by
        by_cases eu : x=u
        · exact Or.inl eu
        right; apply Classical.byContradiction; intro ev
        have le := three_size (restrict C (orbit B.fromFun u)) ⟨u,0,rfl⟩ ⟨v,same⟩ ⟨x,hx⟩
          (fun e => ne (congrArg Subtype.val e)) (fun e => eu (congrArg Subtype.val e).symm)
          (fun e => ev (congrArg Subtype.val e).symm)
        rw [cycle_size] at le; omega
      apply colored L free C a B maps h acc sole _ _ z cu cv ou ov (fun x => x=u) _ (by omega)
      intro j e
      have un := either _ ((orbit_shift C B u u j).mpr ⟨0,rfl⟩)
      have vn := either _ ((orbit_shift C B u v j).mpr same)
      have neq : iterate B.fromFun j u≠iterate B.fromFun j v := fun e => ne (iter_inj (flip B) j e)
      rcases un with p|p
      · exact neq (p.trans (e.mp p).symm)
      · rcases vn with q|q
        · exact ne ((e.mpr q).symm.trans p)
        · exact neq (p.trans q.symm)
    · left
      have pu : period C B u=3 := by omega
      have ru := reduceIndex C B u (period C B h)
      rw [pu,div] at ru
      have rv : iterate B.fromFun (period C B h) v=v := by
        obtain ⟨t,rfl⟩ := same
        rw [←iterate_add,Nat.add_comm,iterate_add,← ru]; rfl
      exact one_hole_bound L free C a B maps h acc sole moved u v z ne cu cv ou ov three ru.symm rv
  · right
    apply colored L free C a B maps h acc sole u v z cu cv ou ov (orbit B.fromFun u) _ (by omega)
    intro j e
    exact same ((orbit_shift C B u v j).mp (e.mp ⟨j,rfl⟩))
#print axioms one_hole_bound
#print axioms three_outside
end Synchrony
