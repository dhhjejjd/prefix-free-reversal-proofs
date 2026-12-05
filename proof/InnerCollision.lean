import CycleCoordinates
import CycleAudit
namespace InnerCollision
open CanonicalReversal FiniteResidual BinaryReduction ExitOrbit UniqueExit NearStructure CollisionOrbit CycleCoordinates
attribute [local instance] Classical.propDecidable

theorem at_least_two (C : Catalog X) (four : 4≤C.size) (S : Mask X) (f g : X → X)
    (fi : Function.Injective f) (gi : Function.Injective g)
    (rule : ∀ x,¬S x → S (f x) ∨ S (g x)) : ¬Thin S := by
  classical
  intro thin
  let A := restrict C S
  let F := restrict C (fun x => ¬S x ∧ S (f x))
  let G := restrict C (fun x => ¬S x ∧ ¬S (f x))
  let u (x : {x // ¬S x ∧ S (f x)}) : {x // S x} := ⟨f x.val,x.property.2⟩
  let v (x : {x // ¬S x ∧ ¬S (f x)}) : {x // S x} := ⟨g x.val,(rule _ x.property.1).resolve_left x.property.2⟩
  have le1 := size_le F A u (fun {_ _} e => Subtype.ext (fi (congrArg Subtype.val e)))
  have le2 := size_le G A v (fun {_ _} e => Subtype.ext (gi (congrArg Subtype.val e)))
  have one : A.size≤1 := by
    cases e : A.items with
    | nil => simp [Catalog.size,e]
    | cons x xs =>
      have nd := A.distinct; rw [e] at nd
      cases xs with
      | nil => simp [Catalog.size,e]
      | cons y ys => exact False.elim ((List.nodup_cons.mp nd).1 (by
          have eq : x=y := Subtype.ext (thin _ _ x.property y.property); simp [eq]))
  have sub : C.items ⊆ A.items.map Subtype.val ++ F.items.map Subtype.val ++ G.items.map Subtype.val := by
    intro x _
    by_cases h : S x
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨_,A.covers ⟨x,h⟩,rfl⟩))
    by_cases b : S (f x)
    · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨_,F.covers ⟨x,h,b⟩,rfl⟩))
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨_,G.covers ⟨x,h,b⟩,rfl⟩)
  have le := C.distinct.length_le_of_subset sub
  simp only [List.length_append,List.length_map] at le
  change C.size≤A.size+F.size+G.size at le; omega

theorem add_inj (z : Fin n) : Function.Injective (fun x : Fin n => x+z) := by
  intro x y eq
  have e := congrArg Fin.val eq
  simp only [Fin.val_add] at e
  have cancel (a : Fin n) : ((a.val+z.val)%n+(n-z.val))%n=a.val := by
    rw [Nat.mod_add_mod,Nat.add_assoc,show z.val+(n-z.val)=n by have := z.isLt; omega]
    simp [Nat.mod_eq_of_lt a.isLt]
  exact Fin.ext ((cancel x).symm.trans ((congrArg (fun t => (t+(n-z.val))%n) e).trans (cancel y)))

theorem lift_masks (L : Lang Bool) (free : PrefixFree L) (C : Catalog (Core L))
    (a) (B : Bijection (Core L) (Core L)) (maps : ∀ x,tag L a x=some (B.toFun x))
    (h) (acc : exit L (!a) h) (sole : ∀ x,tag L (!a) x=none ↔ x=h)
    (s t : Fin (period C B h)) (z : Core L)
    (cu : tag L (!a) (point B h s).val=some z) (cv : tag L (!a) (point B h t).val=some z)
    (four : 4≤period C B h) (ds : List Nat) (nd : ds.Nodup)
    (good : ∀ d,d∈ds → CycleAudit.Good (period C B h) s.val t.val d) :
    ∀ outside : Mask (Core L),∃ f : {d // d∈ds} → {S // ¬Appears L S},
      Function.Injective f ∧ ∀ d x,¬orbit B.fromFun h x → ((f d).val x ↔ outside x) := by
  intro outside
  classical
  let l := period C B h
  let E := coordinates C B h
  let keep (d : Nat) (x : Core L) : Prop :=
    if hx : orbit B.fromFun h x then d.testBit (E.fromFun ⟨x,hx⟩).val=false else outside x
  have kp d (i : Fin l) : keep d (point B h i).val ↔ d.testBit i.val=false := by
    have eq : E.fromFun (point B h i)=i := E.left_inv i
    simp only [keep,dif_pos (point B h i).property]; rw [eq]
  have atTime d j (i : Fin l) :
      keep d (iterate B.fromFun j (point B h i).val) ↔ d.testBit ((j+i.val)%l)=false := by
    rw [← jump C B h i j]; exact kp _ _
  have root d j : keep d (iterate B.fromFun j h) ↔ d.testBit (j%l)=false := by
    let zero : Fin l := ⟨0,(period_spec C B h).1.1⟩
    exact atTime d j zero
  let M := restrict (ofFin (masks C)) (fun S => ¬Appears L S)
  have miss (d) (hd : d∈ds) : ¬Appears L (keep d) := by
    have gd := (good d hd).2
    apply CollisionOrbit.obstruction L free a B maps h acc sole _ _ z cu cv
    · intro th
      let I : Bijection (Fin l) (Fin l) := ⟨id,id,fun _ => rfl,fun _ => rfl⟩
      apply at_least_two (ofFin I) (by rw [fin_size]; exact four)
        (fun i => d.testBit i.val=false) (fun i => i+s) (fun i => i+t) (add_inj _) (add_inj _)
      · intro x hx; have tr : d.testBit x.val=true := by cases e : d.testBit x.val <;> simp_all
        have diff : d.testBit ((x.val+s.val)%l)≠d.testBit ((x.val+t.val)%l) := gd x tr
        change d.testBit ((x.val+s.val)%l)=false ∨ d.testBit ((x.val+t.val)%l)=false
        cases u : d.testBit ((x.val+s.val)%l) <;> cases v : d.testBit ((x.val+t.val)%l) <;> first | simp_all | trivial
      · intro i j hi hj
        exact point_inj C B h (Subtype.ext (th _ _ ((kp _ _).mpr hi) ((kp _ _).mpr hj)))
    · intro j hh
      have hj : d.testBit (j%l)=true := by
        have n := fun e => hh ((root d j).mpr e)
        cases e : d.testBit (j%l) <;> simp_all
      have v := gd ⟨j%l,Nat.mod_lt _ (period_spec C B h).1.1⟩ hj
      change d.testBit ((j%l+s.val)%l)≠d.testBit ((j%l+t.val)%l) at v
      simp only [Nat.mod_add_mod] at v
      rw [atTime,atTime]
      change ¬(d.testBit ((j+s.val)%l)=false ↔ d.testBit ((j+t.val)%l)=false)
      change d.testBit ((j+s.val)%l) ≠ d.testBit ((j+t.val)%l) at v
      cases e : d.testBit ((j+s.val)%l) <;> cases f : d.testBit ((j+t.val)%l) <;> simp_all
  let f (d : {d // d∈ds}) : {S // ¬Appears L S} := ⟨keep d.val,miss _ d.property⟩
  have inj : Function.Injective f := by
    intro x y e; apply Subtype.ext; apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i<l
    · let j : Fin l := ⟨i,hi⟩
      have eq := congrFun (congrArg Subtype.val e) (point B h j).val
      have iff := ((kp x.val j).symm.trans (Iff.of_eq eq)).trans (kp y.val j)
      change (x.val.testBit i=false ↔ y.val.testBit i=false) at iff
      cases ex : x.val.testBit i <;> cases ey : y.val.testBit i <;> simp_all
    · have upper : 2^l≤2^i := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (good _ x.property).1 upper),
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (good _ y.property).1 upper)]
  refine ⟨f,inj,?_⟩
  intro d x no; simp only [f,keep,dif_neg no]

def memberCatalog (ds : List Nat) (nd : ds.Nodup) : Catalog {d // d∈ds} :=
  ⟨ds.attach, by
    have e : (ds.attach.map Subtype.val).Nodup := by simpa using nd
    exact List.Pairwise.of_map Subtype.val (fun _ _ h eq => h (congrArg Subtype.val eq)) e,
    List.mem_attach ds⟩

theorem inner_list_bound (L : Lang Bool) (free : PrefixFree L) (C : Catalog (Core L))
    (a) (B : Bijection (Core L) (Core L)) (maps : ∀ x,tag L a x=some (B.toFun x))
    (h) (acc : exit L (!a) h) (sole : ∀ x,tag L (!a) x=none ↔ x=h)
    (s t : Fin (period C B h)) (z : Core L)
    (cu : tag L (!a) (point B h s).val=some z) (cv : tag L (!a) (point B h t).val=some z)
    (four : 4≤period C B h) (ds : List Nat) (nd : ds.Nodup)
    (good : ∀ d,d∈ds → CycleAudit.Good (period C B h) s.val t.val d) :
    ds.length≤missing L C := by
  classical
  obtain ⟨f,inj,_⟩ := lift_masks L free C a B maps h acc sole s t z cu cv four ds nd good (fun _ => False)
  have le := size_le (memberCatalog ds nd) (restrict (ofFin (masks C)) (fun S => ¬Appears L S)) f inj
  have sz : (memberCatalog ds nd).size=ds.length := by simp [Catalog.size,memberCatalog]
  rw [sz] at le; exact le

theorem double_list (L : Lang Bool) (free : PrefixFree L) (C : Catalog (Core L))
    (a) (B : Bijection (Core L) (Core L)) (maps : ∀ x,tag L a x=some (B.toFun x))
    (h) (acc : exit L (!a) h) (sole : ∀ x,tag L (!a) x=none ↔ x=h)
    (s t : Fin (period C B h)) (z : Core L)
    (cu : tag L (!a) (point B h s).val=some z) (cv : tag L (!a) (point B h t).val=some z)
    (four : 4≤period C B h) (ds : List Nat) (nd : ds.Nodup)
    (good : ∀ d,d∈ds → CycleAudit.Good (period C B h) s.val t.val d) :
    (∃ x,¬orbit B.fromFun h x) → 2*ds.length≤missing L C := by
  classical
  rintro ⟨x,no⟩
  obtain ⟨f,fi,fp⟩ := lift_masks L free C a B maps h acc sole s t z cu cv four ds nd good (fun _ => False)
  obtain ⟨g,gi,gp⟩ := lift_masks L free C a B maps h acc sole s t z cu cv four ds nd good (fun _ => True)
  have dis i j (e : f i=g j) : False :=
    (fp i x no).mp (Eq.mpr (congrFun (congrArg Subtype.val e) x) ((gp j x no).mpr trivial))
  have le := two_families (memberCatalog ds nd) (memberCatalog ds nd)
    (restrict (ofFin (masks C)) (fun S => ¬Appears L S)) f g fi gi dis
  have sz : (memberCatalog ds nd).size=ds.length := by simp [Catalog.size,memberCatalog]
  rw [sz] at le; change ds.length+ds.length≤missing L C at le; omega
#print axioms inner_list_bound
#print axioms double_list
end InnerCollision
