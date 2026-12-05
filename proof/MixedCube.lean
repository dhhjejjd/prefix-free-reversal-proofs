import TwoExits
namespace MixedCube
open CanonicalReversal FiniteResidual BinaryReduction ExitOrbit UniqueExit NearStructure CollisionOrbit CycleCoordinates InnerCollision OuterCollision Maximum IndependentHoles
attribute [local instance] Classical.propDecidable
def subperm (C : Catalog X) (B : Bijection X X) (h : X) :
    Bijection {x // orbit B.fromFun h x} {x // orbit B.fromFun h x} where
  toFun x := ⟨B.toFun x.val,forward_closed C B h _ x.property⟩
  fromFun x := ⟨B.fromFun x.val,(orbit_shift C B h x.val 1).mpr x.property⟩
  left_inv x := Subtype.ext (B.left_inv x.val)
  right_inv x := Subtype.ext (B.right_inv x.val)
theorem subiter (C : Catalog X) (B : Bijection X X) (h : X) (j) (x) :
    (iterate (subperm C B h).fromFun j x).val=iterate B.fromFun j x.val := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih => exact ih ((subperm C B h).fromFun x)

theorem seventeen (L : Lang Bool) (free : PrefixFree L) (C : Catalog (Core L))
    (a) (B : Bijection (Core L) (Core L)) (maps : ∀ x,tag L a x=some (B.toFun x))
    (h) (acc : exit L (!a) h) (sole : ∀ x,tag L (!a) x=none ↔ x=h)
    (u v z : Core L) (cu : tag L (!a) u=some z) (cv : tag L (!a) v=some z)
    (iu : orbit B.fromFun h u) (ov : ¬orbit B.fromFun h v) (big : 10≤period C B h) :
    17≤missing L C := by
  classical
  let I := restrict C (orbit B.fromFun h)
  let P := subperm C B h
  let hh : {x // orbit B.fromFun h x} := ⟨h,0,rfl⟩
  let uu : {x // orbit B.fromFun h x} := ⟨u,iu⟩
  have sn : hh≠uu := by
    intro e; have eq : h=u := congrArg Subtype.val e
    rw [← eq,(sole h).mpr rfl] at cu; contradiction
  have sz : 10≤I.size := by change 10≤(restrict C _).size; rw [cycle_size]; exact big
  obtain ⟨T,nd,len,avoid⟩ := independent_four I P hh uu sn sz
  let pt (i : Fin 4) := T[i.val]'(by have := i.isLt; omega)
  have inj : Function.Injective pt := by
    intro i j e
    have v := congrArg (fun x => T.idxOf x) e
    change T.idxOf (T[i.val]'(by have := i.isLt; omega))=T.idxOf (T[j.val]'(by have := j.isLt; omega)) at v
    rw [nd.idxOf_getElem,nd.idxOf_getElem] at v; exact Fin.ext v
  let keep (S : Fin 4 → Prop) (x : Core L) := orbit B.fromFun h x ∧ ∀ i,x=(pt i).val → S i
  have outsideT S (x : {x // orbit B.fromFun h x}) (fresh : x∉T) : keep S x.val :=
    ⟨x.property,fun i eq => False.elim (fresh ((Subtype.ext eq : x=pt i).symm ▸ List.getElem_mem _))⟩
  have miss S : ¬Appears L (keep S) := by
    apply CollisionOrbit.obstruction L free a B maps h acc sole u v z cu cv
    · intro thin
      obtain ⟨x,hx⟩ := pick I T (by omega)
      obtain ⟨y,hy⟩ := pick I (x::T) (by simp [len]; omega)
      have neq : y≠x ∧ y∉T := by simpa using hy
      exact neq.1 (Subtype.ext (thin _ _ (outsideT S _ neq.2) (outsideT S _ hx)))
    · intro j hole
      have hx : iterate P.fromFun j hh∈T := by
        apply Classical.byContradiction; intro no; apply hole
        have t := outsideT S _ no; simpa only [P,subiter,hh] using t
      have ok := outsideT S _ (avoid j hx)
      have yes : keep S (iterate B.fromFun j u) := by simpa only [P,subiter,uu] using ok
      exact fun eq => ov ((orbit_shift C B h v j).mp ((eq.mp yes).1))
  let M := restrict (ofFin (masks C)) (fun s => ¬Appears L s)
  let f (S) : {s // ¬Appears L s} := ⟨keep S,miss S⟩
  have kp S i : keep S (pt i).val ↔ S i := by
    refine ⟨fun h => h.2 i rfl,fun h => ⟨(pt i).property,?_⟩⟩
    intro j e; exact inj (Subtype.ext e) ▸ h
  have fi : Function.Injective f := by
    intro S U eq; funext i
    exact propext (((kp _ _).symm.trans (Iff.of_eq (congrFun (congrArg Subtype.val eq) (pt i).val))).trans (kp _ _))
  let F : Bijection (Fin 4) (Fin 4) := ⟨id,id,fun _ => rfl,fun _ => rfl⟩
  have moved : B.fromFun h≠h := by
    intro fixed
    obtain ⟨j,e⟩ := iu
    have constant (n) : iterate B.fromFun n h=h := by
      induction n with
      | zero => rfl
      | succ n ih => change iterate B.fromFun n (B.fromFun h)=h; rw [fixed,ih]
    rw [constant] at e
    exact sn (Subtype.ext e)
  let full : {s // ¬Appears L s} := ⟨fun _ => True,missing_full_cycle L free C a B maps h
    ((sole h).mpr rfl) moved _ (fun _ _ => trivial)⟩
  let singleton : Catalog Unit := ⟨[()],by simp,fun _ => by simp⟩
  have dis t (_ : Unit) (eq : f t=full) : False := by
    have e := congrFun (congrArg Subtype.val eq) v
    exact ov (Eq.mpr e trivial).1
  have le := two_families (ofFin (masks (ofFin F))) singleton M f (fun _ => full)
    fi (fun _ _ _ => rfl) dis
  rw [fin_size,fin_size] at le; exact le

theorem sixteen (L : Lang Bool) (free : PrefixFree L) (C : Catalog (Core L))
    (a) (B : Bijection (Core L) (Core L)) (maps : ∀ x,tag L a x=some (B.toFun x))
    (h) (acc : exit L (!a) h) (sole : ∀ x,tag L (!a) x=none ↔ x=h)
    (u v z : Core L) (cu : tag L (!a) u=some z) (cv : tag L (!a) v=some z)
    (iu : orbit B.fromFun h u) (ov : ¬orbit B.fromFun h v) (big : 10≤period C B h) :
    16≤missing L C := Nat.le_trans (by decide : 16≤17) (seventeen L free C a B maps h acc sole u v z cu cv iu ov big)
#print axioms sixteen
end MixedCube
