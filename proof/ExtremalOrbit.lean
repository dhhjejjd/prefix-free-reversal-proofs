import FiberCount
import ExactUpper
namespace ExtremalOrbit
open CanonicalReversal FiniteResidual BinaryReduction ExitOrbit UniqueExit NearStructure CollisionOrbit CycleCoordinates InnerCollision OuterCollision Maximum Synchrony TwoExits FiberCount ExactUpper
attribute [local instance] Classical.propDecidable
theorem small_colors :
    ∀ d : Fin 5,d.val=2 ∨ d.val=4 → ∀ v : Fin d.val,0<v.val →
      ∃ c : Fin 16,∀ j : Fin d.val,c.val.testBit j.val ≠ c.val.testBit ((j.val+v.val)%d.val) := by decide
theorem even_color (C : Catalog X) (B : Bijection X X) (u v : X) (same : orbit B.fromFun u v)
    (ne : u≠v) (small : period C B u=2 ∨ period C B u=4) :
    ∃ color : X → Prop,∀ j,¬(color (iterate B.fromFun j u) ↔ color (iterate B.fromFun j v)) := by
  let d := period C B u
  let E := coordinates C B u
  let p := E.fromFun ⟨v,same⟩
  have pv : (point B u p).val=v := congrArg Subtype.val (E.right_inv _)
  have dp : 0<d := (period_spec C B u).1.1
  have pos : 0<p.val := by
    apply Nat.pos_of_ne_zero; intro eq; apply ne
    change iterate B.fromFun p.val u=v at pv; rwa [eq] at pv
  obtain ⟨c,ok⟩ := small_colors ⟨d,by change d=2 ∨ d=4 at small; omega⟩ small p pos
  let color (x : X) := if hx : orbit B.fromFun u x then c.val.testBit (E.fromFun ⟨x,hx⟩).val=true else False
  have cp (i : Fin d) : color (point B u i).val ↔ c.val.testBit i.val=true := by
    have e : E.fromFun (point B u i)=i := E.left_inv i
    simp only [color,dif_pos (point B u i).property,e]
  refine ⟨color,fun j => ?_⟩
  let z : Fin d := ⟨0,dp⟩
  have cv (i : Fin d) : color (iterate B.fromFun j (point B u i).val) ↔ c.val.testBit ((j+i.val)%d)=true := by
    rw [← jump C B u i j]; exact cp _
  have left : color (iterate B.fromFun j u) ↔ c.val.testBit (j%d)=true := cv z
  rw [left,←pv,cv]
  have e := ok ⟨j%d,Nat.mod_lt _ dp⟩
  change c.val.testBit (j%d) ≠ c.val.testBit ((j%d+p.val)%d) at e
  rw [Nat.mod_add_mod] at e
  cases a : c.val.testBit (j%d) <;> cases b : c.val.testBit ((j+p.val)%d) <;> simp_all

theorem color_or_three (C : Catalog X) (B : Bijection X X) (h u v : X)
    (ou : ¬orbit B.fromFun h u) (ne : u≠v)
    (small : (restrict C (fun x => ¬orbit B.fromFun h x)).size≤4) :
    (∃ color : X → Prop,∀ j,¬(color (iterate B.fromFun j u) ↔ color (iterate B.fromFun j v))) ∨
    (period C B u=3 ∧ orbit B.fromFun u v) := by
  by_cases same : orbit B.fromFun u v
  · have hi := Nat.le_trans (other_orbit C B h u ou) small
    have pos := (period_spec C B u).1.1
    have notOne : period C B u≠1 := by
      intro e; obtain ⟨t,eq⟩ := same
      have p := reduceIndex C B u t; rw [e,Nat.mod_one] at p
      exact ne (p.trans eq)
    by_cases three : period C B u=3
    · exact Or.inr ⟨three,same⟩
    · exact Or.inl (even_color C B u v same ne (by omega))
  · exact Or.inl ⟨orbit B.fromFun u,fun j eq => same ((orbit_shift C B u v j).mp (eq.mp ⟨j,rfl⟩))⟩

theorem all_missing (L : Lang Bool) (free : PrefixFree L) (C : Catalog (Core L))
    (a) (B : Bijection (Core L) (Core L)) (maps : ∀ x,tag L a x=some (B.toFun x))
    (h) (out : tag L (!a) h=none) (moved : B.fromFun h≠h)
    (tight : missing L C≤2^(restrict C (fun x => ¬orbit B.fromFun h x)).size) (S : Mask (Core L)) :
    ¬Appears L S ↔ ∀ x,orbit B.fromFun h x → S x := by
  classical
  refine ⟨?_,missing_full_cycle L free C a B maps h out moved _⟩
  intro no x hx
  apply Classical.byContradiction; intro absent
  let circ := orbit B.fromFun h
  let O := restrict C (fun x => ¬circ x)
  let M := restrict (ofFin (masks C)) (fun s => ¬Appears L s)
  let fill (t : Mask {x // ¬circ x}) (x : Core L) : Prop := if p : circ x then True else t ⟨x,p⟩
  have all t x (q : circ x) : fill t x := by simp [fill,q]
  let f (t) : {s // ¬Appears L s} := ⟨fill t,missing_full_cycle L free C a B maps h out moved _ (all t)⟩
  have inj : Function.Injective f := by
    intro u v eq; funext x
    have e := congrFun (congrArg Subtype.val eq) x.val
    change fill u x.val=fill v x.val at e; simpa only [fill,dif_neg x.property] using e
  let single : Catalog Unit := ⟨[()],by simp,fun _ => by simp⟩
  let g (_ : Unit) : {s // ¬Appears L s} := ⟨S,no⟩
  have dis t i (e : f t=g i) : False := absent (Eq.mp (congrFun (congrArg Subtype.val e) x) (all t x hx))
  have le := two_families (ofFin (masks O)) single M f g inj (fun _ _ _ => rfl) dis
  rw [fin_size] at le; change 2^O.size+1≤missing L C at le
  change missing L C≤2^O.size at tight; omega
#print axioms color_or_three
#print axioms all_missing
end ExtremalOrbit
