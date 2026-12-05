import CollisionOrbit
namespace CycleCoordinates
open CanonicalReversal FiniteResidual BinaryReduction ExitOrbit CollisionOrbit
attribute [local instance] Classical.propDecidable
theorem least {P : Nat → Prop} (x) (yes : P x) : ∃ t,P t ∧ ∀ s,P s → t≤s := by
  classical
  by_cases low : ∃ y,y<x ∧ P y
  · obtain ⟨y,lt,p⟩ := low; exact least y p
  · exact ⟨x,yes,fun s h => Nat.le_of_not_gt (fun lt => low ⟨s,lt,h⟩)⟩
termination_by x

theorem hasPeriod (C : Catalog X) (B : Bijection X X) (h : X) :
    ∃ l, (0<l ∧ iterate B.fromFun l h=h) ∧ ∀ t,0<t ∧ iterate B.fromFun t h=h → l≤t := by
  obtain ⟨t,ok⟩ := periodic C B h; exact least t ok
noncomputable def period (C : Catalog X) (B : Bijection X X) (h : X) := Classical.choose (hasPeriod C B h)
theorem period_spec (C : Catalog X) (B : Bijection X X) (h : X) :
    (0<period C B h ∧ iterate B.fromFun (period C B h) h=h) ∧
    ∀ t,0<t ∧ iterate B.fromFun t h=h → period C B h≤t := Classical.choose_spec (hasPeriod C B h)
theorem reduceIndex (C : Catalog X) (B : Bijection X X) (h : X) (t) :
    iterate B.fromFun (t%period C B h) h=iterate B.fromFun t h := by
  let l := period C B h
  have ps := (period_spec C B h).1
  have multiple (j) : iterate B.fromFun (l*j) h=h := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Nat.mul_succ,iterate_add,ps.2,ih]
  have e : t%l+l*(t/l)=t := Nat.mod_add_div t l
  conv => rhs; rw [← e,iterate_add,multiple]

def point (B : Bijection X X) (h : X) (i : Fin l) : {x // orbit B.fromFun h x} :=
  ⟨iterate B.fromFun i.val h,i.val,rfl⟩
theorem point_inj (C : Catalog X) (B : Bijection X X) (h : X) :
    Function.Injective (@point X (period C B h) B h) := by
  intro i j eq
  have same := congrArg Subtype.val eq
  have not_lt (u v : Fin (period C B h)) (lt : u.val<v.val)
      (e : iterate B.fromFun u.val h=iterate B.fromFun v.val h) : False := by
    have ee : iterate B.fromFun v.val h=iterate B.fromFun u.val (iterate B.fromFun (v.val-u.val) h) := by
      rw [← iterate_add]; congr 1; omega
    rw [ee] at e
    have z := congrArg (iterate B.toFun u.val) e
    simp only [restore] at z
    have le := (period_spec C B h).2 _ ⟨by omega,z.symm⟩
    have := v.isLt; omega
  apply Fin.ext
  have n1 : ¬i.val<j.val := fun lt => not_lt i j lt same
  have n2 : ¬j.val<i.val := fun lt => not_lt j i lt same.symm
  omega
noncomputable def coordinates (C : Catalog X) (B : Bijection X X) (h : X) :
    Bijection (Fin (period C B h)) {x // orbit B.fromFun h x} := by
  let f := @point X (period C B h) B h
  have sur (x : {x // orbit B.fromFun h x}) : ∃ i,f i=x := by
    obtain ⟨t,eq⟩ := x.property
    exact ⟨⟨t%_,Nat.mod_lt _ (period_spec C B h).1.1⟩,Subtype.ext ((reduceIndex C B h t).trans eq)⟩
  let g x := Classical.choose (sur x)
  have fg x : f (g x)=x := Classical.choose_spec (sur x)
  exact ⟨f,g,fun i => point_inj C B h (fg _),fg⟩

theorem cycle_size (C : Catalog X) (B : Bijection X X) (h : X) :
    (restrict C (orbit B.fromFun h)).size=period C B h := by
  let I := restrict C (orbit B.fromFun h)
  let D := ofFin (flip (coordinates C B h))
  have l : I.size≤D.size := size_le I D id (fun _ _ e => e)
  have r : D.size≤I.size := size_le D I id (fun _ _ e => e)
  exact (Nat.le_antisymm l r).trans (fin_size _)
theorem jump (C : Catalog X) (B : Bijection X X) (h : X)
    (i : Fin (period C B h)) (t) :
    (point B h ⟨(t+i.val)%period C B h,Nat.mod_lt _ (period_spec C B h).1.1⟩).val=
      iterate B.fromFun t (point B h i).val := by
  exact (reduceIndex _ _ _ _).trans (iterate_add _ _ _ _)
#print axioms coordinates
#print axioms cycle_size
#print axioms jump
end CycleCoordinates
