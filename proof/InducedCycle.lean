import NearStructure
namespace InducedCycle
open CanonicalReversal FiniteResidual BinaryReduction
variable {V : Type}
def viable (f g : V → V) (xs : List V) := xs≠[] ∧ ∀ x,x∈xs → f x∈xs ∨ g x∈xs

theorem minimal (f g : V → V) [DecidableEq V] (xs : List V) (ok : viable f g xs) :
    ∃ ys,ys⊆xs ∧ viable f g ys ∧ ∀ y,y∈ys → ¬viable f g (ys.erase y) := by
  classical
  by_cases more : ∃ x,x∈xs ∧ viable f g (xs.erase x)
  · obtain ⟨x,h,red⟩ := more
    have smaller : (xs.erase x).length<xs.length := by
      have e := (List.perm_cons_erase h).length_eq; simp at e; omega
    obtain ⟨ys,sub,safe,minimal⟩ := minimal f g (xs.erase x) red
    exact ⟨ys,fun _ h => List.mem_of_mem_erase (sub h),safe,minimal⟩
  · exact ⟨xs,fun _ h => h,ok,fun x h r => more ⟨x,h,r⟩⟩
termination_by xs.length

theorem within (C : Catalog V) (xs : List V) (f g : V → V)
    (nf : ∀ x,f x≠x) (ng : ∀ x,g x≠x) (apart : ∀ x,f x≠g x) :
    viable f g xs → ∃ S : Mask V, (∀ x,S x → x∈xs) ∧ (∃ x,S x) ∧ (∃ y,¬S y) ∧ ∀ x,S x → (S (f x) ↔ ¬S (g x)) := by
  classical
  intro safe
  obtain ⟨ys,sub,ok,irreducible⟩ := minimal f g xs safe
  let S := fun x => x∈ys
  let D := restrict C S
  have predecessor (x : {i // S i}) : ∃ y : {i // S i},
      (f y.val=x.val ∧ ¬S (g y.val)) ∨ (g y.val=x.val ∧ ¬S (f y.val)) := by
    have pos : ys.erase x.val≠[] := by
      intro e
      rcases ok.2 _ x.property with h|h
      · have m := (List.mem_erase_of_ne (nf x.val)).mpr h; simp [e] at m
      · have m := (List.mem_erase_of_ne (ng x.val)).mpr h; simp [e] at m
    have fail := irreducible x.val x.property
    have stuck : ∃ y,y∈ys.erase x.val ∧ f y∉ys.erase x.val ∧ g y∉ys.erase x.val := by
      apply Classical.byContradiction; intro no
      exact fail ⟨pos,fun y hy => Classical.byContradiction (fun neg =>
        no ⟨y,hy,fun h => neg (Or.inl h),fun h => neg (Or.inr h)⟩)⟩
    obtain ⟨y,hy,hf,hg⟩ := stuck
    have mem := List.mem_of_mem_erase hy
    have eqf (h : S (f y)) : f y=x.val := Classical.byContradiction (fun ne =>
      hf ((List.mem_erase_of_ne ne).mpr h))
    have eqg (h : S (g y)) : g y=x.val := Classical.byContradiction (fun ne =>
      hg ((List.mem_erase_of_ne ne).mpr h))
    refine ⟨⟨y,mem⟩,?_⟩
    rcases ok.2 _ mem with h|h
    · exact Or.inl ⟨eqf h, fun bad => apart y ((eqf h).trans (eqg bad).symm)⟩
    · exact Or.inr ⟨eqg h, fun bad => apart y ((eqf bad).trans (eqg h).symm)⟩
  let pred (x : {i // S i}) := Classical.choose (predecessor x)
  have hp x : (f (pred x).val=x.val ∧ ¬S (g (pred x).val)) ∨ (g (pred x).val=x.val ∧ ¬S (f (pred x).val)) := Classical.choose_spec (predecessor x)
  have inj : Function.Injective pred := by
    intro x y eq
    have a := hp x; have b := hp y
    change (f (pred x).val=_ ∧ _) ∨ (g (pred x).val=_ ∧ _) at a
    change (f (pred y).val=_ ∧ _) ∨ (g (pred y).val=_ ∧ _) at b
    rw [eq] at a
    apply Subtype.ext
    rcases a with ⟨e,no⟩|⟨e,no⟩ <;> rcases b with ⟨j,n⟩|⟨j,n⟩
    · exact e.symm.trans j
    · exact False.elim (no (j.symm ▸ y.property))
    · exact False.elim (no (j.symm ▸ y.property))
    · exact e.symm.trans j
  have valid (x) (mem : S x) : S (f x) ↔ ¬S (g x) := by
    obtain ⟨y,eq⟩ := onto_self D pred inj ⟨x,mem⟩
    have h := hp y
    change (f (pred y).val=_ ∧ _) ∨ (g (pred y).val=_ ∧ _) at h
    rw [eq] at h
    rcases h with ⟨j,no⟩|⟨j,no⟩
    · exact ⟨fun _ => no,fun _ => j.symm ▸ y.property⟩
    · exact ⟨fun h => False.elim (no h),fun h => False.elim (h (j.symm ▸ y.property))⟩
  have live : ∃ x,S x := by
    cases e : ys with
    | nil => exact False.elim (ok.1 e)
    | cons x xs => exact ⟨x,by simp [S,e]⟩
  refine ⟨S,(fun _ h => sub h),live,?_,valid⟩
  obtain ⟨x,hx⟩ := live
  by_cases h : S (f x)
  · exact ⟨g x,(valid x hx).mp h⟩
  · exact ⟨f x,h⟩
theorem witness (C : Catalog V) (vertex : V) (f g : V → V)
    (nf : ∀ x,f x≠x) (ng : ∀ x,g x≠x) (apart : ∀ x,f x≠g x) :
    ∃ S : Mask V, (∃ x,S x) ∧ (∃ y,¬S y) ∧ ∀ x,S x → (S (f x) ↔ ¬S (g x)) := by
  have nonemptyC : C.items≠[] := by intro e; have m := C.covers vertex; simp [e] at m
  obtain ⟨S,_,v,n,r⟩ := within C C.items f g nf ng apart ⟨nonemptyC,fun x _ => Or.inl (C.covers _)⟩
  exact ⟨S,v,n,r⟩
#print axioms within
#print axioms witness
end InducedCycle
