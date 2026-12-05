import ExtremalStructure
namespace PrefixFreeReversal
open CanonicalReversal FiniteResidual BinaryReduction ExitOrbit CycleCoordinates Maximum ExactUpper ExtremalStructure
attribute [local instance] Classical.propDecidable
theorem maximum (n : Nat) (size : 12≤n) :
    (∀ L : Lang Bool, PrefixFree L → Bijection (State L) (Fin n) →
      AtMost (rev L) (if n%3=2 then 2^(n-2)-15 else 2^(n-2)-7)) ∧
    (∃ L : Lang Bool, PrefixFree L ∧ Nonempty (Bijection (State L) (Fin n)) ∧
      Nonempty (Bijection (State (rev L)) (Fin (if n%3=2 then 2^(n-2)-15 else 2^(n-2)-7)))) :=
  AllParameters.exact n size

theorem rigidity (n : Nat) (size : 12≤n) (L : Lang Bool) (free : PrefixFree L)
    (source : Bijection (State L) (Fin n)) (achieves : Bijection (State (rev L)) (Fin (BinaryWitness.claimed n))) :
    let C := cores L (ofFin source)
    ∃ (a : Bool) (B : Bijection (Core L) (Core L)) (h t : Core L),
      (∀ x,tag L a x=some (B.toFun x)) ∧ (∀ x,tag L (!a) x=none ↔ x=h) ∧
      ¬orbit B.fromFun h t ∧ period C B t=3 ∧ (period C B h)%3≠0 ∧
      period C B h=n-2-outsideSize n ∧
      (∀ x,¬orbit B.fromFun h x → ¬orbit B.fromFun t x → B.fromFun x=x) ∧
      (∀ S,¬Appears L S ↔ ∀ x,orbit B.fromFun h x → S x) := by
  let D := ofFin source
  let C := cores L D
  have sz : D.size=n := fin_size source
  have E := exact_count L free (nonempty_of_size L D (by omega)) D
  have le := size_le (ofFin achieves) (ofFin E) id (fun _ _ e => e)
  rw [fin_size,fin_size,sz] at le
  have p : 2^10≤2^(n-2) := Nat.pow_le_pow_right (by decide) (by omega)
  have bound : missing L C≤deficit D.size := by
    change BinaryWitness.claimed n≤1+2^(n-2)-missing L C at le
    rw [sz]; unfold BinaryWitness.claimed at le; unfold deficit; split <;> simp_all <;> omega
  have h := classify L free D (by omega) bound
  simpa only [sz] using h

-- Minimality has its usual DFA meaning: actual reachable, pairwise
-- distinguishable states correspond bijectively to the residuals.
theorem dfa_semantics (D : Machine A Q)
    (access : ∀ q,∃ w,read D D.initial w=q)
    (separate : ∀ p q,(∀ w,D.final (read D p w) ↔ D.final (read D q w)) → p=q) :
    Nonempty (Bijection (State (accepts D)) Q) := by
  let L := accepts D
  let readRep (s : State L) := read D D.initial (representative s)
  let word q := Classical.choose (access q)
  have spec q : read D D.initial (word q)=q := Classical.choose_spec (access q)
  let residual q := state L (word q)
  refine ⟨⟨readRep,residual,?_,?_⟩⟩
  · intro s; apply Subtype.ext; rw [←represents s]; funext w
    change D.final (read D D.initial (word (readRep s)++w))=D.final (read D D.initial (representative s++w))
    have app (u v : List A) : read D D.initial (u++v)=read D (read D D.initial u) v := List.foldl_append
    rw [app,app,spec]
  · intro q; apply separate
    intro w
    have e := congrFun (represents (residual q)) w
    change D.final (read D D.initial (representative (residual q)++w))=D.final (read D D.initial (word q++w)) at e
    have app (u v : List A) : read D D.initial (u++v)=read D (read D D.initial u) v := List.foldl_append
    rw [app,app,spec] at e; exact Iff.of_eq e
#print axioms maximum
#print axioms rigidity
#print axioms dfa_semantics
end PrefixFreeReversal
