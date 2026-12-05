import ExactWitness
namespace InputMinimal
open CanonicalReversal ExactWitness NormalGap Witness
def indicator (q : Pos m f) : Tape m :=
  ⟨fun i => decide (Pos.long i=q), fun i => decide (Pos.short i=q),
   if h : f=true then decide (Pos.aux h=q) else false⟩

theorem valid (big : 2≤m) (q : Pos m f) : admissible f (indicator q) := by
  constructor
  · by_cases h : Pos.long 0=q
    · refine ⟨1,?_⟩
      subst q
      simp [indicator,Ne.symm (distinct01 big)]
    · exact ⟨0,by simp [indicator,h]⟩
  · intro h; subst f; simp [indicator]

theorem marks (q : Pos m f) (a : q≠.final) (b : q≠.sink) (p : Pos m f) :
    mark (indicator q) p=true ↔ p=q := by
  cases p with
  | long i => simp [indicator,mark]
  | short i => simp [indicator,mark]
  | aux h => subst f; simp [indicator,mark]
  | final => simp [mark,Ne.symm a]
  | sink => simp [mark,Ne.symm b]

theorem separated (big : 2≤m) (cop : (m+1)%3≠0) (p q : Pos m f)
    (h : ∀ w, run w p=.final ↔ run w q=.final) : p=q := by
  have singleTest (x y : Pos m f) (a : x≠.final) (b : x≠.sink)
      (same : ∀ w, run w x=.final ↔ run w y=.final) : y=x := by
    obtain ⟨w,_,rep⟩ := word_of_moves (all_proper big cop f _ (valid big x))
    exact (marks x a b y).mp ((rep y).mp ((same w).mp ((rep x).mpr ((marks x a b x).mpr rfl))))
  by_cases a : p=.final
  · subst p; exact ((h []).mp rfl).symm
  by_cases b : p=.sink
  · subst p
    by_cases c : q=.final
    · subst q; exact (h []).mpr rfl
    by_cases d : q=.sink
    · exact d.symm
    exact singleTest q .sink c d (fun w => (h w).symm)
  exact (singleTest p q a b h).symm

noncomputable def input_states (big : 2≤m) (cop : (m+1)%3≠0) (f : Bool) :
    Bijection (State (language m f)) (Pos m f) := by
  let access (p : Pos m f) := Classical.choose (accessible big p)
  have ha (p) : run (access p) (.long 0)=p := Classical.choose_spec (accessible big p)
  let readRep (q : State (language m f)) := run (representative q) (.long 0 : Pos m f)
  let d (p : Pos m f) := state (language m f) (access p)
  refine ⟨readRep,d,?_,?_⟩
  · intro q; apply Subtype.ext; rw [← represents q]
    funext w
    change (run (access (readRep q) ++ w) (.long 0 : Pos m f)=.final) =
      (run (representative q ++ w) (.long 0)=.final)
    rw [run_append,run_append,ha]
  · intro p
    apply separated big cop
    intro w
    have eq := congrFun (represents (d p)) w
    change (run (representative (d p) ++ w) (.long 0 : Pos m f)=.final) =
      (run (access p ++ w) (.long 0)=.final) at eq
    rw [run_append,run_append,ha] at eq
    exact Iff.of_eq eq

#print axioms input_states
end InputMinimal
