import Std

namespace ReverseCore
variable {Q A : Type}

def run (δ : Q → A → Q) (q : Q) (w : List A) : Q :=
  w.foldl δ q

def pre (δ : Q → A → Q) (S : Q → Prop) (a : A) : Q → Prop :=
  fun q => S (δ q a)

theorem reverse_run (δ : Q → A → Q) (w : List A) (S : Q → Prop) (q : Q) :
    (run (pre δ) S w.reverse) q ↔ S (run δ q w) := by
  induction w generalizing q S with
  | nil => rfl
  | cons a w ih =>
    simpa [run, pre, List.foldl_append] using ih S (δ q a)

theorem distinguishable (δ : Q → A → Q) (q₀ : Q)
    (accessible : ∀ q, ∃ w, run δ q₀ w = q)
    (S T : Q → Prop) (different : S ≠ T) :
    ∃ w, ¬ ((run (pre δ) S w) q₀ ↔ (run (pre δ) T w) q₀) := by
  apply Classical.byContradiction
  intro hn
  apply different
  funext q
  apply propext
  obtain ⟨w, hw⟩ := accessible q
  have same : (run (pre δ) S w.reverse) q₀ ↔
      (run (pre δ) T w.reverse) q₀ := by
    apply Classical.byContradiction
    intro h
    exact hn ⟨w.reverse, h⟩
  simpa [reverse_run, hw] using same

-- Accessibility is automatic on the reachable state type.
def Reachable (δ : Q → A → Q) (q₀ : Q) := {q : Q // ∃ w, run δ q₀ w = q}
def start (δ : Q → A → Q) (q₀ : Q) : Reachable δ q₀ := ⟨q₀, [], rfl⟩
def step (δ : Q → A → Q) (q₀ : Q) (q : Reachable δ q₀) (a : A) : Reachable δ q₀ :=
  ⟨δ q.val a, by
    obtain ⟨w, hw⟩ := q.property
    exact ⟨w ++ [a], by simp [run, List.foldl_append] at hw ⊢; rw [hw]⟩⟩

theorem forget_run (δ : Q → A → Q) (q₀ : Q) (q : Reachable δ q₀) (w : List A) :
    (run (step δ q₀) q w).val = run δ q.val w := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih => exact ih (step δ q₀ q a)

theorem trimmed_accessible (δ : Q → A → Q) (q₀ : Q) :
    ∀ q : Reachable δ q₀, ∃ w, run (step δ q₀) (start δ q₀) w = q := by
  intro q
  obtain ⟨w, hw⟩ := q.property
  exact ⟨w, Subtype.ext ((forget_run δ q₀ (start δ q₀) w).trans hw)⟩

#print axioms distinguishable
#print axioms trimmed_accessible
end ReverseCore
