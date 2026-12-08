import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

namespace SharedRollingMask

def readMask (w : ℕ) (u : List Bool) : Fin w → Bool :=
  fun i => u.reverse[i.val]?.getD false

def shift {w : ℕ} (M : Fin (w+1) → Bool) (b : Bool) : Fin (w+1) → Bool :=
  Fin.cons b (fun i : Fin w => M i.castSucc)

theorem read_after_bit (w : ℕ) (u : List Bool) (b : Bool) :
    readMask (w+1) (u++[b]) = shift (readMask (w+1) u) b := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [readMask,shift]
  · simp [readMask,shift]

theorem all_masks_at_width (w : ℕ) (M : Fin w → Bool) :
    ∃ u : List Bool, u.length=w ∧ readMask w u=M := by
  refine ⟨(List.ofFn M).reverse,by simp,?_⟩
  funext i
  simp [readMask, List.getElem?_eq_getElem]

theorem distinguishing_lookups (w : ℕ) (M N : Fin w→Bool) (ne : M≠N) :
    ∃ i, M i≠N i := by
  by_contra! h
  exact ne (funext h)

noncomputable def first_slice (w : ℕ) (b : Bool) :
    {M : Fin (w+1)→Bool // M 0=b} ≃ (Fin w→Bool) where
  toFun M := fun i => M.val i.succ
  invFun f := ⟨Fin.cons b f,by simp⟩
  left_inv M := by
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using M.property.symm
    · simp
  right_inv f := by funext i; simp

theorem first_slice_count (w : ℕ) (b : Bool) :
    Fintype.card {M : Fin (w+1)→Bool // M 0=b} = 2^w := by
  classical
  rw [Fintype.card_congr (first_slice w b), Fintype.card_fun]
  simp

theorem shift_image (w : ℕ) (b : Bool) :
    Set.range (fun M : Fin (w+1)→Bool => shift M b) =
      {M | M 0=b} := by
  ext M
  constructor
  · rintro ⟨N,rfl⟩
    simp [shift]
  · intro H
    refine ⟨fun i => if l : i.val < w then M (Fin.succ ⟨i.val,l⟩) else false,?_⟩
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [shift] using H.symm
    · simp [shift,j.isLt]

end SharedRollingMask
#print axioms SharedRollingMask.read_after_bit
#print axioms SharedRollingMask.all_masks_at_width
#print axioms SharedRollingMask.first_slice_count
#print axioms SharedRollingMask.shift_image
