import Mathlib.Data.Finset.Max
import Mathlib.Tactic

namespace SharedSelectorSupports

def placed (T U : Finset ℕ) (s : ℕ) : Prop :=
  ∀ i ∈ U, i+s ∈ T

def last (T U : Finset ℕ) (h : ℕ) : Prop :=
  placed T U h ∧ ∀ s, placed T U s → s ≤ h

def shiftSupport (T : Finset ℕ) (m : ℕ) : Finset ℕ :=
  T.map ⟨fun x => x+m, fun _ _ h => Nat.add_right_cancel h⟩

/-- The possible minima of an occurrence shifted down form a full interval. -/
theorem down_iff (T U : Finset ℕ) (h t : ℕ) (H : last T U h) :
    (∃ j, placed T U (t+j)) ↔ t ≤ h := by
  constructor
  · rintro ⟨j,Hj⟩
    exact (Nat.le_add_right t j).trans (H.2 _ Hj)
  · intro ht
    exact ⟨h-t,by simpa [Nat.add_sub_cancel' ht] using H.1⟩

theorem shifted_last (T U : Finset ℕ) (h m : ℕ) (hU : 0∈U)
    (H : last T U h) : last (shiftSupport T m) U (h+m) := by
  constructor
  · intro i hi
    refine Finset.mem_map.mpr ⟨i+h,H.1 i hi,?_⟩
    change i+h+m=i+(h+m)
    omega
  · intro s Hs
    obtain ⟨a,ha,es⟩ := Finset.mem_map.mp (Hs 0 hU)
    change a+m = 0+s at es
    have hm : m ≤ s := by omega
    have hr : placed T U (s-m) := by
      intro i hi
      obtain ⟨x,hx,e⟩ := Finset.mem_map.mp (Hs i hi)
      change x+m=i+s at e
      have eq : i+(s-m)=x := by omega
      rwa [eq]
    have z := H.2 _ hr
    omega

/-- For two separate normalized shapes, the maximum left start is
the minimum of the two right endpoint capacities. -/
theorem displacement_last (L R x : ℤ) (hL : 0 < L) (hR : 0 < R) :
    (∃ s : ℤ, 0 ≤ s ∧ s < L ∧ 0 ≤ s+x ∧ s+x < R) ↔ 1-L ≤ x ∧ x ≤ R-1 := by
  constructor
  · rintro ⟨s,hs,hl,hx,hr⟩
    omega
  · rintro ⟨hl,hr⟩
    refine ⟨min (L-1) (R-1-x), ?_⟩
    rw [min_def]
    split <;> omega

theorem displacement_max (L R x : ℤ) (hL : 0 < L) (hR : 0 < R)
    (hl : 1-L ≤ x) (hr : x ≤ R-1) :
    let s := min (L-1) (R-1-x)
    (0 ≤ s ∧ s < L ∧ 0 ≤ s+x ∧ s+x < R) ∧
      ∀ t : ℤ, (0 ≤ t ∧ t < L ∧ 0 ≤ t+x ∧ t+x < R) → t ≤ s := by
  dsimp
  constructor
  · rw [min_def]
    split <;> omega
  · intro t ht
    obtain ⟨a,b,c,d⟩ := ht
    exact le_min (by omega) (by omega)

end SharedSelectorSupports
#print axioms SharedSelectorSupports.down_iff
#print axioms SharedSelectorSupports.shifted_last
#print axioms SharedSelectorSupports.displacement_last
#print axioms SharedSelectorSupports.displacement_max
