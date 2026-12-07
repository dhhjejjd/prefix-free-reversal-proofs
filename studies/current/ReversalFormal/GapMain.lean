import ReversalFormal.GapMarkers

namespace ReversalFormal.ShortestCircular
open ReversalFormal.ExitObstructions ReversalFormal.TopBand
open scoped Pointwise

private theorem firstUnit_unique_nat (b m x : Nat) (hb : b=2 ∨ b=3 ∨ b=4)
    (hm : 17≤m) (hmod : m%b=1) (hx : x<m) :
    (unitFirst b x ∧ unitFirst b (wrap m x 1)) ↔ x=0 := by
  rcases hb with rfl|rfl|rfl <;> simp only [unitFirst,wrap] at * <;> split <;> omega

private theorem firstTwo_unique_nat (m x : Nat) (hm : 17≤m) (hmod : m%3=2) (hx : x<m) :
    (twoFirst x ∧ twoFirst (wrap m x 2)) ↔ x=0 := by
  simp only [twoFirst,wrap] at *
  split <;> omega

set_option maxHeartbeats 2000000 in
private theorem second2_unique_nat (m x : Nat) (hm : 17≤m) (hmod : m%2=1) (hx : x<m) :
    (unitSecond 2 x ∧ unitSecond 2 (wrap m x 1) ∧ unitSecond 2 (wrap m x 3) ∧
      unitSecond 2 (wrap m x 4)) ↔ x=0 := by
  simp [unitSecond,wrap] at *
  split <;> split <;> split <;> omega

set_option maxHeartbeats 2000000 in
private theorem second3_unique_nat (m x : Nat) (hm : 17≤m) (hmod : m%3=1) (hx : x<m) :
    (unitSecond 3 x ∧ unitSecond 3 (wrap m x 1) ∧ unitSecond 3 (wrap m x 2)) ↔ x=8 := by
  simp [unitSecond,wrap] at *
  split <;> split <;> omega

set_option maxHeartbeats 2000000 in
private theorem second4_unique_nat (m x : Nat) (hm : 17≤m) (hmod : m%4=1) (hx : x<m) :
    (unitSecond 4 x ∧ unitSecond 4 (wrap m x 1) ∧ unitSecond 4 (wrap m x 2) ∧
      unitSecond 4 (wrap m x 3)) ↔ x=6 := by
  simp [unitSecond,wrap] at *
  split <;> split <;> split <;> omega

set_option maxHeartbeats 2000000 in
private theorem secondTwo_unique_nat (m x : Nat) (hm : 17≤m) (hmod : m%3=2) (hx : x<m) :
    (twoSecond x ∧ twoSecond (wrap m x 2) ∧ twoSecond (wrap m x 4) ∧
      twoSecond (wrap m x 6) ∧ twoSecond (wrap m x 8)) ↔ x=0 := by
  simp [twoSecond,wrap] at *
  split <;> split <;> split <;> split <;> omega

private theorem simple_site {m : Nat} [NeZero m] (P : Nat → Prop) [DecidablePred P]
    (d x : Nat) (hx : x+d<m) (h0 : P x) (h1 : P (x+d)) :
    (x : ZMod m)∈signature [d] (pattern P) := by
  apply signature_at [d] P x (by omega) h0
  intro y hy
  have e : y=d := by simpa using hy
  exact e.symm ▸ ⟨hx,h1⟩

private theorem firstUnit_signature {m : Nat} [NeZero m] (b : Nat)
    (hm : 17≤m) (hb : b=2 ∨ b=3 ∨ b=4) (hmod : m%b=1) :
    signature [1] (pattern (m:=m) (unitFirst b)) = {((0 : Nat) : ZMod m)} := by
  exact signature_single (m:=m) [1] _ 0 (by omega) (by simp <;> omega) (by
    intro x hx
    simpa using firstUnit_unique_nat b m x hb hm hmod hx)

theorem unit_gap_count {m : Nat} [NeZero m] (b : Nat)
    (hm : 17≤m) (hb : 2≤b ∧ b≤4) (hmod : m%b=1) :
    2*m+1 ≤ Nat.card (CircularCuts (1 : ZMod m) (b : ZMod m)) := by
  classical
  have casesB : b=2 ∨ b=3 ∨ b=4 := by omega
  let H := pattern (m:=m) (unitFirst b)
  let K := pattern (m:=m) (unitSecond b)
  have hH : CircularValid 1 (b : ZMod m) H := by
    simpa only [Nat.cast_one] using pattern_valid (m:=m) (s:=1) (t:=b) (unitFirst b)
      (by omega) (by omega) (unit_first_valid_nat b m · casesB hm hmod · ·)
  have hK : CircularValid 1 (b : ZMod m) K := by
    simpa only [Nat.cast_one] using pattern_valid (m:=m) (s:=1) (t:=b) (unitSecond b)
      (by omega) (by omega) (unit_second_valid_nat b m · casesB hm hmod · ·)
  have h1 : signature [1] H = {((0 : Nat) : ZMod m)} := firstUnit_signature b hm casesB hmod
  rcases casesB with rfl|rfl|rfl
  · have h2 : signature [1,3,4] K = {((0 : Nat) : ZMod m)} := by
      exact signature_single (m:=m) [1,3,4] _ 0 (by omega) (by simp <;> omega) (by
        intro x hx; simpa using second2_unique_nat m x hm hmod hx)
    have hx : ((0 : Nat) : ZMod m)∈signature [1] K :=
      simple_site (m:=m) (unitSecond 2) 1 0 (by omega) (by decide) (by decide)
    have hy : ((3 : Nat) : ZMod m)∈signature [1] K :=
      simple_site (m:=m) (unitSecond 2) 1 3 (by omega) (by decide) (by decide)
    have ne : ((0 : Nat) : ZMod m)≠((3 : Nat) : ZMod m) := by
      intro e
      have H := congrArg ZMod.val e
      rw [Nat.cast_zero,ZMod.val_zero,ZMod.val_natCast_of_lt (by omega)] at H
      omega
    exact gap_two_orbit_count _ _ H K hH hK _ _ _ _ _ _ ne h1 h2 hx hy
  · have h2 : signature [1,2] K = {((8 : Nat) : ZMod m)} := by
      exact signature_single (m:=m) [1,2] _ 8 (by omega) (by simp <;> omega) (by
        intro x hx; simpa using second3_unique_nat m x hm hmod hx)
    have hx : ((0 : Nat) : ZMod m)∈signature [1] K :=
      simple_site (m:=m) (unitSecond 3) 1 0 (by omega) (by decide) (by decide)
    have hy : ((4 : Nat) : ZMod m)∈signature [1] K :=
      simple_site (m:=m) (unitSecond 3) 1 4 (by omega) (by decide) (by decide)
    have ne : ((0 : Nat) : ZMod m)≠((4 : Nat) : ZMod m) := by
      intro e
      have H := congrArg ZMod.val e
      rw [Nat.cast_zero,ZMod.val_zero,ZMod.val_natCast_of_lt (by omega)] at H
      omega
    exact gap_two_orbit_count _ _ H K hH hK _ _ _ _ _ _ ne h1 h2 hx hy
  · have h2 : signature [1,2,3] K = {((6 : Nat) : ZMod m)} := by
      exact signature_single (m:=m) [1,2,3] _ 6 (by omega) (by simp <;> omega) (by
        intro x hx; simpa using second4_unique_nat m x hm hmod hx)
    have hx : ((0 : Nat) : ZMod m)∈signature [1] K :=
      simple_site (m:=m) (unitSecond 4) 1 0 (by omega) (by decide) (by decide)
    have hy : ((1 : Nat) : ZMod m)∈signature [1] K :=
      simple_site (m:=m) (unitSecond 4) 1 1 (by omega) (by decide) (by decide)
    have ne : ((0 : Nat) : ZMod m)≠((1 : Nat) : ZMod m) := by
      intro e
      have H := congrArg ZMod.val e
      rw [Nat.cast_zero,ZMod.val_zero,ZMod.val_natCast_of_lt (by omega)] at H
      omega
    exact gap_two_orbit_count _ _ H K hH hK _ _ _ _ _ _ ne h1 h2 hx hy

theorem two_three_gap_count {m : Nat} [NeZero m] (hm : 17≤m) (hmod : m%3=2) :
    2*m+1 ≤ Nat.card (CircularCuts (2 : ZMod m) 3) := by
  classical
  let H := pattern (m:=m) twoFirst
  let K := pattern (m:=m) twoSecond
  have hH : CircularValid 2 3 H := pattern_valid (m:=m) (s:=2) (t:=3) twoFirst
    (by omega) (by omega) (two_first_valid_nat m · hm hmod · ·)
  have hK : CircularValid 2 3 K := pattern_valid (m:=m) (s:=2) (t:=3) twoSecond
    (by omega) (by omega) (two_second_valid_nat m · hm hmod · ·)
  have h1 : signature [2] H={((0 : Nat) : ZMod m)} := by
    exact signature_single (m:=m) [2] _ 0 (by omega) (by simp <;> omega) (by
      intro x hx; simpa using firstTwo_unique_nat m x hm hmod hx)
  have h2 : signature [2,4,6,8] K = {((0 : Nat) : ZMod m)} := by
    exact signature_single (m:=m) [2,4,6,8] _ 0 (by omega) (by simp <;> omega) (by
      intro x hx; simpa using secondTwo_unique_nat m x hm hmod hx)
  have hx : ((0 : Nat) : ZMod m)∈signature [2] K :=
    simple_site (m:=m) twoSecond 2 0 (by omega) (by decide) (by decide)
  have hy : ((2 : Nat) : ZMod m)∈signature [2] K :=
    simple_site (m:=m) twoSecond 2 2 (by omega) (by decide) (by decide)
  have ne : ((0 : Nat) : ZMod m)≠((2 : Nat) : ZMod m) := by
    intro e
    have H := congrArg ZMod.val e
    rw [Nat.cast_zero,ZMod.val_zero,ZMod.val_natCast_of_lt (by omega)] at H
    omega
  exact gap_two_orbit_count _ _ H K hH hK _ _ _ _ _ _ ne h1 h2 hx hy

end ReversalFormal.ShortestCircular
