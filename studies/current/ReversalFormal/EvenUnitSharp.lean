import ReversalFormal.GeneratedWeak

namespace ReversalFormal.ShortestCircular
open ReversalFormal.ExitObstructions ReversalFormal.TopBand

def evenUnitSecond (x : Nat) : Prop :=
  (x≤10 ∧ x%3≠2) ∨ (12≤x ∧ x%2=0)
instance (x : Nat) : Decidable (evenUnitSecond x) := by unfold evenUnitSecond; infer_instance

private theorem first_valid (m x : Nat) (hm : 14≤m) (he : m%2=0)
    (hx : x<m) (h : evenUnit x) :
    evenUnit (wrap m x 1) ↔ ¬evenUnit (wrap m x 2) := by
  simp [evenUnit,wrap] at *
  split <;> split <;> omega

private theorem second_valid (m x : Nat) (hm : 14≤m) (he : m%2=0)
    (hx : x<m) (h : evenUnitSecond x) :
    evenUnitSecond (wrap m x 1) ↔ ¬evenUnitSecond (wrap m x 2) := by
  simp [evenUnitSecond,wrap] at *
  split <;> split <;> omega

private theorem first_sig (m x : Nat) (hm : 14≤m) (he : m%2=0) (hx : x<m) :
    (evenUnit x ∧ evenUnit (wrap m x 1) ∧ evenUnit (wrap m x 3) ∧
      evenUnit (wrap m x 4)) ↔ x=0 := by
  simp [evenUnit,wrap] at *
  split <;> split <;> split <;> omega

private theorem second_site (m x : Nat) (hm : 14≤m) (he : m%2=0) (hx : x<m) :
    (evenUnitSecond x ∧ evenUnitSecond (wrap m x 1)) ↔
      (x=0 ∨ x=3 ∨ x=6 ∨ x=9) := by
  simp [evenUnitSecond,wrap] at *
  split <;> omega

private theorem second_sig (m x : Nat) (hm : 14≤m) (he : m%2=0) (hx : x<m) :
    (evenUnitSecond x ∧ evenUnitSecond (wrap m x 1) ∧
     evenUnitSecond (wrap m x 3) ∧ evenUnitSecond (wrap m x 4) ∧
     evenUnitSecond (wrap m x 9) ∧ evenUnitSecond (wrap m x 10)) ↔ x=0 := by
  constructor
  · rintro ⟨h0,h1,h3,h4,h9,h10⟩
    rcases (second_site m x hm he hx).1 ⟨h0,h1⟩ with E|E|E|E
    · exact E
    · subst x
      simp [wrap,evenUnitSecond] at h9 h10
      split at h9 <;> split at h10 <;> omega
    · subst x
      simp [wrap,evenUnitSecond] at h9 h10
      split at h9 <;> split at h10 <;> omega
    · subst x
      have B : 13<m := by omega
      simp [wrap,evenUnitSecond,B] at h4
  · rintro rfl
    simp [wrap,evenUnitSecond,show 1<m by omega,show 3<m by omega,show 4<m by omega,show 9<m by omega,show 10<m by omega]

theorem even_unit_sharp {m : Nat} [NeZero m] (hm : 14≤m) (he : m%2=0) :
    2*m+1≤Nat.card (CircularCuts (1 : ZMod m) 2) := by
  let H := pattern (m:=m) evenUnit
  let K := pattern (m:=m) evenUnitSecond
  have hH : CircularValid 1 2 H := by
    simpa only [Nat.cast_one,Nat.cast_ofNat] using pattern_valid (m:=m) (s:=1) (t:=2) evenUnit
      (by omega) (by omega) (first_valid m · hm he · ·)
  have hK : CircularValid 1 2 K := by
    simpa only [Nat.cast_one,Nat.cast_ofNat] using pattern_valid (m:=m) (s:=1) (t:=2) evenUnitSecond
      (by omega) (by omega) (second_valid m · hm he · ·)
  have h1 : signature [1,3,4] H={((0 : Nat) : ZMod m)} :=
    signature_single (m:=m) [1,3,4] _ 0 (by omega) (by simp <;> omega)
      (by intro x hx; simpa using first_sig m x hm he hx)
  have h2 : signature [1,3,4,9,10] K={((0 : Nat) : ZMod m)} :=
    signature_single (m:=m) [1,3,4,9,10] _ 0 (by omega) (by simp <;> omega)
      (by intro x hx; simpa using second_sig m x hm he hx)
  have h0 : ((0 : Nat) : ZMod m)∈signature [1,3,4] K := by
    apply signature_at _ _ 0 (by omega) (by decide)
    intro d hd
    simp at hd
    rcases hd with rfl|rfl|rfl <;> exact ⟨by omega,by decide⟩
  have h3 : ((3 : Nat) : ZMod m)∈signature [1,3,4] K := by
    apply signature_at _ _ 3 (by omega) (by decide)
    intro d hd
    simp at hd
    rcases hd with rfl|rfl|rfl <;> exact ⟨by omega,by decide⟩
  have ne : ((0 : Nat) : ZMod m)≠((3 : Nat) : ZMod m) := by
    intro e
    have H := congrArg ZMod.val e
    rw [Nat.cast_zero,ZMod.val_zero,ZMod.val_natCast_of_lt (by omega)] at H
    omega
  exact gap_two_orbit_count _ _ H K hH hK _ _ _ _ _ _ ne h1 h2 h0 h3

end ReversalFormal.ShortestCircular
