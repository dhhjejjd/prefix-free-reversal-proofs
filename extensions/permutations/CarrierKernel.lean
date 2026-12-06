import Std

namespace CarrierKernel

/-- After canceling the equal ordinary residue multiset, the two
exceptional slots force two actual identities. -/
theorem exceptional_slots {zslot one aImage aPlusOne : Nat}
    (different : zslot ≠ one)
    (balanced : [zslot, aImage].Perm [one, aPlusOne]) :
    aPlusOne = zslot ∧ aImage = one := by
  have z : zslot ∈ [one, aPlusOne] :=
    balanced.mem_iff.mp (by simp)
  have o : one ∈ [zslot, aImage] :=
    balanced.mem_iff.mpr (by simp)
  constructor
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at z
    rcases z with eq | eq
    · exact False.elim (different eq)
    · exact eq.symm
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at o
    rcases o with eq | eq
    · exact False.elim (different eq.symm)
    · exact eq.symm

/-- A buffer operation replaces short c by the tail of the chain and
prepends old short c to the remaining chain. Their weight is conserved. -/
theorem reservoir_weight (other oldShort lastFixed : Nat) (prefixFixed : List Nat) :
    other + oldShort + (prefixFixed ++ [lastFixed]).sum =
      other + lastFixed + (oldShort :: prefixFixed).sum := by
  rw [List.sum_append]
  simp only [List.sum_cons, List.sum_nil, Nat.add_zero]
  omega

theorem phase_translation (e x y r : Int) (same : x % e = y % e) :
    (x+r) % e = (y+r) % e := by
  rw [Int.add_emod x r, Int.add_emod y r, same]

/-- The chosen coordinates in the three extraction steps exchange short
bits only with the next color, even if full q-phases differ. -/
theorem extraction_next_color (e p a first second third : Int)
    (ha : (a+1) % e = 0)
    (h1 : first % e = (p+a+1) % e)
    (h2 : second % e = p % e)
    (h3 : third % e = p % e) :
    (first+1) % e = (p+1) % e ∧
    (second+1) % e = (p+1) % e ∧
    (third+1) % e = (p+1) % e := by
  have he : (p+a+1) % e = p % e := by
    have re : p+a+1 = p+(a+1) := by omega
    rw [re, Int.add_emod, ha, Int.add_zero, Int.emod_emod]
  exact ⟨phase_translation _ _ _ _ (h1.trans he),
    phase_translation _ _ _ _ h2, phase_translation _ _ _ _ h3⟩

theorem newly_aligned_color (e p a aImage : Int)
    (ha : (a+1) % e = 0)
    (hp : (aImage-1) % e = 0) :
    (p + aImage - 1 - a) % e = (p+1) % e := by
  have hd : ((aImage-1)-(a+1)) % e = 0 := by
    rw [Int.sub_emod, hp, ha, Int.sub_self, Int.zero_emod]
  have hw : p+aImage-1-a = (p+1)+((aImage-1)-(a+1)) := by omega
  rw [hw, Int.add_emod, hd, Int.add_zero, Int.emod_emod]

/-- A +1 cyclic relay reaches every possible stationary color in fewer
than one full turn (including distance zero when already there). -/
theorem cycles_hit {e : Nat} (_he : 0 < e) (start target : Fin e) :
    ∃ j, j < e ∧ (start.val + j) % e = target.val := by
  by_cases h : start.val ≤ target.val
  · refine ⟨target.val-start.val, by omega, ?_⟩
    rw [Nat.add_sub_of_le h]
    exact Nat.mod_eq_of_lt target.isLt
  · refine ⟨e+target.val-start.val, by omega, ?_⟩
    have hb : start.val ≤ e + target.val := by omega
    rw [Nat.add_sub_of_le hb, Nat.add_mod_left]
    exact Nat.mod_eq_of_lt target.isLt

inductive Walk {S : Type} (edge : S → S → Prop) (seed : S) : S → Prop
  | here : Walk edge seed seed
  | step {s s'} : Walk edge seed s → edge s s' → Walk edge seed s'

theorem walk_trans {S : Type} {edge : S → S → Prop} {a b c : S}
    (ab : Walk edge a b) (bc : Walk edge b c) : Walk edge a c := by
  induction bc with
  | here => exact ab
  | step _ e ih => exact Walk.step ih e

/-- Finite relay with an actual path. Each step either produces a
reachable progress certificate, or moves a carrier one color forward. -/
theorem relay_terminates {S : Type} {e : Nat} (he : 0 < e)
    (edge : S → S → Prop) (color : S → Fin e) (stationary : Fin e)
    (success : S → Prop)
    (hit : ∀ s, color s = stationary → success s)
    (advance : ∀ (s : S), ¬ success s →
      ∃ s' : S, Walk edge s s' ∧
        (success s' ∨ (color s').val = ((color s).val+1)%e))
    (seed : S) :
    ∃ s : S, Walk edge seed s ∧ success s := by
  apply Classical.byContradiction
  intro no
  have outside {s : S} (reach : Walk edge seed s) : ¬ success s :=
    fun done => no ⟨s, reach, done⟩
  obtain ⟨j, _, dest⟩ := cycles_hit he (color seed) stationary
  have visit (i : Nat) :
      ∃ s : S, Walk edge seed s ∧ (color s).val = ((color seed).val+i)%e := by
    induction i with
    | zero => exact ⟨seed, Walk.here, by simp [Nat.mod_eq_of_lt (color seed).isLt]⟩
    | succ i ih =>
      obtain ⟨s, reach, hs⟩ := ih
      obtain ⟨s', path, done | next⟩ := advance s (outside reach)
      · exact False.elim (outside (walk_trans reach path) done)
      · refine ⟨s', walk_trans reach path, ?_⟩
        rw [next, hs]
        have ident : (color seed).val + (i+1) = ((color seed).val+i)+1 := by omega
        rw [ident, Nat.mod_add_mod]
  obtain ⟨s, hs, eq⟩ := visit j
  exact outside hs (hit s (Fin.ext (eq.trans dest)))

#print axioms exceptional_slots
#print axioms reservoir_weight
#print axioms extraction_next_color
#print axioms newly_aligned_color
#print axioms cycles_hit
#print axioms relay_terminates

end CarrierKernel
