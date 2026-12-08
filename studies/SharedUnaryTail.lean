import ReversalFormal.SharedSelectorSupports

namespace SharedUnaryTail
open SharedSelectorSupports

def strip (S : Finset ℕ) (j : ℕ) : Finset ℕ :=
  (S.filter (fun t => j ≤ t)).image (fun t => t-j)

theorem mem_strip_iff (S : Finset ℕ) (j t : ℕ) :
    t∈strip S j ↔ t+j∈S := by
  simp only [strip,Finset.mem_image,Finset.mem_filter]
  constructor
  · rintro ⟨u,⟨hu,le⟩,eq⟩
    have e : t+j=u := by omega
    rwa [e]
  · intro h
    refine ⟨t+j,⟨h,by omega⟩,?_⟩
    omega

theorem strip_add (S : Finset ℕ) (j k : ℕ) :
    strip (strip S j) k = strip S (j+k) := by
  ext x
  simp only [mem_strip_iff]
  rw [show x+k+j=x+(j+k) by omega]

/-- The nonempty unary-tail states are precisely the subsets of downward
shifts, with no additional reachability condition or phase assumption. -/
theorem exact_reachable (T S : Finset ℕ) :
    (∃ U⊆T, ∃ j : ℕ, strip U j=S) ↔ ∃ j, placed T S j := by
  constructor
  · rintro ⟨U,hU,j,rfl⟩
    exact ⟨j,fun x hx => hU ((mem_strip_iff U j x).mp hx)⟩
  · rintro ⟨j,H⟩
    refine ⟨shiftSupport S j, ?_, j, ?_⟩
    · intro a ha
      rcases Finset.mem_map.mp ha with ⟨i,hi,rfl⟩
      exact H i hi
    · ext a
      rw [mem_strip_iff]
      constructor
      · intro h
        rcases Finset.mem_map.mp h with ⟨i,hi,eq⟩
        change i+j=a+j at eq
        simpa [Nat.add_right_cancel eq] using hi
      · intro h
        exact Finset.mem_map.mpr ⟨a,h,rfl⟩

/-- The real unary transitions (one shift and the terminal delimiter)
distinguish all nonempty unary signatures, including the zero case. -/
theorem unary_signature_inj :
    Function.Injective (fun S : Finset ℕ => (strip S 1, (0∈S))) := by
  intro S T eq
  have eq1 := congrArg Prod.fst eq
  change strip S 1 = strip T 1 at eq1
  have eq0 := congrArg Prod.snd eq
  ext a
  cases a with
  | zero => exact Iff.of_eq eq0
  | succ k =>
    rw [← mem_strip_iff S 1 k,← mem_strip_iff T 1 k]
    rw [eq1]

end SharedUnaryTail
#print axioms SharedUnaryTail.exact_reachable
#print axioms SharedUnaryTail.unary_signature_inj
