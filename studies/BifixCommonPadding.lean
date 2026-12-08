import ReversalFormal.BifixGapRepair

namespace BifixCommonPadding
open BifixPaddingResiduals PairCodeLanguageClass TaggedBifixComposition BifixGapRepair
open SharedSpectrumEndToEnd
open PairCodeResiduals (residuals)

theorem tail_suffix (K : Bits) (p : suffixFree K) (b : Bool) : suffixFree (tail [b] K) := by
  rintro u _ ⟨v,hv,rfl⟩ ⟨w,hw,e⟩
  change w++[b]=u++(v++[b]) at e
  rw [← List.append_assoc] at e
  have E := List.append_cancel_right e
  exact p u v hv (by rw [← E]; exact hw)

theorem rev_tail (K : Bits) (b : Bool) : rev (tail [b] K)=front [b] (rev K) := by
  ext w
  rw [rev_mem]
  constructor
  · rintro ⟨u,hu,e⟩
    exact ⟨u.reverse,(rev_mem _ _).mpr (by simpa using hu),
      by simpa [List.reverse_append] using congrArg List.reverse e⟩
  · rintro ⟨u,hu,rfl⟩
    exact ⟨u.reverse,(rev_mem _ _).mp hu,by simp⟩

theorem tail_residuals (K : Bits) (b : Bool) (p : prefixFree K) (ne : K.Nonempty) :
    residuals (tail [b] K) = tail [b] '' residuals K ∪ {{[]}} := by
  have nt : (tail [b] K).Nonempty := ne.image _
  ext R
  constructor
  · rintro ⟨u,rfl⟩
    change quo u (tail [b] K)∈_
    by_cases h : u∈tail [b] K
    · rw [quo_tail_terminal _ _ _ h p]
      exact Or.inr rfl
    · rw [quo_tail_nonterminal _ _ _ h]
      exact Or.inl ⟨_,⟨u,rfl⟩,rfl⟩
  · rintro (⟨U,⟨u,rfl⟩,rfl⟩|(rfl : R={[]}))
    · by_cases h : u∈tail [b] K
      · obtain ⟨v,hv,rfl⟩ := h
        have de : quo (v++[b]) K=∅ := by
          ext z
          constructor
          · intro h
            have := p v (b::z) hv (by simpa [quo,List.append_assoc] using h)
            contradiction
          · simp
        change tail [b] (quo (v++[b]) K) ∈ residuals (tail [b] K)
        rw [de,tail_empty]
        exact dead _ (tail_prefix K p b) nt
      · refine ⟨u,?_⟩
        exact quo_tail_nonterminal _ _ _ h
    · obtain ⟨u,hu⟩ := nt
      exact ⟨u,quo_tail_terminal _ _ _ hu p⟩

theorem tail_count (K : Bits) (b : Bool) (p : prefixFree K) (ne : K.Nonempty)
    (fin : (residuals K).Finite) : rc (tail [b] K)=rc K+1 := by
  have disj : Disjoint (tail [b] '' residuals K) {{[]}} := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨S,_,rfl⟩ (e : tail [b] S={[]})
    exact eps_not_tail S b (e.symm ▸ Set.mem_singleton _)
  change (residuals (tail [b] K)).ncard=_
  rw [tail_residuals K b p ne,Set.ncard_union_eq disj (fin.image _),
    Set.ncard_singleton,Set.ncard_image_of_injective _ (tail_injective [b])]

theorem front_residuals (K : Bits) (b : Bool) (p : prefixFree K) (ne : K.Nonempty) :
    residuals (front [b] K) = residuals K ∪ {front [b] K} := by
  obtain ⟨w,hw⟩ := dead K p ne
  unfold residuals
  rw [prepend_residuals [b] K ⟨w,hw⟩]
  congr 1
  ext P
  constructor
  · rintro ⟨u,v,h,hv,rfl⟩
    cases u with
    | nil =>
      simp only [List.nil_append] at h
      subst v
      rfl
    | cons a u =>
      have H : 1=u.length+1+v.length := by
        simpa only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add]
          using congrArg List.length h
      exact (hv (List.length_eq_zero_iff.mp (by omega))).elim
  · rintro (rfl : P=front [b] K)
    exact ⟨[],[b],rfl,by simp,rfl⟩

theorem front_count (K : Bits) (b : Bool) (p : prefixFree K) (s : suffixFree K)
    (ne : K.Nonempty) (fin : (residuals K).Finite) :
    rc (front [b] K)=rc K+1 := by
  have disj : Disjoint (residuals K) {front [b] K} := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨u,rfl⟩ (e : quo u K=front [b] K)
    exact new_not_old K ne s [b] u (by simp) e.symm
  change (residuals (front [b] K)).ncard=_
  rw [front_residuals K b p ne,Set.ncard_union_eq disj fin,Set.ncard_singleton]

theorem pad_tail (K : Bits) (h : Valid K) (b : Bool) :
    Valid (tail [b] K) ∧ rc (tail [b] K)=rc K+1 ∧ rc (rev (tail [b] K))=rc (rev K)+1 := by
  have H := valid_rev h
  refine ⟨⟨h.nonempty.image _,tail_prefix _ h.pref b,tail_suffix _ h.suf b,?_,?_⟩,
    tail_count K b h.pref h.nonempty h.finite,?_⟩
  · rw [tail_residuals K b h.pref h.nonempty]
    exact (h.finite.image _).union (Set.toFinite _)
  · rw [rev_tail,front_residuals _ b H.pref H.nonempty]
    exact H.finite.union (Set.toFinite _)
  · rw [rev_tail]
    exact front_count _ b H.pref H.suf H.nonempty H.finite

theorem pad_by (K : Bits) (h : Valid K) (m : ℕ) :
    ∃ J : Bits, Valid J ∧ rc J=rc K+m ∧ rc (rev J)=rc (rev K)+m := by
  induction m with
  | zero => exact ⟨K,h,by simp,by simp⟩
  | succ m ih =>
    obtain ⟨J,v,e1,e2⟩ := ih
    obtain ⟨v',h1,h2⟩ := pad_tail J v false
    exact ⟨_,v',by omega,by omega⟩

theorem minPair_after_pad (s D n : ℕ) (w : Witness s D) (hs : s≤n) :
    ∃ K : Bits, Valid K ∧ isMinimum K n ∧ isMinimum (rev K) (n+D) := by
  obtain ⟨K,h,e1,e2⟩ := w
  obtain ⟨J,v,j1,j2⟩ := pad_by K h (n-s)
  exact witness_minima ⟨J,v,by omega,by omega⟩

theorem minPair_after_flip (s D n : ℕ) (w : Witness s D) (hs : s≤n) :
    ∃ K : Bits, Valid K ∧ isMinimum K (n+D) ∧ isMinimum (rev K) n := by
  obtain ⟨K,h,m1,m2⟩ := minPair_after_pad s D n w hs
  exact ⟨rev K,valid_rev h,m2,by simpa using m1⟩


theorem diagonal (n : ℕ) (h : 2≤n) :
    ∃ K : Bits, Valid K ∧ isMinimum K n ∧ isMinimum (rev K) n := by
  let K : Bits := {[]}
  have pref : prefixFree K := by
    rintro u v (rfl : u=[]) hv
    exact hv
  have suf : suffixFree K := by
    rintro u v (rfl : v=[]) hu
    simpa [K] using hu
  have ne : K.Nonempty := ⟨[],rfl⟩
  have eq : rev K=K := by ext w; simp [K,rev_mem]
  have rset : residuals K = {K,∅} := by
    ext S
    constructor
    · rintro ⟨u,rfl⟩
      cases u with
      | nil => exact Or.inl rfl
      | cons b u =>
        apply Or.inr
        ext v
        change (b::u)++v=[] ↔ v∈(∅ : Bits)
        simp
    · rintro (rfl|rfl)
      · exact ⟨[],rfl⟩
      · exact dead K pref ne
  have f : (residuals K).Finite := by rw [rset]; exact Set.toFinite _
  have r : rc K=2 := by
    change (residuals K).ncard=2
    rw [rset,Set.ncard_pair]
    exact ne.ne_empty
  have W : Witness 2 0 := ⟨K,⟨ne,pref,suf,f,eq.symm ▸ f⟩,r,by rw [eq,r]⟩
  simpa using minPair_after_pad 2 0 n W h

/-- An unconditional band of exact pairs, obtained from a single explicit
four-word base language and the general tagged/padding identities. -/
theorem linear_band (n m : ℕ) (h : 2≤min n m)
    (budget : 8*(max n m-min n m)≤min n m+1) :
    ∃ K : Bits, Valid K ∧ isMinimum K n ∧ isMinimum (rev K) m := by
  rcases lt_trichotomy n m with lt|rfl|lt
  · rw [max_eq_right (by omega),min_eq_left (by omega)] at budget
    have w := linear_base (m-n) (by omega)
    have t := minPair_after_pad _ _ _ w (show 8*(m-n)-1≤n by omega)
    rwa [show n+(m-n)=m by omega] at t
  · exact diagonal n (by simpa using h)
  · rw [max_eq_left (by omega),min_eq_right (by omega)] at budget
    have w := linear_base (n-m) (by omega)
    have t := minPair_after_flip _ _ _ w (show 8*(n-m)-1≤m by omega)
    rwa [show m+(n-m)=n by omega] at t

/-- An approximate-gap selector theorem suffices for exact pairs on both
sides of the diagonal. The smaller-side budget is all the padding needs. -/
theorem spectrum_from_approximation (C cutoff : ℕ) (level : ℕ→ℕ)
    (step : ∀ D, 0<D → cutoff≤D →
      ∃ s E, E<D ∧ Witness s (D-E) ∧
        ((E=0 ∧ s≤C*level D+8*cutoff) ∨
         (0<E ∧ s+1+C*level E ≤ C*level D)))
    (n m : ℕ) (h : 2≤min n m)
    (bound : n≠m → C*level (max n m-min n m)+8*cutoff≤min n m) :
    ∃ K : Bits, Valid K ∧ isMinimum K n ∧ isMinimum (rev K) m := by
  have repair := exact_repair_from_approximation C (8*cutoff) cutoff level (by
    intro D _ hD
    omega) step
  rcases lt_trichotomy n m with lt|rfl|lt
  · have b := bound (by omega)
    rw [max_eq_right (by omega),min_eq_left (by omega)] at b
    obtain ⟨s,hs,w⟩ := repair (m-n) (by omega)
    have t := minPair_after_pad s (m-n) n w (hs.trans b)
    rwa [show n+(m-n)=m by omega] at t
  · exact diagonal n (by simpa using h)
  · have b := bound (by omega)
    rw [max_eq_left (by omega),min_eq_right (by omega)] at b
    obtain ⟨s,hs,w⟩ := repair (n-m) (by omega)
    have t := minPair_after_flip s (n-m) m w (hs.trans b)
    rwa [show m+(n-m)=n by omega] at t


/-- Concrete reduction: the only remaining task is to supply selector
sets with the stated numerical bounds. No language or DFA hypothesis is
left in the premise. -/
theorem spectrum_from_selectors (C cutoff : ℕ) (level : ℕ→ℕ)
    (selectApprox : ∀ D, 0<D → cutoff≤D →
      ∃ (L W E : ℕ) (T : Finset (Fin (L+1))), T.card=W+1 ∧ Fin.last L∈T ∧ E<D ∧
        (let s := 2*L+5*(W+1)+8
         9*2^W+2*(SharedReverseCardinality.good T).ncard+2 = s+(D-E) ∧
           ((E=0 ∧ s≤C*level D+8*cutoff) ∨
            (0<E ∧ s+1+C*level E ≤ C*level D))))
    (n m : ℕ) (h : 2≤min n m)
    (bound : n≠m → C*level (max n m-min n m)+8*cutoff≤min n m) :
    ∃ K : Bits, Valid K ∧ isMinimum K n ∧ isMinimum (rev K) m := by
  apply spectrum_from_approximation C cutoff level _ n m h bound
  intro D dp dc
  obtain ⟨L,W,E,T,card,last,less,gap,cost⟩ := selectApprox D dp dc
  exact ⟨_,E,less,core_witness T card last _ gap,cost⟩

end BifixCommonPadding
#print axioms BifixCommonPadding.minPair_after_pad
#print axioms BifixCommonPadding.minPair_after_flip
#print axioms BifixCommonPadding.linear_band
#print axioms BifixCommonPadding.spectrum_from_selectors
