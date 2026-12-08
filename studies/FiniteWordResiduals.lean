import ReversalFormal.TaggedBifixComposition

namespace FiniteWordResiduals
open BifixPaddingResiduals PairCodeLanguageClass TaggedBifixComposition
open PairCodeResiduals (residuals)

def quotWords (words : List (List Bool)) (u : List Bool) : Finset (List Bool) :=
  ((words.filter (u.isPrefixOf ·)).map (List.drop u.length)).toFinset

theorem quotWords_correct (words : List (List Bool)) (u : List Bool) :
    ((quotWords words u : Finset (List Bool)) : Set (List Bool)) = quo u (↑words.toFinset) := by
  ext z
  change z∈quotWords words u ↔ u++z∈words.toFinset
  unfold quotWords
  rw [List.mem_toFinset,List.mem_toFinset]
  constructor
  · intro h
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
    obtain ⟨hw,hpre⟩ := List.mem_filter.mp hv
    obtain ⟨t,rfl⟩ := List.isPrefixOf_iff_prefix.mp hpre
    simpa using hw
  · intro h
    refine List.mem_map.mpr ⟨u++z,List.mem_filter.mpr ⟨h,?_⟩,by simp⟩
    exact List.isPrefixOf_iff_prefix.mpr ⟨z,rfl⟩

def allPrefixes (words : List (List Bool)) : List (List Bool) :=
  words.flatMap (fun w => (List.range (w.length+1)).map (fun k => w.take k))

def table (words : List (List Bool)) : Finset (Finset (List Bool)) :=
  insert ∅ ((allPrefixes words).map (quotWords words)).toFinset

theorem table_correct (words : List (List Bool))
    (p : prefixFree (↑words.toFinset : Bits)) (n : (↑words.toFinset : Bits).Nonempty) :
    residuals (↑words.toFinset : Bits) =
      (fun x : Finset (List Bool) => (x : Bits)) '' (↑(table words)) := by
  ext R
  constructor
  · rintro ⟨u,rfl⟩
    by_cases h : (quo u (↑words.toFinset : Bits)).Nonempty
    · obtain ⟨w,hw⟩ := h
      have wMem : u++w∈words := by simpa [quo] using hw
      have pMem : u∈allPrefixes words := by
        refine List.mem_flatMap.mpr ⟨u++w,wMem,?_⟩
        refine List.mem_map.mpr ⟨u.length, List.mem_range.mpr (by simp),?_⟩
        simp
      refine ⟨quotWords words u,?_ ,quotWords_correct _ _⟩
      exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,pMem,rfl⟩))
    · exact ⟨∅,Finset.mem_insert_self _ _, by simpa only [Finset.coe_empty] using (Set.not_nonempty_iff_eq_empty.mp h).symm⟩
  · rintro ⟨S,h,rfl⟩
    rcases Finset.mem_insert.mp h with rfl|h
    · simpa only [Finset.coe_empty] using dead _ p n
    · obtain ⟨w,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
      exact ⟨w,(quotWords_correct _ _).symm⟩

theorem table_count (words : List (List Bool))
    (p : prefixFree (↑words.toFinset : Bits)) (n : (↑words.toFinset : Bits).Nonempty) :
    rc (↑words.toFinset : Bits)=(table words).card := by
  change (residuals (↑words.toFinset : Bits)).ncard=_
  rw [table_correct words p n,Set.ncard_image_of_injective _ Finset.coe_injective,Set.ncard_coe_finset]

theorem sameLength_bifix (words : List (List Bool)) (n : ℕ)
    (h : ∀ w∈words, w.length=n) :
    prefixFree (↑words.toFinset : Bits) ∧ suffixFree (↑words.toFinset : Bits) := by
  constructor
  · intro u v hu huv
    have l := h u (by simpa using hu)
    have m := h (u++v) (by simpa using huv)
    simp only [List.length_append] at m
    exact List.length_eq_zero_iff.mp (by omega)
  · intro u v hv huv
    have l := h v (by simpa using hv)
    have m := h (u++v) (by simpa using huv)
    simp only [List.length_append] at m
    exact List.length_eq_zero_iff.mp (by omega)

theorem rev_words (words : List (List Bool)) :
    rev (↑words.toFinset : Bits) = ↑(words.map List.reverse).toFinset := by
  ext w
  simp [rev,List.mem_map]

def gapOneWords : List (List Bool) :=
  [[false,false,false],[false,false,true],[true,false,false],[true,true,false]]

theorem gapOne_exact :
    let K : Bits := ↑gapOneWords.toFinset
    prefixFree K ∧ suffixFree K ∧ K.Nonempty ∧
      (residuals K).Finite ∧ (residuals (rev K)).Finite ∧ rc K=7 ∧ rc (rev K)=8 := by
  let K : Bits := ↑gapOneWords.toFinset
  have h : ∀ w∈gapOneWords, w.length=3 := by simp [gapOneWords]
  obtain ⟨p,s⟩ := sameLength_bifix gapOneWords 3 h
  have ne : K.Nonempty := ⟨[false,false,false],by decide⟩
  have nr : (rev K).Nonempty := ne.image _
  have f : (residuals K).Finite := by
    rw [table_correct _ p ne]
    exact (Finset.finite_toSet _).image _
  have fr : (residuals (rev K)).Finite := by
    have pr := rev_prefix K s
    rw [show rev K=↑(gapOneWords.map List.reverse).toFinset from rev_words _] at pr nr ⊢
    rw [table_correct _ pr nr]
    exact (Finset.finite_toSet _).image _
  refine ⟨p,s,ne,f,fr,?_,?_⟩
  · rw [table_count _ p ne]
    decide +kernel
  · have pr := rev_prefix K s
    rw [show rev K=↑(gapOneWords.map List.reverse).toFinset from rev_words _] at pr nr ⊢
    rw [table_count _ pr nr]
    decide +kernel

end FiniteWordResiduals
#print axioms FiniteWordResiduals.gapOne_exact
