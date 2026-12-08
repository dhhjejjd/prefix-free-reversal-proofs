import ReversalFormal.SharedSpectrumEndToEnd

namespace TaggedBifixComposition
open BifixPaddingResiduals PairCodeLanguageClass
open PairCodeResiduals (residuals)

abbrev Bits := Set (List Bool)
noncomputable abbrev rc (K : Bits) := (residuals K).ncard

def rev (K : Bits) : Bits := List.reverse '' K

def tagged (K J : Bits) : Bits := front [false] (tail [false] K) ∪ front [true] (tail [true] J)

theorem rev_mem (K : Bits) (w : List Bool) : w∈rev K ↔ w.reverse∈K := by
  constructor
  · rintro ⟨w,hw,rfl⟩
    simpa using hw
  · exact fun h => ⟨w.reverse,h,List.reverse_reverse _⟩

@[simp] theorem rev_rev (K : Bits) : rev (rev K)=K := by ext w; simp [rev_mem]

theorem tagged_mem (K J : Bits) (w : List Bool) :
    w∈tagged K J ↔
      (∃ u∈K, w=false::u++[false]) ∨ (∃ u∈J, w=true::u++[true]) := by
  constructor
  · rintro (⟨_,⟨u,h,rfl⟩,rfl⟩|⟨_,⟨u,h,rfl⟩,rfl⟩)
    · exact Or.inl ⟨u,h,rfl⟩
    · exact Or.inr ⟨u,h,rfl⟩
  · rintro (⟨u,h,rfl⟩|⟨u,h,rfl⟩)
    · exact Or.inl ⟨_,⟨_,h,rfl⟩,rfl⟩
    · exact Or.inr ⟨_,⟨_,h,rfl⟩,rfl⟩

theorem rev_tagged (K J : Bits) : rev (tagged K J)=tagged (rev K) (rev J) := by
  ext w
  rw [rev_mem,tagged_mem,tagged_mem]
  constructor
  · rintro (⟨u,h,e⟩|⟨u,h,e⟩)
    · exact Or.inl ⟨u.reverse,(rev_mem _ _).mpr (by simpa using h),
        by simpa [List.reverse_append,List.reverse_cons,List.append_assoc] using congrArg List.reverse e⟩
    · exact Or.inr ⟨u.reverse,(rev_mem _ _).mpr (by simpa using h),
        by simpa [List.reverse_append,List.reverse_cons,List.append_assoc] using congrArg List.reverse e⟩
  · rintro (⟨u,h,rfl⟩|⟨u,h,rfl⟩)
    · exact Or.inl ⟨u.reverse,(rev_mem _ _).mp h,
        by simp [List.reverse_append,List.reverse_cons,List.append_assoc]⟩
    · exact Or.inr ⟨u.reverse,(rev_mem _ _).mp h,
        by simp [List.reverse_append,List.reverse_cons,List.append_assoc]⟩

theorem rev_prefix (K : Bits) (h : suffixFree K) : prefixFree (rev K) := by
  intro u w hu huw
  have a := (rev_mem _ _).mp hu
  have b := (rev_mem _ _).mp huw
  have e : w.reverse=[] := h _ _ a (by simpa [List.reverse_append] using b)
  simpa using e

theorem rev_suffix (K : Bits) (h : prefixFree K) : suffixFree (rev K) := by
  intro u w hw huw
  have a := (rev_mem _ _).mp hw
  have b := (rev_mem _ _).mp huw
  have e : u.reverse=[] := h _ _ a (by simpa [List.reverse_append] using b)
  simpa using e

theorem tail_prefix (K : Bits) (h : prefixFree K) (b : Bool) : prefixFree (tail [b] K) := by
  rintro _ w ⟨u,hu,rfl⟩ ⟨v,hv,e⟩
  change v++[b]=(u++[b])++w at e
  rcases List.append_eq_append_iff.mp (show v++[b]=u++([b]++w) by simpa [List.append_assoc] using e)
    with ⟨z,ez,ez'⟩|⟨z,ez,ez'⟩
  · -- v is a prefix of u
    have k := h v z hv (by simpa [ez] using hu)
    subst z
    have len := congrArg List.length ez'
    simpa using len
  · have k := h u z hu (by simpa [ez] using hv)
    subst z
    have len := congrArg List.length ez'
    simpa using len

theorem tagged_prefix (K J : Bits) (hu : prefixFree K) (hv : prefixFree J) :
    prefixFree (tagged K J) := by
  intro u w h1 h2
  rw [tagged_mem] at h1 h2
  rcases h1 with ⟨a,ha,rfl⟩|⟨a,ha,rfl⟩ <;>
    rcases h2 with ⟨b,hb,e⟩|⟨b,hb,e⟩
  · apply tail_prefix K hu false (a++[false]) w ⟨a,ha,rfl⟩
    exact ⟨b,hb,by simpa using congrArg List.tail e.symm⟩
  · simp at e
  · simp at e
  · apply tail_prefix J hv true (a++[true]) w ⟨a,ha,rfl⟩
    exact ⟨b,hb,by simpa using congrArg List.tail e.symm⟩

theorem tagged_suffix (K J : Bits) (hu : suffixFree K) (hv : suffixFree J) :
    suffixFree (tagged K J) := by
  have h := tagged_prefix (rev K) (rev J) (rev_prefix _ hu) (rev_prefix _ hv)
  rw [← rev_tagged] at h
  simpa using rev_suffix _ h

theorem dead (K : Bits) (p : prefixFree K) (ne : K.Nonempty) : ∅∈residuals K := by
  obtain ⟨w,hw⟩ := ne
  refine ⟨w++[false],?_⟩
  ext z
  constructor
  · intro hz
    have t : w++(false::z)∈K := by simpa [quo,List.append_assoc] using hz
    have := p w (false::z) hw t
    contradiction
  · simp

theorem quo_tail_nonterminal (K : Bits) (b : Bool) (u : List Bool)
    (h : u∉tail [b] K) : quo u (tail [b] K)=tail [b] (quo u K) := by
  ext w
  constructor
  · rintro ⟨v,hv,e⟩
    cases w using List.reverseRecOn with
    | nil => exact (h ⟨v,hv,by simpa using e⟩).elim
    | append_singleton w c =>
      change v++[b]=u++(w++[c]) at e
      rw [← List.append_assoc] at e
      have hc : b=c := by
        simpa using congrArg (fun l : List Bool => l.getLast?) e
      subst c
      have hvu := List.append_cancel_right e
      exact ⟨w,by simpa [quo,hvu] using hv,rfl⟩
  · rintro ⟨v,hv,rfl⟩
    exact ⟨u++v,hv,List.append_assoc _ _ _⟩

theorem quo_tail_terminal (K : Bits) (b : Bool) (u : List Bool)
    (h : u∈tail [b] K) (p : prefixFree K) : quo u (tail [b] K)={[]} := by
  ext w
  constructor
  · exact fun hw => tail_prefix K p b u w h hw
  · rintro (rfl : w=[])
    simpa [quo] using h

theorem after_tag (K J : Bits) (u : List Bool) (b : Bool) :
    quo (b::u) (tagged K J) = quo u (tail [b] (if b then J else K)) := by
  ext w
  change (b::(u++w))∈tagged K J ↔ _
  rw [tagged_mem]
  cases b <;> simp [quo,tail,eq_comm]


theorem tag_nonempty (K J : Bits) (hne : K.Nonempty) : (tagged K J).Nonempty := by
  obtain ⟨w,h⟩ := hne
  exact ⟨_,(tagged_mem _ _ _).mpr (Or.inl ⟨w,h,rfl⟩)⟩

theorem eps_not_tag (K J : Bits) : []∉tagged K J := by simp [tagged_mem]

theorem eps_not_tail (K : Bits) (b : Bool) : []∉tail [b] K := by simp [tail]

theorem tail_empty (b : Bool) : tail [b] (∅ : Bits)=∅ := by simp [tail]

theorem tag_residuals (K J : Bits) (pK : prefixFree K) (pJ : prefixFree J)
    (nK : K.Nonempty) :
    residuals (tagged K J) =
      (tail [false] '' residuals K ∪ tail [true] '' residuals J) ∪ {tagged K J,{[]}} := by
  ext R
  constructor
  · rintro ⟨u,rfl⟩
    cases u with
    | nil => exact Or.inr (Or.inl rfl)
    | cons b u =>
      change quo (b::u) (tagged K J) ∈ _
      rw [after_tag]
      by_cases t : u∈tail [b] (if b then J else K)
      · rw [quo_tail_terminal _ _ _ t (by cases b <;> assumption)]
        exact Or.inr (Or.inr rfl)
      · rw [quo_tail_nonterminal _ _ _ t]
        cases b
        · exact Or.inl (Or.inl ⟨_,⟨u,rfl⟩,rfl⟩)
        · exact Or.inl (Or.inr ⟨_,⟨u,rfl⟩,rfl⟩)
  · have hdead := dead (tagged K J) (tagged_prefix K J pK pJ) (tag_nonempty K J nK)
    have branch (b : Bool) (u : List Bool) :
        tail [b] (quo u (if b then J else K))∈residuals (tagged K J) := by
      by_cases t : u∈tail [b] (if b then J else K)
      · obtain ⟨v,hv,rfl⟩ := t
        have pref : prefixFree (if b then J else K) := by cases b <;> assumption
        have de : quo (v++[b]) (if b then J else K)=∅ := by
          ext z
          constructor
          · intro hh
            have := pref v (b::z) hv (by simpa [quo,List.append_assoc] using hh)
            contradiction
          · simp
        rw [de,tail_empty]
        exact hdead
      · refine ⟨b::u,?_⟩
        change quo (b::u) (tagged K J) = _
        rw [after_tag,quo_tail_nonterminal _ _ _ t]
    rintro ((⟨R,⟨u,rfl⟩,rfl⟩|⟨R,⟨u,rfl⟩,rfl⟩)|(rfl|rfl))
    · exact branch false u
    · exact branch true u
    · exact ⟨[],rfl⟩
    · obtain ⟨w,hw⟩ := tag_nonempty K J nK
      exact ⟨w,Set.ext fun z => ⟨fun h => tagged_prefix _ _ pK pJ w z hw h,
        by rintro (rfl : z=[]); simpa [quo] using hw⟩⟩

theorem tail_cross (K J : Bits) :
    tail [false] K = tail [true] J → tail [false] K = ∅ := by
  intro eq
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro _ ⟨u,hu,rfl⟩
  have H : u++[false]∈tail [true] J := eq ▸ ⟨u,hu,rfl⟩
  obtain ⟨v,_,e⟩ := H
  change v++[true]=u++[false] at e
  simpa using congrArg (fun l : List Bool => l.getLast?) e

theorem tagged_count (K J : Bits) (pK : prefixFree K) (pJ : prefixFree J)
    (nK : K.Nonempty) (nJ : J.Nonempty)
    (fK : (residuals K).Finite) (fJ : (residuals J).Finite) :
    rc (tagged K J)=rc K+rc J+1 := by
  let A := tail [false] '' residuals K
  let B := tail [true] '' residuals J
  have fa : A.Finite := fK.image _
  have fb : B.Finite := fJ.image _
  have memA : ∅∈A := ⟨∅,dead K pK nK,tail_empty _⟩
  have memB : ∅∈B := ⟨∅,dead J pJ nJ,tail_empty _⟩
  have inter : A∩B={∅} := by
    ext X
    constructor
    · rintro ⟨⟨U,_,rfl⟩,⟨V,_,h⟩⟩
      exact tail_cross U V h.symm
    · rintro (rfl : X=∅)
      exact ⟨memA,memB⟩
  have extra : Disjoint (A∪B) {tagged K J,{[]}} := by
    have notTail (b : Bool) (X : Bits) : tagged K J≠tail [b] X := by
      intro eq
      cases b
      · obtain ⟨u,h⟩ := nJ
        have m := (tagged_mem K J _).mpr (Or.inr ⟨u,h,rfl⟩)
        rw [eq] at m
        obtain ⟨v,_,e⟩ := m
        change v++[false]=(true::u)++[true] at e
        have ee : (v++[_]).getLast? = ((_::u)++[_]).getLast? :=
          congrArg (fun l : List Bool => l.getLast?) e
        rw [List.getLast?_append,List.getLast?_append] at ee
        simp at ee
      · obtain ⟨u,h⟩ := nK
        have m := (tagged_mem K J _).mpr (Or.inl ⟨u,h,rfl⟩)
        rw [eq] at m
        obtain ⟨v,_,e⟩ := m
        change v++[true]=(false::u)++[false] at e
        have ee : (v++[_]).getLast? = ((_::u)++[_]).getLast? :=
          congrArg (fun l : List Bool => l.getLast?) e
        rw [List.getLast?_append,List.getLast?_append] at ee
        simp at ee
    apply Set.disjoint_left.mpr
    rintro _ (⟨U,_,rfl⟩|⟨U,_,rfl⟩) (h|h)
    · exact notTail false _ h.symm
    · exact eps_not_tail U false (h.symm ▸ (Set.mem_singleton ([] : List Bool)))
    · exact notTail true _ h.symm
    · exact eps_not_tail U true (h.symm ▸ (Set.mem_singleton ([] : List Bool)))
  have ca : A.ncard=rc K := Set.ncard_image_of_injective _ (tail_injective [false])
  have cb : B.ncard=rc J := Set.ncard_image_of_injective _ (tail_injective [true])
  have h := Set.ncard_union_add_ncard_inter A B fa fb
  rw [inter,Set.ncard_singleton,ca,cb] at h
  have ne : tagged K J ≠ {[]} := fun eq => eps_not_tag K J (eq.symm ▸ Set.mem_singleton _)
  change (residuals (tagged K J)).ncard=_
  rw [tag_residuals K J pK pJ nK,Set.ncard_union_eq extra (fa.union fb),
    Set.ncard_pair ne]
  omega

theorem tagged_finite (K J : Bits) (pK : prefixFree K) (pJ : prefixFree J)
    (nK : K.Nonempty) (fK : (residuals K).Finite) (fJ : (residuals J).Finite) :
    (residuals (tagged K J)).Finite := by
  rw [tag_residuals K J pK pJ nK]
  exact ((fK.image _).union (fJ.image _)).union (Set.toFinite _)

end TaggedBifixComposition
#print axioms TaggedBifixComposition.tagged_count
