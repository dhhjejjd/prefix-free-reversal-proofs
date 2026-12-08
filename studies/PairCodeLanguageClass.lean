import ReversalFormal.PairCodeResiduals

namespace PairCodeLanguageClass
open PairCodeResiduals

def revPairs (w : List Letter) := w.reverse.map Prod.swap

@[simp] theorem enc_revPairs (w : List Letter) :
    enc (revPairs w) = (enc w).reverse := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rcases a with ⟨b,c⟩
    simpa [revPairs, enc, List.map_append, List.reverse_cons, List.append_assoc] using ih

theorem reverse_code (K : Lang) :
    (List.reverse '' code K) = code (revPairs '' K) := by
  ext z
  constructor
  · rintro ⟨x,⟨w,hw,rfl⟩,rfl⟩
    exact ⟨revPairs w,⟨w,hw,rfl⟩,enc_revPairs w⟩
  · rintro ⟨w,⟨v,hv,rfl⟩,rfl⟩
    exact ⟨enc v,⟨v,hv,rfl⟩,(enc_revPairs v).symm⟩

def prefixFree {A : Type*} (K : Set (List A)) : Prop :=
  ∀ u w, u∈K → u++w∈K → w=[]

theorem code_prefix_free (K : Lang) (P : prefixFree K) :
    prefixFree (code K) := by
  rintro _ w ⟨u,hu,rfl⟩ ⟨x,hx,he⟩
  have hw : ∃ y, x=u++y ∧ w=enc y := by
    have hz : enc u++w ∈ code K := ⟨x,hx,he⟩
    change w ∈ BifixPaddingResiduals.quo (enc u) (code K) at hz
    rw [boundary_quotient] at hz
    obtain ⟨y,hy,ey⟩ := hz
    have e' : enc x=enc (u++y) := by rw [enc_append, ey]; exact he
    exact ⟨y,enc_inj e',ey.symm⟩
  rcases hw with ⟨y,rfl,rfl⟩
  rw [P u y hu hx]
  rfl

theorem prefix_revPairs (K : Lang) (S : BifixPaddingResiduals.suffixFree K) :
    prefixFree (revPairs '' K) := by
  rintro _ w ⟨u,hu,rfl⟩ ⟨v,hv,h⟩
  have q : v = (revPairs w) ++ u := by
    have H := congrArg revPairs h
    simpa [revPairs,List.reverse_append,List.map_append,List.map_map,
      Function.comp_def] using H
  subst v
  have E := S (revPairs w) u hu hv
  have len := congrArg List.length E
  simpa [revPairs] using len

theorem code_suffix_free (K : Lang) (S : BifixPaddingResiduals.suffixFree K) :
    BifixPaddingResiduals.suffixFree (code K) := by
  intro u w hw hw'
  have hP := code_prefix_free (revPairs '' K) (prefix_revPairs K S)
  rw [← reverse_code] at hP
  have h1 : w.reverse∈List.reverse '' code K := ⟨w,hw,rfl⟩
  have h2 : w.reverse++u.reverse∈List.reverse '' code K :=
    ⟨u++w,hw',by simp⟩
  have eq := congrArg List.length (hP _ _ h1 h2)
  simpa using eq

end PairCodeLanguageClass
#print axioms PairCodeLanguageClass.reverse_code
#print axioms PairCodeLanguageClass.code_prefix_free
#print axioms PairCodeLanguageClass.code_suffix_free
