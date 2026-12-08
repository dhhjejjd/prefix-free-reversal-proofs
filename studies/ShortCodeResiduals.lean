import ReversalFormal.ShortSelectorCode

namespace ShortCodeResiduals
open BifixPaddingResiduals
open PairCodeResiduals (Letter Lang Bits residuals)
open ShortSelectorCode

def codeLang (R : Lang) : Bits := enc '' R

def incomplete (p : List Bool) : Prop :=
  p≠[] ∧ ∃ a s, s≠[] ∧ word a=p++s

def sigLang (p : List Bool) (R : Lang) : Bits :=
  {x | ∃ a s u, word a=p++s ∧ a::u∈R ∧ x=s++enc u}

theorem boundary (K : Lang) (u : List Letter) :
    quo (enc u) (codeLang K)=codeLang (quo u K) := by
  ext z
  constructor
  · rintro ⟨v,hv,e⟩
    obtain ⟨w,rfl,eq⟩ := parse_prefix u v z e.symm
    exact ⟨w,hv,eq.symm⟩
  · rintro ⟨w,hw,rfl⟩
    exact ⟨u++w,hw,enc_append u w⟩

theorem no_complete_prefix {p : List Bool} (hp : incomplete p) (a : Letter) :
    ¬ word a <+: p := by
  rintro ⟨z,e⟩
  obtain ⟨b,s,hs,E⟩ := hp.2
  have pre : word a <+: word b := ⟨z++s,by rw [E,←e,List.append_assoc]⟩
  have ab := word_prefix a b pre
  subst b
  have eq : word a++[]=word a++(z++s) := by simpa [←e,List.append_assoc] using E
  exact hs (List.append_eq_nil_iff.mp (List.append_cancel_left eq).symm).2

theorem partial_quotient (K : Lang) (u : List Letter) (p : List Bool) (hp : incomplete p) :
    quo (enc u++p) (codeLang K)=sigLang p (quo u K) := by
  ext x
  constructor
  · rintro ⟨v,hv,e⟩
    have Z : enc u++(p++x)=enc v := by simpa [List.append_assoc] using e.symm
    obtain ⟨w,rfl,h⟩ := parse_prefix u v (p++x) Z
    cases w with
    | nil =>
      change p++x=[] at h
      exact (hp.1 (List.append_eq_nil_iff.mp h).1).elim
    | cons a w =>
      rw [enc_cons] at h
      rcases List.append_eq_append_iff.mp h with ⟨s,e',e''⟩|⟨s,e',_⟩
      · exact ⟨a,s,w,e',hv,e''⟩
      · exact (no_complete_prefix hp a ⟨s,e'.symm⟩).elim
  · rintro ⟨a,s,v,e,mem,rfl⟩
    refine ⟨u++(a::v),mem,?_⟩
    simp [e,List.append_assoc]

theorem encoded_prefix_form (u : List Letter) (p z : List Bool)
    (h : enc u=p++z) :
    (∃ v, p=enc v) ∨ ∃ v t, incomplete t ∧ p=enc v++t := by
  induction u generalizing p z with
  | nil =>
    have H : p++z=[] := h.symm
    exact Or.inl ⟨[],(List.append_eq_nil_iff.mp H).1⟩
  | cons a u ih =>
    rw [enc_cons] at h
    rcases List.append_eq_append_iff.mp h with ⟨q,e,r⟩|⟨q,e,r⟩
    · rcases ih q z r with ⟨v,rfl⟩|⟨v,t,hp,rfl⟩
      · exact Or.inl ⟨a::v,e⟩
      · exact Or.inr ⟨a::v,t,hp,by simpa [List.append_assoc] using e⟩
    · by_cases pn : p=[]
      · exact Or.inl ⟨[],pn⟩
      · by_cases qn : q=[]
        · rw [qn,List.append_nil] at e
          exact Or.inl ⟨[a],by simpa [enc] using e.symm⟩
        · exact Or.inr ⟨[],p,⟨pn,a,q,qn,e⟩,rfl⟩

theorem residuals_exact (K : Lang) (dead : (∅ : Lang)∈residuals K) :
    residuals (codeLang K) =
      (codeLang '' residuals K) ∪ {R | ∃ p, incomplete p ∧ ∃ U∈residuals K, R=sigLang p U} := by
  ext R
  constructor
  · rintro ⟨p,rfl⟩
    by_cases n : (quo p (codeLang K)).Nonempty
    · obtain ⟨z,⟨u,hu,e⟩⟩ := n
      rcases encoded_prefix_form u p z e with ⟨v,rfl⟩ | ⟨v,t,hp,rfl⟩
      · exact Or.inl ⟨_,⟨v,rfl⟩,(boundary K v).symm⟩
      · exact Or.inr ⟨t,hp,_,⟨v,rfl⟩,partial_quotient K v t hp⟩
    · exact Or.inl ⟨∅,dead,by change codeLang ∅ = quo p (codeLang K); rw [Set.not_nonempty_iff_eq_empty.mp n]; simp [codeLang]⟩
  · rintro (⟨U,⟨u,rfl⟩,rfl⟩|⟨p,hp,U,⟨u,rfl⟩,rfl⟩)
    · exact ⟨enc u,boundary K u⟩
    · exact ⟨enc u++p,partial_quotient K u p hp⟩

def joinChannels (F : List Bool → Lang) : Bits :=
  {z | ∃ s u, u∈F s ∧ z=s++enc u}

theorem joinChannels_injective (F G : List Bool→Lang)
    (hF : ∀ s, ¬channel s → F s=∅) (hG : ∀ s, ¬channel s → G s=∅)
    (e : joinChannels F=joinChannels G) : F=G := by
  funext s
  by_cases hs : channel s
  · ext u
    constructor
    · intro hu
      have H : s++enc u∈joinChannels F := ⟨s,u,hu,rfl⟩
      rw [e] at H
      obtain ⟨t,v,hv,ev⟩ := H
      have ht : channel t := by
        by_contra h
        rw [hG t h] at hv
        exact hv
      obtain ⟨rfl,rfl⟩ := channel_concatenation_injective t s v u ht hs ev.symm
      exact hv
    · intro hu
      have H : s++enc u∈joinChannels G := ⟨s,u,hu,rfl⟩
      rw [←e] at H
      obtain ⟨t,v,hv,ev⟩ := H
      have ht : channel t := by
        by_contra h
        rw [hF t h] at hv
        exact hv
      obtain ⟨rfl,rfl⟩ := channel_concatenation_injective t s v u ht hs ev.symm
      exact hv
  · rw [hF s hs,hG s hs]


theorem code_reverse (K : Lang) :
    List.reverse '' codeLang K = codeLang (List.reverse '' K) := by
  ext z
  constructor
  · rintro ⟨_,⟨u,h,rfl⟩,rfl⟩
    exact ⟨u.reverse,⟨u,h,rfl⟩,(enc_reverse u).symm⟩
  · rintro ⟨_,⟨u,h,rfl⟩,rfl⟩
    exact ⟨enc u,⟨u,h,rfl⟩,enc_reverse u⟩

theorem code_pref (K : Lang) (hK : PairCodeLanguageClass.prefixFree K) :
    PairCodeLanguageClass.prefixFree (codeLang K) := by
  rintro _ z ⟨u,hu,rfl⟩ ⟨v,hv,h⟩
  obtain ⟨w,rfl,eq⟩ := parse_prefix u v z h.symm
  rw [hK u w hu hv] at eq
  exact eq

theorem code_suf (K : Lang) (hK : suffixFree K) :
    suffixFree (codeLang K) := by
  rintro z _ ⟨u,hu,rfl⟩ ⟨v,hv,h⟩
  have e : enc u.reverse++z.reverse=enc v.reverse := by
    simpa [List.reverse_append,enc_reverse] using (congrArg List.reverse h).symm
  obtain ⟨w,eq,eqz⟩ := parse_prefix u.reverse v.reverse z.reverse e
  have vEq : v=w.reverse++u := by
    simpa [List.reverse_append] using congrArg List.reverse eq
  have E := hK w.reverse u hu (vEq ▸ hv)
  have ww : w=[] := by simpa using E
  simpa [ww,enc] using eqz


def frontier : Finset (List Bool) :=
  {[true],[true,false],[true,false,false]}

theorem incomplete_iff_frontier (p : List Bool) : incomplete p ↔ p∈frontier := by
  constructor
  · rintro ⟨ne,a,s,hs,e⟩
    have non : 0<p.length := List.length_pos_iff.mpr ne
    have len := congrArg List.length e
    have hs' : 0<s.length := List.length_pos_iff.mpr hs
    have pre : p <+: word a := ⟨s,e.symm⟩
    have eq := List.prefix_iff_eq_take.mp pre
    rcases a with ⟨a,b⟩
    cases a <;> cases b <;> simp only [word,List.length_cons,List.length_nil,List.length_append] at eq len
    all_goals try omega
    all_goals
      have n : p.length≤3 := by omega
      interval_cases h : p.length <;> simp [h] at eq
      all_goals first | omega | (rw [eq]; decide)
  · intro hp
    simp only [frontier,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact ⟨by decide,(true,false),[true],by decide,rfl⟩
    · exact ⟨by decide,(false,false),[true],by decide,rfl⟩
    · exact ⟨by decide,(true,true),[true],by decide,rfl⟩

end ShortCodeResiduals
#print axioms ShortCodeResiduals.residuals_exact
#print axioms ShortCodeResiduals.joinChannels_injective
#print axioms ShortCodeResiduals.code_suf
#print axioms ShortCodeResiduals.incomplete_iff_frontier
