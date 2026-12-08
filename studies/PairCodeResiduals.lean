import ReversalFormal.BifixPaddingResiduals
import Mathlib.Data.Set.Card

namespace PairCodeResiduals

open BifixPaddingResiduals
abbrev Letter := Bool × Bool
abbrev Lang := Set (List Letter)
abbrev Bits := Set (List Bool)

def enc : List Letter → List Bool
  | [] => []
  | (a,b)::v => a::b::enc v

def code (K : Lang) : Bits := enc '' K

def middle (P : Lang × Lang) : Bits :=
  ((false::·) '' code P.1) ∪ ((true::·) '' code P.2)

@[simp] theorem enc_append (u v : List Letter) : enc (u++v)=enc u++enc v := by
  induction u with
  | nil => rfl
  | cons a u ih => rcases a with ⟨x,y⟩; simp [enc,ih]

@[simp] theorem enc_length (v : List Letter) : (enc v).length=2*v.length := by
  induction v with
  | nil => rfl
  | cons a u ih => rcases a with ⟨x,y⟩; simp [enc,ih]; omega

theorem enc_inj : Function.Injective enc := by
  intro u
  induction u with
  | nil =>
    intro v h
    cases v with
    | nil => rfl
    | cons x v => rcases x with ⟨a,b⟩; simp [enc] at h
  | cons x xs ih =>
    rcases x with ⟨a,b⟩
    intro v h
    cases v with
    | nil => simp [enc] at h
    | cons y ys =>
      rcases y with ⟨c,d⟩
      simp only [enc,List.cons.injEq] at h
      obtain ⟨rfl,rfl,t⟩ := h
      rw [ih t]

theorem code_inj : Function.Injective code := by
  intro A B eq
  ext u
  constructor
  · intro hu
    have H : enc u∈code A := ⟨u,hu,rfl⟩
    rw [eq] at H
    obtain ⟨v,hv,he⟩ := H
    simpa [enc_inj he] using hv
  · intro hu
    have H : enc u∈code B := ⟨u,hu,rfl⟩
    rw [←eq] at H
    obtain ⟨v,hv,he⟩ := H
    simpa [enc_inj he] using hv

theorem bit_prefix_form (u : List Bool) :
    (∃ v, u=enc v) ∨ ∃ v b, u=enc v++[b] := by
  match u with
  | [] => exact Or.inl ⟨[],rfl⟩
  | [b] => exact Or.inr ⟨[],b,rfl⟩
  | a::b::u =>
    rcases bit_prefix_form u with ⟨v,rfl⟩|⟨v,c,rfl⟩
    · exact Or.inl ⟨(a,b)::v,rfl⟩
    · exact Or.inr ⟨(a,b)::v,c,rfl⟩

private theorem cut_code (v : List Letter) (x : List Bool) (u : List Letter)
    (h : enc u=enc v++x) : ∃ w, u=v++w ∧ x=enc w := by
  induction v generalizing u with
  | nil => exact ⟨u,rfl,by simpa [enc] using h.symm⟩
  | cons z v ih =>
    rcases z with ⟨a,b⟩
    cases u with
    | nil => simp [enc] at h
    | cons q u =>
      rcases q with ⟨c,d⟩
      simp only [enc,List.cons_append,List.cons.injEq] at h
      obtain ⟨rfl,rfl,H⟩ := h
      obtain ⟨w,rfl,eq⟩ := ih u H
      exact ⟨w,rfl,eq⟩

theorem boundary_quotient (K : Lang) (v : List Letter) :
    quo (enc v) (code K) = code (quo v K) := by
  ext x
  constructor
  · rintro ⟨u,hu,h⟩
    obtain ⟨w,rfl,rfl⟩ := cut_code v x u h
    exact ⟨w,hu,rfl⟩
  · rintro ⟨w,hw,rfl⟩
    exact ⟨v++w,hw,enc_append v w⟩

private theorem prefix_bit_quotient (K : Lang) (a : Bool) :
    quo [a] (code K) = middle (quo [(a,false)] K,quo [(a,true)] K) := by
  ext x
  constructor
  · rintro ⟨u,hu,h⟩
    change enc u=a::x at h
    cases u with
    | nil => simp [enc] at h
    | cons q u =>
      rcases q with ⟨b,c⟩
      simp only [enc,List.cons.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      cases c
      · exact Or.inl ⟨enc u,⟨u,hu,rfl⟩,rfl⟩
      · exact Or.inr ⟨enc u,⟨u,hu,rfl⟩,rfl⟩
  · rintro (⟨_,⟨u,hu,rfl⟩,rfl⟩|⟨_,⟨u,hu,rfl⟩,rfl⟩)
    · exact ⟨(a,false)::u,hu,rfl⟩
    · exact ⟨(a,true)::u,hu,rfl⟩

private theorem quo_append {A : Type*} (u v : List A) (S : Set (List A)) :
    quo (u++v) S = quo v (quo u S) := by ext x; simp [quo,List.append_assoc]

theorem intermediate_quotient (K : Lang) (v : List Letter) (b : Bool) :
    quo (enc v++[b]) (code K) =
      middle (quo (v++[(b,false)]) K,quo (v++[(b,true)]) K) := by
  rw [quo_append (enc v) [b],boundary_quotient,prefix_bit_quotient,
    quo_append v [(b,false)],quo_append v [(b,true)]]

theorem middle_inj : Function.Injective middle := by
  rintro ⟨A,B⟩ ⟨C,D⟩ H
  have hc (a : Bool) (u : List Letter) (P : Lang × Lang) :
      a::enc u ∈ middle P ↔ u ∈ (if a then P.2 else P.1) := by
    cases a <;> cases P <;> simp [middle,code,enc_inj.eq_iff]
  have H0 : A=C := by
    ext u
    have e := congrArg (fun K => false::enc u ∈ K) H
    simpa only [hc, Bool.false_eq_true,if_false] using Iff.of_eq e
  have H1 : B=D := by
    ext u
    have e := congrArg (fun K => true::enc u ∈ K) H
    simpa only [hc, if_true] using Iff.of_eq e
  exact Prod.ext H0 H1

def residuals {A : Type*} (K : Set (List A)) : Set (Set (List A)) :=
  Set.range (fun u => quo u K)

def pairs (K : Lang) : Set (Lang × Lang) :=
  Set.range (fun p : List Letter × Bool =>
    (quo (p.1++[(p.2,false)]) K,quo (p.1++[(p.2,true)]) K))

def livePairs (K : Lang) := pairs K \ {(∅,∅)}

theorem code_residuals (K : Lang) (dead : (∅ : Lang) ∈ residuals K) :
    residuals (code K) = (code '' residuals K) ∪ (middle '' livePairs K) := by
  ext X
  constructor
  · rintro ⟨u,rfl⟩
    rcases bit_prefix_form u with ⟨v,rfl⟩|⟨v,b,rfl⟩
    · exact Or.inl ⟨quo v K,⟨v,rfl⟩,(boundary_quotient K v).symm⟩
    · change quo (enc v++[b]) (code K) ∈ _
      rw [intermediate_quotient]
      let P : Lang×Lang := (quo (v++[(b,false)]) K,quo (v++[(b,true)]) K)
      by_cases h : P=(∅,∅)
      · refine Or.inl ⟨∅,dead,?_⟩
        change code ∅=middle P
        simp [h,code,middle]
      · exact Or.inr ⟨P,⟨⟨(v,b),rfl⟩,h⟩,rfl⟩
  · rintro (⟨S,⟨v,rfl⟩,rfl⟩|⟨P,⟨⟨⟨v,b⟩,rfl⟩,_⟩,rfl⟩)
    · exact ⟨enc v,boundary_quotient K v⟩
    · exact ⟨enc v++[b],intermediate_quotient K v b⟩

private theorem images_disjoint (K : Lang) :
    Disjoint (code '' residuals K) (middle '' livePairs K) := by
  classical
  refine Set.disjoint_left.mpr ?_
  rintro X ⟨S,_,rfl⟩ ⟨P,hP,h⟩
  have hn : (middle P).Nonempty := by
    obtain ⟨A,B⟩ := P
    by_cases hA : A.Nonempty
    · obtain ⟨u,hu⟩ := hA
      exact ⟨false::enc u,Or.inl ⟨enc u,⟨u,hu,rfl⟩,rfl⟩⟩
    · by_cases hB : B.Nonempty
      · obtain ⟨u,hu⟩ := hB
        exact ⟨true::enc u,Or.inr ⟨enc u,⟨u,hu,rfl⟩,rfl⟩⟩
      · apply False.elim
        exact hP.2 (by rw [Set.not_nonempty_iff_eq_empty.mp hA,
          Set.not_nonempty_iff_eq_empty.mp hB]; rfl)
  obtain ⟨x,hx⟩ := hn
  have hc : x ∈ code S := h ▸ hx
  obtain ⟨v,_,rfl⟩ := hc
  rcases hx with ⟨_,⟨w,_,rfl⟩,he⟩ | ⟨_,⟨w,_,rfl⟩,he⟩
  all_goals
    have hl := congrArg List.length he
    simp only [List.length_cons,enc_length] at hl
    omega

/-- Exact binary quotient count: boundary states and distinct live
second-bit signatures, including both prefix-bit values in one set. -/
theorem exact_count (K : Lang) (dead : (∅ : Lang) ∈ residuals K)
    (finite : (residuals K).Finite) :
    (residuals (code K)).ncard = (residuals K).ncard+(livePairs K).ncard := by
  have pf : (livePairs K).Finite := by
    apply (finite.prod finite).subset
    rintro P ⟨⟨⟨v,b⟩,rfl⟩,_⟩
    exact ⟨⟨v++[(b,false)],rfl⟩,⟨v++[(b,true)],rfl⟩⟩
  rw [code_residuals K dead,Set.ncard_union_eq (images_disjoint K) (finite.image _) (pf.image _),
    Set.ncard_image_of_injective _ code_inj,Set.ncard_image_of_injective _ middle_inj]

end PairCodeResiduals
#print axioms PairCodeResiduals.exact_count
