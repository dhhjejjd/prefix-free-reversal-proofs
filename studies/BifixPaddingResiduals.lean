import Mathlib.Data.Set.Lattice
import Mathlib.Tactic

namespace BifixPaddingResiduals
variable {A : Type*}

def quo (u : List A) (K : Set (List A)) : Set (List A) :=
  {w | u ++ w ∈ K}

def front (p : List A) (K : Set (List A)) : Set (List A) :=
  (p ++ ·) '' K

def tail (p : List A) (K : Set (List A)) : Set (List A) :=
  (· ++ p) '' K

def suffixFree (K : Set (List A)) : Prop :=
  ∀ u w, w ∈ K → u ++ w ∈ K → u = []

theorem tail_injective (p : List A) :
    Function.Injective (tail p : Set (List A) → Set (List A)) := by
  intro K J h
  ext z
  constructor
  · intro hk
    have hz : z ++ p ∈ tail p K := ⟨z,hk,rfl⟩
    rw [h] at hz
    obtain ⟨x,hx,he⟩ := hz
    have e : x=z := List.append_cancel_right he
    simpa [e] using hx
  · intro hj
    have hz : z ++ p ∈ tail p J := ⟨z,hj,rfl⟩
    rw [← h] at hz
    obtain ⟨x,hx,he⟩ := hz
    have e : x=z := List.append_cancel_right he
    simpa [e] using hx

theorem quo_after_pad (p u : List A) (K : Set (List A)) :
    quo (p++u) (front p K) = quo u K := by
  ext w
  constructor
  · rintro ⟨x,hx,h⟩
    change p++x = (p++u)++w at h
    rw [List.append_assoc] at h
    have e := List.append_cancel_left h
    simpa [quo,← e] using hx
  · intro h
    exact ⟨u++w,h,by rw [List.append_assoc]⟩

theorem quo_inside_pad (p u : List A) (K : Set (List A)) :
    quo u (front (u++p) K) = front p K := by
  ext w
  constructor
  · rintro ⟨x,hx,h⟩
    change (u++p)++x = u++w at h
    rw [List.append_assoc] at h
    exact ⟨x,hx,List.append_cancel_left h⟩
  · rintro ⟨x,hx,h⟩
    refine ⟨x,hx,?_⟩
    change (u++p)++x=u++w
    change p++x=w at h
    rw [List.append_assoc,h]

/-- Exact description of all quotient languages after a common prefix. -/
theorem prepend_residuals (p : List A) (K : Set (List A)) (dead : ∃ u, quo u K=∅) :
    Set.range (fun u => quo u (front p K)) =
      (Set.range (fun u => quo u K)) ∪
      {S | ∃ u v, p=u++v ∧ v≠[] ∧ S=front v K} := by
  ext S
  constructor
  · rintro ⟨u,rfl⟩
    by_cases h : (quo u (front p K)).Nonempty
    · obtain ⟨w,h⟩ := h
      obtain ⟨x,_,he⟩ := h
      change p++x = u++w at he
      rcases List.append_eq_append_iff.mp he with ⟨v,rfl,_⟩ | ⟨v,hp,_⟩
      · exact Or.inl ⟨v,(quo_after_pad p v K).symm⟩
      · by_cases h0 : v=[]
        · refine Or.inl ⟨[],?_⟩
          change quo [] K = quo u (front p K)
          rw [hp,h0]
          simpa only [List.append_nil] using (quo_after_pad u [] K).symm
        · refine Or.inr ⟨u,v,hp,h0,?_⟩
          change quo u (front p K) = front v K
          rw [hp,quo_inside_pad]
    · have eq := Set.not_nonempty_iff_eq_empty.mp h
      obtain ⟨v,hv⟩ := dead
      exact Or.inl ⟨v,hv.trans eq.symm⟩
  · rintro (⟨u,rfl⟩ | ⟨u,v,rfl,_,rfl⟩)
    · exact ⟨p++u,quo_after_pad p u K⟩
    · exact ⟨u,quo_inside_pad v u K⟩

/-- A nonempty prefix shift cannot coincide with an old quotient of a
nonempty suffix-free language. -/
theorem new_not_old (K : Set (List A)) (hK : K.Nonempty)
    (hs : suffixFree K) (p u : List A) (hp : p ≠ []) :
    front p K ≠ quo u K := by
  intro he
  obtain ⟨w,hw⟩ := hK
  have hh : p++w ∈ front p K := ⟨w,hw,rfl⟩
  rw [he] at hh
  have hh' : (u++p)++w ∈ K := by simpa [quo,List.append_assoc] using hh
  have z := hs (u++p) w hw hh'
  exact hp (by simpa using (List.append_eq_nil_iff.mp z).2)

/-- Distinct remaining padding words cannot yield the same language. -/
theorem new_injective (K : Set (List A)) (hK : K.Nonempty) :
    Function.Injective (fun p : List A => front p K) := by
  classical
  intro p q h
  change front p K = front q K at h
  have existsLen : ∃ n : ℕ, ∃ w ∈ K, List.length w = n := by
    obtain ⟨w,hw⟩ := hK
    exact ⟨w.length,w,hw,rfl⟩
  obtain ⟨w,hw,hl⟩ := Nat.find_spec existsLen
  have pIn : p++w ∈ front q K := by
    rw [←h]
    exact ⟨w,hw,rfl⟩
  have qIn : q++w ∈ front p K := by
    rw [h]
    exact ⟨w,hw,rfl⟩
  obtain ⟨x,hx,he⟩ := pIn
  obtain ⟨y,hy,hf⟩ := qIn
  change q++x=p++w at he
  change p++y=q++w at hf
  have hx' := Nat.find_min' existsLen ⟨x,hx,rfl⟩
  have hy' := Nat.find_min' existsLen ⟨y,hy,rfl⟩
  have e1 := congrArg List.length he
  have e2 := congrArg List.length hf
  simp only [List.length_append] at e1 e2
  have eq : p.length = q.length := by omega
  exact List.append_inj_left hf eq

end BifixPaddingResiduals
#print axioms BifixPaddingResiduals.prepend_residuals
#print axioms BifixPaddingResiduals.new_not_old
#print axioms BifixPaddingResiduals.tail_injective
#print axioms BifixPaddingResiduals.new_injective
