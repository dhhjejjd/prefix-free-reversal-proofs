import ReversalFormal.SharedSpectrumEndToEnd

namespace ShortSelectorCode
open PairCodeResiduals

def word (a : Letter) : List Bool :=
  match a with
  | (false,false) => [true,false,true] -- A
  | (false,true) => [false]                   -- B
  | (true,false) => [true,true]               -- D
  | (true,true) => [true,false,false,true] -- H

def enc (u : List Letter) := u.flatMap word

theorem word_pal (a : Letter) : (word a).reverse=word a := by
  rcases a with ⟨a,b⟩
  cases a <;> cases b <;> rfl

theorem word_ne_nil (a : Letter) : word a≠[] := by
  rcases a with ⟨a,b⟩
  cases a <;> cases b <;> decide

theorem word_prefix (a b : Letter) (h : word a <+: word b) : a=b := by
  rcases a with ⟨a,b⟩
  rename_i other
  rcases other with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [word,List.prefix_iff_eq_take] at h ⊢

@[simp] theorem enc_append (u v : List Letter) : enc (u++v)=enc u++enc v := by
  simp [enc]

@[simp] theorem enc_cons (a : Letter) (u : List Letter) : enc (a::u)=word a++enc u := rfl

theorem enc_nil_iff (u : List Letter) : enc u=[] ↔ u=[] := by
  cases u with
  | nil => simp [enc]
  | cons a u => simp [word_ne_nil]

theorem enc_reverse (u : List Letter) : (enc u).reverse=enc u.reverse := by
  induction u with
  | nil => rfl
  | cons a u ih => rw [enc_cons,List.reverse_append,word_pal,ih,List.reverse_cons,enc_append,enc_cons]; simp [enc]

theorem parse_prefix (u v : List Letter) (z : List Bool)
    (h : enc u++z=enc v) : ∃ w, v=u++w ∧ z=enc w := by
  induction u generalizing v with
  | nil => exact ⟨v,rfl,h⟩
  | cons a u ih =>
    cases v with
    | nil =>
      have e : word a++(enc u++z)=[] := by simpa [enc,List.append_assoc] using h
      exact (word_ne_nil a (List.append_eq_nil_iff.mp e).1).elim
    | cons b v =>
      simp only [enc_cons,List.append_assoc] at h
      have ab : a=b := by
        rcases List.append_eq_append_iff.mp h with ⟨w,e,_⟩ | ⟨w,e,_⟩
        · exact word_prefix a b ⟨w,e.symm⟩
        · exact (word_prefix b a ⟨w,e.symm⟩).symm
      subst b
      obtain ⟨w,rfl,e⟩ := ih v (List.append_cancel_left h)
      exact ⟨w,rfl,e⟩

theorem enc_injective : Function.Injective enc := by
  intro u v h
  obtain ⟨w,rfl,e⟩ := parse_prefix u v [] (by simpa using h)
  rw [(enc_nil_iff w).mp e.symm]
  simp

def channel (s : List Bool) : Prop :=
  s=[] ∨ ∃ a t, t≠[] ∧ word a=t++s

theorem no_code_prefix (s : List Bool) (hs : channel s) (a : Letter) (z : List Bool) :
    s.reverse≠word a++z := by
  intro h
  rcases hs with rfl | ⟨b,t,ht,e⟩
  · have eq : word a++z=[] := h.symm
    exact word_ne_nil a (List.append_eq_nil_iff.mp eq).1
  · have E : word b=(word a++z)++t.reverse := by
      have k := congrArg List.reverse e
      simpa [word_pal,List.reverse_append,h] using k
    have ba := word_prefix a b ⟨z++t.reverse,by simpa [List.append_assoc] using E.symm⟩
    subst b
    have T := List.append_cancel_left (show word a++[]=word a++(z++t.reverse) by
      simpa only [List.append_nil,List.append_assoc] using E)
    exact ht (by simpa using (List.append_eq_nil_iff.mp T.symm).2)

theorem channel_concatenation_injective (s t : List Bool) (u v : List Letter)
    (hs : channel s) (ht : channel t)
    (h : s++enc u=t++enc v) : s=t ∧ u=v := by
  have E : enc u.reverse++s.reverse=enc v.reverse++t.reverse := by
    simpa [List.reverse_append,enc_reverse] using congrArg List.reverse h
  rcases List.append_eq_append_iff.mp E with ⟨z,e,r⟩ | ⟨z,e,r⟩
  · obtain ⟨w,hv,rfl⟩ := parse_prefix u.reverse v.reverse z e.symm
    cases w with
    | nil =>
      have h := congrArg List.reverse r
      have h' := congrArg List.reverse hv
      exact ⟨by simpa [enc] using h,by simpa using h'.symm⟩
    | cons a w =>
      exact (no_code_prefix s hs a (enc w++t.reverse)
        (by simpa [List.append_assoc] using r)).elim
  · obtain ⟨w,hu,rfl⟩ := parse_prefix v.reverse u.reverse z e.symm
    cases w with
    | nil =>
      have h := congrArg List.reverse r
      have h' := congrArg List.reverse hu
      exact ⟨by simpa [enc] using h.symm,by simpa using h'⟩
    | cons a w =>
      exact (no_code_prefix t ht a (enc w++s.reverse)
        (by simpa [List.append_assoc] using r)).elim

end ShortSelectorCode
#print axioms ShortSelectorCode.channel_concatenation_injective
