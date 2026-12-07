import ReversalFormal.RareStepIntervals

namespace ReversalFormal.ShortestCircular
open ReversalFormal.ExitObstructions ReversalFormal.TopBand

theorem grouped_weight {m : Nat} (s t : ZMod m) (u v : Nat) :
    weight (stepPair s t) (grouped u v) = u • s + v • t := by
  simp [grouped,weight,List.map_replicate,stepPair]

theorem count_length (w : List Bool) : w.count false + w.count true = w.length := by
  induction w with
  | nil => rfl
  | cons x w ih => cases x <;> simp <;> omega

theorem shortest_grouped_counts {m : Nat} (s t : ZMod m) (w : List Bool)
    (h : Shortest (stepPair s t) w) :
    Shortest (stepPair s t) (grouped (w.count false) (w.count true)) := by
  apply shortest_perm _ h
  apply List.perm_iff_count.2
  intro a
  cases a <;> simp [grouped,List.count_append,List.count_replicate]

theorem rare_relation {m : Nat} (s t : ZMod m) (w : List Bool)
    (h : Shortest (stepPair s t) w) (hv : w.count true=1) :
    t = -(w.count false • s) := by
  have e := (shortest_grouped_counts s t w h).returns
  rw [grouped_weight,hv,one_nsmul] at e
  exact eq_neg_of_add_eq_zero_right e

private theorem negative_word_returns {m a u v j : Nat} (e : a*v=m*j+u) :
    weight (stepPair (1 : ZMod m) (-(a : ZMod m))) (grouped u v)=0 := by
  rw [grouped_weight,nsmul_eq_mul,nsmul_eq_mul,mul_one,mul_neg,←Nat.cast_mul,
    Nat.mul_comm v a,e,Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,zero_add,add_neg_cancel]

theorem shortest_to_minimum_negative {m a : Nat} (w : List Bool)
    (h : Shortest (stepPair (1 : ZMod m) (-(a : ZMod m))) w)
    (hlen : w.length=a+1) : MinimalNegative m a := by
  intro u v j hpos e
  have n : grouped u v ≠ [] := List.ne_nil_of_length_pos (by rw [grouped_len]; exact hpos)
  have H := h.minimal (grouped u v) n (negative_word_returns e)
  rwa [hlen,grouped_len] at H

private theorem scales_small_one {m a b : Nat} (eq : m=b*a+1) :
    Scales (1 : ZMod m) (-(a : ZMod m)) 1 (b : ZMod m) := by
  have e : (b : ZMod m)*(a : ZMod m)+1 = 0 := by
    rw [←Nat.cast_mul,←Nat.cast_one,←Nat.cast_add,←eq,ZMod.natCast_self]
  have inv : (b : ZMod m)*(-(a : ZMod m))=1 := by
    rw [mul_neg,neg_eq_iff_add_eq_zero]
    exact e
  exact ⟨-(a : ZMod m),b,inv,Or.inr ⟨by simp,(mul_comm _ _).trans inv |>.symm⟩⟩

private theorem scales_small_two_three {m a : Nat} (eq : m=3*a+2) :
    Scales (1 : ZMod m) (-(a : ZMod m)) 2 3 := by
  let u : ZMod m := ((a+1 : Nat) : ZMod m)
  have e : (3 : ZMod m)*u=1 := by
    unfold u
    rw [←Nat.cast_ofNat,←Nat.cast_mul,show 3*(a+1)=m+1 by omega,
      Nat.cast_add,ZMod.natCast_self,zero_add,Nat.cast_one]
  have z : (a : ZMod m)+u*2=0 := by
    calc
      _ = ((a+(a+1)*2 : Nat) : ZMod m) := by simp [u,Nat.cast_add,Nat.cast_mul]
      _ = 0 := by rw [show a+(a+1)*2=m by omega,ZMod.natCast_self]
  have et : -(a : ZMod m)=u*2 := (eq_neg_of_add_eq_zero_right z).symm
  exact ⟨u,3,e,Or.inr ⟨et,((mul_comm u 3).trans e).symm⟩⟩

/-- In the short-circumference regime, a once-used step needs no
switch-count bound: the minimal return resolves the normalized pair into
an already proved mixed case or one of four elementary gap encodings. -/
theorem rare_small_reduction {m a : Nat} [NeZero m] (hm : 17≤m)
    (ha : a+2≤m) (hs : m<4*a+2)
    (w : List Bool) (h : Shortest (stepPair (1 : ZMod m) (-(a : ZMod m))) w)
    (hlen : w.length=a+1) (hne : (1 : ZMod m)≠-(a : ZMod m)) :
    m+12 ≤ Nat.card (CircularCuts (1 : ZMod m) (-(a : ZMod m))) ∨
      (∃ b : Nat, 2≤b ∧ b≤4 ∧ m%b=1 ∧ Scales (1 : ZMod m) (-(a : ZMod m)) 1 (b : ZMod m)) ∨
      (m%3=2 ∧ Scales (1 : ZMod m) (-(a : ZMod m)) 2 3) := by
  obtain ⟨b,c,eq,H⟩ := mixed_normal_form m a hm ha hs (shortest_to_minimum_negative w h hlen)
  have cm (hb : b=2 ∨ b=3) (he : c=b) :
      m+12 ≤ Nat.card (CircularCuts (1 : ZMod m) (-(a : ZMod m))) := by
    have e : m=b*a+b := by rwa [he] at eq
    obtain ⟨u,v,hu,hv,hlen',he'⟩ := mixed_equal_remainder m a b hm hb e
    let V := grouped u v
    have SV : Shortest (stepPair (1 : ZMod m) (-(a : ZMod m))) V := by
      refine ⟨List.ne_nil_of_length_pos (by simp [V]; omega),negative_word_returns (j:=1) (by simpa using he'),?_⟩
      intro x hx hr
      rw [grouped_len,hlen',←hlen]
      exact h.minimal x hx hr
    exact no_exceptions_two_mixed hm _ _ hne V SV
      (by simpa [V,grouped,List.count_replicate] using hu) (by simpa [V,grouped,List.count_replicate] using hv)
  rcases H with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl|rfl⟩|⟨rfl,rfl⟩
  · exact Or.inr (Or.inl ⟨2,by decide,by decide,by omega,scales_small_one eq⟩)
  · exact Or.inl (cm (Or.inl rfl) rfl)
  · exact Or.inr (Or.inl ⟨3,by decide,by decide,by omega,scales_small_one eq⟩)
  · exact Or.inr (Or.inr ⟨by omega,scales_small_two_three eq⟩)
  · exact Or.inl (cm (Or.inr rfl) rfl)
  · exact Or.inr (Or.inl ⟨4,by decide,by decide,by omega,scales_small_one eq⟩)


/-- A once-used second step on a unit-normalized cycle either already
has enough cuts, or is one of the four elementary gap cases. -/
theorem normalized_rare_structure {m : Nat} [NeZero m] (hm : 17≤m)
    (t : ZMod m) (hne : (1 : ZMod m)≠t) (w : List Bool)
    (h : Shortest (stepPair 1 t) w) (hu : 0<w.count false) (hv : w.count true=1) :
    m+12 ≤ Nat.card (CircularCuts (1 : ZMod m) t) ∨
      (∃ b : Nat, 2≤b ∧ b≤4 ∧ m%b=1 ∧ Scales (1 : ZMod m) t 1 (b : ZMod m)) ∨
      (m%3=2 ∧ Scales (1 : ZMod m) t 2 3) := by
  let a := w.count false
  have ht : t=-(a : ZMod m) := by
    have E := rare_relation 1 t w h hv
    rw [nsmul_eq_mul,mul_one] at E
    exact E
  have hlen : w.length=a+1 := by
    have E := count_length w
    rw [hv] at E
    exact E.symm
  have hret : weight (stepPair (1 : ZMod m) t) (grouped m 0)=0 := by simp [grouped_weight]
  have hpos : grouped m 0 ≠ [] :=
    List.ne_nil_of_length_pos (by rw [grouped_len]; omega)
  have B := h.minimal (grouped m 0) hpos hret
  rw [hlen,grouped_len,Nat.add_zero] at B
  have ha : a+2≤m := by
    by_contra! n
    have eq : a+1=m := by omega
    have J : (a : ZMod m)+1=0 := by
      rw [←Nat.cast_one,←Nat.cast_add,eq,ZMod.natCast_self]
    have r : (1 : ZMod m)=-(a : ZMod m) := eq_neg_of_add_eq_zero_right J
    exact hne (r.trans ht.symm)
  subst t
  by_cases hb : 4*a+2≤m
  · exact Or.inl (rare_normalized_large_top a hu hm hb)
  · exact rare_small_reduction hm ha (by omega) w h hlen hne

end ReversalFormal.ShortestCircular
