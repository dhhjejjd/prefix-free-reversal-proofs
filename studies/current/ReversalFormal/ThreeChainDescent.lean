import ReversalFormal.ThreeChainWait

namespace ReversalFormal.GeneralGates
open ReversalFormal
open ReversalFormal.CoprimeThree (turn)
open ReversalFormal.TopBand (bitCount)

theorem three_drop_pair {l : ℕ} (hl : 0<l) (h3 : ¬3∣l+1) (h : L l) (j : S 2)
    (T : Mask (Pos l 2 m)) (Tc : CoreOnly T)
    (others : ∀ x : L l, x≠turn h 1 → T (.long x)=false)
    (a : T (.short j)=true) (b : T (.short (turn j 1))=true) :
    ∃ X, BackStep (standardSpec l 2 hl) T X ∧ CoreOnly X ∧
      LongSingle X (turn h 1) ∧ totalWeight X+1=totalWeight T := by
  let P := standardSpec l 2 hl
  have q1 := three_q l h3
  have hd : 3*q l 2≤3 := by rw [q1]
  have tie : T (.short j)=T (.short (turn j (q l 2))) := by rw [q1,a,b]
  have hne := boundary_points_ne hl h
  have H := others h hne.symm
  obtain ⟨k,K,lh,sj⟩ := three_phase_any h3 h j
  have K' := Nat.le_of_lt K
  let X := repair P k h j T
  refine ⟨X,repair_actual P hd k h j T K' lh sj Tc H tie,
    repair_coreOnly P k h j T K' lh sj,?_,?_⟩
  · intro x
    have L := standard_repair_long_bit hl hd K' h j lh sj T x
    change X (.long x)=_ at L
    rw [L,a]
    by_cases E : x=turn h 1
    · subst x
      simp [hne]
    · rw [others x E]
      by_cases Hx : x=h <;> simp [E,Hx,hne.symm,oneAt]
  · have W := repair_weight P hd k h j T K' lh sj Tc H tie
    rwa [a,show bitCount true=1 from rfl] at W

private theorem adjacent_zero_three (B : S 2→Bool)
    (no : ∀ j, ¬(B j=true ∧ B (turn j 1)=true)) :
    ∃ j, B j=false ∧ B (turn j 1)=false := by
  have F : ∀ B : S 2→Bool,
      (∀ j, ¬(B j=true ∧ B (turn j 1)=true)) → ∃ j, B j=false ∧ B (turn j 1)=false := by decide
  exact F B no

theorem three_switch_ready {l : ℕ} (hl : 0<l) (h3 : ¬3∣l+1) (u : L l) (j : S 2)
    (T : Mask (Pos l 2 m)) (Tc : CoreOnly T) (L1 : LongSingle T u)
    (a : T (.short j)=false) (b : T (.short (turn j 1))=false) (R : ThreeReady T j) :
    ∃ X, BackStep (standardSpec l 2 hl) T X ∧ CoreOnly X ∧ LongZero X ∧
      X (.short j)=true ∧ X (.short (turn j 2))=true ∧ totalWeight X=totalWeight T := by
  let P := standardSpec l 2 hl
  obtain ⟨h,H⟩ := long_prev u
  have hne : h≠u := fun E => boundary_points_ne hl h (H.trans E.symm)
  have Hz : T (.long h)=false := (L1 _).trans (decide_eq_false hne)
  have Hy : T (.long (turn h 1))=true := by rw [H,L1]; simp
  have q1 := three_q l h3
  have hd : 3*q l 2≤3 := by rw [q1]
  have tie : T (.short j)=T (.short (turn j (q l 2))) := by rw [q1,a,b]
  obtain ⟨k,K,lh,sj⟩ := three_phase_any h3 h j
  have K' := Nat.le_of_lt K
  let X := repair P k h j T
  refine ⟨X,repair_actual P hd k h j T K' lh sj Tc Hz tie,
    repair_coreOnly P k h j T K' lh sj,?_,?_,?_,?_⟩
  · intro x
    have L := standard_repair_long_bit hl hd K' h j lh sj T x
    change X (.long x)=_ at L
    rw [L,a,H]
    by_cases E : x=u
    · subst x; simp [hne.symm]
    · simp [E,L1 x]
  · exact (three_repair_short_head hl h3 K' h j lh sj T).trans Hy
  · by_cases E : m=0
    · subst m
      exact (three_repair_nochain hl h3 K' h j lh sj T).trans (R.1 rfl)
    · obtain ⟨i,last,U⟩ := R.2 (Nat.pos_of_ne_zero E)
      exact (three_repair_tail hl h3 K' h j lh sj T i last).trans U
  · have W := repair_weight P hd k h j T K' lh sj Tc Hz tie
    rwa [a,show bitCount false=0 from rfl,Nat.add_zero] at W

/-- With a single long one and some outside one, three-cycle gates can
reduce total weight once, ending again with exactly one long one. -/
theorem three_single_long_reduce {l : ℕ} (large : 2<l+1) (hl : 0<l) (h3 : ¬3∣l+1)
    (u : L l) (T : Mask (Pos l 2 m)) (Tc : CoreOnly T)
    (L1 : LongSingle T u) (B : 1<totalWeight T) :
    ∃ X, BackStep (standardSpec l 2 hl) T X ∧ CoreOnly X ∧
      (∃ v, LongSingle X v) ∧ totalWeight X+1=totalWeight T := by
  let P := standardSpec l 2 hl
  by_cases pair : ∃ j : S 2, T (.short j)=true ∧ T (.short (turn j 1))=true
  · obtain ⟨j,a,b⟩ := pair
    obtain ⟨h,H⟩ := long_prev u
    have others (x : L l) (N : x≠turn h 1) : T (.long x)=false := by
      rw [H] at N
      exact (L1 x).trans (decide_eq_false N)
    obtain ⟨X,TX,Xc,Xl,w⟩ := three_drop_pair hl h3 h j T Tc others a b
    exact ⟨X,TX,Xc,⟨_,Xl⟩,w⟩
  · have no (j : S 2) : ¬(T (.short j)=true ∧ T (.short (turn j 1))=true) :=
      fun E => pair ⟨j,E⟩
    obtain ⟨j,z0,z1⟩ := adjacent_zero_three (fun j => T (.short j)) no
    obtain ⟨V,TV,Vc,Vl,Va,Vb,wV,ready⟩ := three_wait_ready large hl h3 u j T Tc L1 z0 z1 B
    obtain ⟨W,VW,Wc,W0,a,b,wW⟩ := three_switch_ready hl h3 u j V Vc Vl Va Vb ready
    have next : W (.short (turn (turn j 2) 1))=true := by rw [(short_three_ne j).2.2.2,a]
    obtain ⟨X,WX,Xc,Xl,wX⟩ := three_drop_pair hl h3 0 (turn j 2) W Wc (fun x _ => W0 x) b next
    exact ⟨X,(TV.trans P VW).trans P WX,Xc,⟨_,Xl⟩,wX.trans (wW.trans wV)⟩

theorem three_chain_remaining {l : ℕ} (large : 2<l+1) (hl : 0<l) (h3 : ¬3∣l+1) (m : ℕ) :
    RemainingPure (standardSpec l 2 hl) m := by
  let P := standardSpec l 2 hl
  intro T Tc Z high no
  have q1 := three_q l h3
  have hd : 3*q l 2≤3 := by rw [q1]
  have no' (j : S 2) : ¬(T (.short j)=true ∧ T (.short (turn j 1))=true) := by
    simpa [q1] using no j
  obtain ⟨j,a,b⟩ := adjacent_zero_three (fun j => T (.short j)) no'
  let h : L l := 0
  obtain ⟨k,K,lh,sj⟩ := three_phase_any h3 h j
  have K' := Nat.le_of_lt K
  have tie : T (.short j)=T (.short (turn j (q l 2))) := by rw [q1,a,b]
  let Y := repair P k h j T
  let V := light Y h
  have step := repair_actual_light P hd k h j T K' lh sj Tc (Z h) tie
  have Vc : CoreOnly V := light_core Y h (repair_coreOnly P k h j T K' lh sj)
  have L1 : LongSingle V h := by
    intro x
    by_cases E : x=h
    · rw [E]; exact (light_true Y h).trans (by simp)
    have J := standard_repair_long_bit hl hd K' h j lh sj T x
    change Y (.long x)=_ at J
    have J0 : Y (.long x)=false := by
      rw [J,if_neg E,a,Z]
      split <;> rfl
    exact (light_off Y h (.long x) (fun R => E (Pos.long.inj R))).trans (J0.trans (decide_eq_false E).symm)
  have wy := repair_weight P hd k h j T K' lh sj Tc (Z h) tie
  rw [a,show bitCount false=0 from rfl,Nat.add_zero] at wy
  have wv : totalWeight V=totalWeight T+1 :=
    (light_weight Y h (repair_long_h_zero P k h j T K' lh sj)).trans (congrArg (·+1) wy)
  obtain ⟨W,VW,Wc,⟨u,Lw⟩,wW⟩ := three_single_long_reduce large hl h3 h V Vc L1 (by omega)
  obtain ⟨X,WX,Xc,⟨v,Lx⟩,wX⟩ := three_single_long_reduce large hl h3 u W Wc Lw (by omega)
  exact Or.inr ⟨X,Xc,longSingle_hole hl X v Lx,(step.trans P VW).trans P WX,
    generalRank_weight_lt (by omega)⟩

theorem three_chain_complete {l : ℕ} (large : 2<l+1) (hl : 0<l) (h3 : ¬3∣l+1) (m : ℕ) :
    ReachComplete (standardSpec l 2 hl) m := by
  have q1 := three_q l h3
  exact reach_complete_from_remaining_pure hl m (by rw [q1]) (by rw [q1]; decide)
    (three_chain_remaining large hl h3 m)

end ReversalFormal.GeneralGates
