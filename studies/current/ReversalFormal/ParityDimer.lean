import ReversalFormal.ParitySmall

namespace ReversalFormal.GeneralGates
open ReversalFormal.CoprimeThree (turn turn_add turn_period turn_inj)
open ReversalFormal.TopBand (bitCount)

private theorem atS_val (n : Nat) (N : n<d+1) : (atS d n).val=n := by
  simp [atS,turn,Nat.mod_eq_of_lt N]

private theorem zero_long_swap (T : Mask (Pos l d m)) (h : L l) (j : S d) (b : Bool)
    (emp : ∀ x, T (.long x)=false) (hl : 0<l) (x : L l) :
    swapInverse T h j false b (.long x)=(if x=h then T (.short j) else false) := by
  by_cases X : x=h
  · subst x
    simp [swapInverse,boundary_points_ne hl h]
  · have N : turn x 1≠turn h 1 := fun E => X (turn_inj _ E)
    by_cases E : turn x 1=h <;> simp [swapInverse,E,N,X,emp]

private theorem clear_long_swap (T : Mask (Pos l d m)) (h : L l) (j : S d)
    (emp : ∀ x, T (.long x)=decide (x=turn h 1)) (t : T (.short j)=false) (x : L l) :
    swapInverse T h j false false (.long x)=false := by
  by_cases H : turn x 1=h
  · simp [swapInverse,H]
  by_cases E : turn x 1=turn h 1
  · simp [swapInverse,H,E,t]
  · simp [swapInverse,H,E,emp]

private theorem zero_chain_swap (T : Mask (Pos l d m)) (h : L l) (j : S d)
    (emp : ∀ x, T (.chain x)=false) (s : T (.short (turn j 1))=false) (x : Fin m) :
    swapInverse T h j false true (.chain x)=false := by
  by_cases E : x.val=0 <;> simp [swapInverse,E,s,emp]

theorem parity_five_step_dimer_descent (P : Spec l d) (odd : OddPivotImage P)
    (pivot1 : P.pivot=turn 0 1) (q2 : q l d=2) (m0 : 0<m)
    (T : Mask (Pos l d m)) (C : CoreOnly T) (s : ℕ) (s5 : 5≤s) (ds : s+3<d+1)
    (el : ∀ x : L l, T (.long x)=false) (ec : ∀ x : Fin m, T (.chain x)=false)
    (left : T (.short (atS d 0))=true ∧ T (.short (atS d 1))=true)
    (right : T (.short (atS d s))=true ∧ T (.short (atS d (s+1)))=true)
    (gap : ∀ n, (2≤n ∧ n<s) ∨ (s+2≤n ∧ n≤s+3) → T (.short (atS d n))=false) :
    ∃ X₁ X₂ X₃ X₄ X₅ : Mask (Pos l d m),
      CappedBackStep P T X₁ ∧ CappedBackStep P X₁ X₂ ∧ CappedBackStep P X₂ X₃ ∧
      CappedBackStep P X₃ X₄ ∧ CappedBackStep P X₄ X₅ ∧
      canonicalPotential X₁=canonicalPotential T+1 ∧
      canonicalPotential X₂=canonicalPotential T+1 ∧
      canonicalPotential X₃=canonicalPotential T ∧
      canonicalPotential X₄=canonicalPotential T ∧
      canonicalPotential X₅+1=canonicalPotential T ∧ CoreOnly X₅ ∧ HasLocalPhase X₅ := by
  have hl : 0<l := by
    have E := Nat.gcd_dvd_left (l+1) (d+1)
    rw [←q,q2] at E
    by_contra! N
    have F : l=0 := by omega
    subst l
    simp at E
  have evenL : (l+1)%2=0 := by
    have E := Nat.gcd_dvd_left (l+1) (d+1)
    rw [←q,q2] at E
    exact Nat.mod_eq_zero_of_dvd E
  have hd : 3*q l d≤d+1 := by omega
  let c (n : Nat) : L l := ⟨n%2,by omega⟩
  let p (x : L l) : L l := turn x l
  have post (x : L l) : turn (p x) 1=x := by simp [p,turn_add,turn_period]
  have before_ne (x : L l) : p x≠x := fun E =>
    boundary_points_ne hl x (by simpa [E] using post x)
  have congrA (i j : Nat) (J : j<d+1) (E : i%2=j%2) :
      (c i).val≡(atS d j).val [MOD q l d] := by
    rw [q2,atS_val _ J]
    change (i%2)%2=j%2
    rw [Nat.mod_mod,E]
  have pred_phase (z : L l) (i j : Nat) (J : j<d+1) (I : z.val%2=i%2)
      (E : (i+1)%2=j%2) : (p z).val≡(atS d j).val [MOD q l d] := by
    rw [q2,atS_val _ J]
    change (p z).val%2=j%2
    have M := mod_turn (p z) 1 (Nat.dvd_of_mod_eq_zero evenL)
    rw [post,I] at M
    omega
  have ss (u v : Nat) : turn (atS d u) v=atS d (u+v) := turn_add _ _ _
  let r := s%2
  have rBound : r≤1 := by dsimp [r]; omega
  let j₁ := s-3
  let j₂ := s-1
  let j₃ := r+2
  let j₄ := r
  let j₅ := r+5
  have j1 : j₁+2=s-1 := by dsimp [j₁]; omega
  have j2 : j₂+2=s+1 := by dsimp [j₂]; omega
  have j2m : j₂+1=s := by dsimp [j₂]; omega
  have j3 : j₃=j₄+2 := rfl
  have j2h : j₂+2<d+1 := by omega
  have j1h : j₁+2<d+1 := by omega
  have j3h : j₃+2<d+1 := by dsimp [j₃]; omega
  have j4h : j₄+2<d+1 := by dsimp [j₄]; omega
  have j5h : j₅+2<d+1 := by dsimp [j₅]; omega
  let h₂ := c j₂
  let h₄ := c j₄
  let X₁ := swapInverse T (c j₁) (atS d j₁) false true
  have Tj1 : T (.short (atS d j₁))=false := gap _ (Or.inl (by dsimp [j₁]; omega))
  have Tj1m : T (.short (atS d (j₁+1)))=false := gap _ (Or.inl (by dsimp [j₁]; omega))
  have Tj1p : T (.short (atS d (j₁+2)))=false := gap _ (Or.inl (by dsimp [j₁]; omega))
  have X1row (n : Nat) (N : n<d+1) :
      X₁ (.short (atS d n))=if n=j₂ then true else T (.short (atS d n)) := by
    dsimp only [X₁]
    rw [short_swap_at T _ _ _ j1h N]
    by_cases A : n=j₁
    · subst n
      simp [if_pos rfl,show j₁≠j₂ by dsimp [j₁,j₂]; omega,el,Tj1]
    by_cases B : n=j₂
    · subst n
      simp [A,j1,j₂]
    by_cases D : n=j₁+1
    · subst n
      have NE : j₁+1≠j₂ := by dsimp [j₁,j₂]; omega
      simp [A,NE,show j₁+1≠j₁+2 by omega,m0,ec,Tj1m]
    · simp [A,B,D,j1,j₂] at *
  have X1long (x : L l) : X₁ (.long x)=false := by
    rw [show X₁=swapInverse T (c j₁) (atS d j₁) false true from rfl,zero_long_swap _ _ _ _ el hl,Tj1]
    simp
  have X1chain (x : Fin m) : X₁ (.chain x)=false := by
    apply zero_chain_swap T _ _ ec
    rwa [ss]
  have X1j2 : X₁ (.short (atS d j₂))=true := by rw [X1row _ (by omega),if_pos rfl]
  have X1j2p : X₁ (.short (atS d (j₂+2)))=true := by
    rw [X1row _ j2h,if_neg (by omega),j2]
    exact right.2
  obtain ⟨X₂,z₂,S₂,C₂,w2,Z₂,X2L,X2r,_⟩ := realize_capture_eleven P odd pivot1 q2 hd X₁
    (swapInverse_core ..) h₂ (atS d j₂) (congrA _ _ (by omega) rfl) X1long X1j2 (by rwa [ss])
  have zp₂ : z₂.val%2=j₂%2 := by rwa [atS_val _ (by omega)] at Z₂
  let h₃ := p z₂
  let X₃ := swapInverse X₂ h₃ (atS d j₃) false false
  have X2row (n : Nat) (N : n<d+1) :
      X₂ (.short (atS d n))=if j₂≤n ∧ n≤j₂+2 then false else T (.short (atS d n)) := by
    change row X₂ (atS d n)=_
    rw [X2r]
    change (swapInverse X₁ h₂ (atS d j₂) false false) (.short (atS d n))=_
    rw [short_swap_at X₁ _ _ _ j2h N,X1row _ N]
    by_cases A : n=j₂
    · subst n
      simp [X1long]
    by_cases B : n=j₂+2
    · subst n
      simp [A]
    by_cases D : n=j₂+1
    · subst n
      simp [A,show j₂+1≠j₂+2 by omega,m0,X1chain]
    · have E : ¬(j₂≤n ∧ n≤j₂+2) := by omega
      simp [A,B,D,E]
  have X2zero (n : Nat) (a : 2≤n) (b : n≤8) : X₂ (.short (atS d n))=false := by
    rw [X2row _ (by omega)]
    split
    · rfl
    · apply gap
      dsimp [j₂] at *
      omega
  have X2one (n : Nat) (b : n≤1) : X₂ (.short (atS d n))=true := by
    rw [X2row _ (by omega),if_neg (by dsimp [j₂]; omega)]
    interval_cases n
    · exact left.1
    · exact left.2
  have X3L (x : L l) : X₃ (.long x)=false := by
    apply clear_long_swap
    · intro z
      rw [X2L,post]
    · exact X2zero _ (by dsimp [j₃]; omega) (by dsimp [j₃]; omega)
  have X3J : X₃ (.short (atS d j₃))=true := by
    dsimp only [X₃]
    rw [short_swap_at _ _ _ _ j3h (by omega),if_pos rfl,X2L,post]
    simp
  have X3K : X₃ (.short (atS d j₄))=true := by
    dsimp only [X₃]
    rw [short_swap_at _ _ _ _ j3h (by omega)]
    have one := X2one j₄ rBound
    have E : j₄<j₃ := by omega
    simp [show j₄≠j₃ by omega,show j₄≠j₃+2 by omega,show j₄≠j₃+1 by omega,one]
  have X3zero (n : Nat) (a : 5≤n) (b : n≤8) : X₃ (.short (atS d n))=false := by
    dsimp only [X₃]
    rw [short_swap_at _ _ _ _ j3h (by omega)]
    have e : j₃≤3 := by dsimp [j₃]; omega
    simp [show n≠j₃ by omega,show n≠j₃+1 by omega,X2zero n (by omega) b]
  obtain ⟨X₄,z₄,S₄,C₄,w4,Z₄,X4L,X4r,_⟩ := realize_capture_eleven P odd pivot1 q2 hd X₃
    (swapInverse_core ..) h₄ (atS d j₄) (congrA _ _ (by omega) rfl) X3L X3K (by rwa [ss,←j3])
  have zp₄ : z₄.val%2=j₄%2 := by rwa [atS_val _ (by omega)] at Z₄
  let h₅ := p z₄
  let X₅ := swapInverse X₄ h₅ (atS d j₅) false false
  have X4eq (n : Nat) (N : n<d+1) (A : n=j₄ ∨ n=j₄+2 ∨ 5≤n ∧ n≤8) :
      X₄ (.short (atS d n))=false := by
    change row X₄ (atS d n)=_
    rw [X4r]
    change (swapInverse X₃ h₄ (atS d j₄) false false) (.short (atS d n))=_
    rw [short_swap_at _ _ _ _ j4h N]
    rcases A with rfl|rfl|⟨a,b⟩
    · simp [X3L]
    · simp
    · have e : j₄≤1 := rBound
      simp [show n≠j₄ by omega,show n≠j₄+1 by omega,show n≠j₄+2 by omega,X3zero n a b]
  have j5b : 5≤j₅ ∧ j₅+2≤8 := by dsimp [j₅]; omega
  have X5L (x : L l) : X₅ (.long x)=false := by
    apply clear_long_swap
    · intro z
      rw [X4L,post]
    · exact X4eq _ (by omega) (Or.inr (Or.inr ⟨j5b.1,by omega⟩))
  have endL (n : Nat) (A : n=j₄ ∨ n=j₄+2) :
      X₅ (.short (atS d n))=false := by
    have e : n≤3 := by rcases A with rfl|rfl <;> dsimp [j₄] <;> omega
    dsimp only [X₅]
    rw [short_swap_at _ _ _ _ j5h (by omega)]
    simp [show n≠j₅ by omega,show n≠j₅+1 by omega,show n≠j₅+2 by omega,
      X4eq n (by omega) (A.imp id Or.inl)]
  have S₁ := realize_zero_rows P pivot1 q2 hd T C (c j₁) (atS d j₁)
    (congrA _ _ (by omega) rfl) (el _) (fun x _ => el x) Tj1 (by rwa [ss]) true
  have S₃ := realize_zero_rows P pivot1 q2 hd X₂ C₂ h₃ (atS d j₃)
    (pred_phase z₂ _ _ (by omega) zp₂ (by dsimp [j₂,j₃,r]; omega))
    (by simp [X2L,h₃,before_ne])
    (fun x H => by simpa [X2L,h₃,post] using H)
    (X2zero _ (by dsimp [j₃]; omega) (by dsimp [j₃]; omega))
    (by rw [ss]; exact X2zero _ (by dsimp [j₃]; omega) (by dsimp [j₃]; omega)) false
  have S₅ := realize_zero_rows P pivot1 q2 hd X₄ C₄ h₅ (atS d j₅)
    (pred_phase z₄ _ _ (by omega) zp₄ (by dsimp [j₄,j₅]; omega))
    (by simp [X4L,h₅,before_ne])
    (fun x H => by simpa [X4L,h₅,post] using H)
    (X4eq _ (by omega) (Or.inr (Or.inr ⟨j5b.1,by omega⟩)))
    (by rw [ss]; exact X4eq _ (by omega) (Or.inr (Or.inr ⟨by omega,j5b.2⟩))) false
  have w1 := S₁.2
  have w3 := S₃.2
  have w5 := S₅.2
  simp [el,bitCount] at w1
  simp [X2L,h₃,post,bitCount] at w3
  simp [X4L,h₅,post,bitCount] at w5
  change canonicalPotential T+1=canonicalPotential X₁ at w1
  change canonicalPotential X₂=canonicalPotential X₃+1 at w3
  change canonicalPotential X₄=canonicalPotential X₅+1 at w5
  refine ⟨X₁,X₂,X₃,X₄,X₅,S₁.1,S₂,S₃.1,S₄,S₅.1,by omega,by omega,
    by omega,by omega,by omega,swapInverse_core ..,?_⟩
  refine ⟨j₄,?_⟩
  unfold bothPhase
  refine ⟨X5L _,?_⟩
  change X₅ (.short (atS d j₄))=X₅ (.short (turn (turn 0 (q l d)) j₄))
  rw [q2,turn_plus_comm]
  rw [turn_add]
  change X₅ (.short (atS d j₄))=X₅ (.short (atS d (j₄+2)))
  rw [endL _ (Or.inl rfl),endL _ (Or.inr rfl)]

theorem parity_dimer_window_descent (P : Spec l d) (odd : OddPivotImage P)
    (pivot1 : P.pivot=turn 0 1) (q2 : q l d=2) (m0 : 0<m) (T : Mask (Pos l d m))
    (C : CoreOnly T) (el : ∀ x : L l, T (.long x)=false)
    (ec : ∀ x : Fin m, T (.chain x)=false) (pattern : HasDimerWindow T) :
    ∃ X, CoreOnly X ∧ HasLocalPhase X ∧ canonicalPotential X+1=canonicalPotential T ∧ BackStep P T X ∧
      ∀ cap, canonicalPotential T+1≤cap → CappedCoreRun P m cap X → CappedCoreRun P m cap T := by
  obtain ⟨k,s,s5,ds,left,right,gap⟩ := pattern
  let U := rotated T k
  have rank : canonicalPotential U=canonicalPotential T := canonical_rotation_conserves T k
  obtain ⟨X₁,X₂,X₃,X₄,X₅,B₁,B₂,B₃,B₄,B₅,w₁,w₂,w₃,w₄,w₅,XC,H⟩ :=
    parity_five_step_dimer_descent P odd pivot1 q2 m0 U C s s5 ds (fun _ => el _)
      (fun _ => ec _) left right gap
  have rot := CappedBackStep.unrotate P T C k
  have all := BackStep.trans P (BackStep.trans P (BackStep.trans P
    (BackStep.trans P (BackStep.trans P rot.1 B₁.1) B₂.1) B₃.1) B₄.1) B₅.1
  refine ⟨X₅,XC,H,w₅.trans rank,all,?_⟩
  intro cap V R
  apply rot.2 cap (by omega)
  apply B₁.2 cap (by omega)
  apply B₂.2 cap (by omega)
  apply B₃.2 cap (by omega)
  apply B₄.2 cap (by omega)
  exact B₅.2 cap (by omega) R


theorem parity_zeroTies_dimer_descent (P : Spec l d) (odd : OddPivotImage P)
    (pivot1 : P.pivot=turn 0 1) (q2 : q l d=2) (hd : 3*q l d≤d+1) (m0 : 0<m)
    (T : Mask (Pos l d m)) (C : CoreOnly T)
    (el : ∀ x : L l, T (.long x)=false)
    (ec : ∀ x : Fin m, T (.chain x)=false)
    (zt : ZeroTies T) (phase : HasLocalPhase T)
    (more : ∀ x y : S d, ∃ z : S d, T (.short z)=true ∧ z≠x ∧ z≠y) :
    ∃ X, CoreOnly X ∧ HasLocalPhase X ∧ canonicalPotential X+1=canonicalPotential T ∧ BackStep P T X ∧
      ∀ cap, canonicalPotential T+1≤cap → CappedCoreRun P m cap X → CappedCoreRun P m cap T :=
  parity_dimer_window_descent P odd pivot1 q2 m0 T C el ec
    (dimer_window_of_zeroTies T q2 hd zt phase more)



end ReversalFormal.GeneralGates
