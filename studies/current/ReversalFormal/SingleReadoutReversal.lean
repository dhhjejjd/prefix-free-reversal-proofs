import ReversalFormal.AlphabetReversal

namespace ReversalFormal.AlphabetReversal

universe u v
variable {R : Type u} {C : Type v}

abbrev ReadoutState (R : Type u) (C : Type v) := R ⊕ (C ⊕ Unit)

def onReader (X : Mask R) : Mask (ReadoutState R C)
  | .inl r => X r
  | .inr _ => false

def onClock (X : Mask C) : Mask (ReadoutState R C)
  | .inr (.inl c) => X c
  | _ => false

def zeroMask : Mask (ReadoutState R C) := fun _ => false

/-- `true` advances both permutation layers; `false` reads the clock
into the reader and sends all other states to the zero sink. -/
def readoutDFA (r₀ : R) (ρ : Equiv.Perm R) (σ : Equiv.Perm C)
    (sample : R → C) (seed : Mask C) : Machine (ReadoutState R C) Bool where
  start := .inl r₀
  step q b := match b, q with
    | true, .inl r => .inl (ρ r)
    | true, .inr (.inl c) => .inr (.inl (σ c))
    | false, .inl r => .inr (.inl (sample r))
    | _, _ => .inr (.inr ())
  final := onClock seed

abbrev ticks (k : Nat) := List.replicate k true

def clockPhase (σ : Equiv.Perm C) (seed : Mask C) (k : Nat) : Mask C :=
  fun c => seed ((σ ^ k) c)

def readerPhase (ρ : Equiv.Perm R) (σ : Equiv.Perm C)
    (sample : R → C) (seed : Mask C) (i j : Nat) : Mask R :=
  fun r => clockPhase σ seed j (sample ((ρ ^ i) r))

theorem readout_ticks_reader (r₀ : R) (ρ : Equiv.Perm R) (σ : Equiv.Perm C)
    (sample : R → C) (seed : Mask C) (r : R) (k : Nat) :
    run (readoutDFA r₀ ρ σ sample seed) (.inl r) (ticks k) = .inl ((ρ ^ k) r) := by
  induction k generalizing r with
  | zero => simp [ticks,run]
  | succ k ih =>
    simp only [ticks,List.replicate_succ]
    change run (readoutDFA r₀ ρ σ sample seed) (.inl (ρ r)) (ticks k) = _
    rw [ih,pow_succ,Equiv.Perm.mul_apply]

theorem readout_ticks_clock (r₀ : R) (ρ : Equiv.Perm R) (σ : Equiv.Perm C)
    (sample : R → C) (seed : Mask C) (c : C) (k : Nat) :
    run (readoutDFA r₀ ρ σ sample seed) (.inr (.inl c)) (ticks k) = .inr (.inl ((σ ^ k) c)) := by
  induction k generalizing c with
  | zero => simp [ticks,run]
  | succ k ih =>
    simp only [ticks,List.replicate_succ]
    change run (readoutDFA r₀ ρ σ sample seed) (.inr (.inl (σ c))) (ticks k) = _
    rw [ih,pow_succ,Equiv.Perm.mul_apply]

theorem readout_sink (r₀ : R) (ρ : Equiv.Perm R) (σ : Equiv.Perm C)
    (sample : R → C) (seed : Mask C) (w : List Bool) :
    run (readoutDFA r₀ ρ σ sample seed) (.inr (.inr ())) w = .inr (.inr ()) := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> exact ih

theorem readout_accessible (r₀ : R) (ρ : Equiv.Perm R) (σ : Equiv.Perm C)
    (sample : R → C) (seed : Mask C)
    (Rall : ∀ r, ∃ k : Nat, (ρ^k) r₀=r)
    (Call : ∀ c, ∃ (r : R) (k : Nat), (σ^k) (sample r)=c) :
    Accessible (readoutDFA r₀ ρ σ sample seed) := by
  intro q
  rcases q with r|(c|⟨⟩)
  · obtain ⟨k,K⟩ := Rall r
    exact ⟨ticks k,(readout_ticks_reader r₀ ρ σ sample seed r₀ k).trans (congrArg Sum.inl K)⟩
  · obtain ⟨r,k,K⟩ := Call c
    obtain ⟨i,I⟩ := Rall r
    refine ⟨ticks i ++ false :: ticks k,?_⟩
    change run (readoutDFA r₀ ρ σ sample seed) (.inl r₀) _ = _
    rw [run_append,readout_ticks_reader,I]
    change run (readoutDFA r₀ ρ σ sample seed) (.inr (.inl (sample r))) (ticks k) = _
    rw [readout_ticks_clock,K]
  · exact ⟨[false,false],rfl⟩

theorem readout_ticks_mask (r₀ : R) (ρ : Equiv.Perm R) (σ : Equiv.Perm C)
    (sample : R → C) (seed : Mask C) (j : Nat) :
    let D := readoutDFA r₀ ρ σ sample seed
    applyWord D (ticks j) D.final = onClock (clockPhase σ seed j) := by
  funext q
  let D := readoutDFA r₀ ρ σ sample seed
  change D.final (run D q (ticks j))=_
  rcases q with r|(c|⟨⟩)
  · rw [show run D (.inl r) (ticks j)=_ from readout_ticks_reader r₀ ρ σ sample seed r j]
    rfl
  · rw [show run D (.inr (.inl c)) (ticks j)=_ from readout_ticks_clock r₀ ρ σ sample seed c j]
    rfl
  · rw [show run D (.inr (.inr ())) (ticks j)=_ from readout_sink r₀ ρ σ sample seed _]
    rfl

/-- Normal form in original word order. The reverse word has its sole
readout following the clock prefix. -/
theorem readout_one_mask (r₀ : R) (ρ : Equiv.Perm R) (σ : Equiv.Perm C)
    (sample : R → C) (seed : Mask C) (i j : Nat) :
    let D := readoutDFA r₀ ρ σ sample seed
    applyWord D (ticks i ++ false :: ticks j) D.final =
      onReader (readerPhase ρ σ sample seed i j) := by
  apply funext
  intro q
  let D := readoutDFA r₀ ρ σ sample seed
  change D.final (run D q (ticks i ++ false :: ticks j)) = _
  rw [run_append]
  rcases q with r|(c|⟨⟩)
  · rw [show run D (.inl r) (ticks i) = _ from readout_ticks_reader r₀ ρ σ sample seed r i]
    change D.final (run D (.inr (.inl (sample ((ρ^i) r)))) (ticks j)) = _
    rw [show run D (.inr (.inl (sample ((ρ^i) r)))) (ticks j)=_ from
      readout_ticks_clock r₀ ρ σ sample seed _ j]
    rfl
  · rw [show run D (.inr (.inl c)) (ticks i)=_ from readout_ticks_clock r₀ ρ σ sample seed c i]
    change D.final (run D (.inr (.inr ())) (ticks j)) = _
    rw [show run D (.inr (.inr ())) (ticks j)=_ from readout_sink r₀ ρ σ sample seed _]
    rfl
  · rw [show run D (.inr (.inr ())) (ticks i)=_ from readout_sink r₀ ρ σ sample seed _,
      show run D (.inr (.inr ())) (false :: ticks j)=_ from readout_sink r₀ ρ σ sample seed _]
    rfl

theorem readout_two_zero (r₀ : R) (ρ : Equiv.Perm R) (σ : Equiv.Perm C)
    (sample : R → C) (seed : Mask C) (i j : Nat) (w : List Bool) :
    let D := readoutDFA r₀ ρ σ sample seed
    applyWord D (ticks i ++ false :: (ticks j ++ false :: w)) D.final = zeroMask := by
  let D := readoutDFA r₀ ρ σ sample seed
  funext q
  change D.final (run D q (ticks i ++ false :: (ticks j ++ false :: w))) = _
  rw [run_append]
  rcases q with r|(c|⟨⟩)
  · rw [show run D (.inl r) (ticks i)=_ from readout_ticks_reader r₀ ρ σ sample seed r i]
    change D.final (run D (.inr (.inl (sample ((ρ ^ i) r)))) (ticks j ++ false :: w)) = _
    rw [run_append,show run D (.inr (.inl (sample ((ρ ^ i) r)))) (ticks j)=_ from
      readout_ticks_clock r₀ ρ σ sample seed _ j]
    change D.final (run D (.inr (.inr ())) w) = _
    rw [show run D (.inr (.inr ())) w=_ from readout_sink r₀ ρ σ sample seed _]
    rfl
  · rw [show run D (.inr (.inl c)) (ticks i)=_ from readout_ticks_clock r₀ ρ σ sample seed c i]
    change D.final (run D (.inr (.inr ())) (ticks j ++ false :: w)) = _
    rw [show run D (.inr (.inr ())) (ticks j ++ false :: w)=_ from readout_sink r₀ ρ σ sample seed _]
    rfl
  · rw [show run D (.inr (.inr ())) (ticks i)=_ from readout_sink r₀ ρ σ sample seed _,
      show run D (.inr (.inr ())) (false :: (ticks j ++ false :: w))=_ from
      readout_sink r₀ ρ σ sample seed _]
    rfl

private theorem split_first_read (w : List Bool) :
    (∃ k, w=ticks k) ∨ ∃ k v, w=ticks k ++ false :: v := by
  induction w with
  | nil => exact Or.inl ⟨0,rfl⟩
  | cons b w ih =>
    cases b
    · exact Or.inr ⟨0,w,rfl⟩
    · rcases ih with ⟨k,rfl⟩|⟨k,v,rfl⟩
      · exact Or.inl ⟨k+1,List.replicate_succ.symm⟩
      · exact Or.inr ⟨k+1,v,by simp only [ticks,List.replicate_succ,List.cons_append]⟩

theorem readout_mask_iff (r₀ : R) (ρ : Equiv.Perm R) (σ : Equiv.Perm C)
    (sample : R → C) (seed : Mask C) (X : Mask (ReadoutState R C)) :
    Hit (readoutDFA r₀ ρ σ sample seed) X ↔
    X=zeroMask ∨ (∃ j, X=onClock (clockPhase σ seed j)) ∨
      ∃ i j, X=onReader (readerPhase ρ σ sample seed i j) := by
  constructor
  · rintro ⟨w,rfl⟩
    rcases split_first_read w with ⟨i,rfl⟩|⟨i,v,rfl⟩
    · exact Or.inr (Or.inl ⟨i,readout_ticks_mask r₀ ρ σ sample seed i⟩)
    · rcases split_first_read v with ⟨j,rfl⟩|⟨j,v,rfl⟩
      · exact Or.inr (Or.inr ⟨i,j,readout_one_mask r₀ ρ σ sample seed i j⟩)
      · exact Or.inl (readout_two_zero r₀ ρ σ sample seed i j v)
  · rintro (rfl|⟨j,rfl⟩|⟨i,j,rfl⟩)
    · exact ⟨[false,false],readout_two_zero r₀ ρ σ sample seed 0 0 []⟩
    · exact ⟨ticks j,readout_ticks_mask r₀ ρ σ sample seed j⟩
    · exact ⟨ticks i ++ false :: ticks j,readout_one_mask r₀ ρ σ sample seed i j⟩

abbrev ClockOrbit (σ : Equiv.Perm C) (seed : Mask C) :=
  {Y : Mask C // ∃ j, Y=clockPhase σ seed j}

abbrev NonzeroReaderSet (ρ : Equiv.Perm R) (σ : Equiv.Perm C)
    (sample : R → C) (seed : Mask C) :=
  {Y : Mask R // (∃ r, Y r=true) ∧ ∃ i j, Y=readerPhase ρ σ sample seed i j}

/-- Separate clock and reader masks, removing zero from the latter instead
of counting it twice. This counts actual right residuals of the reversal. -/
noncomputable def readoutResidualLayers (r₀ : R) (ρ : Equiv.Perm R) (σ : Equiv.Perm C)
    (sample : R → C) (seed : Mask C)
    (A : Accessible (readoutDFA r₀ ρ σ sample seed)) (S : ∃ c, seed c=true) :
    Unit ⊕ (ClockOrbit σ seed ⊕ NonzeroReaderSet ρ σ sample seed) ≃
      Residual (readoutDFA r₀ ρ σ sample seed) := by
  classical
  let D := readoutDFA r₀ ρ σ sample seed
  let P := ClockOrbit σ seed
  let Q := NonzeroReaderSet ρ σ sample seed
  have clockNZ (Y : P) : ∃ c, Y.val c=true := by
    obtain ⟨j,J⟩ := Y.prop
    obtain ⟨c,E⟩ := S
    exact ⟨(σ^j).symm c,by rw [J,clockPhase,Equiv.apply_symm_apply,E]⟩
  let emb : Unit ⊕ (P ⊕ Q) → {X // Hit D X} := by
    rintro (⟨⟩|(x|y))
    · exact ⟨zeroMask,(readout_mask_iff r₀ ρ σ sample seed _).mpr (Or.inl rfl)⟩
    · refine ⟨onClock x.val,(readout_mask_iff r₀ ρ σ sample seed _).mpr (Or.inr (Or.inl ?_))⟩
      obtain ⟨j,J⟩ := x.prop
      exact ⟨j,congrArg onClock J⟩
    · refine ⟨onReader y.val,(readout_mask_iff r₀ ρ σ sample seed _).mpr (Or.inr (Or.inr ?_))⟩
      obtain ⟨i,j,J⟩ := y.prop.2
      exact ⟨i,j,congrArg onReader J⟩
  have noClockZero (x : P) : (onClock x.val : Mask (ReadoutState R C))≠zeroMask := by
    obtain ⟨c,C⟩ := clockNZ x
    intro E
    have H := congrFun E (Sum.inr (Sum.inl c))
    change x.val c=false at H
    rw [C] at H
    contradiction
  have noReaderZero (y : Q) : (onReader y.val : Mask (ReadoutState R C))≠zeroMask := by
    obtain ⟨r,R⟩ := y.prop.1
    intro E
    have H := congrFun E (Sum.inl r)
    change y.val r=false at H
    rw [R] at H
    contradiction
  have noClockReader (x : P) (y : Q) :
      (onClock x.val : Mask (ReadoutState R C))≠onReader y.val := by
    obtain ⟨c,C⟩ := clockNZ x
    intro E
    have H := congrFun E (Sum.inr (Sum.inl c))
    change x.val c=false at H
    rw [C] at H
    contradiction
  have inj : Function.Injective emb := by
    rintro (⟨⟩|(x|y)) (⟨⟩|(x'|y')) E
    all_goals have e := congrArg Subtype.val E
    · rfl
    · exact (noClockZero x' e.symm).elim
    · exact (noReaderZero y' e.symm).elim
    · exact (noClockZero x e).elim
    · exact congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext (funext (fun c => congrFun e (.inr (.inl c)))))
    · exact (noClockReader x y' e).elim
    · exact (noReaderZero y e).elim
    · exact (noClockReader x' y e.symm).elim
    · exact congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext (funext (fun r => congrFun e (.inl r))))
  have surj : Function.Surjective emb := by
    intro X
    rcases (readout_mask_iff r₀ ρ σ sample seed X.val).mp X.prop with H|⟨j,H⟩|⟨i,j,H⟩
    · exact ⟨.inl (),Subtype.ext H.symm⟩
    · exact ⟨.inr (.inl ⟨_,⟨j,rfl⟩⟩),Subtype.ext H.symm⟩
    · by_cases E : ∃ r, readerPhase ρ σ sample seed i j r=true
      · exact ⟨.inr (.inr ⟨_,E,⟨i,j,rfl⟩⟩),Subtype.ext H.symm⟩
      · push Not at E
        have K : onReader (C:=C) (readerPhase ρ σ sample seed i j) = zeroMask := by
          funext q
          cases q with
          | inl r => exact Bool.eq_false_iff.mpr (E r)
          | inr _ => rfl
        exact ⟨.inl (),Subtype.ext (H.trans K).symm⟩
  exact (Equiv.ofBijective emb ⟨inj,surj⟩).trans (residualEquiv D A)

theorem readout_reversal_count [Fintype R] [Fintype C]
    (r₀ : R) (ρ : Equiv.Perm R) (σ : Equiv.Perm C) (sample : R → C) (seed : Mask C)
    (A : Accessible (readoutDFA r₀ ρ σ sample seed)) (S : ∃ c, seed c=true) :
    Nat.card (Residual (readoutDFA r₀ ρ σ sample seed)) =
      1 + Nat.card (ClockOrbit σ seed) + Nat.card (NonzeroReaderSet ρ σ sample seed) := by
  classical
  letI : Fintype (ClockOrbit σ seed) := inferInstanceAs (Fintype {Y : Mask C // ∃ j, Y = clockPhase σ seed j})
  letI : Fintype (NonzeroReaderSet ρ σ sample seed) := inferInstanceAs (Fintype {Y : Mask R // (∃ r, Y r=true) ∧ ∃ i j, Y=readerPhase ρ σ sample seed i j})
  rw [←Nat.card_congr (readoutResidualLayers r₀ ρ σ sample seed A S),Nat.card_sum,Nat.card_sum]
  simp [Nat.add_assoc]


end AlphabetReversal
end ReversalFormal
