import ReversalFormal.CutWordCount

namespace ReversalFormal.AlphabetReversal

def rowCode : Bool × Bool ≃ Bool ⊕ Bool where
  toFun x := if x.1=x.2 then .inr x.1 else .inl x.1
  invFun x := match x with
    | .inl s => (s,!s)
    | .inr t => (t,t)
  left_inv := by rintro ⟨a,b⟩; cases a <;> cases b <;> rfl
  right_inv := by rintro (a|b)
                  · cases a <;> rfl
                  · cases b <;> rfl

theorem rowCode_test (p : Bool × Bool) (s : Bool) :
    (∀ b, rowCode p=Sum.inl b → b=s) ↔ p.1=p.2 ∨ p=(s,!s) := by
  rcases p with ⟨a,b⟩
  cases a <;> cases b <;> cases s <;> decide

def pairWordEquiv (g : Nat) : Mask (PairState g) ≃ SignWord g Bool where
  toFun X i := rowCode (rowPair X i)
  invFun w x := if x.2 then (rowCode.symm (w x.1)).2 else (rowCode.symm (w x.1)).1
  left_inv X := by
    funext q
    obtain ⟨i,b⟩ := q
    cases b <;> simp [rowPair]
  right_inv w := by
    funext i
    change rowCode (rowPair (fun x => if x.2 then (rowCode.symm (w x.1)).2
      else (rowCode.symm (w x.1)).1) i)=_
    simp [rowPair]

theorem paired_hit_as_cut (g : Nat) (X : Mask (PairState g)) :
    Hit (pairedMachine g) X ↔ CutWord (pairWordEquiv g X) := by
  rw [pairedMachine_hit,CutWord]
  constructor
  · rintro ⟨t,s,T,H⟩
    exact ⟨t,s,T,fun i => (rowCode_test _ _).mpr (H i)⟩
  · rintro ⟨t,s,T,H⟩
    exact ⟨t,s,T,fun i => (rowCode_test _ _).mp (H i)⟩

theorem pairedMachine_original_accessible (g : Nat) : Accessible (pairedMachine g) :=
  copyMachine_accessible _ _ _ _ (pairRotor_transitive g)

theorem pairedMachine_single (g : Nat) (p : PairState g) :
    Hit (pairedMachine g) (fun q => decide (q=p)) := by
  obtain ⟨i,b⟩ := p
  refine (pairedMachine_hit _ _).mpr ⟨g+1,!b,le_rfl,fun j => ?_⟩
  by_cases H : j=i
  · subst j
    right
    have L := i.isLt
    cases b <;> simp [rowPair,cutoffPhase,L]
  · left
    have A (v : Bool) : (j,v)≠(i,b) := fun e => H (congrArg Prod.fst e)
    simp [rowPair,A]

theorem pairedMachine_original_separates (g : Nat) : Separates (pairedMachine g) := by
  intro q r E
  obtain ⟨w,W⟩ := pairedMachine_single g q
  have K := E w
  change applyWord (pairedMachine g) w (pairedMachine g).final q =
    applyWord (pairedMachine g) w (pairedMachine g).final r at K
  rw [W] at K
  simpa [eq_comm] using K.symm

theorem pairedMachine_exact (g : Nat) :
    Nat.card (Residual (pairedMachine g))=2^(g+1)+2*(g+1)*3^g := by
  rw [←Nat.card_congr (residualEquiv _ (pairedMachine_original_accessible g)),
    Nat.card_congr (Equiv.subtypeEquiv (pairWordEquiv g) (paired_hit_as_cut g)),
    cut_word_count]
  simp

theorem pairedMachine_binary_spectrum (g : Nat) :
    HasSpectrumPair (2*(g+1)) (2^(g+1)+2*(g+1)*3^g) := by
  refine ⟨_,Bool,inferInstance,inferInstance,pairedMachine g,pairedMachine_original_accessible g,
    pairedMachine_original_separates g,?_,pairedMachine_exact g⟩
  rw [Nat.card_congr (pairIndex g),Nat.card_fin]

end ReversalFormal.AlphabetReversal
