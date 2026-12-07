import ReversalFormal.PairedRotorCount

namespace ReversalFormal.AlphabetReversal
variable {I : Type*} [DecidableEq I]

def RowStepAllowed (X Y : Mask (I × Bool)) (i : I) : Prop :=
  rowPair Y i=rowPair X i ∨
  ((rowPair X i).1≠(rowPair X i).2 ∧ (rowPair Y i).1=(rowPair Y i).2)

theorem paired_arbitrary_seed [Fintype I] (X Y : Mask (I × Bool)) :
    CopyReach mate X Y ↔ ∀ i, RowStepAllowed X Y i := by
  constructor
  · intro E
    induction E with
    | refl => exact fun _ => Or.inl rfl
    | tail _ edge ih =>
      obtain ⟨⟨i,b⟩,rfl⟩ := edge
      intro j
      by_cases A : j=i
      · subst j
        rcases ih i with H|⟨H,_⟩
        · by_cases Xeq : (rowPair X i).1=(rowPair X i).2
          · left
            rw [row_copy_same]
            cases b with
            | false =>
              have E := congrArg Prod.snd H
              exact Prod.ext (E.trans Xeq.symm) E
            | true =>
              have E := congrArg Prod.fst H
              exact Prod.ext E (E.trans Xeq)
          · exact Or.inr ⟨Xeq,by rw [row_copy_same]⟩
        · exact Or.inr ⟨H,by rw [row_copy_same]⟩
      · unfold RowStepAllowed
        rw [row_copy_other _ _ _ A]
        exact ih j
  · intro E
    classical
    have edit (S : Finset I) : ∃ T, CopyReach mate X T ∧
        (∀ i ∈ S, rowPair T i=rowPair Y i) ∧ (∀ i ∉ S, rowPair T i=rowPair X i) := by
      induction S using Finset.induction_on with
      | empty => exact ⟨X,.refl,by simp,by simp⟩
      | @insert i S N ih =>
        obtain ⟨T,R,yes,no⟩ := ih
        rcases E i with H|⟨H,K⟩
        · exact ⟨T,R,fun j hx => by
            rcases Finset.mem_insert.mp hx with rfl|hx
            · exact (no j N).trans H.symm
            · exact yes j hx,
            fun j h => no j (fun z => h (Finset.mem_insert.mpr (Or.inr z)))⟩
        · have D : T (i,false)≠T (i,true) := by
            have V : (rowPair T i).1≠(rowPair T i).2 := (no i N).symm ▸ H
            exact V
          let v := (rowPair Y i).1
          have V : rowPair Y i=(v,v) := Prod.ext rfl K.symm
          obtain ⟨b,B⟩ : ∃ b : Bool, T (i,!b)=v := by
            by_cases A : T (i,false)=v
            · exact ⟨true,A⟩
            · have W : T (i,true)=v := by
                cases h0 : T (i,false) <;> cases h1 : T (i,true) <;> cases hv : v <;> simp_all
              exact ⟨false,W⟩
          refine ⟨copyMove mate (i,b) T,R.tail ⟨(i,b),rfl⟩,?_,?_⟩
          · intro j h
            rcases Finset.mem_insert.mp h with rfl|h
            · rw [row_copy_same,B,V]
            · rw [row_copy_other _ _ _ (fun e : j=i => N (by simpa only [←e] using h))]
              exact yes j h
          · intro j h
            rw [row_copy_other _ _ _ (fun e => h (Finset.mem_insert.mpr (Or.inl e)))]
            exact no j (fun m => h (Finset.mem_insert.mpr (Or.inr m)))
    obtain ⟨T,R,W,_⟩ := edit Finset.univ
    have Q : T=Y := by
      funext p
      obtain ⟨i,b⟩ := p
      cases b
      · exact congrArg Prod.fst (W i (Finset.mem_univ _))
      · exact congrArg Prod.snd (W i (Finset.mem_univ _))
    exact Q ▸ R

theorem paired_rotor_arbitrary_hit (g : Nat) (F X : Mask (PairState g)) :
    Hit (copyMachine (pairRotor g) mate (pairAnchor g) F) X ↔
      ∃ k, ∀ i, RowStepAllowed (spinMask (pairRotor g) k F) X i := by
  rw [copyMachine_factor _ _ _ _ (pairRotor_commutes g) (pairRotor_transitive g)]
  exact exists_congr (fun _ => paired_arbitrary_seed _ _)

end ReversalFormal.AlphabetReversal

namespace ReversalFormal.AlphabetReversal

/-- Each pair in isolation admits either orientation after some rotation.
These three individually possible choices cannot share a rotation. -/
def badThreePairs : Mask (PairState 2) :=
  fun x => if x.2 then decide (x.1=1) else decide (x.1≠1)

theorem badThreePairs_unreachable : ¬ Hit (pairedMachine 2) badThreePairs := by
  intro H
  obtain ⟨t,s,T,W⟩ := (pairedMachine_hit 2 badThreePairs).mp H
  have E0 : cutoffPhase t s (0:Fin 3)=true := by
    rcases W 0 with K|K
    · have B : rowPair badThreePairs (0:Fin 3)=(true,false) := by decide
      rw [B] at K
      contradiction
    · exact (congrArg Prod.fst K).symm
  have E1 : cutoffPhase t s (1:Fin 3)=false := by
    rcases W 1 with K|K
    · have B : rowPair badThreePairs (1:Fin 3)=(false,true) := by decide
      rw [B] at K
      contradiction
    · exact (congrArg Prod.fst K).symm
  have E2 : cutoffPhase t s (2:Fin 3)=true := by
    rcases W 2 with K|K
    · have B : rowPair badThreePairs (2:Fin 3)=(true,false) := by decide
      rw [B] at K
      contradiction
    · exact (congrArg Prod.fst K).symm
  change (if 0<t then s else !s)=true at E0
  change (if 1<t then s else !s)=false at E1
  change (if 2<t then s else !s)=true at E2
  by_cases A : 1<t
  · have B : 0<t := by omega
    simp only [if_pos A,if_pos B] at E0 E1
    rw [E0] at E1
    contradiction
  · have B : ¬ (2<t) := by omega
    simp only [if_neg A,if_neg B] at E1 E2
    rw [E1] at E2
    contradiction

theorem three_pairs_exact :
    Nat.card (Residual (pairedMachine 2))=62 :=
  (pairedMachine_exact 2).trans (by decide)

end ReversalFormal.AlphabetReversal
