import ReversalFormal.SingleCopyFactor

namespace ReversalFormal.AlphabetReversal

variable {I : Type*} [DecidableEq I]

def mate : I × Bool → I × Bool := fun q => (q.1,!q.2)

def rowPair (X : Mask (I × Bool)) (i : I) : Bool × Bool :=
  (X (i,false),X (i,true))

def PackedSeed (X : Mask (I × Bool)) : Prop :=
  ∀ i, (rowPair X i).1≠(rowPair X i).2

def RowAllowed (X Y : Mask (I × Bool)) (i : I) : Prop :=
  (rowPair Y i).1=(rowPair Y i).2 ∨ rowPair Y i=rowPair X i

theorem row_copy_other (X : Mask (I × Bool)) (i j : I) (h : j≠i) (b : Bool) :
    rowPair (copyMove mate (i,b) X) j=rowPair X j := by
  have E (v : Bool) : (j,v)≠(i,b) := fun H => h (congrArg Prod.fst H)
  simp [rowPair,copyMove,E]

theorem row_copy_same (X : Mask (I × Bool)) (i : I) (b : Bool) :
    rowPair (copyMove mate (i,b) X) i=(X (i,!b),X (i,!b)) := by
  cases b <;> simp [rowPair,copyMove,mate]

theorem pairedCopy_iff [Fintype I] (X Y : Mask (I × Bool)) (H : PackedSeed X) :
    CopyReach mate X Y ↔ ∀ i, RowAllowed X Y i := by
  constructor
  · intro E
    induction E with
    | refl => exact fun i => Or.inr rfl
    | tail _ edge ih =>
      obtain ⟨⟨i,b⟩,rfl⟩ := edge
      intro j
      by_cases eq : j=i
      · subst j
        left
        change (rowPair (copyMove mate (i,b) _) i).1=(rowPair (copyMove mate (i,b) _) i).2
        rw [row_copy_same]
      · unfold RowAllowed
        rw [row_copy_other _ _ _ eq]
        exact ih j
  · intro E
    classical
    have extend (T : Finset I) : ∃ Z, CopyReach mate X Z ∧
        (∀ i ∈ T, rowPair Z i=rowPair Y i) ∧ (∀ i ∉ T, rowPair Z i=rowPair X i) := by
      induction T using Finset.induction_on with
      | empty => exact ⟨X,.refl,by simp,by simp⟩
      | @insert i T N ih =>
        obtain ⟨Z,R,B,C⟩ := ih
        have F := C i N
        rcases E i with W|W
        · let v := (rowPair Y i).1
          have Yeq : rowPair Y i=(v,v) := Prod.ext rfl W.symm
          have diff : Z (i,false)≠Z (i,true) := by
            have eq : (rowPair Z i).1≠(rowPair Z i).2 := F.symm ▸ H i
            exact eq
          obtain ⟨b,G⟩ : ∃ b : Bool, Z (i,!b)=v := by
            by_cases A : Z (i,false)=v
            · exact ⟨true,A⟩
            · cases B : Z (i,false) <;> cases C : Z (i,true) <;> cases D : v <;>
                simp_all
          refine ⟨copyMove mate (i,b) Z,R.tail ⟨(i,b),rfl⟩,?_,?_⟩
          · intro j h
            rcases Finset.mem_insert.mp h with rfl|h
            · rw [row_copy_same,G,Yeq]
            · rw [row_copy_other _ _ _ (fun e : j=i => N (by simpa only [←e] using h))]
              exact B j h
          · intro j h
            rw [row_copy_other _ _ _ (fun e => h (Finset.mem_insert.mpr (Or.inl e)))]
            exact C j (fun m => h (Finset.mem_insert.mpr (Or.inr m)))
        · exact ⟨Z,R,fun j h => by
            rcases Finset.mem_insert.mp h with rfl|h
            · exact F.trans W.symm
            · exact B j h,
          fun j h => C j (fun m => h (Finset.mem_insert.mpr (Or.inr m)))⟩
    obtain ⟨Z,R,B,_⟩ := extend Finset.univ
    have F : Z=Y := by
      funext p
      obtain ⟨i,b⟩ := p
      have E := B i (Finset.mem_univ i)
      cases b
      · exact congrArg Prod.fst E
      · exact congrArg Prod.snd E
    exact F ▸ R

end ReversalFormal.AlphabetReversal
