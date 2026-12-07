import ReversalFormal.PairedCopyRows

namespace ReversalFormal.AlphabetReversal

abbrev PairState (g : Nat) := Fin (g+1) × Bool

def pairIndex (g : Nat) : PairState g ≃ Fin (2*(g+1)) where
  toFun x := ⟨x.1.val+(if x.2 then g+1 else 0),by
    have H := x.1.isLt
    cases x.2 <;> simp <;> omega⟩
  invFun x := if H : x.val<g+1 then (⟨x.val,H⟩,false)
    else (⟨x.val-(g+1),by have := x.isLt; omega⟩,true)
  left_inv := by
    rintro ⟨r,b⟩
    have L := r.isLt
    cases b
    · simp [L]
    · have H : ¬r.val+(g+1)<g+1 := by omega
      simp [H]
  right_inv := by
    intro x
    apply Fin.ext
    dsimp only
    split
    · simp
    · rename_i H
      simp
      omega

def finAdvance (g : Nat) (x : Fin (2*(g+1))) (k : Nat) : Fin (2*(g+1)) :=
  ⟨(x.val+k)%(2*(g+1)),Nat.mod_lt _ (by omega)⟩

@[simp] theorem finAdvance_zero (g : Nat) (x : Fin (2*(g+1))) :
    finAdvance g x 0=x := by
  apply Fin.ext
  simp [finAdvance,Nat.mod_eq_of_lt x.isLt]

theorem finAdvance_add (g : Nat) (x : Fin (2*(g+1))) (j k : Nat) :
    finAdvance g (finAdvance g x j) k=finAdvance g x (j+k) := by
  apply Fin.ext
  simp only [finAdvance, Nat.mod_add_mod, Nat.add_assoc]

theorem finAdvance_period (g : Nat) (x : Fin (2*(g+1))) :
    finAdvance g x (2*(g+1))=x := by
  apply Fin.ext
  simp [finAdvance,Nat.mod_eq_of_lt x.isLt]

def pairRotor (g : Nat) : Equiv.Perm (PairState g) where
  toFun q := (pairIndex g).symm (finAdvance g (pairIndex g q) 1)
  invFun q := (pairIndex g).symm (finAdvance g (pairIndex g q) (2*(g+1)-1))
  left_inv q := by
    simp only [Equiv.apply_symm_apply,finAdvance_add]
    rw [show 1+(2*(g+1)-1)=2*(g+1) by omega,finAdvance_period,Equiv.symm_apply_apply]
  right_inv q := by
    simp only [Equiv.apply_symm_apply,finAdvance_add]
    rw [show 2*(g+1)-1+1=2*(g+1) by omega,finAdvance_period,Equiv.symm_apply_apply]

theorem pairRotor_pow (g k : Nat) (q : PairState g) :
    pairIndex g ((pairRotor g ^ k) q)=finAdvance g (pairIndex g q) k := by
  induction k with
  | zero => simp [Equiv.Perm.one_apply]
  | succ k ih =>
    rw [pow_succ',Equiv.Perm.mul_apply]
    change pairIndex g ((pairIndex g).symm (finAdvance g (pairIndex g ((pairRotor g ^ k) q)) 1))=_
    rw [Equiv.apply_symm_apply,ih,finAdvance_add]

theorem pair_mate_index (g : Nat) (q : PairState g) :
    pairIndex g (mate q)=finAdvance g (pairIndex g q) (g+1) := by
  rcases q with ⟨r,b⟩
  have L := r.isLt
  apply Fin.ext
  cases b
  · change r.val+(g+1)=(r.val+0+(g+1))%(2*(g+1))
    have A : r.val+0+(g+1)<2*(g+1) := by omega
    exact (Nat.mod_eq_of_lt A).symm
  · change r.val+0=(r.val+(g+1)+(g+1))%(2*(g+1))
    rw [Nat.add_zero,show r.val+(g+1)+(g+1)=r.val+2*(g+1) by omega,Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]

theorem pairRotor_commutes (g : Nat) (q : PairState g) :
    pairRotor g (mate q)=mate (pairRotor g q) := by
  have P (p : PairState g) := pairRotor_pow g 1 p
  simp only [pow_one] at P
  apply (pairIndex g).injective
  rw [P,pair_mate_index,pair_mate_index,P,finAdvance_add,finAdvance_add,Nat.add_comm 1]

def pairAnchor (g : Nat) : PairState g := (0,false)

theorem pairRotor_transitive (g : Nat) (q : PairState g) :
    ∃ k : Nat, (pairRotor g ^ k) (pairAnchor g)=q := by
  refine ⟨(pairIndex g q).val,(pairIndex g).injective ?_⟩
  rw [pairRotor_pow]
  apply Fin.ext
  change (0+(pairIndex g q).val)%(2*(g+1))=(pairIndex g q).val
  rw [Nat.zero_add,Nat.mod_eq_of_lt (pairIndex g q).isLt]

def packed (g : Nat) : Mask (PairState g) := fun x => !x.2

def pairedMachine (g : Nat) : Machine (PairState g) Bool :=
  copyMachine (pairRotor g) mate (pairAnchor g) (packed g)

def phaseAt (g k : Nat) (i : Fin (g+1)) : Bool :=
  decide ((i.val+k)%(2*(g+1))<g+1)

theorem packed_reads_index (g : Nat) (x : PairState g) :
    packed g x=decide ((pairIndex g x).val<g+1) := by
  obtain ⟨i,b⟩ := x
  have H := i.isLt
  cases b <;> simp [packed,pairIndex] <;> omega

theorem shifted_pair_phase (g k : Nat) (i : Fin (g+1)) :
    rowPair (spinMask (pairRotor g) k (packed g)) i=(phaseAt g k i,!(phaseAt g k i)) := by
  have L : spinMask (pairRotor g) k (packed g) (i,false)=phaseAt g k i := by
    unfold spinMask
    rw [packed_reads_index,pairRotor_pow]
    rfl
  have R : spinMask (pairRotor g) k (packed g) (i,true)=!(phaseAt g k i) := by
    have C : (i,true)=mate (i,false) := rfl
    rw [C,←L]
    unfold spinMask
    rw [pow_jump_comm _ _ (pairRotor_commutes g)]
    cases ((pairRotor g^k) (i,false)).2 <;> simp [packed,mate]
  exact Prod.ext L R

def cutoffPhase (t : Nat) (s : Bool) (i : Fin (g+1)) : Bool :=
  if i.val<t then s else !s

theorem phase_small (g k : Nat) (H : k≤g+1) (i : Fin (g+1)) :
    phaseAt g k i=cutoffPhase (g+1-k) true i := by
  have L : i.val+k<2*(g+1) := by have := i.isLt; omega
  unfold phaseAt cutoffPhase
  rw [Nat.mod_eq_of_lt L]
  by_cases S : i.val<g+1-k <;> simp [S] <;> omega

theorem phase_large (g k : Nat) (H : g+1≤k) (U : k<2*(g+1)) (i : Fin (g+1)) :
    phaseAt g k i=cutoffPhase (2*(g+1)-k) false i := by
  have L := i.isLt
  by_cases C : i.val+k<2*(g+1)
  · have E : i.val<2*(g+1)-k := by omega
    simp [phaseAt,cutoffPhase,E,Nat.mod_eq_of_lt C,show ¬i.val+k<g+1 by omega]
  · have E : ¬i.val<2*(g+1)-k := by omega
    have J : (i.val+k)%(2*(g+1))=i.val+k-2*(g+1) := by
      have B := Nat.le_of_not_gt C
      have D : (i.val + k - 2 * (g + 1) : Nat) < 2 * (g + 1) := by omega
      rw [Nat.mod_eq_sub_mod B,Nat.mod_eq_of_lt D]
    simp [phaseAt,cutoffPhase,E,J,show i.val+k-2*(g+1)<g+1 by omega]

theorem all_shift_phases (g k : Nat) :
    ∃ (t : Nat) (s : Bool), t≤g+1 ∧ phaseAt g k=cutoffPhase t s := by
  let u := k%(2*(g+1))
  have U : u<2*(g+1) := Nat.mod_lt _ (by omega)
  have E : phaseAt g k=phaseAt g u := by
    funext i
    unfold phaseAt u
    rw [Nat.add_mod_mod]
  rw [E]
  by_cases H : u≤g+1
  · exact ⟨g+1-u,true,by omega,funext (phase_small g u H)⟩
  · exact ⟨2*(g+1)-u,false,by omega,funext (phase_large g u (by omega) U)⟩

theorem every_cut_phase (g t : Nat) (s : Bool) (H : t≤g+1) :
    ∃ k, phaseAt g k=cutoffPhase t s := by
  cases s
  · by_cases T : t=0
    · subst t
      exact ⟨0,funext (fun i => by
        have J := i.isLt
        simp [phaseAt,cutoffPhase,Nat.mod_eq_of_lt (show i.val<2*(g+1) by omega),J])⟩
    · refine ⟨2*(g+1)-t,funext (fun i => ?_)⟩
      rw [phase_large g _ (by omega) (by omega),show 2*(g+1)-(2*(g+1)-t)=t by omega]
  · refine ⟨g+1-t,funext (fun i => ?_)⟩
    rw [phase_small g _ (by omega),show g+1-(g+1-t)=t by omega]

theorem pairedMachine_hit (g : Nat) (X : Mask (PairState g)) :
    Hit (pairedMachine g) X ↔
      ∃ (t : Nat) (s : Bool), t≤g+1 ∧ ∀ i,
        (rowPair X i).1=(rowPair X i).2 ∨ rowPair X i=(cutoffPhase t s i,!(cutoffPhase t s i)) := by
  unfold pairedMachine
  rw [copyMachine_factor _ _ _ _ (pairRotor_commutes g) (pairRotor_transitive g)]
  have packedness (k : Nat) : PackedSeed (spinMask (pairRotor g) k (packed g)) := by
    intro i
    rw [shifted_pair_phase]
    cases phaseAt g k i <;> decide
  constructor
  · rintro ⟨k,K⟩
    obtain ⟨t,s,T,E⟩ := all_shift_phases g k
    refine ⟨t,s,T,fun i => ?_⟩
    have H := (pairedCopy_iff _ _ (packedness k)).mp K i
    unfold RowAllowed at H
    rwa [shifted_pair_phase,E] at H
  · rintro ⟨t,s,T,H⟩
    obtain ⟨k,E⟩ := every_cut_phase g t s T
    refine ⟨k,(pairedCopy_iff _ _ (packedness k)).mpr (fun i => ?_)⟩
    unfold RowAllowed
    rw [shifted_pair_phase,E]
    exact H i

end ReversalFormal.AlphabetReversal
