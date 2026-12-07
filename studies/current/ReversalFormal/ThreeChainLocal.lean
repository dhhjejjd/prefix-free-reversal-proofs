import ReversalFormal.GeneralFreeLong
import ReversalFormal.FirstWitnesses

namespace ReversalFormal.GeneralGates
open ReversalFormal
open ReversalFormal.CoprimeThree (turn)
open ReversalFormal.ExitObstructions (occupied mem_occupied)
open ReversalFormal.TopBand (bitCount)

def LongSingle (T : Mask (Pos l d m)) (u : L l) : Prop :=
  ∀ x : L l, T (.long x)=oneAt u x

def LongZero (T : Mask (Pos l d m)) : Prop :=
  ∀ x : L l, T (.long x)=false

theorem longSingle_hole {l : ℕ} (hl : 0<l) (T : Mask (Pos l d m)) (u : L l)
    (H : LongSingle T u) : ∃ h : L l, T (.long h)=false := by
  exact ⟨turn u 1,(H _).trans (decide_eq_false (boundary_points_ne hl u))⟩

theorem three_phase_any {l : ℕ} (h3 : ¬3∣l+1) (h : L l) (j : S 2) :
    ∃ k < Nat.lcm (l+1) 3, turn 0 k=h ∧ turn 0 k=j := by
  apply (phase_iff h j).1
  change h.val ≡ j.val [MOD q l 2]
  rw [three_q l h3]
  simp [Nat.ModEq,Nat.mod_one]

theorem three_repair_short_head {l : ℕ} (hl : 0<l) (h3 : ¬3∣l+1)
    {m k : ℕ} (hk : k≤Nat.lcm (l+1) 3) (h : L l) (j : S 2)
    (lh : turn 0 k=h) (sj : turn 0 k=j) (T : Mask (Pos l 2 m)) :
    repair (standardSpec l 2 hl) k h j T (.short j)=T (.long (turn h 1)) := by
  have H := repair_short_head hl (by rw [three_q l h3]) hk h j lh sj T
  simpa [tau] using H

theorem three_repair_short_dup {l : ℕ} (hl : 0<l) (h3 : ¬3∣l+1)
    {m k : ℕ} (hk : k≤Nat.lcm (l+1) 3) (h : L l) (j : S 2)
    (lh : turn 0 k=h) (sj : turn 0 k=j) (T : Mask (Pos l 2 m)) :
    repair (standardSpec l 2 hl) k h j T (.short (turn j 1))=false := by
  have H := repair_short_dup_zero (standardSpec l 2 hl) (by rw [three_q l h3]) hk h j lh sj T
  simpa [three_q l h3,tau] using H

theorem three_repair_tail {l : ℕ} (hl : 0<l) (h3 : ¬3∣l+1)
    {m k : ℕ} (hk : k≤Nat.lcm (l+1) 3) (h : L l) (j : S 2)
    (lh : turn 0 k=h) (sj : turn 0 k=j) (T : Mask (Pos l 2 m)) (i : Fin m) (last : i.val+1=m) :
    repair (standardSpec l 2 hl) k h j T (.short (turn j 2))=T (.chain i) := by
  have H := repair_splice_tail (standardSpec l 2 hl) (by rw [three_q l h3]) hk h j lh sj T i last
  simpa [offset,three_q l h3,tau] using H

theorem three_repair_nochain {l : ℕ} (hl : 0<l) (h3 : ¬3∣l+1)
    {k : ℕ} (hk : k≤Nat.lcm (l+1) 3) (h : L l) (j : S 2)
    (lh : turn 0 k=h) (sj : turn 0 k=j) (T : Mask (Pos l 2 0)) :
    repair (standardSpec l 2 hl) k h j T (.short (turn j 2))=T (.short (turn j 2)) := by
  have H := repair_splice_no_chain (standardSpec l 2 hl) (by rw [three_q l h3]) hk h j lh sj T
  simpa [offset,three_q l h3,tau] using H

theorem three_repair_first {l : ℕ} (hl : 0<l) (h3 : ¬3∣l+1)
    {m k : ℕ} (m0 : 0<m) (hk : k≤Nat.lcm (l+1) 3) (h : L l) (j : S 2)
    (lh : turn 0 k=h) (sj : turn 0 k=j) (T : Mask (Pos l 2 m)) :
    repair (standardSpec l 2 hl) k h j T (.chain ⟨0,m0⟩)=T (.short (turn j 2)) := by
  have H := repair_chain_first (standardSpec l 2 hl) (by rw [three_q l h3]) m0 hk h j lh sj T
  simpa [offset,three_q l h3] using H

theorem total_singleton_or_off {l d m : ℕ} (T : Mask (Pos l d m)) (Tc : CoreOnly T)
    (u : L l) (L1 : LongSingle T u) (hi : 1<totalWeight T) :
    (∃ s : S d, T (.short s)=true) ∨ (∃ i : Fin m, T (.chain i)=true) := by
  classical
  by_contra! no
  obtain ⟨S,C⟩ := no
  have T0 : occupied T={.long u} := by
    ext z
    cases z with
    | long x => simp [L1 x,oneAt]
    | short x => simp [S x]
    | chain i => simp [C i]
    | finish => simp [Tc.1]
    | dead => simp [Tc.2]
  unfold totalWeight at hi
  rw [T0,Finset.card_singleton] at hi
  omega

theorem longSingle_total_pos (T : Mask (Pos l d m)) (u : L l)
    (L1 : LongSingle T u) : 0<totalWeight T :=
  Finset.card_pos.2 ⟨.long u,mem_occupied.2 (by simp [L1 u])⟩

end ReversalFormal.GeneralGates
