import ReversalFormal.GeneralWitnessEndpoint

namespace ReversalFormal.GeneralGates
open ReversalFormal
open ReversalFormal.CoprimeThree (turn turn_add turn_zero turn_inj)
open ReversalFormal.ExitObstructions (occupied mem_occupied)
open ReversalFormal.TopBand (bitCount)

theorem coreGate_splice_row (P : Spec l d) (hd : 3*q l d≤d+1)
    {k : Nat} (hk : k≤Nat.lcm (l+1) (d+1)) (j : S d) (sj : turn 0 k=j) :
    coreGate (m:=m) P k (.short (turn j (offset l d)))=coreTurn k (chainHead l d m) := by
  have b := basic_distinct hd
  let e (u : S d) := turn u k
  have a0 : turn j (offset l d)≠j := by
    intro E
    rw [←sj,turn_plus_comm] at E
    exact b.2.2.2.1 (turn_inj _ E)
  have aq : turn j (offset l d)≠turn j (q l d) := by
    intro E
    rw [←sj,turn_plus_comm 0 k (offset l d),turn_plus_comm 0 k (q l d)] at E
    exact b.2.2.2.2 (turn_inj _ E)
  have es : turn (splice l d) k=turn j (offset l d) := by
    rw [turn_plus_comm,sj]
  have eq : turn (dup l d) k=turn j (q l d) := by rw [turn_plus_comm,sj]
  rw [coreGate_short P hk,sj,eq,es,if_neg (fun E => E.elim a0 aq),if_pos rfl]

theorem repair_short_regular (P : Spec l d) (hd : 3*q l d≤d+1)
    {k : Nat} (hk : k≤Nat.lcm (l+1) (d+1)) (h : L l) (j : S d)
    (lh : turn 0 k=h) (sj : turn 0 k=j) (T : Mask (Pos l d m))
    (u : S d) (u0 : u≠j) (uq : u≠turn j (q l d)) (us : u≠turn j (offset l d)) :
    repair P k h j T (.short (turn u (tau d)))=T (.short u) := by
  have G : coreGate (m:=m) P k (.short u)=.short (turn u (tau d)) := by
    rw [coreGate_short P hk,sj,show turn (dup l d) k=turn j (q l d) by rw [turn_plus_comm,sj],
      show turn (splice l d) k=turn j (offset l d) by rw [turn_plus_comm,sj]]
    rw [if_neg (fun E => E.elim u0 uq),if_neg us]
  have R : Retained h (turn j (q l d)) (.short u : Pos l d m) :=
    ⟨by simp [Core],by simp,fun E => uq (Pos.short.inj E)⟩
  have E := repair_read P hd k h j T hk lh sj (.short u) R
  rwa [G] at E

theorem repair_short_head {l d : ℕ} (hl : 0<l) (hd : 3*q l d≤d+1)
    {m k : ℕ} (hk : k≤Nat.lcm (l+1) (d+1))
    (h : L l) (j : S d) (lh : turn 0 k=h) (sj : turn 0 k=j) (T : Mask (Pos l d m)) :
    repair (standardSpec l d hl) k h j T (.short (turn j (tau d)))=T (.long (turn h 1)) := by
  have G : coreGate (m:=m) (standardSpec l d hl) k (.long (turn h 1))=.short (turn j (tau d)) := by
    rw [coreGate_long _ hk,lh,standard_pivot_rotate hl k h lh,
      if_neg (boundary_points_ne hl h),if_pos rfl,turn_plus_comm,sj]
  have R : Retained h (turn j (q l d)) (.long (turn h 1) : Pos l d m) :=
    ⟨by simp [Core],fun E => boundary_points_ne hl h (Pos.long.inj E),by simp⟩
  have E := repair_read (standardSpec l d hl) hd k h j T hk lh sj _ R
  rwa [G] at E

theorem repair_short_dup_zero (P : Spec l d) (hd : 3*q l d≤d+1)
    {k : Nat} (hk : k≤Nat.lcm (l+1) (d+1))
    (h : L l) (j : S d) (lh : turn 0 k=h) (sj : turn 0 k=j) (T : Mask (Pos l d m)) :
    repair P k h j T (.short (turn (turn j (q l d)) (tau d)))=false := by
  by_contra! H
  obtain ⟨x,_,R,E⟩ := (repair_mem_iff P k h j T _).1 (Bool.eq_true_of_not_eq_false H)
  have J : coreTurn k (.short (turn (dup l d) (tau d)) : Pos l d m)=
      .short (turn (turn j (q l d)) (tau d)) := by
    change Pos.short (turn (turn (dup l d) (tau d)) k)=_
    rw [turn_plus_comm,show turn (dup l d) k=turn j (q l d) by rw [turn_plus_comm,sj]]
  rw [←J] at E
  have K := coreTurn_inj k E
  exact ((gate_short_incoming P m hd (dup l d) (basic_distinct hd).1 _).1 K).1 rfl

theorem repair_chain_first (P : Spec l d) (hd : 3*q l d≤d+1)
    {m k : ℕ} (m0 : 0<m) (hk : k≤Nat.lcm (l+1) (d+1))
    (h : L l) (j : S d) (lh : turn 0 k=h) (sj : turn 0 k=j) (T : Mask (Pos l d m)) :
    repair P k h j T (.chain ⟨0,m0⟩)=T (.short (turn j (offset l d))) := by
  have G := coreGate_splice_row (m:=m) P hd hk j sj
  rw [chainHead,dif_pos m0] at G
  have ne : turn j (offset l d)≠turn j (q l d) := by
    intro J
    rw [←sj,turn_plus_comm 0 k (offset l d),turn_plus_comm 0 k (q l d)] at J
    exact (basic_distinct hd).2.2.2.2 (turn_inj _ J)
  have R : Retained h (turn j (q l d)) (.short (turn j (offset l d)) : Pos l d m) :=
    ⟨by simp [Core],by simp,fun E => ne (Pos.short.inj E)⟩
  have E := repair_read P hd k h j T hk lh sj _ R
  rw [G] at E
  exact E

theorem repair_chain_succ (P : Spec l d) (hd : 3*q l d≤d+1)
    {m k : ℕ} (hk : k≤Nat.lcm (l+1) (d+1))
    (h : L l) (j : S d) (lh : turn 0 k=h) (sj : turn 0 k=j) (T : Mask (Pos l d m))
    (i : Fin m) (H : i.val+1<m) :
    repair P k h j T (.chain ⟨i.val+1,H⟩)=T (.chain i) := by
  have R : Retained h (turn j (q l d)) (.chain i : Pos l d m) := by simp [Retained,Core]
  have E := repair_read P hd k h j T hk lh sj (.chain i) R
  rw [coreGate_chain P k i,dif_pos H] at E
  exact E

theorem repair_splice_tail (P : Spec l d) (hd : 3*q l d≤d+1)
    {m k : ℕ} (hk : k≤Nat.lcm (l+1) (d+1))
    (h : L l) (j : S d) (lh : turn 0 k=h) (sj : turn 0 k=j) (T : Mask (Pos l d m))
    (i : Fin m) (last : i.val+1=m) :
    repair P k h j T (.short (turn (turn j (offset l d)) (tau d)))=T (.chain i) := by
  have R : Retained h (turn j (q l d)) (.chain i : Pos l d m) := by simp [Retained,Core]
  have E := repair_read P hd k h j T hk lh sj (.chain i) R
  have es : turn (turn (0:S d) (offset l d+tau d)) k=turn (turn j (offset l d)) (tau d) := by
    rw [turn_plus_comm,sj,turn_add]
  rw [coreGate_chain P k i,dif_neg (by omega : ¬i.val+1<m),es] at E
  exact E

theorem repair_splice_no_chain (P : Spec l d) (hd : 3*q l d≤d+1)
    {k : ℕ} (hk : k≤Nat.lcm (l+1) (d+1))
    (h : L l) (j : S d) (lh : turn 0 k=h) (sj : turn 0 k=j) (T : Mask (Pos l d 0)) :
    repair P k h j T (.short (turn (turn j (offset l d)) (tau d)))=T (.short (turn j (offset l d))) := by
  have G := coreGate_splice_row (m:=0) P hd hk j sj
  have G0 : coreTurn k (chainHead l d 0)=
      .short (turn (turn j (offset l d)) (tau d)) := by
    unfold chainHead
    rw [dif_neg (by omega : ¬0 < (0:Nat))]
    change Pos.short (turn (turn (0:S d) (offset l d+tau d)) k)=_
    rw [turn_plus_comm,sj,turn_add]
  rw [G0] at G
  have ne : turn j (offset l d)≠turn j (q l d) := by
    intro J
    rw [←sj,turn_plus_comm 0 k (offset l d),turn_plus_comm 0 k (q l d)] at J
    exact (basic_distinct hd).2.2.2.2 (turn_inj _ J)
  have R : Retained h (turn j (q l d)) (.short (turn j (offset l d)) : Pos l d 0) :=
    ⟨by simp [Core],by simp,fun E => ne (Pos.short.inj E)⟩
  have E := repair_read P hd k h j T hk lh sj _ R
  rwa [G] at E

end ReversalFormal.GeneralGates
