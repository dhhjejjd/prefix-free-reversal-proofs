import ReversalFormal.GeneralLocalRepair

namespace ReversalFormal.GeneralGates
open ReversalFormal
open ReversalFormal.CoprimeThree (turn)
open ReversalFormal.ExitObstructions (occupied mem_occupied)
open ReversalFormal.TopBand (bitCount)

theorem coreGate_ne_long_h (P : Spec l d) (hd : 3*q l d≤d+1)
    {k : ℕ} (hk : k≤Nat.lcm (l+1) (d+1)) (h : L l) (j : S d)
    (lh : turn 0 k=h) (sj : turn 0 k=j) (z : Pos l d m) (C : Core z) :
    coreGate P k z≠.long h := by
  by_cases h0 : z=.long h
  · rw [h0,coreGate_long P hk,lh,if_pos rfl]
    simp
  by_cases q0 : z=.short (turn j (q l d))
  · rw [q0,←coreGate_duplicate P hd hk j sj]
    exact coreGate_long_h_unread P k h j hk lh sj (.short j)
      ⟨by simp [Core],by simp,fun E => dup_rot_ne hd j (Pos.short.inj E).symm⟩
  · exact coreGate_long_h_unread P k h j hk lh sj z ⟨C,h0,q0⟩

def light (X : Mask (Pos l d m)) (h : L l) : Mask (Pos l d m) :=
  fun z => if z=.long h then true else X z

theorem light_core (X : Mask (Pos l d m)) (h : L l) (C : CoreOnly X) :
    CoreOnly (light X h) := by
  exact ⟨C.1,C.2⟩

theorem light_true (X : Mask (Pos l d m)) (h : L l) : light X h (.long h)=true := by simp [light]

theorem light_off (X : Mask (Pos l d m)) (h : L l) (z : Pos l d m) (ne : z≠.long h) :
    light X h z=X z := if_neg ne

theorem light_weight (X : Mask (Pos l d m)) (h : L l) (X0 : X (.long h)=false) :
    totalWeight (light X h)=totalWeight X+1 := by
  classical
  have E : occupied (light X h)=insert (.long h) (occupied X) := by
    ext z
    by_cases H : z=.long h <;> simp [H,light]
  unfold totalWeight
  rw [E,Finset.card_insert_of_notMem (by simp [X0])]

theorem repair_actual_light (P : Spec l d) (hd : 3*q l d≤d+1) (k : Nat) (h : L l) (j : S d)
    (T : Mask (Pos l d m)) (hk : k≤Nat.lcm (l+1) (d+1)) (lh : turn 0 k=h) (sj : turn 0 k=j)
    (Tc : CoreOnly T) (hole : T (.long h)=false)
    (eq : T (.short j)=T (.short (turn j (q l d)))) :
    BackStep P T (light (repair P k h j T) h) := by
  classical
  let X := repair P k h j T
  let Y := light X h
  let w := (ReversalFormal.CoprimeThree.pp k++ReversalFormal.CoprimeThree.bb)++
    ReversalFormal.CoprimeThree.pp (Nat.lcm (l+1) (d+1)-k)
  have Xc : CoreOnly X := repair_coreOnly P k h j T hk lh sj
  have Yc : CoreOnly Y := light_core X h Xc
  have E : play (machine P m) Y w=play (machine P m) X w := by
    funext z
    by_cases K : Core z
    · have ex := coreGate_word P z K k hk X Xc.1 Xc.2
      have ey := coreGate_word P z K k hk Y Yc.1 Yc.2
      change play (machine P m) X w z=X (coreGate P k z) at ex
      change play (machine P m) Y w z=Y (coreGate P k z) at ey
      rw [ex,ey]
      exact light_off X h _ (coreGate_ne_long_h P hd hk h j lh sj z K)
    · have CX := coreOnly_play P w X Xc
      have CY := coreOnly_play P w Y Yc
      rcases not_and_or.1 (show ¬(z≠.finish ∧ z≠.dead) from K) with U|V
      · rw [not_not] at U; subst z; exact CY.1.trans CX.1.symm
      · rw [not_not] at V; subst z; exact CY.2.trans CX.2.symm
  -- Extract the real word by rebuilding the same per-state congruence.
  have direct : play (machine P m) X w=T := by
    funext z
    have Xt := coreOnly_play P w X Xc
    by_cases C : Core z
    · have ex := coreGate_word P z C k hk X Xc.1 Xc.2
      change play (machine P m) X w z=X (coreGate P k z) at ex
      rw [ex]
      by_cases H : z=.long h
      · rw [H,coreGate_long P hk,lh,if_pos rfl,hole]
        exact Xc.1
      by_cases S : z=.short (turn j (q l d))
      · rw [S,←coreGate_duplicate P hd hk j sj,←eq]
        exact repair_read P hd k h j T hk lh sj (.short j)
          ⟨by simp [Core],by simp,fun J => dup_rot_ne hd j (Pos.short.inj J).symm⟩
      exact repair_read P hd k h j T hk lh sj z ⟨C,H,S⟩
    · rcases not_and_or.1 (show ¬(z≠.finish ∧ z≠.dead) from C) with U|V
      · rw [not_not] at U; subst z; exact Xt.1.trans Tc.1.symm
      · rw [not_not] at V; subst z; exact Xt.2.trans Tc.2.symm
  exact ⟨w,E.trans direct⟩

end ReversalFormal.GeneralGates
