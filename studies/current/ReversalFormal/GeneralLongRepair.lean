import ReversalFormal.GeneralRepair

namespace ReversalFormal.GeneralGates
open ReversalFormal
open ReversalFormal.CoprimeThree (turn turn_add turn_zero turn_inj turn_start)
open ReversalFormal.TopBand (bitCount)
open scoped BigOperators

theorem standard_pivot_rotate {l d : Nat} (hl : 0<l) (k : ℕ) (h : L l)
    (lh : turn 0 k=h) : turn (standardSpec l d hl).pivot k=turn h 1 := by
  have p : (standardSpec l d hl).pivot=turn 0 1 := by
    apply Fin.ext
    simp [standardSpec,turn, Nat.mod_eq_of_lt (show 1<l+1 by omega)]
  rw [p,turn_plus_comm,lh]

theorem boundary_points_ne {l : ℕ} (hl : 0<l) (h : L l) : turn h 1≠h := by
  intro H
  by_cases K : h.val+1<l+1
  · have E := congrArg Fin.val H
    simp [turn,Nat.mod_eq_of_lt K] at E
  · have E := congrArg Fin.val H
    have eq : h.val+1=l+1 := by have := h.isLt; omega
    simp [turn,eq] at E
    omega

theorem base_long_zero_unread (P : Spec l d) (x : Pos l d m)
    (ret : Retained 0 (dup l d) x) : gate P x≠.long 0 := by
  intro E
  rcases base_long_incoming P x 0 ret E with ⟨H,_⟩|⟨_,J⟩
  · have Z : P.perm.invFun 0=0 := by
      have K := P.perm.left_inv 0
      simpa [P.fixes_zero] using K
    exact ret.2.1 (by rwa [Z] at H)
  · exact P.pivot_ne_zero (iso_inj P.perm (J.symm.trans P.fixes_zero.symm))

theorem coreGate_long_h_unread (P : Spec l d) (k : ℕ) (h : L l) (j : S d)
    (hk : k≤Nat.lcm (l+1) (d+1)) (lh : turn 0 k=h) (sj : turn 0 k=j)
    (x : Pos l d m) (ret : Retained h (turn j (q l d)) x) : coreGate P k x≠.long h := by
  intro E
  have J : coreTurn k (.long (0:L l) : Pos l d m)=.long h := by simp [coreTurn,lh]
  rw [←J] at E
  exact base_long_zero_unread P _ (retained_move h j x hk lh sj ret) (coreTurn_inj k E)

theorem repair_long_h_zero (P : Spec l d) (k : ℕ) (h : L l) (j : S d)
    (T : Mask (Pos l d m)) (hk : k≤Nat.lcm (l+1) (d+1)) (lh : turn 0 k=h) (sj : turn 0 k=j) :
    repair P k h j T (.long h)=false := by
  by_contra! E
  obtain ⟨x,_,ret,J⟩ := (repair_mem_iff P k h j T (.long h)).1 (Bool.eq_true_of_not_eq_false E)
  exact coreGate_long_h_unread P k h j hk lh sj x ret J

theorem standard_coreGate_long_regular {l d : ℕ} (hl : 0<l) {m k : ℕ}
    (hk : k≤Nat.lcm (l+1) (d+1)) (h u : L l) (lh : turn 0 k=h)
    (uh : u≠h) (uy : u≠turn h 1) :
    coreGate (m:=m) (standardSpec l d hl) k (.long u)=.long u := by
  have cancel := (turn_anchor h (Nat.dvd_lcm_left (l+1) (d+1)) hk lh).1
  have rev : turn (turn u (Nat.lcm (l+1) (d+1)-k)) k=u := by
    rw [turn_plus_comm,cancel]
  rw [coreGate_long _ hk,lh,standard_pivot_rotate hl k h lh,if_neg uh,if_neg uy]
  exact congrArg Pos.long rev

theorem standard_coreGate_short_zero {l d : ℕ} (hl : 0<l) {m k : ℕ}
    (hk : k≤Nat.lcm (l+1) (d+1)) (h : L l) (j : S d) (lh : turn 0 k=h) (sj : turn 0 k=j) :
    coreGate (m:=m) (standardSpec l d hl) k (.short j)=.long (turn h 1) := by
  rw [coreGate_short _ hk,sj,if_pos (Or.inl rfl)]
  change Pos.long (turn (standardSpec l d hl).pivot k)=Pos.long (turn h 1)
  exact congrArg Pos.long (standard_pivot_rotate (d:=d) hl k h lh)

theorem standard_repair_long_bit {l d : ℕ} (hl : 0<l) (hd : 3*q l d≤d+1)
    {m k : ℕ} (hk : k≤Nat.lcm (l+1) (d+1)) (h : L l) (j : S d) (lh : turn 0 k=h) (sj : turn 0 k=j)
    (T : Mask (Pos l d m)) (u : L l) :
    repair (standardSpec l d hl) k h j T (.long u)=
      if u=h then false else if u=turn h 1 then T (.short j) else T (.long u) := by
  by_cases uh : u=h
  · subst u
    rw [if_pos rfl]
    exact repair_long_h_zero _ k h j T hk lh sj
  rw [if_neg uh]
  by_cases uy : u=turn h 1
  · subst u
    rw [if_pos rfl,←standard_coreGate_short_zero hl hk h j lh sj]
    exact repair_read _ hd k h j T hk lh sj (.short j)
      ⟨by simp [Core],by simp,fun E => dup_rot_ne hd j (Pos.short.inj E).symm⟩
  · rw [if_neg uy]
    have R := repair_read (standardSpec l d hl) hd k h j T hk lh sj (.long u)
      ⟨by simp [Core],fun E => uh (Pos.long.inj E),by simp⟩
    rwa [standard_coreGate_long_regular (m:=m) hl hk h u lh uh uy] at R

noncomputable def longMass (T : Mask (Pos l d m)) : ℕ :=
  ∑ u : L l, bitCount (T (.long u))

theorem longMass_le (T : Mask (Pos l d m)) : longMass T≤l+1 := by
  unfold longMass
  have B : (∑ u : L l, bitCount (T (.long u)))≤∑ _ : L l, (1:ℕ) := by
    apply Finset.sum_le_sum
    intro i _
    cases T (.long i) <;> simp [bitCount]
  simpa using B

theorem standard_repair_longMass {l d : ℕ} (hl : 0<l) (hd : 3*q l d≤d+1)
    {m k : ℕ} (hk : k≤Nat.lcm (l+1) (d+1)) (h : L l) (j : S d) (lh : turn 0 k=h) (sj : turn 0 k=j)
    (T : Mask (Pos l d m)) (hole : T (.long h)=false) :
    longMass (repair (standardSpec l d hl) k h j T)+bitCount (T (.long (turn h 1))) =
      longMass T+bitCount (T (.short j)) := by
  classical
  let y := turn h 1
  let X := repair (standardSpec l d hl) k h j T
  have y0 : y≠h := boundary_points_ne hl h
  have Y : X (.long y)=T (.short j) := by
    unfold X
    rw [standard_repair_long_bit hl hd hk h j lh sj T y]
    simp [y0,y]
  have E (u : L l) (ne : u≠y) : X (.long u)=T (.long u) := by
    unfold X
    rw [standard_repair_long_bit hl hd hk h j lh sj]
    by_cases uh : u=h
    · subst u
      simp [hole]
    · rw [if_neg uh,if_neg ne]
  have sum : (∑ u ∈ (Finset.univ : Finset (L l)).erase y, bitCount (X (.long u))) =
      ∑ u ∈ (Finset.univ : Finset (L l)).erase y, bitCount (T (.long u)) := by
    apply Finset.sum_congr rfl
    intro u hu
    rw [E u (Finset.mem_erase.1 hu).1]
  have SX := Finset.sum_erase_add (Finset.univ : Finset (L l)) (fun u => bitCount (X (.long u))) (Finset.mem_univ y)
  have ST := Finset.sum_erase_add (Finset.univ : Finset (L l)) (fun u => bitCount (T (.long u))) (Finset.mem_univ y)
  change longMass X+bitCount (T (.long y))=longMass T+bitCount (T (.short j))
  unfold longMass
  rw [←SX,←ST,sum,Y]
  omega

end ReversalFormal.GeneralGates
