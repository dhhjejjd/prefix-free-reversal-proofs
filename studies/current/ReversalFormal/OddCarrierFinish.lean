import ReversalFormal.OddCarrierSwitch

namespace ReversalFormal.GeneralGates
open ReversalFormal
open ReversalFormal.CoprimeThree (turn)
open ReversalFormal.TopBand (bitCount)
open ReversalFormal.ExitObstructions (occupied mem_occupied)

theorem longMass_pos_of_bit (T : Mask (Pos l d m)) (u : L l) (H : T (.long u)=true) :
    0<longMass T := by
  classical
  rw [longMass_eq_occupied]
  exact Finset.card_pos.2 ⟨u,mem_occupied.2 H⟩

theorem longMass_has_hole (T : Mask (Pos l d m)) (H : longMass T<l+1) :
    ∃ u : L l, T (.long u)=false := by
  classical
  by_contra! N
  have ones (u : L l) : T (.long u)=true := Bool.eq_true_of_not_eq_false (N u)
  have E : longMass T=l+1 := by unfold longMass; simp [ones,bitCount]
  omega

/-- One pair of adjacent short ones can always reduce total weight when the
long part is empty or a singleton. The new long part has one or two ones. -/
theorem odd_drop_pair {l d : ℕ} (hl : 0<l) (hd : 3*q l d≤d+1) (wide : 3*q l d≤l+1)
    (T : Mask (Pos l d m)) (Tc : CoreOnly T)
    (Lt : LongZero T ∨ ∃ u : L l, LongSingle T u) (pair : ShortPair T) :
    ∃ X, BackStep (standardSpec l d hl) T X ∧ CoreOnly X ∧
      1≤longMass X ∧ longMass X≤2 ∧ totalWeight X+1=totalWeight T := by
  let P := standardSpec l d hl
  obtain ⟨j,a,b⟩ := pair
  have phase : ∃ h : L l, h.val≡j.val [MOD q l d] ∧ T (.long h)=false := by
    rcases Lt with H|⟨u,H⟩
    · obtain ⟨h,M⟩ := wide_phase_choice (0:L l) j
      exact ⟨h,M,H h⟩
    · obtain ⟨h,M,U,_⟩ := choose_long_phase_avoiding wide j u u
      exact ⟨h,M,(H h).trans (decide_eq_false U)⟩
  obtain ⟨h,M,h0⟩ := phase
  obtain ⟨k,K,lh,sj⟩ := (phase_iff h j).1 M
  have K' := Nat.le_of_lt K
  let X := repair P k h j T
  have tie : T (.short j)=T (.short (turn j (q l d))) := a.trans b.symm
  refine ⟨X,repair_actual P hd k h j T K' lh sj Tc h0 tie,
    repair_coreOnly P k h j T K' lh sj,?_,?_,?_⟩
  · apply longMass_pos_of_bit X (turn h 1)
    have L := standard_repair_long_bit hl hd K' h j lh sj T (turn h 1)
    change X (.long (turn h 1))=_ at L
    rw [if_neg (boundary_points_ne hl h),if_pos rfl] at L
    exact L.trans a
  · have g : longMass T≤1 := by
      rcases Lt with H|⟨u,H⟩
      · rw [longZero_mass T H]; decide
      · rw [longSingle_mass T u H]
    have E := standard_repair_longMass hl hd K' h j lh sj T h0
    rw [a,show bitCount true=1 from rfl] at E
    change longMass X+bitCount (T (.long (turn h 1)))=longMass T+1 at E
    omega
  · have W := repair_weight P hd k h j T K' lh sj Tc h0 tie
    rwa [a,show bitCount true=1 from rfl] at W

theorem odd_reduce_long_single {l d : ℕ} (hl : 0<l) (hd : 3*q l d≤d+1)
    (wide : 3*q l d≤l+1) (odd : Odd ((d+1)/q l d)) (tau1 : tau d=1)
    (T : Mask (Pos l d m)) (Tc : CoreOnly T)
    (u : L l) (L1 : LongSingle T u) (many : 1<totalWeight T) :
    ∃ X, BackStep (standardSpec l d hl) T X ∧ CoreOnly X ∧
      1≤longMass X ∧ longMass X≤2 ∧ totalWeight X+1=totalWeight T := by
  let P := standardSpec l d hl
  by_cases pair : ShortPair T
  · exact odd_drop_pair hl hd wide T Tc (Or.inr ⟨u,L1⟩) pair
  obtain ⟨V,TV,Vc,Vl,wV,s,s1⟩ := odd_wait_short_nonempty hl hd wide T Tc u L1 many
  obtain ⟨h,hu⟩ := long_prev u
  obtain ⟨W,VW,Wc,Wl,wW,H⟩ := odd_align_or_pair hl hd wide odd tau1 u h V Vc Vl s s1
  have total : totalWeight W=totalWeight T := wW.trans wV
  have TW : BackStep P T W := TV.trans P VW
  rcases H with pair|⟨x,ph,x1⟩
  · obtain ⟨X,WX,Xc,L,U,t⟩ := odd_drop_pair hl hd wide W Wc (Or.inr ⟨u,Wl⟩) pair
    exact ⟨X,TW.trans P WX,Xc,L,U,t.trans total⟩
  · by_cases pair : ShortPair W
    · obtain ⟨X,WX,Xc,L,U,t⟩ := odd_drop_pair hl hd wide W Wc (Or.inr ⟨u,Wl⟩) pair
      exact ⟨X,TW.trans P WX,Xc,L,U,t.trans total⟩
    obtain ⟨z,M,z1,z0,z00⟩ := sparse_triple_in_class odd W pair x x1
    have phz : h.val≡z.val [MOD q l d] := ph.trans M.symm
    have W1 : LongSingle W (turn h 1) := hu.symm ▸ Wl
    obtain ⟨B,WB,Bc,B0,Bpair,Bw⟩ := odd_switch_triple hl hd tau1 h z phz W Wc W1 z1 z0 z00
    obtain ⟨X,BX,Xc,L,U,t⟩ := odd_drop_pair hl hd wide B Bc (Or.inl B0) Bpair
    exact ⟨X,(TW.trans P WB).trans P BX,Xc,L,U,t.trans (Bw.trans total)⟩

/-- Add one free long bit to a pure sparse target without changing its
ordinary inverse gate image. -/
theorem odd_seed_long {l d : ℕ} (hl : 0<l) (hd : 3*q l d≤d+1)
    (odd : Odd ((d+1)/q l d)) (T : Mask (Pos l d m)) (Tc : CoreOnly T)
    (zero : LongZero T) (sparse : ¬ShortPair T) :
    ∃ X, BackStep (standardSpec l d hl) T X ∧ CoreOnly X ∧
      LongSingle X (0:L l) ∧ totalWeight X=totalWeight T+1 := by
  let P := standardSpec l d hl
  let h : L l := 0
  obtain ⟨j,M,H⟩ := odd_phase_pair T h odd
  have a : T (.short j)=false := Bool.eq_false_of_not_eq_true (fun E => sparse ⟨j,E,H.symm.trans E⟩)
  obtain ⟨k,K,lh,sj⟩ := (phase_iff h j).1 M
  have K' := Nat.le_of_lt K
  let Y := repair P k h j T
  let X := light Y h
  refine ⟨X,repair_actual_light P hd k h j T K' lh sj Tc (zero h) H,
    light_core Y h (repair_coreOnly P k h j T K' lh sj),?_,?_⟩
  · intro x
    by_cases E : x=h
    · rw [E]
      exact (light_true Y h).trans (by simp [h])
    have L := standard_repair_long_bit hl hd K' h j lh sj T x
    change Y (.long x)=_ at L
    have Z : Y (.long x)=false := by
      rw [L,if_neg E,a,zero]
      split <;> rfl
    exact (light_off Y h _ (fun J => E (Pos.long.inj J))).trans (Z.trans (decide_eq_false E).symm)
  · have wy := repair_weight P hd k h j T K' lh sj Tc (zero h) H
    rw [a,show bitCount false=0 from rfl,Nat.add_zero] at wy
    exact (light_weight Y h (repair_long_h_zero P k h j T K' lh sj)).trans (congrArg (·+1) wy)

/-- At long weight two, an ordinary mixed descent either decreases total
weight or leaves a long singleton and preserves total weight. -/
theorem mass_two_descend {l d : ℕ} (large : 2<l+1) (hl : 0<l)
    (hd : 3*q l d≤d+1) (odd : Odd ((d+1)/q l d))
    (T : Mask (Pos l d m)) (Tc : CoreOnly T) (two : longMass T=2) :
    ∃ X, BackStep (standardSpec l d hl) T X ∧ CoreOnly X ∧
      (∃ h : L l, X (.long h)=false) ∧
      (totalWeight X<totalWeight T ∨ totalWeight X=totalWeight T ∧ longMass X=1) := by
  let P := standardSpec l d hl
  obtain ⟨h,H,y⟩ := long_boundary T (longMass_pos_one T (by omega)) (longMass_has_hole T (by omega))
  obtain ⟨j,M,tie⟩ := odd_phase_pair T h odd
  obtain ⟨k,K,lh,sj⟩ := (phase_iff h j).1 M
  have K' := Nat.le_of_lt K
  let X := repair P k h j T
  refine ⟨X,repair_actual P hd k h j T K' lh sj Tc H tie,repair_coreOnly P k h j T K' lh sj,
    ⟨h,repair_long_h_zero P k h j T K' lh sj⟩,?_⟩
  have W := repair_weight P hd k h j T K' lh sj Tc H tie
  have L := standard_repair_longMass hl hd K' h j lh sj T H
  rw [y,two] at L
  cases E : T (.short j)
  · rw [E,show bitCount false=0 from rfl,Nat.add_zero] at W
    rw [E,show bitCount true=1 from rfl,show bitCount false=0 from rfl,Nat.add_zero] at L
    exact Or.inr ⟨W,by change longMass X+1=2 at L; omega⟩
  · rw [E,show bitCount true=1 from rfl] at W
    change totalWeight X+1=totalWeight T at W
    exact Or.inl (by omega)

theorem odd_remaining_pure {l d : ℕ} (hl : 0<l) (hd : 3*q l d≤d+1)
    (wide : 3*q l d≤l+1) (odd : Odd ((d+1)/q l d)) (tau1 : tau d=1)
    (m : ℕ) : RemainingPure (standardSpec l d hl) m := by
  let P := standardSpec l d hl
  intro T Tc Z high no
  have sparse : ¬ShortPair T := fun ⟨j,a,b⟩ => no j ⟨a,b⟩
  obtain ⟨U,TU,Uc,U1,wtU⟩ := odd_seed_long hl hd odd T Tc Z sparse
  obtain ⟨V,UV,Vc,Vp,Vb,wtV⟩ := odd_reduce_long_single hl hd wide odd tau1 U Uc 0 U1 (by omega)
  have Wv : totalWeight V=totalWeight T := by omega
  have TV := TU.trans P UV
  have large : 2<l+1 := by
    have p : 0<q l d := Nat.gcd_pos_of_pos_left _ (by omega)
    omega
  have complete (S : Mask (Pos l d m)) (TS : BackStep P T S) (Sc : CoreOnly S)
      (wS : totalWeight S=totalWeight T) (Sm : longMass S=1) :
      ∃ X, CoreOnly X ∧ (∃ h : L l, X (.long h)=false) ∧ BackStep P T X ∧
        GeneralRank X<GeneralRank T := by
    obtain ⟨u,Su⟩ := longMass_one_single S Sm
    obtain ⟨X,SX,Xc,_,Xb,W⟩ := odd_reduce_long_single hl hd wide odd tau1 S Sc u Su (by omega)
    exact ⟨X,Xc,longMass_has_hole X (by omega),TS.trans P SX,generalRank_weight_lt (by omega)⟩
  apply Or.inr
  by_cases m1 : longMass V=1
  · exact complete V TV Vc Wv m1
  have m2 : longMass V=2 := by omega
  obtain ⟨X,VX,Xc,Xh,H⟩ := mass_two_descend large hl hd odd V Vc m2
  rcases H with lo|⟨same,M⟩
  · exact ⟨X,Xc,Xh,TV.trans P VX,generalRank_weight_lt (by omega)⟩
  · exact complete X (TV.trans P VX) Xc (same.trans Wv) M

end ReversalFormal.GeneralGates
