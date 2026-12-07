import ReversalFormal.OddCarrierPhase

namespace ReversalFormal.GeneralGates
open ReversalFormal
open ReversalFormal.CoprimeThree (turn turn_add)
open ReversalFormal.TopBand (bitCount)

structure OddQuiet (T X : Mask (Pos l d m)) (u : L l) (j : S d) : Prop where
  core : CoreOnly X
  sameLong : LongSingle X u
  weight : totalWeight X=totalWeight T
  regular : ∀ s : S d, s≠j → s≠turn j (q l d) → s≠turn j (offset l d) →
    X (.short (turn s (tau d)))=T (.short s)
  nextChain : ∀ (i : Fin m) (H : i.val+1<m), X (.chain ⟨i.val+1,H⟩)=T (.chain i)
  tail : ∀ (i : Fin m), i.val+1=m → X (.short (turn (turn j (offset l d)) (tau d)))=T (.chain i)

/-- A legal zero-pair inverse gate at two empty long sites preserves
the long singleton and shifts each ordinary short carrier. -/
theorem odd_quiet_step {l d : ℕ} (hl : 0<l) (hd : 3*q l d≤d+1)
    (wide : 3*q l d≤l+1) (T : Mask (Pos l d m)) (Tc : CoreOnly T)
    (u : L l) (T1 : LongSingle T u) (j : S d)
    (a : T (.short j)=false) (b : T (.short (turn j (q l d)))=false) :
    ∃ X, BackStep (standardSpec l d hl) T X ∧ OddQuiet T X u j := by
  let P := standardSpec l d hl
  obtain ⟨h,M,hu,yu⟩ := unique_one_neutral_anchor wide j u
  obtain ⟨k,K,lh,sj⟩ := (phase_iff h j).1 M
  have K' := Nat.le_of_lt K
  have Hz : T (.long h)=false := (T1 h).trans (decide_eq_false hu)
  have tie := a.trans b.symm
  let X := repair P k h j T
  refine ⟨X,repair_actual P hd k h j T K' lh sj Tc Hz tie,
    ⟨repair_coreOnly P k h j T K' lh sj,?_,?_,?_,?_,?_⟩⟩
  · intro x
    have L := standard_repair_long_bit hl hd K' h j lh sj T x
    change X (.long x)=_ at L
    rw [L,a]
    by_cases H : x=h
    · subst x; simp [hu,oneAt]
    · by_cases Y : x=turn h 1
      · subst x; simp [H,yu,oneAt]
      · rw [if_neg H,if_neg Y,T1]
  · have W := repair_weight P hd k h j T K' lh sj Tc Hz tie
    rwa [a,show bitCount false=0 from rfl,Nat.add_zero] at W
  · exact repair_short_regular P hd K' h j lh sj T
  · exact repair_chain_succ P hd K' h j lh sj T
  · exact repair_splice_tail P hd K' h j lh sj T

/-- If a long singleton has any additional one, a finite neutral prefix
can always make some short-circle bit one. -/
theorem odd_wait_short_nonempty {l d : ℕ} (hl : 0<l) (hd : 3*q l d≤d+1)
    (wide : 3*q l d≤l+1) (T : Mask (Pos l d m)) (Tc : CoreOnly T)
    (u : L l) (T1 : LongSingle T u) (many : 1<totalWeight T) :
    ∃ X, BackStep (standardSpec l d hl) T X ∧ CoreOnly X ∧ LongSingle X u ∧
      totalWeight X=totalWeight T ∧ ∃ s : S d, X (.short s)=true := by
  classical
  let P := standardSpec l d hl
  have tailRun (n : ℕ) : ∀ (T : Mask (Pos l d m)) (i : Fin m), m-(i.val+1)=n →
      CoreOnly T → LongSingle T u → T (.chain i)=true →
      ∃ X, BackStep P T X ∧ CoreOnly X ∧ LongSingle X u ∧
        totalWeight X=totalWeight T ∧ ∃ s : S d, X (.short s)=true := by
    induction n with
    | zero =>
      intro T i I Tc T1 bit
      by_cases H : ∃ s : S d, T (.short s)=true
      · exact ⟨T,⟨[],rfl⟩,Tc,T1,rfl,H⟩
      have no (s : S d) : T (.short s)=false := Bool.eq_false_of_not_eq_true (fun E => H ⟨s,E⟩)
      have last : i.val+1=m := by have := i.isLt; omega
      obtain ⟨X,TX,Q⟩ := odd_quiet_step hl hd wide T Tc u T1 0 (no _) (no _)
      exact ⟨X,TX,Q.core,Q.sameLong,Q.weight,_,(Q.tail i last).trans bit⟩
    | succ n ih =>
      intro T i I Tc T1 bit
      by_cases H : ∃ s : S d, T (.short s)=true
      · exact ⟨T,⟨[],rfl⟩,Tc,T1,rfl,H⟩
      have no (s : S d) : T (.short s)=false := Bool.eq_false_of_not_eq_true (fun E => H ⟨s,E⟩)
      have M : i.val+1<m := by omega
      obtain ⟨V,TV,Q⟩ := odd_quiet_step hl hd wide T Tc u T1 0 (no _) (no _)
      obtain ⟨X,VX,Xc,X1,E,hit⟩ := ih V ⟨i.val+1,M⟩ (by change m-(i.val+1+1)=n; omega)
        Q.core Q.sameLong ((Q.nextChain i M).trans bit)
      exact ⟨X,TV.trans P VX,Xc,X1,E.trans Q.weight,hit⟩
  obtain ⟨s,H⟩|⟨i,H⟩ := total_singleton_or_off T Tc u T1 many
  · exact ⟨T,⟨[],rfl⟩,Tc,T1,rfl,s,H⟩
  · exact tailRun _ T i rfl Tc T1 H

/-- When q>1, the splice is in a different phase; one marked site therefore
advances by a unit, unless an already usable one-pair appears. -/
theorem odd_walk_or_pair {l d : ℕ} (hl : 0<l) (hd : 3*q l d≤d+1)
    (wide : 3*q l d≤l+1) (odd : Odd ((d+1)/q l d)) (hq : 1<q l d)
    (tau1 : tau d=1) (u : L l)
    (n : ℕ) (T : Mask (Pos l d m)) (Tc : CoreOnly T) (T1 : LongSingle T u)
    (s : S d) (mark : T (.short s)=true) :
    ∃ X, BackStep (standardSpec l d hl) T X ∧ CoreOnly X ∧ LongSingle X u ∧
      totalWeight X=totalWeight T ∧ (ShortPair X ∨ X (.short (turn s n))=true) := by
  classical
  let P := standardSpec l d hl
  induction n generalizing T s with
  | zero => exact ⟨T,⟨[],rfl⟩,Tc,T1,rfl,Or.inr (by simpa using mark)⟩
  | succ n ih =>
    by_cases H : ShortPair T
    · exact ⟨T,⟨[],rfl⟩,Tc,T1,rfl,Or.inl H⟩
    obtain ⟨j,M,a,b⟩ := zero_pair_in_class odd T H s
    obtain ⟨V,TV,Q⟩ := odd_quiet_step hl hd wide T Tc u T1 j a b
    have n0 : s≠j := fun E => Bool.noConfusion ((E ▸ mark).symm.trans a)
    have nq : s≠turn j (q l d) := fun E => Bool.noConfusion ((E ▸ mark).symm.trans b)
    have no : s≠turn j (offset l d) := by
      intro E
      exact short_splice_other_phase hq j ((congrArg (fun w : S d => w.val%q l d) E).symm.trans M.symm)
    have bit := (Q.regular s n0 nq no).trans mark
    rw [tau1] at bit
    obtain ⟨W,VW,Wc,Wl,wt,g⟩ := ih V Q.core Q.sameLong (turn s 1) bit
    refine ⟨W,TV.trans P VW,Wc,Wl,wt.trans Q.weight,g.imp id ?_⟩
    intro G
    rwa [turn_add,Nat.add_comm 1 n] at G

theorem odd_align_or_pair {l d : ℕ} (hl : 0<l) (hd : 3*q l d≤d+1)
    (wide : 3*q l d≤l+1) (odd : Odd ((d+1)/q l d)) (tau1 : tau d=1)
    (u h : L l) (T : Mask (Pos l d m)) (Tc : CoreOnly T) (T1 : LongSingle T u)
    (s : S d) (mark : T (.short s)=true) :
    ∃ X, BackStep (standardSpec l d hl) T X ∧ CoreOnly X ∧ LongSingle X u ∧
      totalWeight X=totalWeight T ∧
      (ShortPair X ∨ ∃ x : S d, h.val≡x.val [MOD q l d] ∧ X (.short x)=true) := by
  let P := standardSpec l d hl
  by_cases H : 1<q l d
  · let a := q l d
    have ap : 0<a := Nat.gcd_pos_of_pos_left _ (by omega)
    have ad : a≤d+1 := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)
    let x : S d := ⟨h.val%a,(Nat.mod_lt _ ap).trans_le ad⟩
    have M : h.val≡x.val [MOD a] := by change h.val%a=(h.val%a)%a; simp
    obtain ⟨n,N⟩ := shift_to s x
    obtain ⟨W,TW,Wc,Wl,p,Z⟩ := odd_walk_or_pair hl hd wide odd H tau1 u n T Tc T1 s mark
    refine ⟨W,TW,Wc,Wl,p,Z.imp id ?_⟩
    intro X
    exact ⟨x,M,N ▸ X⟩
  · have ap : 0<q l d := Nat.gcd_pos_of_pos_left _ (by omega)
    have E : q l d=1 := by omega
    have M : h.val≡s.val [MOD q l d] := by rw [E]; simp [Nat.ModEq,Nat.mod_one]
    exact ⟨T,⟨[],rfl⟩,Tc,T1,rfl,Or.inr ⟨s,M,mark⟩⟩

end ReversalFormal.GeneralGates
