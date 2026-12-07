import ReversalFormal.MixedEvenInfinite

namespace ReversalFormal.GeneralGates
open ReversalFormal
open ReversalFormal.CoprimeThree (turn turn_add turn_zero turn_inj)

abbrev freeShort (l d m : Nat) : Pos l d m := .short (turn (dup l d) (tau d))
abbrev tiedShort (l d m : Nat) : Pos l d m := .short (turn 0 (tau d))

/-- The two unread bits are set to a hole and a matching short neighbour. -/
def canonicalPhase (Y : Mask (Pos l d m)) : Mask (Pos l d m) := fun x =>
  if x=.long 0 then false else if x=freeShort l d m then Y (tiedShort l d m) else Y x

theorem canonicalPhase_core (Y : Mask (Pos l d m)) (C : CoreOnly Y) :
    CoreOnly (canonicalPhase Y) := by exact C

theorem gate_misses_long_zero (P : Spec l d) (x : Pos l d m) :
    gate P x≠.long 0 := by
  have aux (u : L l) (ne : u≠0) : P.perm.toFun u≠0 := fun E =>
    ne (iso_inj P.perm (E.trans P.fixes_zero.symm))
  cases x with
  | long u =>
    by_cases ne : u=0 <;> by_cases p : u=P.pivot <;> simp_all [gate]
  | short u =>
    by_cases s : u=0 ∨ u=dup l d
    · simpa [gate,s] using aux P.pivot P.pivot_ne_zero
    · by_cases c : u=splice l d
      · rw [gate,if_neg s,if_pos c]; by_cases hm : 0<m <;> simp [chainHead,hm]
      · simp [gate,s,c]
  | chain u => by_cases c : u.val+1<m <;> simp [gate,nextChain,c]
  | finish | dead => simp [gate]

theorem gate_misses_short_dup (P : Spec l d) (hd : 3*q l d≤d+1) (x : Pos l d m) :
    gate P x≠freeShort l d m := fun E =>
  ((gate_short_incoming P m hd (dup l d) (basic_distinct hd).1 x).1 E).1 rfl

theorem canonicalPhase_gate (P : Spec l d) (hd : 3*q l d≤d+1)
    (Y : Mask (Pos l d m)) : back P (canonicalPhase Y)=back P Y := by
  funext x
  simp [back,canonicalPhase,gate_misses_long_zero P x,gate_misses_short_dup P hd x]

theorem gate_image_else (P : Spec l d) (hd : 3*q l d≤d+1)
    (z : Pos l d m) (C : Core z) (l0 : z≠.long 0) (sd : z≠freeShort l d m) :
    ∃ x, gate P x=z := by
  cases z with
  | finish | dead => simp [Core] at C
  | long u =>
    let v := P.perm.invFun u
    have vu : P.perm.toFun v=u := P.perm.right_inv _
    have v0 : v≠0 := by
      intro E
      apply l0
      rw [←vu,E,P.fixes_zero]
    by_cases vp : v=P.pivot
    · exact ⟨.short 0,by rw [←vu,vp]; simp [gate]⟩
    · exact ⟨.long v,by simp [gate,v0,vp,vu]⟩
  | short u =>
    obtain ⟨v,V⟩ := (Finite.surjective_of_injective
      (fun _ _ E => turn_inj (tau d) E) : Function.Surjective (fun x : S d => turn x (tau d))) u
    by_cases v0 : v=0
    · subst v; exact ⟨.long P.pivot,by simpa [gate,P.pivot_ne_zero] using congrArg (Pos.short (l:=l) (m:=m)) V⟩
    · have vd : v≠dup l d := fun E => sd (by rw [←V,E])
      exact ⟨shortPre m v,(gate_short_incoming P m hd v v0 _).2 ⟨vd,rfl⟩ |>.trans (congrArg Pos.short V)⟩
  | chain u =>
    by_cases u0 : u.val=0
    · have M : 0<m := by have := u.isLt; omega
      have E : (⟨0,M⟩ : Fin m)=u := Fin.ext u0.symm
      refine ⟨.short (splice l d),?_⟩
      rw [gate,if_neg (fun H => H.elim (basic_distinct hd).2.2.2.1 (basic_distinct hd).2.2.2.2),
        if_pos rfl,chainHead,dif_pos M,E]
    · let v : Fin m := ⟨u.val-1,by have := u.isLt; omega⟩
      have D : v.val+1=u.val := by dsimp [v]; omega
      have V : v.val+1<m := D ▸ u.isLt
      refine ⟨.chain v,?_⟩
      rw [gate,nextChain,dif_pos V]
      exact congrArg Pos.chain (Fin.ext D)

/-- All preimages of a base gate have one and the same canonical form. -/
theorem canonicalPhase_unique (P : Spec l d) (hd : 3*q l d≤d+1)
    (X Y : Mask (Pos l d m)) (Xc : CoreOnly X) (Yc : CoreOnly Y)
    (E : back P X=back P Y) : canonicalPhase X=canonicalPhase Y := by
  have agree (z : Pos l d m) (l0 : z≠.long 0) (sd : z≠freeShort l d m) : X z=Y z := by
    by_cases C : Core z
    · obtain ⟨u,U⟩ := gate_image_else P hd z C l0 sd
      have V := congrFun E u
      change X (gate P u)=Y (gate P u) at V
      rwa [U] at V
    · rcases not_and_or.1 (show ¬(z≠.finish ∧ z≠.dead) from C) with F|D
      · rw [not_not] at F
        rw [F,Xc.1,Yc.1]
      · rw [not_not] at D
        rw [D,Xc.2,Yc.2]
  have tied_ne : tiedShort l d m ≠ freeShort l d m := fun H =>
    (basic_distinct hd).1 ((turn_inj _ (Pos.short.inj H)).symm)
  funext x
  by_cases L : x=.long 0
  · simp [canonicalPhase,L]
  by_cases S : x=freeShort l d m
  · simpa [canonicalPhase,L,S] using agree (tiedShort l d m) (by simp) tied_ne
  · simpa [canonicalPhase,L,S] using agree x L S

private theorem phaseWitness (T : Mask (Pos l d m)) :
    HasLocalPhase T ↔ ∃ (x : L l) (y : S d),
      x.val≡y.val [MOD q l d] ∧ T (.long x)=false ∧
      T (.short y)=T (.short (turn y (q l d))) := by
  constructor
  · rintro ⟨k,A,B⟩
    refine ⟨turn 0 k,turn 0 k,?_,A,?_⟩
    · change ((0+k)%(l+1))%q l d=((0+k)%(d+1))%q l d
      unfold q
      rw [Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left (l+1) (d+1)),
        Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right (l+1) (d+1))]
    · rw [turn_plus_comm 0 k (q l d)]
      exact B
  · rintro ⟨x,y,C,H,E⟩
    obtain ⟨k,_,lh,sj⟩ := (phase_iff x y).1 C
    have B : turn (dup l d) k=turn y (q l d) := by rw [turn_plus_comm,sj]
    refine ⟨k,?_⟩
    unfold bothPhase
    rw [lh,sj,B]
    exact ⟨H,E⟩

/-- Setting the unread bits this way can only help the local phase test. -/
theorem canonicalPhase_preserves (hd : 3*q l d≤d+1) (Y : Mask (Pos l d m))
    (H : HasLocalPhase Y) : HasLocalPhase (canonicalPhase Y) := by
  obtain ⟨x,y,M,X,U⟩ := (phaseWitness Y).1 H
  let a : S d := turn 0 (tau d)
  let b : S d := turn a (q l d)
  have B : b=turn (dup l d) (tau d) := turn_plus_comm 0 (tau d) (q l d)
  have BA : b.val≡a.val [MOD q l d] := short_step_same_phase (l:=l) a
  have nab : a≠b := (dup_rot_ne hd a).symm
  have Xc : canonicalPhase Y (.long x)=false := by
    by_cases e : x=0 <;> simp [canonicalPhase,e,X]
  apply (phaseWitness _).2
  by_cases my : y.val≡a.val [MOD q l d]
  · refine ⟨x,a,M.trans my,Xc,?_⟩
    have n : (.short a : Pos l d m)≠freeShort l d m := fun E => nab ((Pos.short.inj E).trans B.symm)
    have bE : (.short b : Pos l d m)=freeShort l d m := congrArg Pos.short B
    change canonicalPhase Y (.short a)=canonicalPhase Y (.short b)
    simp [canonicalPhase,n,bE,a]
  · refine ⟨x,y,M,Xc,?_⟩
    have ny : (.short y : Pos l d m)≠freeShort l d m := fun E =>
      my (show y.val≡a.val [MOD q l d] by rw [(Pos.short.inj E).trans B.symm]; exact BA)
    have ne : let j := turn y (q l d); (.short j : Pos l d m)≠freeShort l d m := fun E =>
      my ((short_step_same_phase (l:=l) y).symm.trans
        (show (turn y (q l d)).val≡a.val [MOD q l d] by rw [(Pos.short.inj E).trans B.symm]; exact BA))
    simpa [canonicalPhase,ny,ne] using U


private def gateRows (l d m : Nat) : List (Pos l d m) :=
  ((List.finRange (l+1)).map Pos.long ++ (List.finRange (d+1)).map Pos.short) ++
    (List.finRange m).map Pos.chain

private def readRows (P : Spec l d) (T : Mask (Pos l d m)) (z : Pos l d m) : Bool :=
  (gateRows l d m).any (fun x => T x && decide (x ≠ .long 0) &&
    decide (x ≠ .short (dup l d)) && decide (gate P x=z))

private theorem readRows_true (P : Spec l d) (T : Mask (Pos l d m)) (z : Pos l d m) :
    readRows P T z=true ↔ ∃ x, T x=true ∧ Retained 0 (dup l d) x ∧ gate P x=z := by
  have M (x : Pos l d m) : x∈gateRows l d m ↔ Core x := by
    cases x <;> simp [gateRows,Core]
  simp only [readRows,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,M,Retained]
  constructor
  · rintro ⟨x,C,⟨⟨t,h⟩,s⟩,e⟩
    exact ⟨x,t,⟨C,h,s⟩,e⟩
  · rintro ⟨x,t,⟨C,h,s⟩,e⟩
    exact ⟨x,C,⟨⟨t,h⟩,s⟩,e⟩

private theorem readRows_core (P : Spec l d) (T : Mask (Pos l d m)) : CoreOnly (readRows P T) := by
  have V (z : Pos l d m) (N : ¬Core z) : readRows P T z=false := by
    apply Bool.eq_false_iff.2
    intro H
    obtain ⟨x,_,R,E⟩ := (readRows_true P T z).1 H
    exact N (E ▸ base_retained_core P x R)
  exact ⟨V _ (by simp [Core]),V _ (by simp [Core])⟩

/-- A single executable canonical predecessor computed by reading the gate rows. -/
def canonicalCandidate (P : Spec l d) (T : Mask (Pos l d m)) : Mask (Pos l d m) :=
  canonicalPhase (readRows P T)

theorem canonicalCandidate_core (P : Spec l d) (T : Mask (Pos l d m)) :
    CoreOnly (canonicalCandidate P T) := canonicalPhase_core _ (readRows_core P T)

theorem canonicalCandidate_actual (P : Spec l d) (hd : 3*q l d≤d+1)
    (T : Mask (Pos l d m)) (C : CoreOnly T) (A : bothPhase T 0) :
    back P (canonicalCandidate P T)=T := by
  unfold canonicalCandidate
  rw [canonicalPhase_gate P hd]
  have read (x : Pos l d m) (R : Retained 0 (dup l d) x) : readRows P T (gate P x)=T x := by
    apply Bool.eq_iff_iff.2
    rw [readRows_true]
    constructor
    · rintro ⟨y,Y,S,E⟩
      rwa [base_retained_inj P hd y x S R E] at Y
    · exact fun X => ⟨x,X,R,rfl⟩
  funext z
  change readRows P T (gate P z)=T z
  by_cases K : Core z
  · have A0 : T (.long 0)=false := by simpa [bothPhase] using A.1
    by_cases L : z=.long 0
    · rw [L,gate,if_pos rfl,A0]
      exact (readRows_core P T).1
    by_cases S : z=.short (dup l d)
    · have E : gate P (.short (dup l d))=gate P (.short 0 : Pos l d m) := by simp [gate]
      have tie : T (.short 0)=T (.short (dup l d)) := by simpa [bothPhase] using A.2
      rw [S,E,←tie]
      exact read _ ⟨by simp [Core],by simp,fun N => (basic_distinct hd).1 (Pos.short.inj N).symm⟩
    exact read z ⟨K,L,S⟩
  · rcases not_and_or.1 (show ¬(z≠.finish ∧ z≠.dead) from K) with F|D
    · rw [not_not] at F
      rw [F,C.1]
      exact (readRows_core P T).2
    · rw [not_not] at D
      rw [D,C.2]
      exact (readRows_core P T).2

/-- Exact two-step local test in the unrotated frame: among the four possible
assignments to unread bits, checking the canonical one is necessary and sufficient. -/
theorem canonicalCandidate_iff (P : Spec l d) (hd : 3*q l d≤d+1)
    (T : Mask (Pos l d m)) (C : CoreOnly T) (A : bothPhase T 0) :
    HasLocalPhase (canonicalCandidate P T) ↔
      ∃ Y, CoreOnly Y ∧ back P Y=T ∧ HasLocalPhase Y := by
  constructor
  · exact fun H => ⟨_,canonicalCandidate_core P T,canonicalCandidate_actual P hd T C A,H⟩
  · rintro ⟨Y,Yc,E,H⟩
    have J := canonicalPhase_unique P hd (readRows P T) Y (readRows_core P T) Yc
      ((canonicalPhase_gate P hd _).symm.trans ((canonicalCandidate_actual P hd T C A).trans E.symm))
    change canonicalCandidate P T=canonicalPhase Y at J
    rw [J]
    exact canonicalPhase_preserves hd Y H


private abbrev period (l d : Nat) := Nat.lcm (l+1) (d+1)

private theorem rotate_cancel (T : Mask (Pos l d m)) (k : Fin (period l d)) :
    rotated (rotated T (period l d-k.val)) k.val=T ∧
    rotated (rotated T k.val) (period l d-k.val)=T := by
  have E : k.val+(period l d-k.val)=period l d := Nat.add_sub_of_le (Nat.le_of_lt k.isLt)
  have F : (period l d-k.val)+k.val=period l d := by rw [Nat.add_comm,E]
  have p : rotated T (period l d)=T := funext (fun z => congrArg T (coreTurn_period z))
  exact ⟨by rw [rotated_comp,E,p],by rw [rotated_comp,F,p]⟩

private theorem rotated_core (T : Mask (Pos l d m)) (C : CoreOnly T) (k : Nat) :
    CoreOnly (rotated T k) := C

private def phaseBit (T : Mask (Pos l d m)) (k : Nat) : Bool :=
  !T (.long (turn 0 k)) && (T (.short (turn 0 k)) == T (.short (turn (dup l d) k)))

@[simp] private theorem phaseBit_true (T : Mask (Pos l d m)) (k : Nat) :
    phaseBit T k=true ↔ bothPhase T k := by simp [phaseBit,bothPhase]

def phaseCheck (T : Mask (Pos l d m)) : Bool :=
  (List.finRange (period l d)).any (fun k => phaseBit T k.val)

@[simp] theorem phaseCheck_true (T : Mask (Pos l d m)) :
    phaseCheck T=true ↔ HasLocalPhase T := by
  rw [local_phase_iff_small]
  simp [phaseCheck,List.any_eq_true]

/-- At most lcm(L,D) canonical masks are inspected. No search over free bits. -/
def twoStepCheck (P : Spec l d) (T : Mask (Pos l d m)) : Bool :=
  (List.finRange (period l d)).any (fun k =>
    let U := rotated T (period l d-k.val)
    phaseBit U 0 && phaseCheck (canonicalCandidate P U))

/-- The executable test detects exactly whether there is a rotated ordinary gate
predecessor satisfying the previously proved local necessity. -/
theorem twoStepCheck_iff (P : Spec l d) (hd : 3*q l d≤d+1)
    (T : Mask (Pos l d m)) (C : CoreOnly T) :
    twoStepCheck P T=true ↔
      ∃ (Y : Mask (Pos l d m)) (k : Nat), CoreOnly Y ∧
        T=rotated (back P Y) k ∧ HasLocalPhase Y := by
  simp only [twoStepCheck,List.any_eq_true,List.mem_finRange,true_and,
    Bool.and_eq_true,phaseBit_true,phaseCheck_true]
  constructor
  · rintro ⟨k,A,H⟩
    let U := rotated T (period l d-k.val)
    obtain ⟨Y,Yc,E,L⟩ := (canonicalCandidate_iff P hd U (rotated_core _ C _) A).1 H
    exact ⟨Y,k.val,Yc,by rw [E]; exact (rotate_cancel T k).1.symm,L⟩
  · rintro ⟨Y,k,Yc,E,L⟩
    let a : Fin (period l d) := ⟨k%(period l d),Nat.mod_lt _ (Nat.lcm_pos (by omega) (by omega))⟩
    have E' : T=rotated (back P Y) a.val := E.trans (rotated_mod (back P Y) k)
    have U : rotated T (period l d-a.val)=back P Y := by rw [E']; exact (rotate_cancel (back P Y) a).2
    have A : bothPhase (back P Y) 0 := phase_b_after_core P Y Yc
    refine ⟨a,?_⟩
    rw [U]
    exact ⟨A,(canonicalCandidate_iff P hd _ (core_pre P false Yc) A).2 ⟨Y,Yc,rfl,L⟩⟩

theorem twoStepCheck_necessary {l d m : Nat} (hl : 0<l) (P : Spec l d)
    (hd : 3*q l d≤d+1) (T : Mask (Pos l d m))
    (C : CoreOnly T) (E : T≠CoprimeThree.emptyMask)
    (N : ∀ k, T≠rotated (CoprimeThree.single (.long 0)) k) (H : Hit P m T) :
    twoStepCheck P T=true := by
  obtain ⟨w,W⟩ := H
  have wn : w≠[] := by
    rintro rfl
    have F := congrFun W (.finish : Pos l d m)
    change true=T .finish at F
    rw [C.1] at F
    contradiction
  rcases general_last_gate P w wn with Z|⟨k,Z⟩|⟨Y,k,v,V,F,Z⟩
  · exact (E (W.symm.trans Z)).elim
  · exact (N k (W.symm.trans Z)).elim
  apply (twoStepCheck_iff P hd T C).2
  exact ⟨Y,k,F.symm ▸ nonempty_reverse_core P v V,W.symm.trans Z,
    F.symm ▸ reachable_has_local_phase hl P v V⟩

theorem twisted_example_rejected :
    twoStepCheck EvenMixed.twisted EvenMixed.blockedTarget=false := by decide

theorem alternating_example_passes :
    twoStepCheck EvenMixed.straight EvenMixed.alternatingTarget=true := by decide


private def setUnread (X : Mask (Pos l d m)) (a b : Bool) : Mask (Pos l d m) := fun z =>
  if z=.long 0 then a else if z=freeShort l d m then b else X z

/-- The fibre of a compatible ordinary gate consists of exactly four core masks. -/
def ordinaryFiberEquiv (P : Spec l d) (hd : 3*q l d≤d+1)
    (T : Mask (Pos l d m)) (C : CoreOnly T) (A : bothPhase T 0) :
    {Y : Mask (Pos l d m) // CoreOnly Y ∧ back P Y=T} ≃ (Bool × Bool) where
  toFun Y := (Y.val (.long 0),Y.val (freeShort l d m))
  invFun b := ⟨setUnread (canonicalCandidate P T) b.1 b.2,
    canonicalCandidate_core P T,by
      refine Eq.trans (funext (fun z => ?_)) (canonicalCandidate_actual P hd T C A)
      exact (if_neg (gate_misses_long_zero P z)).trans (if_neg (gate_misses_short_dup P hd z))⟩
  left_inv Y := by
    apply Subtype.ext
    funext z
    change setUnread (canonicalCandidate P T) (Y.val (.long 0)) (Y.val (freeShort l d m)) z=Y.val z
    by_cases L : z=.long 0
    · subst z; simp [setUnread]
    by_cases S : z=freeShort l d m
    · subst z; simp [setUnread]
    have E := congrFun (canonicalPhase_unique P hd Y.val (canonicalCandidate P T)
      Y.prop.1 (canonicalCandidate_core P T)
      (Y.prop.2.trans (canonicalCandidate_actual P hd T C A).symm)) z
    change canonicalPhase Y.val z=canonicalPhase (canonicalCandidate P T) z at E
    simpa [canonicalPhase,setUnread,L,S] using E.symm
  right_inv b := by
    apply Prod.ext <;> simp [setUnread]

theorem ordinaryFiber_card (P : Spec l d) (hd : 3*q l d≤d+1)
    (T : Mask (Pos l d m)) (C : CoreOnly T) (A : bothPhase T 0) :
    Nat.card {Y : Mask (Pos l d m) // CoreOnly Y ∧ back P Y=T}=4 := by
  rw [Nat.card_congr (ordinaryFiberEquiv P hd T C A),Nat.card_eq_fintype_card]
  decide

end ReversalFormal.GeneralGates
