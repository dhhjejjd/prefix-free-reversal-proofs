import ReversalFormal.CanonicalPhasePredecessor

namespace ReversalFormal.GeneralGates
open ReversalFormal
open ReversalFormal.CoprimeThree (turn turn_inj turn_add single emptyMask)
open ReversalFormal.ExitObstructions (occupied mem_occupied)
open ReversalFormal.TopBand (bitCount)
open scoped BigOperators

def IsCanonical (Y : Mask (Pos l d m)) : Prop :=
  Y (.long 0)=false ∧ Y (freeShort l d m)=Y (tiedShort l d m)

theorem canonicalPhase_fixed (Y : Mask (Pos l d m)) :
    canonicalPhase Y=Y ↔ IsCanonical Y := by
  constructor
  · intro E
    refine ⟨(congrFun E (.long 0)).symm,?_⟩
    have H := congrFun E (freeShort l d m)
    simpa [canonicalPhase] using H.symm
  · rintro ⟨A,B⟩
    funext z
    by_cases L : z=.long 0
    · simp [L,canonicalPhase,A]
    by_cases S : z=freeShort l d m
    · simp [S,canonicalPhase,B]
    · simp [canonicalPhase,L,S]

private theorem card_erase_count (F : Finset (Pos l d m)) (z : Pos l d m) :
    (F.erase z).card+bitCount (decide (z∈F))=F.card := by
  by_cases Z : z∈F
  · have p := Finset.card_pos.2 ⟨z,Z⟩
    rw [Finset.card_erase_of_mem Z]
    simp only [Z,decide_true,bitCount,if_true]
    omega
  · simp [Z,bitCount]

private theorem card_erase_bit (X : Mask (Pos l d m)) (z : Pos l d m) :
    ((occupied X).erase z).card+bitCount (X z)=(occupied X).card := by
  have E : decide (z∈occupied X)=X z := by simp
  simpa only [E] using card_erase_count (occupied X) z

theorem ordinary_total_balance (P : Spec l d) (hd : 3*q l d≤d+1)
    (Y : Mask (Pos l d m)) (C : CoreOnly Y) :
    totalWeight (back P Y)+bitCount (Y (freeShort l d m))+bitCount (Y (.long 0)) =
      totalWeight Y+bitCount (Y (.long (P.perm.toFun P.pivot))) := by
  classical
  let B := back P Y
  let K := (occupied B).erase (.short (dup l d))
  let F := (occupied Y).erase (freeShort l d m)
  let V := F.erase (.long 0)
  have ret (z : Pos l d m) (Z : z∈K) : Retained 0 (dup l d) z := by
    obtain ⟨nz,Pz⟩ := Finset.mem_erase.1 Z
    have bz := mem_occupied.1 Pz
    refine ⟨?_,?_,nz⟩
    · constructor <;> intro E <;> rw [E] at bz <;> exact Bool.false_ne_true (C.2.symm.trans bz)
    · intro E
      rw [E] at bz
      change Y .finish=true at bz
      rw [C.1] at bz
      contradiction
  have image : K.image (gate P)=V := by
    ext z
    constructor
    · rintro H
      obtain ⟨x,X,rfl⟩ := Finset.mem_image.1 H
      refine Finset.mem_erase.2 ⟨gate_misses_long_zero P x,?_⟩
      refine Finset.mem_erase.2 ⟨gate_misses_short_dup P hd x,?_⟩
      exact mem_occupied.2 (show B x=true from mem_occupied.1 (Finset.mem_of_mem_erase X))
    · intro H
      obtain ⟨lz,H⟩ := Finset.mem_erase.1 H
      obtain ⟨Ns,Z⟩ := Finset.mem_erase.1 H
      have one := mem_occupied.1 Z
      have nc : Core z := by
        constructor
        · intro E; rw [E,C.1] at one; contradiction
        · intro E; rw [E,C.2] at one; contradiction
      obtain ⟨x,X⟩ := gate_image_else P hd z nc lz Ns
      by_cases xn : x=.short (dup l d)
      · have R : gate P (.short (0:S d) : Pos l d m)=z := by
          rw [xn] at X
          simpa [gate] using X
        have s0 : (.short (0:S d) : Pos l d m)≠.short (dup l d) :=
          fun Eq => (basic_distinct hd).1 (Pos.short.inj Eq).symm
        exact Finset.mem_image.2 ⟨.short 0,Finset.mem_erase.2 ⟨s0,mem_occupied.2
          (show Y (gate P (.short 0))=true by rwa [R])⟩,R⟩
      · exact Finset.mem_image.2 ⟨x,Finset.mem_erase.2 ⟨xn,mem_occupied.2
          (show Y (gate P x)=true by rwa [X])⟩,X⟩
  have KC : K.card=V.card := by
    rw [←image,Finset.card_image_of_injOn]
    intro x X y Y' E
    exact base_retained_inj P hd x y (ret x X) (ret y Y') E
  have X := card_erase_bit B (.short (dup l d))
  have Z := card_erase_bit Y (freeShort l d m)
  have ZL := card_erase_count F (.long 0)
  have diff : (.long 0 : Pos l d m)≠freeShort l d m := by simp
  have E : decide ((.long 0 : Pos l d m)∈F)=Y (.long 0) := by simp [F,diff]
  change K.card+bitCount (B (.short (dup l d)))=totalWeight B at X
  change F.card+bitCount (Y (freeShort l d m))=totalWeight Y at Z
  change V.card+bitCount (decide ((.long 0 : Pos l d m)∈F))=F.card at ZL
  rw [E] at ZL
  have tied : B (.short (dup l d))=Y (.long (P.perm.toFun P.pivot)) := by simp [B,back,gate]
  rw [KC,tied] at X
  change totalWeight B+_+_=_
  omega


theorem ordinary_long_balance (P : Spec l d)
    (Y : Mask (Pos l d m)) (C : CoreOnly Y) :
    longMass (back P Y)+bitCount (Y (.long (P.perm.toFun P.pivot)))+bitCount (Y (.long 0)) =
      longMass Y+bitCount (Y (tiedShort l d m)) := by
  classical
  let f (x : L l) := bitCount (Y (.long (P.perm.toFun x)))
  let g (x : L l) := bitCount (back P Y (.long x))
  let e : L l ≃ L l := ⟨P.perm.toFun,P.perm.invFun,P.perm.left_inv,P.perm.right_inv⟩
  have all : ∑ x, f x=longMass Y := e.sum_comp (fun x => bitCount (Y (.long x)))
  let U := (Finset.univ : Finset (L l)).erase P.pivot
  have Z : (0:L l)∈U := Finset.mem_erase.2 ⟨Ne.symm P.pivot_ne_zero,Finset.mem_univ _⟩
  have only : ∑ x ∈ U.erase 0, g x = ∑ x ∈ U.erase 0, f x := by
    apply Finset.sum_congr rfl
    intro x H
    have x0 := (Finset.mem_erase.1 H).1
    have xp := (Finset.mem_erase.1 (Finset.mem_erase.1 H).2).1
    simp [g,f,back,gate,x0,xp]
  have Q := Finset.sum_erase_add (Finset.univ : Finset (L l)) g (Finset.mem_univ P.pivot)
  have R := Finset.sum_erase_add (Finset.univ : Finset (L l)) f (Finset.mem_univ P.pivot)
  have Q0 := Finset.sum_erase_add U g Z
  have R0 := Finset.sum_erase_add U f Z
  have hit : g P.pivot=bitCount (Y (tiedShort l d m)) := by simp [g,back,gate,P.pivot_ne_zero]
  have g0 : g 0=0 := by simp [g,back,gate,C.1,bitCount]
  have f0 : f 0=bitCount (Y (.long 0)) := by simp [f,P.fixes_zero]
  rw [only,g0] at Q0
  rw [f0] at R0
  rw [hit] at Q
  rw [all] at R
  change (∑ x ∈ U,g x)+_=longMass (back P Y) at Q
  change (∑ x ∈ U,f x)+bitCount (Y (.long (P.perm.toFun P.pivot)))=longMass Y at R
  omega

/-- Long states count twice; short and chain states count once on core masks. -/
noncomputable def canonicalPotential (Y : Mask (Pos l d m)) : Nat :=
  totalWeight Y+longMass Y

/-- Exact signed change, without a choice of the two free bits. In reverse
search choosing the long free bit to be one increases potential by 1–3. -/
theorem ordinary_potential_flux (P : Spec l d) (hd : 3*q l d≤d+1)
    (Y : Mask (Pos l d m)) (C : CoreOnly Y) :
    canonicalPotential (back P Y)+ (2*bitCount (Y (.long 0)))+
      bitCount (Y (freeShort l d m)) =
    canonicalPotential Y+bitCount (Y (tiedShort l d m)) := by
  unfold canonicalPotential
  have A := ordinary_total_balance P hd Y C
  have B := ordinary_long_balance P Y C
  omega

theorem canonical_gate_conserves (P : Spec l d) (hd : 3*q l d≤d+1)
    (Y : Mask (Pos l d m)) (C : CoreOnly Y) (U : IsCanonical Y) :
    canonicalPotential (back P Y)=canonicalPotential Y := by
  have E := ordinary_potential_flux P hd Y C
  rw [U.1,U.2] at E
  have zero : bitCount false=0 := rfl
  rw [zero] at E
  omega

theorem canonical_rotation_conserves (Y : Mask (Pos l d m)) (k : ℕ) :
    canonicalPotential (rotated Y k)=canonicalPotential Y := by
  classical
  let e := Equiv.ofBijective (coreTurn (l:=l) (d:=d) (m:=m) k)
    ⟨coreTurn_inj k,Finite.surjective_of_injective (coreTurn_inj k)⟩
  have E : (occupied (rotated Y k)).image e=occupied Y := by
    ext z
    simp only [Finset.mem_image,mem_occupied]
    constructor
    · rintro ⟨u,U,rfl⟩
      exact U
    · intro Z
      exact ⟨e.symm z,by change Y (e (e.symm z))=true; simpa using Z,e.apply_symm_apply z⟩
  have W : totalWeight (rotated Y k)=totalWeight Y := by
    unfold totalWeight
    rw [←E,Finset.card_image_of_injective _ e.injective]
  let c := Equiv.ofBijective (fun x : L l => turn x k)
    ⟨fun _ _ H => turn_inj k H,Finite.surjective_of_injective (fun _ _ H => turn_inj k H)⟩
  have A : longMass (rotated Y k)=longMass Y :=
    c.sum_comp (fun x => bitCount (Y (.long x)))
  unfold canonicalPotential
  rw [W,A]

private theorem weight_empty : totalWeight (emptyMask : Mask (Pos l d m))=0 := by
  have E : occupied (emptyMask : Mask (Pos l d m))=∅ := by ext z; simp [emptyMask]
  simp [totalWeight,E]

private theorem weight_single (x : Pos l d m) : totalWeight (single x)=1 := by
  classical
  have E : occupied (single x)={x} := by ext z; simp [single]
  simp [totalWeight,E]

private theorem longMass_empty : longMass (emptyMask : Mask (Pos l d m))=0 := by
  simp [longMass,emptyMask,bitCount]

private theorem longMass_short_single (s : S d) :
    longMass (single (.short s) : Mask (Pos l d m))=0 := by
  simp [longMass,single,bitCount]

private theorem longMass_long_single (u : L l) :
    longMass (single (.long u) : Mask (Pos l d m))=1 := by
  classical
  unfold longMass
  rw [Finset.sum_eq_single u]
  · simp [single,bitCount]
  · intro b _ ne; simp [single,bitCount,ne]
  · simp

/-- Forward reversal with canonical inverses only. This is the transition
system obtained by keeping all rotations but discarding the other three
predecessor choices at every ordinary gate. -/
inductive CanonicalRun (P : Spec l d) (m : Nat) : Mask (Pos l d m) → Prop where
  | empty : CanonicalRun P m emptyMask
  | single : CanonicalRun P m (CoprimeThree.single (.long 0))
  | spin {Y} (R : CanonicalRun P m Y) (k : Nat) : CanonicalRun P m (rotated Y k)
  | merge {Y} (R : CanonicalRun P m Y) (U : IsCanonical Y) : CanonicalRun P m (back P Y)

theorem CanonicalRun.core {P : Spec l d} {Y : Mask (Pos l d m)} (R : CanonicalRun P m Y) :
    CoreOnly Y := by
  induction R with
  | empty => exact ⟨rfl,rfl⟩
  | single => exact ⟨rfl,rfl⟩
  | spin _ _ ih => exact ih
  | merge _ _ ih => exact core_pre P false ih

theorem CanonicalRun.potential {P : Spec l d} (hd : 3*q l d≤d+1)
    {Y : Mask (Pos l d m)} (R : CanonicalRun P m Y) :
    canonicalPotential Y=0 ∨ canonicalPotential Y=2 := by
  induction R with
  | empty => left; simp [canonicalPotential,weight_empty,longMass_empty]
  | single => right; simp [canonicalPotential,weight_single,longMass_long_single]
  | spin _ k IH => rwa [canonical_rotation_conserves]
  | merge R U IH => rwa [canonical_gate_conserves P hd _ R.core U]

/-- Iterating the canonical two-step choices loses actual reachability,
even for every single short state and already in the two-phase class. -/
theorem short_single_canonical_incomplete (P : Spec l d)
    (hd : 3*q l d≤d+1) (j : S d) :
    Hit P m (single (.short j)) ∧ ¬CanonicalRun P m (single (.short j)) := by
  refine ⟨short_hit P m hd j,fun R => ?_⟩
  have E := R.potential hd
  simp [canonicalPotential,weight_single,longMass_short_single] at E


/-- Backward nonincrease uses at most two bit settings, both with a long hole. -/
theorem inverse_potential_nonincrease_iff (P : Spec l d) (hd : 3*q l d≤d+1)
    (Y : Mask (Pos l d m)) (C : CoreOnly Y) :
    canonicalPotential Y≤canonicalPotential (back P Y) ↔
      Y (.long 0)=false ∧ (Y (freeShort l d m)=false ∨ Y (tiedShort l d m)=true) := by
  have E := ordinary_potential_flux P hd Y C
  cases A : Y (.long 0) <;> cases B : Y (freeShort l d m) <;>
    cases D : Y (tiedShort l d m) <;> simp [A,B,D,bitCount] at E ⊢ <;> omega

/-- There is only one possible assignment giving strict backward decrease.
When it works, the decrease is exactly one. -/
theorem inverse_potential_strict_iff (P : Spec l d) (hd : 3*q l d≤d+1)
    (Y : Mask (Pos l d m)) (C : CoreOnly Y) :
    canonicalPotential Y<canonicalPotential (back P Y) ↔
      Y (.long 0)=false ∧ Y (freeShort l d m)=false ∧ Y (tiedShort l d m)=true := by
  have E := ordinary_potential_flux P hd Y C
  cases A : Y (.long 0) <;> cases B : Y (freeShort l d m) <;>
    cases D : Y (tiedShort l d m) <;> simp [A,B,D,bitCount] at E ⊢ <;> omega

theorem inverse_potential_strict_unit (P : Spec l d) (hd : 3*q l d≤d+1)
    (Y : Mask (Pos l d m)) (C : CoreOnly Y)
    (H : canonicalPotential Y<canonicalPotential (back P Y)) :
    canonicalPotential Y+1=canonicalPotential (back P Y) := by
  obtain ⟨A,B,D⟩ := (inverse_potential_strict_iff P hd Y C).1 H
  have E := ordinary_potential_flux P hd Y C
  simp [A,B,D,bitCount] at E
  omega

namespace EvenMixed

def threeLong : Mask (Pos 5 7 1) := fun x => x==.long 0 || x==.long 1 || x==.long 2

def threeLongWord : Word :=
  [false,true,true,true,true,true,false,false,false,false,true,true,true,true,false,
   false,true,false,true,true,true,true,true,false,true]

theorem threeLong_hit : Hit straight 1 threeLong := by
  refine ⟨threeLongWord,?_⟩
  funext x
  cases x with
  | long u => fin_cases u <;> decide
  | short u => fin_cases u <;> decide
  | chain u => fin_cases u <;> decide
  | finish | dead => decide

theorem threeLong_potential : canonicalPotential threeLong=6 := by
  have O : occupied threeLong=({.long 0,.long 1,.long 2} : Finset (Pos 5 7 1)) := by
    ext x
    cases x with
    | long u => fin_cases u <;> decide
    | short u => fin_cases u <;> decide
    | chain u => fin_cases u <;> decide
    | finish | dead => decide
  have C : ({.long 0,.long 1,.long 2} : Finset (Pos 5 7 1)).card=3 := by decide
  unfold canonicalPotential totalWeight longMass
  rw [O,C]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  decide

theorem threeLong_not_canonical : ¬CanonicalRun straight 1 threeLong := by
  intro H
  have W := H.potential (by decide)
  rw [threeLong_potential] at W
  omega

end EvenMixed

theorem canonicalPhase_isCanonical (Y : Mask (Pos l d m)) (hd : 3*q l d≤d+1) :
    IsCanonical (canonicalPhase Y) := by
  have N : tiedShort l d m ≠ freeShort l d m := fun E =>
    (basic_distinct hd).1 ((turn_inj _ (Pos.short.inj E)).symm)
  exact ⟨by simp [canonicalPhase],by simp [canonicalPhase,N]⟩

/-- If the tied short value is zero, only the canonical inverse can be
nonincreasing in the weighted potential. -/
theorem inverse_forced_canonical (P : Spec l d) (hd : 3*q l d≤d+1)
    (Y : Mask (Pos l d m)) (C : CoreOnly Y) (H : canonicalPotential Y≤canonicalPotential (back P Y))
    (Z : Y (tiedShort l d m)=false) : IsCanonical Y := by
  obtain ⟨L,S⟩ := (inverse_potential_nonincrease_iff P hd Y C).1 H
  rcases S with S|S
  · exact ⟨L,S.trans Z.symm⟩
  · rw [Z] at S
    contradiction

/-- Closure from all core masks of bounded potential, using only forward steps
that do not decrease potential (equivalently, nonincreasing inverse search). -/
inductive MonotonePotentialRun (P : Spec l d) (m limit : Nat) : Mask (Pos l d m) → Prop where
  | seed {Y} (C : CoreOnly Y) (V : canonicalPotential Y≤limit) : MonotonePotentialRun P m limit Y
  | spin {Y} (R : MonotonePotentialRun P m limit Y) (k : Nat) : MonotonePotentialRun P m limit (rotated Y k)
  | merge {Y} (R : MonotonePotentialRun P m limit Y) (V : canonicalPotential Y≤canonicalPotential (back P Y)) :
      MonotonePotentialRun P m limit (back P Y)

theorem MonotonePotentialRun.core {P : Spec l d} {Y : Mask (Pos l d m)}
    (R : MonotonePotentialRun P m limit Y) : CoreOnly Y := by
  induction R with
  | seed C _ => exact C
  | spin _ _ ih => exact ih
  | merge _ _ ih => exact core_pre P false ih

def RotationOrbit (T Y : Mask (Pos l d m)) : Prop := ∃ k, Y=rotated T k

theorem rotationOrbit_cancel (T Y : Mask (Pos l d m)) (j : Nat)
    (R : RotationOrbit T (rotated Y j)) : RotationOrbit T Y := by
  let N := Nat.lcm (l+1) (d+1)
  have p : 0<N := Nat.lcm_pos (by omega) (by omega)
  have jlim : j%N<N := Nat.mod_lt _ p
  let a := N-j%N
  have J : j%N+a=N := Nat.add_sub_of_le (Nat.le_of_lt jlim)
  have Ja : a+j%N=N := by rw [Nat.add_comm,J]
  obtain ⟨k,K⟩ := R
  have E := congrArg (fun X => rotated X a) K
  rw [rotated_mod Y j,rotated_comp,Ja] at E
  rw [show rotated Y N=Y from funext (fun x => congrArg Y (coreTurn_period x)),rotated_comp] at E
  exact ⟨a+k,E⟩

/-- A rotation orbit closed under nonincreasing inverses cannot be entered
from any strictly smaller seed, even by arbitrarily many equal-level moves. -/
theorem monotone_orbit_trap (P : Spec l d) (T : Mask (Pos l d m))
    (lo : limit<canonicalPotential T)
    (closed : ∀ Y, CoreOnly Y → canonicalPotential Y≤canonicalPotential (back P Y) →
      RotationOrbit T (back P Y) → RotationOrbit T Y) :
    ∀ Y, MonotonePotentialRun P m limit Y → ¬RotationOrbit T Y := by
  intro Y H
  induction H with
  | seed _ V =>
    rintro ⟨k,K⟩
    rw [K,canonical_rotation_conserves] at V
    omega
  | spin R j IH => exact fun O => IH (rotationOrbit_cancel T _ j O)
  | merge R V IH => exact fun O => IH (closed _ R.core V O)

/-- Long-empty orbit certificate. Only the canonical candidate must be checked
at an admissible orientation; all other predecessors raise potential. -/
theorem long_empty_orbit_closed (P : Spec l d) (hd : 3*q l d≤d+1)
    (T : Mask (Pos l d m)) (emptyLong : ∀ x : L l, T (.long x)=false)
    (cert : ∀ k : Fin (Nat.lcm (l+1) (d+1)), bothPhase (rotated T k.val) 0 →
      RotationOrbit T (canonicalCandidate P (rotated T k.val)))
    : ∀ Y, CoreOnly Y → canonicalPotential Y≤canonicalPotential (back P Y) →
      RotationOrbit T (back P Y) → RotationOrbit T Y := by
  intro Y C H O
  obtain ⟨k,K⟩ := O
  let N := Nat.lcm (l+1) (d+1)
  let j : Fin N := ⟨k%N,Nat.mod_lt _ (Nat.lcm_pos (by omega) (by omega))⟩
  have E : back P Y=rotated T j.val := K.trans (rotated_mod T k)
  have V : Y (tiedShort l d m)=false := by
    have Z := congrFun E (.long P.pivot)
    change Y (gate P (.long P.pivot))=T (.long (turn P.pivot j.val)) at Z
    simpa [gate,P.pivot_ne_zero,emptyLong] using Z
  have A : bothPhase (rotated T j.val) 0 := E ▸ phase_b_after_core P Y C
  let X := canonicalCandidate P (rotated T j.val)
  have Xc : CoreOnly X := canonicalCandidate_core P _
  have XE : back P X=rotated T j.val := canonicalCandidate_actual P hd _
    (E ▸ core_pre P false C) A
  have CF : canonicalPhase X=X := (canonicalPhase_fixed X).2 (canonicalPhase_isCanonical _ hd)
  have YF : canonicalPhase Y=Y := (canonicalPhase_fixed Y).2 (inverse_forced_canonical P hd Y C H V)
  have Eq := canonicalPhase_unique P hd Y X C Xc (E.trans XE.symm)
  rw [CF,YF] at Eq
  rw [Eq]
  exact cert j A

/-- A structural certificate for the zero-long, zero-chain dimer traps.
Whenever the two endpoints of a length-three short window agree, the
whole window is zero (no 010, 101, or 111). -/
def ZeroTies (T : Mask (Pos l d m)) : Prop :=
  ∀ u : S d, T (.short u)=T (.short (turn u 2)) →
    T (.short u)=false ∧ T (.short (turn u 1))=false

theorem zeroTies_orbit_certificate (P : Spec l d) (q2 : q l d=2)
    (hd : 3*q l d≤d+1) (T : Mask (Pos l d m)) (Tc : CoreOnly T)
    (emptyLong : ∀ x : L l, T (.long x)=false)
    (emptyChain : ∀ x : Fin m, T (.chain x)=false) (zt : ZeroTies T) :
    ∀ k : ℕ, bothPhase (rotated T k) 0 → RotationOrbit T (canonicalCandidate P (rotated T k)) := by
  intro k A
  let U := rotated T k
  let Y := rotated U d
  have UC : CoreOnly U := Tc
  have YC : CoreOnly Y := Tc
  have lU (x : L l) : U (.long x)=false := emptyLong _
  have lY (x : L l) : Y (.long x)=false := emptyLong _
  have cU (x : Fin m) : U (.chain x)=false := emptyChain _
  have cY (x : Fin m) : Y (.chain x)=false := emptyChain _
  have t1 : tau d=1 := by unfold tau; rw [if_neg (by omega : d+1≠3)]
  have o1 : offset l d=1 := by simp [offset,q2]
  have Ueq : U (.short 0)=U (.short (dup l d)) := by simpa [bothPhase,U] using A.2
  have toT (x : S d) : U (.short x)=T (.short (turn x k)) := rfl
  have NB (a : ℕ) : turn (turn (0:S d) a) k=turn (turn 0 k) a := turn_plus_comm 0 a k
  have slope : T (.short (turn 0 k))=T (.short (turn (turn 0 k) 2)) := by
    rw [toT,toT] at Ueq
    change _=T (.short (turn (turn (0:S d) (q l d)) k)) at Ueq
    rw [q2,NB] at Ueq
    exact Ueq
  obtain ⟨at0,at1⟩ := zt (turn 0 k) slope
  have a0 : U (.short 0)=false := at0
  have aD : U (.short (dup l d))=false := Ueq.symm.trans a0
  have aS : U (.short (splice l d))=false := by
    change T (.short (turn (turn (0:S d) (offset l d)) k))=false
    rwa [o1,NB]
  have slide (x : S d) : Y (.short (turn x (tau d)))=U (.short x) := by
    change U (.short (turn (turn x (tau d)) d))=_
    rw [t1,turn_add, Nat.add_comm, CoprimeThree.turn_period]
  have reads : back P Y=U := by
    funext z
    change Y (gate P z)=U z
    cases z with
    | finish => exact YC.2.trans UC.1.symm
    | dead => exact YC.2.trans UC.2.symm
    | long x =>
      rw [lU]
      by_cases Z : x=0
      · simpa [gate,Z] using YC.1
      by_cases V : x=P.pivot
      · rw [gate,if_neg Z,if_pos V,slide,a0]
      · rw [gate,if_neg Z,if_neg V,lY]
    | short x =>
      by_cases Z : x=0 ∨ x=dup l d
      · rw [gate,if_pos Z,lY]
        rcases Z with rfl|rfl
        · exact a0.symm
        · exact aD.symm
      by_cases V : x=splice l d
      · rw [gate,if_neg Z,if_pos V,V,aS,chainHead]
        by_cases M : 0<m
        · rw [dif_pos M,cY]
        · rw [dif_neg M,←turn_add,slide,aS]
      · rw [gate,if_neg Z,if_neg V,slide]
    | chain x =>
      rw [cU,gate,nextChain]
      by_cases H : x.val+1<m
      · rw [dif_pos H,cY]
      · rw [dif_neg H,←turn_add,slide,aS]
  have aligned : IsCanonical Y := ⟨lY _,(slide _ |>.trans aD).trans (slide _ |>.trans a0).symm⟩
  have Xc := canonicalCandidate_core P U
  have Xeq := canonicalCandidate_actual P hd U UC A
  have C := canonicalPhase_unique P hd Y (canonicalCandidate P U) YC Xc (reads.trans Xeq.symm)
  rw [(canonicalPhase_fixed Y).2 aligned,
    (canonicalPhase_fixed (canonicalCandidate P U)).2 (canonicalPhase_isCanonical _ hd)] at C
  exact ⟨d+k,C.symm.trans (rotated_comp T k d)⟩

/-- With a nonempty chain, the dimer condition is precisely what makes the
pure-short rotation orbit closed under all nonincreasing inverse moves. -/
theorem zeroTies_iff_inverse_orbit_closed (P : Spec l d) (q2 : q l d=2)
    (hd : 3*q l d≤d+1) (m0 : 0<m) (T : Mask (Pos l d m)) (Tc : CoreOnly T)
    (emptyLong : ∀ x : L l, T (.long x)=false) (emptyChain : ∀ x : Fin m, T (.chain x)=false) :
    ZeroTies T ↔
      ∀ Y, CoreOnly Y → canonicalPotential Y≤canonicalPotential (back P Y) →
        RotationOrbit T (back P Y) → RotationOrbit T Y := by
  constructor
  · intro Z
    exact long_empty_orbit_closed P hd T emptyLong
      (fun k => zeroTies_orbit_certificate P q2 hd T Tc emptyLong emptyChain Z k.val)
  · intro closed x H
    let U := rotated T x.val
    have lU : U (.long 0)=false := emptyLong _
    have s0 : U (.short 0)=T (.short x) :=
      congrArg (fun z => T (.short z)) (CoprimeThree.turn_start x)
    have od : offset l d=1 := by simp [offset,q2]
    have sD : U (.short (dup l d))=T (.short (turn x 2)) := by
      change T (.short (turn (turn (0:S d) (q l d)) x.val))=_
      rw [turn_plus_comm,CoprimeThree.turn_start,q2]
    have sS : U (.short (splice l d))=T (.short (turn x 1)) := by
      change T (.short (turn (turn (0:S d) (offset l d)) x.val))=_
      rw [turn_plus_comm,CoprimeThree.turn_start,od]
    have A : bothPhase U 0 := by simp [bothPhase,lU,s0,sD,H]
    let Y := canonicalCandidate P U
    have YC : CoreOnly Y := canonicalCandidate_core P U
    have E : back P Y=U := canonicalCandidate_actual P hd U Tc A
    have V := canonical_gate_conserves P hd Y YC (canonicalPhase_isCanonical _ hd)
    obtain ⟨k,K⟩ := closed Y YC (Nat.le_of_eq V.symm) ⟨x.val,E⟩
    have B := congrFun E (.short (0:S d))
    have C := congrFun E (.short (splice l d))
    change Y (gate P (.short 0))=U (.short 0) at B
    change Y (gate P (.short (splice l d)))=U (.short (splice l d)) at C
    have noS : ¬(splice l d=0 ∨ splice l d=dup l d) :=
      fun J => J.elim (basic_distinct hd).2.2.2.1 (basic_distinct hd).2.2.2.2
    rw [gate,if_pos (Or.inl rfl),K,s0] at B
    rw [gate,if_neg noS,if_pos rfl,chainHead,dif_pos m0,K,sS] at C
    exact ⟨B.symm.trans (emptyLong _),C.symm.trans (emptyChain _)⟩

theorem zeroTies_no_monotone (P : Spec l d) (q2 : q l d=2)
    (hd : 3*q l d≤d+1) (T : Mask (Pos l d m)) (Tc : CoreOnly T)
    (emptyLong : ∀ x : L l, T (.long x)=false)
    (emptyChain : ∀ x : Fin m, T (.chain x)=false) (zt : ZeroTies T)
    (lo : limit<canonicalPotential T) : ¬MonotonePotentialRun P m limit T := by
  intro H
  apply monotone_orbit_trap P T lo
    (long_empty_orbit_closed P hd T emptyLong
      (fun k => zeroTies_orbit_certificate P q2 hd T Tc emptyLong emptyChain zt k.val)) T H
  exact ⟨0,by funext x; cases x <;> simp [rotated,coreTurn]⟩

/-- A true core reversal run that stays at or below a fixed potential cap.
In contrast to MonotonePotentialRun it permits decreases in the forward direction. -/
inductive CappedCoreRun (P : Spec l d) (m cap : Nat) : Mask (Pos l d m) → Prop where
  | empty : CappedCoreRun P m cap emptyMask
  | single (H : 2≤cap) : CappedCoreRun P m cap (CoprimeThree.single (.long 0))
  | spin {Y} (R : CappedCoreRun P m cap Y) (k : Nat) : CappedCoreRun P m cap (rotated Y k)
  | merge {Y} (R : CappedCoreRun P m cap Y) (B : canonicalPotential (back P Y)≤cap) :
      CappedCoreRun P m cap (back P Y)

theorem CappedCoreRun.inv {P : Spec l d} {Y : Mask (Pos l d m)}
    (R : CappedCoreRun P m cap Y) : CoreOnly Y ∧ canonicalPotential Y≤cap := by
  induction R with
  | empty => exact ⟨⟨rfl,rfl⟩,by simp [canonicalPotential,weight_empty,longMass_empty]⟩
  | single H => exact ⟨⟨rfl,rfl⟩,by simpa [canonicalPotential,weight_single,longMass_long_single]⟩
  | spin _ _ ih => exact ⟨ih.1,by simpa only [canonical_rotation_conserves] using ih.2⟩
  | merge _ B ih => exact ⟨core_pre P false ih.1,B⟩

theorem capped_orbit_trap (P : Spec l d) (T : Mask (Pos l d m))
    (lo : 2<canonicalPotential T)
    (closed : ∀ Y, CoreOnly Y → canonicalPotential Y≤canonicalPotential (back P Y) →
      RotationOrbit T (back P Y) → RotationOrbit T Y) :
    ∀ Y, CappedCoreRun P m (canonicalPotential T) Y → ¬RotationOrbit T Y := by
  intro Y R
  induction R with
  | empty =>
    rintro ⟨k,K⟩
    have E := (congrArg canonicalPotential K).trans (canonical_rotation_conserves T k)
    have B : canonicalPotential (emptyMask : Mask (Pos l d m))=0 := by
      simp [canonicalPotential,weight_empty,longMass_empty]
    rw [B] at E
    omega
  | single _ =>
    rintro ⟨k,K⟩
    have E := (congrArg canonicalPotential K).trans (canonical_rotation_conserves T k)
    have B : canonicalPotential (single (.long 0) : Mask (Pos l d m))=2 := by
      simp [canonicalPotential,weight_single,longMass_long_single]
    rw [B] at E
    omega
  | spin _ j IH => exact fun O => IH (rotationOrbit_cancel T _ j O)
  | merge R B IH =>
    intro O
    obtain ⟨k,K⟩ := O
    have H := R.inv
    apply IH (closed _ H.1 ?_ ⟨k,K⟩)
    rw [K,canonical_rotation_conserves]
    exact H.2

/-- Any real reversal word all of whose nonempty prefixes respect the cap
induces a capped core run. -/
theorem capped_of_prefix (P : Spec l d) (w : Word) (wn : w≠[])
    (H : ∀ v s : Word, v≠[] → v++s=w →
      canonicalPotential (play (machine P m) (machine P m).final v)≤cap) :
    CappedCoreRun P m cap (play (machine P m) (machine P m).final w) := by
  induction w using List.reverseRecOn with
  | nil => exact (wn rfl).elim
  | append_singleton u b ih =>
    have full := H (u++[b]) [] wn (List.append_nil _)
    by_cases E : u=[]
    · subst u
      cases b
      · change CappedCoreRun P m cap (pre (machine P m) false (machine P m).final)
        change canonicalPotential (pre (machine P m) false (machine P m).final)≤cap at full
        rw [first_pre] at full ⊢
        apply CappedCoreRun.single
        simpa [canonicalPotential,weight_single,longMass_long_single] using full
      · have p : pre (machine P m) true (machine P m).final=emptyMask := by funext x; cases x <;> rfl
        change CappedCoreRun P m cap (pre (machine P m) true (machine P m).final)
        rw [p]
        exact .empty
    · have r := ih E (fun v s V eq => H v (s++[b]) V (by rw [←List.append_assoc,eq]))
      have C := r.inv.1
      rw [play_append]
      rcases b with _|_
      · exact .merge r (by rwa [play_append] at full)
      · change CappedCoreRun P m cap (pre (machine P m) true _)
        rw [pre_spin_is_rotated _ _ C]
        exact .spin r 1

namespace TwoPhaseDimers

abbrev State := Pos 9 11 1

def spec : Spec 9 11 := standardSpec 9 11 (by decide)

/-- Two packets of adjacent short ones, separated by an even gap. -/
def target : Mask State := fun x =>
  x==.short 0 || x==.short 1 || x==.short 4 || x==.short 5

def word : Word :=
  [false,true,true,true,true,true,true,true,true,true,false,false,true,false,false,false,false,
   true,true,true,true,false,false,false,false,true,false,false,true,false,true,false,false,true,true,true]

theorem hit : Hit spec 1 target := by
  refine ⟨word,?_⟩
  funext x
  cases x with
  | long u => fin_cases u <;> decide
  | short u => fin_cases u <;> decide
  | chain u => fin_cases u <;> decide
  | finish | dead => decide

theorem targetPotential : canonicalPotential target=4 := by
  have O : occupied target=({.short 0,.short 1,.short 4,.short 5} : Finset State) := by
    ext x
    cases x with
    | long u => fin_cases u <;> decide
    | short u => fin_cases u <;> decide
    | chain u => fin_cases u <;> decide
    | finish | dead => decide
  have C : ({.short 0,.short 1,.short 4,.short 5} : Finset State).card=4 := by decide
  unfold canonicalPotential totalWeight longMass
  rw [O,C]
  simp [target,bitCount]

private theorem zeroTies_target : ZeroTies target := by
  intro x
  fin_cases x <;> decide

/-- Even with all seeds of potential at most three granted, monotone inverse
search misses this actual reachable target. -/
theorem hit_but_no_monotone_inverse : Hit spec 1 target ∧ ¬MonotonePotentialRun spec 1 3 target := by
  refine ⟨hit,zeroTies_no_monotone spec (by decide) (by decide) target ⟨rfl,rfl⟩
    (fun _ => rfl) (fun _ => rfl) zeroTies_target ?_⟩
  rw [targetPotential]
  decide

/-- Every actual reversal word reaching this mask overshoots its potential. -/
theorem every_word_overshoots (w : Word) (W : play (machine spec 1) (machine spec 1).final w=target) :
    ∃ v s : Word, v≠[] ∧ v++s=w ∧
      4<canonicalPotential (play (machine spec 1) (machine spec 1).final v) := by
  classical
  by_contra! H
  have wn : w≠[] := by
    intro E
    subst w
    have D := congrFun W (.short (0:S 11))
    contradiction
  have R := capped_of_prefix spec w wn H
  rw [W,←targetPotential] at R
  have A := (zeroTies_iff_inverse_orbit_closed spec (by decide) (by decide) (by decide) target
    ⟨rfl,rfl⟩ (fun _ => rfl) (fun _ => rfl)).1 zeroTies_target
  exact capped_orbit_trap spec target (by rw [targetPotential]; decide) A target R
    ⟨0,by funext x; cases x <;> simp [rotated,coreTurn]⟩

def lowWord : Word :=
  ("0111111111010010111111111100100011111110000111".toList).map (· == '1')

theorem lowWord_hit : play (machine spec 1) (machine spec 1).final lowWord=target := by
  funext x
  cases x with
  | long u => fin_cases u <;> decide
  | short u => fin_cases u <;> decide
  | chain u => fin_cases u <;> decide
  | finish | dead => decide

private theorem lowWord_verified (i : Fin (lowWord.length+1)) :
    canonicalPotential (play (machine spec 1) (machine spec 1).final
      (lowWord.take i.val))≤5 := by
  fin_cases i <;> decide

theorem some_word_peaks_at_five :
    ∃ w : Word, play (machine spec 1) (machine spec 1).final w=target ∧
      ∀ v s : Word, v++s=w →
        canonicalPotential (play (machine spec 1) (machine spec 1).final v)≤5 := by
  refine ⟨lowWord,lowWord_hit,?_⟩
  intro v s H
  have le : v.length≤lowWord.length := by rw [←H,List.length_append]; omega
  let i : Fin (lowWord.length+1) := ⟨v.length,by omega⟩
  have K := lowWord_verified i
  change canonicalPotential (play (machine spec 1) (machine spec 1).final (lowWord.take v.length))≤5 at K
  rwa [←H,List.take_append_of_le_length (Nat.le_refl _),List.take_length] at K

/-- The minimum possible peak potential of an actual reversal word for
this target is exactly five. -/
theorem exact_minimum_peak_five (b : Nat) :
    (∃ w : Word, play (machine spec 1) (machine spec 1).final w=target ∧
      ∀ v s : Word, v++s=w →
        canonicalPotential (play (machine spec 1) (machine spec 1).final v)≤b) ↔ 5≤b := by
  constructor
  · rintro ⟨w,W,S⟩
    obtain ⟨v,s,_,E,V⟩ := every_word_overshoots w W
    have B := S v s E
    omega
  · intro B
    obtain ⟨w,W,S⟩ := some_word_peaks_at_five
    exact ⟨w,W,fun v s E => (S v s E).trans B⟩

end TwoPhaseDimers
end ReversalFormal.GeneralGates
