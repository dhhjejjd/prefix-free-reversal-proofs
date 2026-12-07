import ReversalFormal.ParitySmall
import ReversalFormal.ParitySwapBarrier

namespace ReversalFormal.GeneralGates
open ReversalFormal.CoprimeThree (turn)

section Abstract
variable {V : Type*} (weight : V → Nat) (edge : V → V → Prop) (seed : V)

/-- A path confined to the induced subgraph on vertices of weight at most b,
including both endpoints. Edges have their original direction. -/
inductive SublevelPath (b : Nat) (x : V) : V → Prop
  | nil (h : weight x≤b) : SublevelPath b x x
  | step {u v} : SublevelPath b x u → edge u v → weight v≤b → SublevelPath b x v

theorem SublevelPath.endpoint {b : Nat} {x y : V}
    (p : SublevelPath weight edge b x y) : weight y≤b := by
  cases p <;> assumption

theorem SublevelPath.weaken {b c : Nat} {x y : V}
    (p : SublevelPath weight edge b x y) (h : b≤c) : SublevelPath weight edge c x y := by
  induction p with
  | nil h' => exact .nil (h'.trans h)
  | step _ e hy ih => exact .step ih e (hy.trans h)

theorem SublevelPath.join {b : Nat} {x y z : V}
    (p : SublevelPath weight edge b x y) (q : SublevelPath weight edge b y z) :
    SublevelPath weight edge b x z := by
  induction q with
  | nil => exact p
  | step _ e hy ih => exact .step ih e hy

/-- At a fixed cap, a separating closed set is a complete lower-bound certificate. -/
theorem sublevel_unreachable_iff_separator {b : Nat} {x : V} :
    ¬SublevelPath weight edge b seed x ↔
      ∃ S : Set V, (weight seed≤b → seed∈S) ∧ x∉S ∧
       ∀ u v, u∈S → edge u v → weight v≤b → v∈S := by
  constructor
  · intro H
    exact ⟨{y | SublevelPath weight edge b seed y},SublevelPath.nil,H,
      fun _ _ h e v => SublevelPath.step h e v⟩
  · rintro ⟨S,S0,X,closed⟩ p
    apply X
    clear X
    induction p with
    | nil H => exact S0 H
    | step _ e v ih => exact closed _ _ ih e v

/-- A bounded temporary rise followed by strict descent is sufficient.
The returned program uses the same buffer at every recursion level, not
the sum of the individual buffers. -/
theorem uniform_sublevel_of_buffered_descent (A : V → Prop) (r : Nat)
    (reduce : ∀ x, A x →
      SublevelPath weight edge (weight x+r) seed x ∨
        ∃ y, A y ∧ weight y<weight x ∧ SublevelPath weight edge (weight x+r) y x)
    {x : V} (hx : A x) : SublevelPath weight edge (weight x+r) seed x := by
  have rec' (n : Nat) : ∀ x, A x → weight x=n →
      SublevelPath weight edge (weight x+r) seed x := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x hx hn
      obtain B|⟨y,hy,lt,p⟩ := reduce x hx
      · exact B
      · have q := ih (weight y) (by omega) y hy rfl
        exact SublevelPath.join weight edge (q.weaken weight edge (by omega)) p
  exact rec' (weight x) x hx rfl
end Abstract

/-- Actual binary words, with the cap imposed on every nonempty prefix.
For core targets this is the peak after the first move out of the original
final mask. The latter has weight 1; including it adds max(1, ·). -/
def CoreWordPeakLE (P : Spec l d) (m : Nat) (X : Mask (Pos l d m)) (b : Nat) : Prop :=
  ∃ w : Word, w≠[] ∧ play (machine P m) (machine P m).final w=X ∧
    ∀ v s : Word, v≠[] → v++s=w →
      canonicalPotential (play (machine P m) (machine P m).final v)≤b

theorem coreWordPeakLE_iff_capped (P : Spec l d) (m : Nat) (X : Mask (Pos l d m)) (b : Nat) :
    CoreWordPeakLE P m X b ↔ CappedCoreRun P m b X := by
  constructor
  · rintro ⟨w,W,E,C⟩
    exact E ▸ capped_of_prefix P w W C
  · intro R
    obtain ⟨w,W,E,C⟩ := R.actual_prefix_word
    refine ⟨w,W,E,?_⟩
    intro v s V H
    have bound := C v.length (List.length_pos_iff.2 V)
    rwa [←H,List.take_left] at bound

noncomputable def corePeak (P : Spec l d) (m : Nat) (X : Mask (Pos l d m))
    (h : ∃ b, CoreWordPeakLE P m X b) : Nat := by
  classical
  exact Nat.find h

theorem corePeak_le_iff (P : Spec l d) (m : Nat) (X : Mask (Pos l d m))
    (h : ∃ b, CoreWordPeakLE P m X b) (b : Nat) :
    corePeak P m X h≤b ↔ CappedCoreRun P m b X := by
  classical
  unfold corePeak
  rw [←coreWordPeakLE_iff_capped]
  constructor
  · intro H
    obtain ⟨w,W,E,C⟩ := Nat.find_spec h
    exact ⟨w,W,E,fun v s V eq => (C v s V eq).trans H⟩
  · exact Nat.find_min' h

theorem target_le_corePeak (P : Spec l d) (m : Nat) (X : Mask (Pos l d m))
    (h : ∃ b, CoreWordPeakLE P m X b) : canonicalPotential X≤corePeak P m X h :=
  ((corePeak_le_iff P m X h _).1 (Nat.le_refl _)).inv.2

theorem parity_dimer_peak_three (P : Spec l d) (pres : PreservesLongParity P)
    (pivot1 : P.pivot=turn 0 1) (q2 : q l d=2) (hd : 3*q l d≤d+1) (m0 : 0<m) :
    let X : Mask (Pos l d m) := shortTwo 0 (atS d 1)
    ∀ b, CoreWordPeakLE P m X b ↔ 3≤b := by
  intro X b
  rw [coreWordPeakLE_iff_capped]
  constructor
  · intro R
    by_contra! B
    exact single_dimer_not_cap_two P q2 hd m0 (R.weaken (by omega))
  · intro H
    exact (parity_single_dimer_cap_three P (oddPivot_of_preserves P pres pivot1 q2) pivot1 q2 hd).weaken H

/-- An unconditional, sharp unit buffer for every identity-permutation
two-phase local mask, including long length two. -/
theorem identity_local_core_peak_bound (P : Spec l d) (idPerm : ∀ x, P.perm.toFun x=x)
    (pivot1 : P.pivot=turn 0 1) (q2 : q l d=2) (D4 : 4∣d+1) (hd : 3*q l d≤d+1)
    (m0 : 0<m) (T : Mask (Pos l d m)) (C : CoreOnly T) (L : HasLocalPhase T) :
    CoreWordPeakLE P m T (canonicalPotential T+1) := by
  apply (coreWordPeakLE_iff_capped P m T _).2
  by_cases LL : 4≤l+1
  · exact two_phase_local_capped P idPerm pivot1 q2 D4 hd LL m0 T C L
  · have e : 2∣l+1 := q2 ▸ Nat.gcd_dvd_left _ _
    have len : l+1=2 := by obtain ⟨n,E⟩ := e; omega
    have eL : l=1 := by omega
    subst l
    exact two_phase_local_capped_using P idPerm pivot1 q2 D4 hd
      (fun U UC E => length_two_eleven_descent P idPerm pivot1 q2 D4 hd m0 U UC E) m0 T C L

theorem seed_potential (P : Spec l d) (m : Nat) : canonicalPotential (machine P m).final=1 := by
  have E : (machine P m).final=CoprimeThree.single (Pos.finish : Pos l d m) := by
    funext q
    cases q <;> rfl
  rw [E]
  have A : ReversalFormal.ExitObstructions.occupied (CoprimeThree.single (Pos.finish : Pos l d m))={.finish} := by
    ext q
    cases q <;> simp [ReversalFormal.ExitObstructions.mem_occupied,CoprimeThree.single]
  simp [canonicalPotential,totalWeight,A,longMass,CoprimeThree.single,ReversalFormal.TopBand.bitCount]

def ActualWordPeakLE (P : Spec l d) (m : Nat) (X : Mask (Pos l d m)) (b : Nat) : Prop :=
  ∃ w : Word, play (machine P m) (machine P m).final w=X ∧
    ∀ v s : Word, v++s=w →
      canonicalPotential (play (machine P m) (machine P m).final v)≤b

theorem actualWordPeakLE_iff_core (P : Spec l d) (m : Nat) (X : Mask (Pos l d m))
    (C : CoreOnly X) (b : Nat) :
    ActualWordPeakLE P m X b ↔ 1≤b ∧ CoreWordPeakLE P m X b := by
  constructor
  · rintro ⟨w,E,B⟩
    have start := B [] w rfl
    change canonicalPotential (machine P m).final≤b at start
    rw [seed_potential] at start
    refine ⟨start,w,?_,E,fun v s _ => B v s⟩
    intro W
    subst w
    have eq := congrFun E (Pos.finish : Pos l d m)
    change true=X .finish at eq
    rw [C.1] at eq
    contradiction
  · rintro ⟨start,w,_,E,B⟩
    refine ⟨w,E,fun v s eq => ?_⟩
    by_cases V : v=[]
    · subst v
      change canonicalPotential (machine P m).final≤b
      rwa [seed_potential]
    · exact B v s V eq

theorem nonidentity_core_word_peak_thirteen (b : Nat) :
    CoreWordPeakLE ParitySwapBarrier.witness 1 ParitySwapBarrier.target b ↔ 13≤b := by
  have C : CoreOnly ParitySwapBarrier.target := ⟨rfl,rfl⟩
  constructor
  · rintro ⟨w,W,E,B⟩
    obtain ⟨v,s,V,H,rank⟩ := ParitySwapBarrier.all_words_overshoot w E
    exact (Nat.succ_le_of_lt rank).trans (B v s V H)
  · intro H
    exact ((actualWordPeakLE_iff_core _ _ _ C _).1
      ((ParitySwapBarrier.exact_peak_thirteen b).2 H)).2

end ReversalFormal.GeneralGates
