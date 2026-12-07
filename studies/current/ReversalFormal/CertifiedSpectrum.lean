import ReversalFormal.GeneralInverseSemantics

namespace ReversalFormal

private def pairDFA (D : DFA Q) (q r : Q) : DFA (Q × Q) :=
  ⟨(q,r),fun p b => (D.step p.1 b,D.step p.2 b),fun p => D.final p.1 != D.final p.2⟩

private theorem pairDFA_run (D : DFA Q) (a z q r : Q) (w : Word) :
    run (pairDFA D a z) (q,r) w=(run D q w,run D r w) := by
  induction w generalizing q r with
  | nil => rfl
  | cons b w ih => exact ih (D.step q b) (D.step r b)

theorem accessible_bounded (D : DFA Q) [Fintype Q] :
    accessible D ↔ ∀ q, ∃ w : Word, w.length<Fintype.card Q ∧ run D D.start w=q := by
  constructor
  · intro H q
    obtain ⟨w,E,L⟩ := shortest_run_bound D D.start q (H q)
    exact ⟨w,L,E⟩
  · intro H q
    obtain ⟨w,_,E⟩ := H q
    exact ⟨w,E⟩

theorem separation_bounded (D : DFA Q) [Fintype Q] :
    separation D ↔ ∀ q r, q≠r → ∃ w : Word, w.length<(Fintype.card Q)^2 ∧
      D.final (run D q w)≠D.final (run D r w) := by
  classical
  constructor
  · intro H q r ne
    have E : ∃ w : Word, D.final (run D q w)≠D.final (run D r w) := by
      by_contra! F
      exact ne (H q r F)
    obtain ⟨u,U⟩ := E
    obtain ⟨w,W,L⟩ := shortest_run_bound (pairDFA D q r) (q,r) (run D q u,run D r u)
      ⟨u,pairDFA_run D q r q r u⟩
    rw [pairDFA_run] at W
    rw [Fintype.card_prod,←pow_two] at L
    exact ⟨w,L,fun V => U ((congrArg D.final (congrArg Prod.fst W)).symm.trans
      (V.trans (congrArg D.final (congrArg Prod.snd W))))⟩
  · intro H q r eq
    by_contra ne
    obtain ⟨w,_,F⟩ := H q r ne
    exact F (eq w)

theorem prefixFree_bounded (D : DFA Q) [Fintype Q] (A : accessible D) :
    prefixFree (accepts D) ↔ ∀ q, D.final q=true →
      ∀ (b : Bool) (w : Word), w.length<Fintype.card Q → D.final (run D (D.step q b) w)=false := by
  constructor
  · intro H q F b w _
    apply Bool.eq_false_iff.2
    intro B
    obtain ⟨u,U⟩ := A q
    have A' : accepts D u=true := by simpa [accepts,U] using F
    have B' : accepts D (u++b::w)=true := by simpa [accepts,run_append,U] using B
    exact List.cons_ne_nil b w (H u (b::w) A' B')
  · intro H u v U V
    cases v with
    | nil => rfl
    | cons b v =>
      let q := run D D.start u
      have E : D.final q=true := U
      have K : D.final (run D (D.step q b) v)=true := by
        simpa [accepts,run_append,q] using V
      obtain ⟨w,W,L⟩ := shortest_run_bound D (D.step q b) (run D (D.step q b) v) ⟨v,rfl⟩
      have C := H q E b w L
      rw [W,K] at C
      contradiction

def boundedWords : Nat → List Word
  | 0 => []
  | n+1 => [] :: ((boundedWords n).map (false::·)) ++ ((boundedWords n).map (true::·))

@[simp] theorem mem_boundedWords (w : Word) (n : Nat) :
    w∈boundedWords n ↔ w.length<n := by
  induction n generalizing w with
  | zero => simp [boundedWords]
  | succ n ih =>
    cases w with
    | nil => simp [boundedWords]
    | cons b w =>
      cases b <;> simp [boundedWords,ih]

/-- One certified finite description for the entire labelled binary spectrum.
The tests are on ordinary transitions; shortest-run arguments prove the
cutoffs rather than extrapolating observed instances. -/
def BoundedMinimalPrefixFree (D : DFA (Fin n)) : Prop :=
  (∀ q, ∃ w∈boundedWords n, run D D.start w=q) ∧
  (∀ q r, q≠r → ∃ w∈boundedWords (n^2), D.final (run D q w)≠D.final (run D r w)) ∧
  (∀ q, D.final q=true → ∀ b w, w∈boundedWords n → D.final (run D (D.step q b) w)=false)

theorem boundedMinimalPrefixFree_iff (D : DFA (Fin n)) :
    BoundedMinimalPrefixFree D ↔ accessible D ∧ separation D ∧ prefixFree (accepts D) := by
  unfold BoundedMinimalPrefixFree
  rw [accessible_bounded,separation_bounded]
  simp only [Fintype.card_fin,mem_boundedWords] 
  constructor
  · rintro ⟨A,S,F⟩
    exact ⟨A,S,(prefixFree_bounded D ((accessible_bounded D).2 (by simpa using A))).2 (by simpa using F)⟩
  · rintro ⟨A,S,F⟩
    exact ⟨A,S,by
      have H := (prefixFree_bounded D ((accessible_bounded D).2 (by simpa using A))).1 F
      simpa using H⟩

theorem mask_bounded_iff (D : DFA (Fin n)) (X : Mask (Fin n)) :
    (∃ w∈boundedWords (2^n), play D D.final w=X) ↔ X∈({Y | ∃ w, play D D.final w=Y} : Set (Mask (Fin n))) := by
  constructor
  · rintro ⟨w,_,W⟩
    exact ⟨w,W⟩
  · intro H
    obtain ⟨w,W,L⟩ := reverse_short_word D X H
    exact ⟨w,mem_boundedWords w _ |>.2 (by simpa using L),W⟩

theorem bounded_reverse_card (D : DFA (Fin n)) (A : accessible D) :
    Nat.card {X : Mask (Fin n) // ∃ w∈boundedWords (2^n), play D D.final w=X} =
      Nat.card (Residuals (reverseLang (accepts D))) := by
  have E : {X : Mask (Fin n) // ∃ w∈boundedWords (2^n), play D D.final w=X} ≃ Reached D :=
    ⟨fun X => ⟨X.val,(mask_bounded_iff D X.val).1 X.prop⟩,
      fun X => ⟨X.val,(mask_bounded_iff D X.val).2 X.prop⟩,fun _ => rfl,fun _ => rfl⟩
  let R := reversedEquiv D A
  exact Nat.card_congr (E.trans ⟨R.toFun,R.invFun,R.left_inv,R.right_inv⟩)

/-- Constructor-level correctness, not a closed numerical spectrum formula.
The state type Fin n loses no labelled n-state witness. -/
theorem labelled_binary_prefixfree_spectrum (n r : Nat) :
    (∃ D : DFA (Fin n), BoundedMinimalPrefixFree D ∧
      Nat.card {X : Mask (Fin n) // ∃ w∈boundedWords (2^n), play D D.final w=X}=r) ↔
    ∃ D : DFA (Fin n), accessible D ∧ separation D ∧ prefixFree (accepts D) ∧
      Nat.card (Residuals (reverseLang (accepts D)))=r := by
  constructor
  · rintro ⟨D,B,R⟩
    obtain ⟨A,S,F⟩ := (boundedMinimalPrefixFree_iff D).1 B
    exact ⟨D,A,S,F,(bounded_reverse_card D A).symm.trans R⟩
  · rintro ⟨D,A,S,F,R⟩
    exact ⟨D,(boundedMinimalPrefixFree_iff D).2 ⟨A,S,F⟩,(bounded_reverse_card D A).trans R⟩


def renameDFA (D : DFA Q) (e : Q ≃ V) : DFA V :=
  ⟨e D.start,fun q a => e (D.step (e.symm q) a),fun q => D.final (e.symm q)⟩

theorem renameDFA_run (D : DFA Q) (e : Q ≃ V) (q : Q) (w : Word) :
    run (renameDFA D e) (e q) w=e (run D q w) := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih =>
    rw [run_cons,run_cons]
    change run (renameDFA D e) (e (D.step (e.symm (e q)) a)) w=_
    rw [e.symm_apply_apply]
    exact ih _

theorem renameDFA_lang (D : DFA Q) (e : Q ≃ V) :
    accepts (renameDFA D e)=accepts D := by
  funext w
  unfold accepts
  rw [show (renameDFA D e).start=e D.start from rfl,renameDFA_run]
  change D.final (e.symm (e _))=_
  rw [e.symm_apply_apply]

theorem renameDFA_accessible (D : DFA Q) (e : Q ≃ V) (A : accessible D) :
    accessible (renameDFA D e) := by
  intro v
  obtain ⟨w,W⟩ := A (e.symm v)
  exact ⟨w,by rw [show (renameDFA D e).start=e D.start from rfl,renameDFA_run,W,e.apply_symm_apply]⟩

theorem renameDFA_separation (D : DFA Q) (e : Q ≃ V) (S : separation D) :
    separation (renameDFA D e) := by
  intro p q E
  have H : e.symm p=e.symm q := by
    apply S
    intro w
    have K := E w
    rw [←e.apply_symm_apply p,←e.apply_symm_apply q,renameDFA_run,renameDFA_run] at K
    change D.final (e.symm (e _))=D.final (e.symm (e _)) at K
    simpa only [e.symm_apply_apply] using K
  exact e.symm.injective H

theorem unlabelled_binary_prefixfree_spectrum (n r : Nat) :
    (∃ D : DFA (Fin n), BoundedMinimalPrefixFree D ∧
      Nat.card {X : Mask (Fin n) // ∃ w∈boundedWords (2^n), play D D.final w=X}=r) ↔
    ∃ (Q : Type) (_ : Fintype Q) (D : DFA Q), Fintype.card Q=n ∧ accessible D ∧ separation D ∧
      prefixFree (accepts D) ∧ Nat.card (Residuals (reverseLang (accepts D)))=r := by
  rw [labelled_binary_prefixfree_spectrum]
  constructor
  · rintro ⟨D,A,S,F,R⟩
    exact ⟨Fin n,inferInstance,D,Fintype.card_fin n,A,S,F,R⟩
  · rintro ⟨Q,inst,D,H,A,S,F,R⟩
    let e : Q ≃ Fin n := Fintype.equivFinOfCardEq H
    refine ⟨renameDFA D e,renameDFA_accessible D e A,renameDFA_separation D e S,?_,?_⟩
    · simpa [renameDFA_lang] using F
    · simpa [renameDFA_lang] using R

end ReversalFormal
