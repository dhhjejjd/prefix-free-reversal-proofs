import ReversalFormal.CoprimeThree

namespace ReversalFormal.CoprimeThree
open ReversalFormal

def CoreOnly (X : Mask (Pos m)) : Prop :=
  X .finish = false ∧ X .dead = false

theorem core_pre (P : Spec m) (a : Bool) {X : Mask (Pos m)}
    (h : CoreOnly X) : CoreOnly (pre (machine P) a X) := by
  cases a <;> exact ⟨h.2,h.2⟩

def Region (m : Nat) := Long m → Prop

def image (f : Long m → Long m) (U : Region m) : Region m :=
  fun y => ∃ x, U x ∧ f x=y

/-- All the conditions used by the upper bound. In particular it requires
only the real one-step spin and the real zero-anchored gate. A full paper
obstruction family satisfies these conditions. -/
structure ActualTrap (P : Spec m) (F : Region m → Prop) : Prop where
  proper : ∀ U, F U → ∃ x, ¬ U x
  closed : ∀ U, F U → ∀ x, U x → U (turn x P.pivot.val)
  spin : ∀ U, F U → F (image (fun x => turn x 1) U)
  zeroAnchor : ∀ U, F U → U 0 → F (image P.perm.toFun U)

def holes (X : Mask (Pos m)) : Region m := fun l => X (.long l) = false

def Good (P : Spec m) (X : Mask (Pos m)) : Prop :=
  ¬ ∃ F : Region m → Prop, ActualTrap P F ∧
      ∃ U, F U ∧ ∀ x, holes X x → U x

theorem turn_add_cancel (r a : Long m) (ne : a ≠ 0) :
    ∃ s : Long m, s ≠ r ∧ turn s a.val = r := by
  let k := (m+1)-a.val
  let s := turn r k
  have e : k+a.val=m+1 := by
    have lt := a.isLt
    dsimp [k]
    omega
  have hit : turn s a.val = r := by rw [show s=turn r k from rfl,turn_add,e,turn_period]
  refine ⟨s, ?_, hit⟩
  intro eq
  rw [eq] at hit
  have t : turn a r.val = turn r a.val := by
    apply Fin.ext
    simp [turn,Nat.add_comm]
  have eq' : turn a r.val = turn 0 r.val := t.trans (hit.trans (turn_start r).symm)
  exact ne (turn_inj r.val eq')

theorem seed_good (P : Spec m) (q : Long m) : Good P (single (.long q)) := by
  rintro ⟨F,trap,U,member,covered⟩
  obtain ⟨r,nr⟩ := trap.proper U member
  obtain ⟨s,ns,hs⟩ := turn_add_cancel r P.pivot P.pivot_ne_zero
  have hit (x : Long m) (hx : x≠q) : U x := by
    apply covered
    simp [holes,single,hx]
  have eq : r=q := by
    by_cases re : r=q
    · exact re
    · exact False.elim (nr (hit r re))
  have existsPred := trap.closed U member s (hit s (by rwa [←eq]))
  exact nr (hs ▸ existsPred)

theorem empty_good (P : Spec m) : Good P (emptyMask : Mask (Pos m)) := by
  rintro ⟨F,trap,U,hu,cov⟩
  obtain ⟨r,nr⟩ := trap.proper U hu
  exact nr (cov r rfl)

theorem lift_spin (P : Spec m) (X : Mask (Pos m)) {U : Region m}
    (cover : ∀ x, holes (pre (machine P) true X) x → U x) :
    ∀ y, holes X y → image (fun x => turn x 1) U y := by
  intro y hy
  let x := turn y ((m+1)-1)
  have eq : turn x 1=y := by
    change turn (turn y ((m+1)-1)) 1=y
    rw [turn_add,show (m+1)-1+1=m+1 by omega,turn_period]
  refine ⟨x,cover x ?_,eq⟩
  change X (.long (turn x 1))=false
  simpa [holes,eq] using hy

theorem lift_gate (P : Spec m) (X : Mask (Pos m)) (hc : CoreOnly X)
    {F : Region m → Prop} (trap : ActualTrap P F)
    {U : Region m} (hu : F U)
    (cover : ∀ x, holes (pre (machine P) false X) x → U x) :
    U 0 ∧ ∀ y, holes X y → image P.perm.toFun U y := by
  have zero : U 0 := by
    apply cover
    change X (gate P (.long 0)) = false
    simpa [gate] using hc.1
  have pivot : U P.pivot := by
    simpa [turn_start] using trap.closed U hu 0 zero
  refine ⟨zero, ?_⟩
  intro y hy
  let x := P.perm.invFun y
  have eq : P.perm.toFun x=y := P.perm.right_inv y
  refine ⟨x,?_,eq⟩
  by_cases h0 : x=0
  · simpa [h0] using zero
  by_cases ha : x=P.pivot
  · simpa [ha] using pivot
  · apply cover
    change X (gate P (.long x))=false
    simpa [holes,gate,h0,ha,eq] using hy

theorem good_pre (P : Spec m) {X : Mask (Pos m)}
    (hc : CoreOnly X) (hg : Good P X) (a : Bool) :
    Good P (pre (machine P) a X) := by
  rintro ⟨F,trap,U,hu,cov⟩
  apply hg
  cases a with
  | false =>
    obtain ⟨zero,lift⟩ := lift_gate P X hc trap hu cov
    exact ⟨F,trap,_,trap.zeroAnchor U hu zero,lift⟩
  | true =>
    exact ⟨F,trap,_,trap.spin U hu,lift_spin P X cov⟩

def Valid (P : Spec m) (X : Mask (Pos m)) : Prop :=
  X=isFinal ∨ (CoreOnly X ∧ Good P X)

theorem valid_pre (P : Spec m) (a : Bool) {X : Mask (Pos m)}
    (v : Valid P X) : Valid P (pre (machine P) a X) := by
  rcases v with rfl | ⟨hc,hg⟩
  · cases a with
    | false =>
      rw [pre_root_b]
      exact Or.inr ⟨⟨rfl,rfl⟩,seed_good P 0⟩
    | true =>
      rw [pre_root_p]
      exact Or.inr ⟨⟨rfl,rfl⟩,empty_good P⟩
  · exact Or.inr ⟨core_pre P a hc,good_pre P hc hg a⟩

theorem valid_play (P : Spec m) (X : Mask (Pos m)) (w : Word) (v : Valid P X) :
    Valid P (play (machine P) X w) := by
  induction w generalizing X with
  | nil => exact v
  | cons a w ih => exact ih _ (valid_pre P a v)

/-- Necessity from a real binary word, not a contract on a gate machine. -/
theorem actual_obstruction_upper (P : Spec m) (a : Bool) (w : Word) :
    CoreOnly (play (machine P) isFinal (a::w)) ∧
      Good P (play (machine P) isFinal (a::w)) := by
  have h := valid_play P isFinal (a::w) (Or.inl rfl)
  rcases h with eq | result
  · have co : CoreOnly (play (machine P) isFinal (a::w)) := by
      rw [play_cons]
      have c0 : CoreOnly (pre (machine P) a isFinal) := by cases a <;> exact ⟨rfl,rfl⟩
      generalize pre (machine P) a isFinal = X at c0 ⊢
      clear eq
      induction w generalizing X with
      | nil => exact c0
      | cons d w ih => exact ih _ (core_pre P d c0)
    rw [eq] at co
    exact False.elim (Bool.noConfusion co.1)
  · exact result

def GoodCore (P : Spec m) := {X : Mask (Pos m) // CoreOnly X ∧ Good P X}

def ResidualUpper (P : Spec m) :=
  Sum Unit (GoodCore P)

noncomputable def rawUpper (P : Spec m) (X : Reached (machine P)) :
    Option (Mask (Pos m)) :=
  @ite _ (X.val=isFinal) (Classical.propDecidable _) none (some X.val)

theorem rawUpper_inj (P : Spec m) : Function.Injective (rawUpper P) := by
  intro X Y h
  by_cases hx : X.val=isFinal <;> by_cases hy : Y.val=isFinal
  · exact Subtype.ext (hx.trans hy.symm)
  · simp [rawUpper,hx,hy] at h
  · simp [rawUpper,hx,hy] at h
  · apply Subtype.ext
    simpa [rawUpper,hx,hy] using h

noncomputable def liftUpper (P : Spec m) (X : Reached (machine P)) : ResidualUpper P :=
  @dite _ (X.val=isFinal) (Classical.propDecidable _) (fun _ => .inl ())
    (fun h => .inr ⟨X.val, by
      obtain ⟨w, eq⟩ := X.property
      cases w with
      | nil => exact False.elim (h eq.symm)
      | cons a w =>
        rw [←eq]
        exact actual_obstruction_upper P a w⟩)

def forgetUpper (P : Spec m) : ResidualUpper P → Option (Mask (Pos m))
  | .inl _ => none
  | .inr X => some X.val

theorem forget_lift (P : Spec m) (X : Reached (machine P)) :
    forgetUpper P (liftUpper P X) = rawUpper P X := by
  by_cases h : X.val=isFinal <;> simp [liftUpper,forgetUpper,rawUpper,h]

theorem liftUpper_inj (P : Spec m) : Function.Injective (liftUpper P) := by
  intro X Y eq
  apply rawUpper_inj P
  rw [←forget_lift P X,←forget_lift P Y,eq]

/-- Injection for the minimal reverse DFA's residuals, obtained without an
assumption that reachable masks are distinct residuals. -/
noncomputable def residualUpper (P : Spec m)
    (r : Residuals (reverseLang (accepts (machine P)))) : ResidualUpper P :=
  liftUpper P ((reversedResiduals P).invFun r)

theorem residualUpper_inj (P : Spec m) : Function.Injective (residualUpper P) := by
  intro x y xy
  have h := congrArg (reversedResiduals P).toFun (liftUpper_inj P xy)
  rwa [(reversedResiduals P).right_inv,(reversedResiduals P).right_inv] at h

#print axioms actual_obstruction_upper
#print axioms residualUpper_inj

end ReversalFormal.CoprimeThree
