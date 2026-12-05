import Std

/- Theorems about arbitrary sets of positions. A relabelling is supplied
   with its inverse, so no global assumptions about injectivity are used. -/
namespace HoleSupports

abbrev Region (Q : Type) := Q → Prop
def Sub {Q : Type} (X Y : Region Q) := ∀ x, X x → Y x
def Proper {Q : Type} (X : Region Q) := ∃ x, ¬ X x

structure Relabel (Q : Type) where
  f : Q → Q
  g : Q → Q
  gf : ∀ x, g (f x) = x
  fg : ∀ x, f (g x) = x

def act {Q : Type} (p : Relabel Q) (X : Region Q) : Region Q := fun x => X (p.g x)
def inv {Q : Type} (p : Relabel Q) : Relabel Q := ⟨p.g, p.f, p.fg, p.gf⟩

theorem proper_act {Q : Type} (p : Relabel Q) {X : Region Q} (hx : Proper X) :
    Proper (act p X) := by
  obtain ⟨x,hx⟩ := hx
  exact ⟨p.f x, by simpa [act,p.gf] using hx⟩

structure System (Q : Type) where
  next : Q → Q
  rotation : Relabel Q
  twist : Q → Relabel Q
  fixes : ∀ h, (twist h).f h = h

variable {Q : Type}

-- A move rotates or uses the local permutation at an available hole.
inductive Move (S : System Q) : Region Q → Region Q → Prop
  | rot (Z) : Move S Z (act S.rotation Z)
  | unrot (Z) : Move S Z (act (inv S.rotation) Z)
  | localF (Z) (h : Q) : Z h → Move S Z (act (S.twist h) Z)
  | localB (Z) (h : Q) : Z h → Move S Z (act (inv (S.twist h)) Z)

inductive Path (S : System Q) (Z : Region Q) : Region Q → Prop
  | nil : Path S Z Z
  | step {X Y} : Path S Z X → Move S X Y → Path S Z Y

def Closed (S : System Q) (Z : Region Q) := ∀ h, Z h → Z (S.next h)
def Boundary (S : System Q) (Z : Region Q) := ∃ h, Z h ∧ ¬ Z (S.next h)

structure Trap (S : System Q) (F : Region Q → Prop) : Prop where
  proper : ∀ B, F B → Proper B
  closed : ∀ B, F B → Closed S B
  stable : ∀ {B D}, F B → Move S B D → F D

def Good (S : System Q) (Z : Region Q) :=
  ∀ (F : Region Q → Prop), Trap S F → ∀ B, F B → ¬ Sub Z B

theorem path_proper (S : System Q) {Z X : Region Q} (p : Path S Z X)
    (hz : Proper Z) : Proper X := by
  induction p with
  | nil => exact hz
  | step _ m ih =>
    cases m <;> exact proper_act _ ih

-- Without an accessible boundary the full orbit is itself a trap.
theorem escape (S : System Q) {Z : Region Q} (proper : Proper Z) (good : Good S Z) :
    ∃ X, Path S Z X ∧ Boundary S X := by
  apply Classical.byContradiction
  intro hn
  have ht : Trap S (Path S Z) := {
    proper := fun _ p => path_proper S p proper
    closed := by
      intro X p h hx
      apply Classical.byContradiction
      intro missing
      exact hn ⟨X,p,h,hx,missing⟩
    stable := fun p m => Path.step p m }
  exact good (Path S Z) ht Z Path.nil (fun _ h => h)

-- Outside the reset and exchange positions the reverse gate is bijective.
def AgreesOff (S : System Q) (h : Q) (T X : Region Q) :=
  ∀ j, j ≠ h → j ≠ S.next h → (T j ↔ X ((S.twist h).f j))

-- No predecessor of a trapped target escapes. The unused input is arbitrary.
theorem trap_lifts (S : System Q) {F : Region Q → Prop} (ht : Trap S F)
    {B T X : Region Q} {h : Q} (mem : F B) (sub : Sub T B)
    (focus : T h) (away : AgreesOff S h T X) :
    F (act (S.twist h) B) ∧ Sub X (act (S.twist h) B) := by
  let p := S.twist h
  have bh := sub h focus
  refine ⟨ht.stable mem (Move.localF B h bh), ?_⟩
  intro k xk
  change B (p.g k)
  by_cases H : p.g k = h
  · simpa [H] using bh
  by_cases Y : p.g k = S.next h
  · simpa [Y] using ht.closed B mem h bh
  apply sub
  apply (away (p.g k) H Y).mpr
  change X (p.f (p.g k))
  rw [p.fg k]
  exact xk

-- Choosing the unused long input to be zero preserves goodness backwards,
-- even when the short pair forces the exchanged long bit to be one.
theorem good_lifts (S : System Q) {T X : Region Q} {h : Q}
    (good : Good S T) (unused : X h) (away : AgreesOff S h T X) : Good S X := by
  intro F ht B mem sub
  let p := S.twist h
  have bh := sub h unused
  have mem' : F (act (inv p) B) := ht.stable mem (Move.localB B h bh)
  have pivot : act (inv p) B h := by simpa [act,inv,p,S.fixes] using bh
  apply good F ht (act (inv p) B) mem'
  intro j tj
  by_cases H : j = h
  · simpa [H] using pivot
  by_cases Y : j = S.next h
  · simpa [Y] using ht.closed _ mem' h pivot
  exact sub (p.f j) ((away j H Y).mp tj)

#print axioms escape
#print axioms trap_lifts
#print axioms good_lifts
end HoleSupports
namespace HoleSupports
abbrev C (m : Nat) := Fin (m+1)

theorem cancel_closed {m : Nat} (H : Region (C m))
    (add : ∀ x y, H x → H y → H (x+y))
    (h x : C m) (hh : H h) (hs : H (h+x)) : H x := by
  let v (j : Nat) : C m := Fin.ofNat (m+1) (j*h.val + x.val)
  have base : v 1 = h+x := by apply Fin.ext; simp [v,Fin.val_add]
  have succ (j : Nat) : v (j+1) = h + v j := by
    apply Fin.ext
    simp only [v,Fin.val_ofNat,Fin.val_add,Nat.add_mod_mod,Nat.succ_mul]
    congr 1
    omega
  have walk (j : Nat) : H (v (j+1)) := by
    induction j with
    | zero => simpa [base] using hs
    | succ j ih => rw [succ (j+1)]; exact add _ _ hh ih
  have final : v (m+1) = x := by
    apply Fin.ext
    simp [v,Nat.mod_eq_of_lt x.isLt]
  simpa [final] using walk m

-- Group operations on Fin (m+1) are computed modulo m+1.
structure Obstruction {m : Nat} (p : Relabel (C m)) (a : C m)
    (H : Region (C m)) : Prop where
  zero : H 0
  offset : H a
  proper : Proper H
  add : ∀ x y, H x → H y → H (x+y)
  stable : ∀ x, H (p.f x) ↔ H x

inductive CenterPath {m : Nat} (p : Relabel (C m)) (a : C m)
    (Z : Region (C m)) : Region (C m) → Prop
  | start : CenterPath p a Z Z
  | center {X} : CenterPath p a Z X → (h : C m) → X h →
      CenterPath p a Z (fun i => X (h+i))
  | forward {X} : CenterPath p a Z X → X a → CenterPath p a Z (act p X)
  | backward {X} : CenterPath p a Z X → X a → CenterPath p a Z (act (inv p) X)

theorem centered_zero {m : Nat} {p : Relabel (C m)} {a : C m}
    (fix : p.f 0 = 0) {Z X : Region (C m)} (hz : Z 0)
    (w : CenterPath p a Z X) : X 0 := by
  have f0 : p.g 0 = 0 := by simpa [fix] using p.gf 0
  induction w with
  | start => exact hz
  | center _ h hh _ => simpa using hh
  | forward _ _ ih => simpa [act,f0] using ih
  | backward _ _ ih => simpa [act,inv,fix] using ih

theorem obstruction_of_no_exit {m : Nat} {p : Relabel (C m)} {a : C m}
    (fix : p.f 0 = 0) {Z : Region (C m)} (hz : Z 0) (proper : Proper Z)
    (blocked : ∀ X, CenterPath p a Z X → X a) :
    ∃ H, Obstruction p a H := by
  let H : Region (C m) := fun i => ∀ X, CenterPath p a Z X → X i
  refine ⟨H, ⟨?_, blocked, ?_, ?_, ?_⟩⟩
  · exact fun _ w => centered_zero fix hz w
  · obtain ⟨x,hx⟩ := proper
    exact ⟨x,fun h => hx (h Z .start)⟩
  · intro x y hx hy X w
    exact hy _ (CenterPath.center w x (hx X w))
  · intro x
    constructor
    · intro h X w
      have k := h _ (CenterPath.forward w (blocked X w))
      simpa [act,p.gf] using k
    · intro h X w
      exact h _ (CenterPath.backward w (blocked X w))

theorem in_obstruction {m : Nat} {p : Relabel (C m)} {a : C m}
    {H X : Region (C m)} (o : Obstruction p a H) (w : CenterPath p a H X) :
    X = H := by
  induction w with
  | start => rfl
  | center _ h hh ih =>
    subst_vars
    funext x
    exact propext ⟨cancel_closed _ o.add h x hh, o.add h x hh⟩
  | forward _ _ ih =>
    subst_vars
    funext x
    apply propext
    simpa [act,p.fg] using (o.stable (p.g x)).symm
  | backward _ _ ih =>
    subst_vars
    funext x
    exact propext (o.stable x)

theorem centered_criterion {m : Nat} (p : Relabel (C m)) (a : C m)
    (fix : p.f 0 = 0) :
    (∀ Z : Region (C m), Z 0 → Proper Z →
      ∃ X, CenterPath p a Z X ∧ ¬ X a) ↔ ¬ ∃ H, Obstruction p a H := by
  constructor
  · intro all ⟨H,o⟩
    obtain ⟨X,w,hx⟩ := all H o.zero o.proper
    rw [in_obstruction o w] at hx
    exact hx o.offset
  · intro no Z hz hp
    apply Classical.byContradiction
    intro ne
    apply no
    apply obstruction_of_no_exit fix hz hp
    intro X w
    apply Classical.byContradiction
    intro hx
    exact ne ⟨X,w,hx⟩

#print axioms centered_criterion
end HoleSupports
namespace HoleSupports
-- Short coordinates are in the chosen cyclic order U,V,W. For three
-- outside states the auxiliary bit is fixed to false; swapExtra = false
-- also leaves it unchanged on every transition.
structure Mask (Q : Type) where
  long : Q → Bool
  u : Bool
  v : Bool
  w : Bool
  extra : Bool

variable {Q : Type} [DecidableEq Q]
def gate (p : Relabel Q) (h y : Q) (swapExtra : Bool) (X : Mask Q) : Mask Q :=
  { long := fun j => if j = h then false else if j = y then X.u else X.long (p.f j)
    u := X.long (p.f y)
    v := X.long (p.f y)
    w := if swapExtra then X.extra else X.w
    extra := if swapExtra then X.w else X.extra }

def antecedent (p : Relabel Q) (h y : Q) (swapExtra : Bool) (T : Mask Q) : Mask Q :=
  { long := fun j => if p.g j = h then false else if p.g j = y then T.u else T.long (p.g j)
    u := T.long y
    v := false
    w := if swapExtra then T.extra else T.w
    extra := if swapExtra then T.w else T.extra }

theorem gate_antecedent (p : Relabel Q) (h y : Q) (diff : h ≠ y)
    (s : Bool) (T : Mask Q) (zero : T.long h = false) (equal : T.u = T.v) :
    gate p h y s (antecedent p h y s T) = T := by
  cases T with
  | mk l u v w e =>
    simp only at zero equal
    subst v
    unfold gate antecedent
    simp only [p.gf,ne_comm.mp diff,if_false,if_true]
    congr 1
    · funext j
      by_cases a : j = h
      · simp [a,zero]
      · by_cases b : j = y <;> simp [a,b,Ne.symm diff]
    all_goals cases s <;> rfl

def holes (X : Mask Q) : Region Q := fun x => X.long x = false

theorem gate_agrees (S : System Q) (h : Q) (s : Bool) (X : Mask Q) :
    AgreesOff S h (holes (gate (S.twist h) h (S.next h) s X)) (holes X) := by
  intro j jh jy
  simp [gate,holes,jh,jy]

theorem chosen_antecedent_good (S : System Q) (h : Q) (s : Bool)
    (diff : h ≠ S.next h) (T : Mask Q) (zero : T.long h = false)
    (equal : T.u = T.v) (good : Good S (holes T)) :
    Good S (holes (antecedent (S.twist h) h (S.next h) s T)) := by
  let X := antecedent (S.twist h) h (S.next h) s T
  have hf : (S.twist h).g h = h := by
    simpa [S.fixes] using (S.twist h).gf h
  have hx : holes X h := by simp [X,holes,antecedent,hf]
  apply good_lifts S good hx
  have ha := gate_agrees S h s X
  have eq : gate (S.twist h) h (S.next h) s X = T :=
    gate_antecedent _ _ _ diff s T zero equal
  rwa [eq] at ha

#print axioms gate_antecedent
#print axioms chosen_antecedent_good
end HoleSupports
namespace HoleSupports
-- An inclusion witness and a single exceptional coordinate prohibit different
-- nonidentity translation periods for BOTH indicator patterns.
theorem one_bit (X Y : Q → Prop) (q : Q) (s t : Q → Q)
    (one : ∀ x, x ≠ q → (X x ↔ Y x)) (x0 : ¬ X q) (y1 : Y q)
    (sq : s q ≠ q) (tq : t q ≠ q) (comm : s (t q) = t (s q))
    (xs : ∀ x, X (s x) ↔ X x) (yt : ∀ x, Y (t x) ↔ Y x) : False := by
  have incl (x : Q) (hx : X x) : Y x := by
    by_cases h : x = q
    · simpa [h] using y1
    · exact (one x h).mp hx
  have atT : X (t q) := (one _ tq).mpr ((yt q).mpr y1)
  have atST : Y (s (t q)) := incl _ ((xs _).mpr atT)
  rw [comm] at atST
  exact x0 ((xs q).mp ((one _ sq).mpr ((yt _).mp atST)))

private theorem add_fixes_only_zero {m : Nat} (q k : C m) (eq : q+k=q) : k=0 := by
  have h := congrArg Fin.val eq
  simp only [Fin.val_add] at h
  by_cases small : q.val + k.val < m+1
  · rw [Nat.mod_eq_of_lt small] at h
    apply Fin.ext
    simp only [Fin.val_zero]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : m+1 ≤ q.val+k.val),
        Nat.mod_eq_of_lt (by omega)] at h
    omega

def FullPeriod {m : Nat} (X : Region (C m)) :=
  ∀ k : C m, (∀ x, X (x+k) ↔ X x) → k=0

theorem full_period_neighbor {m : Nat} {X Y : Region (C m)} {q : C m}
    (one : ∀ x, x ≠ q → (X x ↔ Y x)) (x0 : ¬ X q) (y1 : Y q) :
    FullPeriod X ∨ FullPeriod Y := by
  classical
  by_cases ok : FullPeriod X
  · exact Or.inl ok
  apply Or.inr
  intro t yt
  apply Classical.byContradiction
  intro tn
  have bad : ∃ s : C m, (∀ x, X (x+s) ↔ X x) ∧ s ≠ 0 := by
    apply Classical.byContradiction
    intro nh
    apply ok
    intro s hs
    apply Classical.byContradiction
    exact fun sn => nh ⟨s,hs,sn⟩
  obtain ⟨s,xs,sn⟩ := bad
  apply one_bit X Y q (· + s) (· + t) one x0 y1
    (fun h => sn (add_fixes_only_zero _ _ h)) (fun h => tn (add_fixes_only_zero _ _ h))
    _ xs yt
  apply Fin.ext
  simp only [Fin.val_add,Nat.mod_add_mod]
  rw [Nat.add_right_comm]
#print axioms full_period_neighbor
end HoleSupports
namespace HoleSupports
-- Reading a cyclic subword from a specified point gives these lemmas
-- immediately. Neither proof enumerates lengths or short-ring patterns.
theorem odd_equal (k : Nat) (b : Nat → Bool) (closed : b (2*k+1) = b 0) :
    ∃ i, i < 2*k+1 ∧ b i = b (i+1) := by
  apply Classical.byContradiction
  intro hn
  have diff (i : Nat) (hi : i < 2*k+1) : b i ≠ b (i+1) :=
    fun eq => hn ⟨i,hi,eq⟩
  have even (j : Nat) (hj : j ≤ k) : b (2*j) = b 0 := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have x := diff (2*j) (by omega)
      have y := diff (2*j+1) (by omega)
      have prior := ih (by omega)
      have two : 2*(j+1) = 2*j+1+1 := by omega
      rw [two]
      cases e : b (2*j) <;> cases f : b (2*j+1) <;> cases g : b (2*j+1+1) <;>
        simp_all
  exact diff (2*k) (by omega) ((even k (by omega)).trans closed.symm)

theorem odd_gap (k : Nat) (b : Nat → Bool) (one : b 0 = true)
    (closed : b (2*k+1) = b 0) (isolated : ∀ i, b i = true → b (i+1) = false) :
    ∃ i, i < 2*k+1 ∧ b i = true ∧ b (i+1) = false ∧ b (i+2) = false := by
  apply Classical.byContradiction
  intro hn
  have even (j : Nat) (hj : j ≤ k) : b (2*j) = true := by
    induction j with
    | zero => exact one
    | succ j ih =>
      have e := ih (by omega)
      have f := isolated (2*j) e
      have two : 2*(j+1) = 2*j+2 := by omega
      rw [two]
      cases g : b (2*j+2) with
      | true => rfl
      | false => exact False.elim (hn ⟨2*j,by omega,e,f,g⟩)
  have f := isolated (2*k) (even k (by omega))
  simp [closed,one] at f

#print axioms odd_equal
#print axioms odd_gap
end HoleSupports
