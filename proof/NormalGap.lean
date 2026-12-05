import HoleSupports
namespace NormalGap
open HoleSupports
variable {m r : Nat}
abbrev L (m : Nat) := Fin (m+1)
abbrev Q (m r : Nat) := Sum (L m) (Fin r)
abbrev Mask (m r : Nat) := Q m r → Prop
def neg (a : L m) : L m := Fin.ofNat (m+1) ((m+1)-a.val)
theorem assoc (x y z : L m) : (x+y)+z = x+(y+z) := by
  apply Fin.ext; simp [Fin.val_add,Nat.mod_add_mod,Nat.add_mod_mod,Nat.add_assoc]
theorem comm (x y : L m) : x+y=y+x := by
  apply Fin.ext; simp [Fin.val_add,Nat.add_comm]
theorem opposite (x : L m) : x+neg x=0 := by
  apply Fin.ext
  simp only [neg,Fin.val_add,Fin.val_ofNat,Nat.add_mod_mod,Fin.val_zero]
  have e : x.val+(m+1-x.val)=m+1 := by omega
  simp [e]
def shift (x : L m) (j : Nat) := x + Fin.ofNat (m+1) j
theorem shift_zero (x : L m) : shift x 0 = x := Fin.add_zero x
theorem shift_succ (x : L m) (j : Nat) : shift x (j+1) = shift (shift x 1) j := by
  apply Fin.ext
  simp only [shift,Fin.val_add,Fin.val_ofNat,Nat.add_mod_mod,Nat.mod_add_mod]
  congr 1; omega

structure Data (m r : Nat) where
  perm : Relabel (Fin r)
  b : Q m r → Option (Q m r)
  exitAt : ∀ x, b x = none ↔ x = .inl 0
  separate : ∀ x y u, b (.inl x) = some u → b y = some u → y = .inl x

def perm (D : Data m r) : Q m r → Q m r
  | .inl x => .inl (x + neg (1 : L m))
  | .inr s => .inr (D.perm.f s)
def back (D : Data m r) : Q m r → Q m r
  | .inl x => .inl (shift x 1)
  | .inr s => .inr (D.perm.g s)
theorem undo (D : Data m r) (x : Q m r) : back D (perm D x) = x := by
  cases x with
  | inl x =>
    simp only [back,perm,shift]
    change Sum.inl ((x + neg (1 : L m)) + 1) = _
    rw [assoc,comm (neg _) 1,opposite,Fin.add_zero]
  | inr s => simp [perm,back,D.perm.gf]
theorem redo (D : Data m r) (x : Q m r) : perm D (back D x) = x := by
  cases x with
  | inl x =>
    change Sum.inl ((x + 1) + neg (1 : L m)) = _
    rw [assoc,opposite,Fin.add_zero]
  | inr s => simp [perm,back,D.perm.fg]

def gate (D : Data m r) (S : Mask m r) (x : Q m r) := ∃ v, D.b x = some v ∧ S v
def rot (D : Data m r) (j : Nat) (x : Q m r) : Q m r :=
  Nat.rec x (fun _ q => perm D q) j

theorem rot_succ (D : Data m r) (j : Nat) (x : Q m r) :
    rot D (j+1) x = rot D j (perm D x) := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg (perm D) ih

theorem rot_long (D : Data m r) (j : Nat) (x : L m) :
    ∃ z : L m, rot D j (.inl x) = .inl z := by
  induction j with
  | zero => exact ⟨_,rfl⟩
  | succ j ih => obtain ⟨z,hz⟩ := ih; exact ⟨_,congrArg (perm D) hz⟩

theorem rot_onto (D : Data m r) (j : Nat) (x : Q m r) :
    ∃ y, rot D j y = x := by
  induction j generalizing x with
  | zero => exact ⟨x,rfl⟩
  | succ j ih => obtain ⟨y,e⟩ := ih (back D x); exact ⟨y,(congrArg (perm D) e).trans (redo D x)⟩

theorem perm_inj (D : Data m r) : Function.Injective (perm D) := by
  intro x y e
  simpa only [undo] using congrArg (back D) e
theorem rot_inj (D : Data m r) (j : Nat) : Function.Injective (rot D j) := by
  induction j with
  | zero => exact fun _ _ h => h
  | succ j ih => exact fun _ _ h => ih (perm_inj D h)

inductive Reach (D : Data m r) : Mask m r → Prop
  | blank : Reach D (fun _ => False)
  | seed : Reach D (fun x => x = .inl 0)
  | spin {S} : Reach D S → Reach D (fun x => S (perm D x))
  | letter {S} : Reach D S → Reach D (gate D S)

def ordinary (D : Data m r) (j : Nat) (S : Mask m r) (x : Q m r) :=
  gate D S (rot D j x)

theorem last_letter (D : Data m r) {T} (re : Reach D T) :
    (∀ x, ¬ T x) ∨ (∀ x y, T x → T y → x=y) ∨
    ∃ j S, Reach D S ∧ T = ordinary D j S := by
  induction re with
  | blank => exact Or.inl (fun _ h => h)
  | seed => exact Or.inr (Or.inl (fun _ _ a b => a.trans b.symm))
  | letter h _ => exact Or.inr (Or.inr ⟨0,_,h,rfl⟩)
  | spin h ih =>
    rcases ih with nil | sing | ⟨j,S,hs,eq⟩
    · exact Or.inl (fun x => nil _)
    · exact Or.inr (Or.inl (fun x y a b => perm_inj D (sing _ _ a b)))
    · exact Or.inr (Or.inr ⟨j+1,S,hs,by funext x; simp [eq,ordinary,rot_succ]⟩)

theorem spins (D : Data m r) (j : Nat) {S} (rs : Reach D S) :
    Reach D (fun x => S (rot D j x)) := by
  induction j with
  | zero => exact rs
  | succ j ih => simpa only [rot_succ] using Reach.spin ih

def Full (S : Mask m r) := ∀ i, S (.inl i)
def hole (v : L m) (x : Q m r) := x ≠ .inl v
def longPart (S : Mask m r) (x : L m) := S (.inl x)
def Presented (D : Data m r) (T : Mask m r) := ∃ j S, T = ordinary D j S

theorem not_full (D : Data m r) (big : 2 ≤ m) {T} (re : Reach D T) : ¬ Full T := by
  induction re with
  | blank => exact fun h => h 0
  | seed =>
    intro h
    have e : (⟨1,by omega⟩ : L m) = 0 := Sum.inl.inj (h ⟨1,by omega⟩)
    have := congrArg Fin.val e
    simp at this
  | spin _ ih =>
    intro h
    apply ih
    intro i
    have e := h (shift i 1)
    simpa only [← show back D (.inl i) = .inl (shift i 1) from rfl,redo] using e
  | letter _ _ =>
    intro h
    obtain ⟨v,b,_⟩ := h 0
    rw [(D.exitAt _).mpr rfl] at b
    contradiction

#print axioms not_full
def fill (T : Mask m r) (v : L m) : Mask m r
  | .inl i => i ≠ v
  | .inr s => T (.inr s)

theorem fiber_test {U V : Type} (f : U → Option V) (T : U → Prop) :
    (∃ S : V → Prop, ∀ x, T x ↔ ∃ v, f x = some v ∧ S v) ↔
    ((∀ x, f x = none → ¬ T x) ∧
     ∀ x y v, f x = some v → f y = some v → (T x ↔ T y)) := by
  constructor
  · intro ⟨S,h⟩
    constructor
    · intro x e tx
      obtain ⟨u,hu,_⟩ := (h x).mp tx
      rw [e] at hu
      contradiction
    · intro x y v xeq yeq
      simp [h x,h y,xeq,yeq]
  · intro ⟨no,fib⟩
    refine ⟨fun v => ∃ x, f x = some v ∧ T x, ?_⟩
    intro x
    constructor
    · intro tx
      cases e : f x with
      | none => exact (no x e tx).elim
      | some v => exact ⟨v,rfl,x,e,tx⟩
    · intro ⟨v,xeq,y,yeq,ty⟩
      exact (fib x y v xeq yeq).mpr ty

theorem lift_fill (D : Data m r) {T : Mask m r} {v : L m} (zero : ¬ T (.inl v))
    (pres : Presented D (fill T v)) : Presented D T := by
  obtain ⟨j,S,eq⟩ := pres
  let f x := D.b (rot D j x)
  have ff := (fiber_test f (fill T v)).mp
    ⟨S,fun x => Iff.of_eq (congrFun eq x)⟩
  have incl (x) : T x → fill T v x := by
    cases x with
    | inl i => exact fun ti e => zero (e ▸ ti)
    | inr s => exact id
  have rigid (x : L m) (y : Q m r) (u : Q m r)
      (e : f (.inl x) = some u) (e' : f y = some u) : y = .inl x := by
    obtain ⟨z,ez⟩ := rot_long D j x
    unfold f at e e'
    rw [ez] at e
    exact rot_inj D j ((D.separate z _ u e e').trans ez.symm)
  obtain ⟨S',hs⟩ := (fiber_test f T).mpr (by
    refine ⟨fun x e tx => ff.1 x e (incl x tx), ?_⟩
    intro x y u ex ey
    cases x with
    | inl i => rw [rigid i y u ex ey]
    | inr s =>
      cases y with
      | inr t => exact ff.2 _ _ u ex ey
      | inl i => rw [rigid i (.inr s) u ey ex])
  exact ⟨j,S',funext (fun x => propext (hs x))⟩

theorem cancel_left (x a b : L m) (h : x+a=x+b) : a=b := by
  have e := congrArg (fun z => neg x + z) h
  change neg x + (x+a) = neg x + (x+b) at e
  rwa [← assoc,← assoc,comm (neg x) x,opposite,comm 0 a,comm 0 b,Fin.add_zero,Fin.add_zero] at e

theorem hole_period (v : L m) : FullPeriod (fun i => i ≠ v) := by
  intro k per
  have h : v+k=v := Classical.byContradiction (fun ne => ((per v).mp ne) rfl)
  exact cancel_left v k 0 (h.trans (Fin.add_zero v).symm)

theorem two_points (big : 2 ≤ m) (v : L m) :
    ∃ a b : L m, a ≠ v ∧ b ≠ v ∧ a ≠ b := by
  let a : L m := ⟨0,by omega⟩
  let b : L m := ⟨1,by omega⟩
  let c : L m := ⟨2,by omega⟩
  have ab : a ≠ b := by intro e; have := congrArg Fin.val e; simp [a,b] at this
  have bc : b ≠ c := by intro e; have := congrArg Fin.val e; simp [b,c] at this
  have ac : a ≠ c := by intro e; have := congrArg Fin.val e; simp [a,c] at this
  by_cases h : v=a
  · exact ⟨b,c,h ▸ ab.symm,h ▸ ac.symm,bc⟩
  by_cases h' : v=b
  · exact ⟨a,c,Ne.symm h,h' ▸ bc.symm,ac⟩
  exact ⟨a,b,Ne.symm h,Ne.symm h',ab⟩

theorem fill_origin (D : Data m r) (big : 2 ≤ m) {T : Mask m r} {v : L m}
    (reachable : Reach D (fill T v)) :
    ∃ j S, Reach D S ∧ fill T v = ordinary D j S := by
  obtain ⟨a,b,ha,hb,ab⟩ := two_points big v
  rcases last_letter D reachable with blank | single | good
  · exact (blank (.inl a) ha).elim
  · exact (ab (Sum.inl.inj (single (.inl a) (.inl b) ha hb))).elim
  · exact good

-- Every extra missing set forces a missing pattern of full long period.
theorem gap_pattern (D : Data m r) (big : 2 ≤ m)
    (extra : ∃ T : Mask m r, ¬ Reach D T ∧ ¬ Full T) :
    ∃ S : Mask m r, ¬ Reach D S ∧ FullPeriod (longPart S) := by
  classical
  by_cases all : ∀ i : L m, ∃ y, D.b y = some (.inl i)
  · let T := fill (fun _ : Q m r => True) (0 : L m)
    refine ⟨T,?_,hole_period 0⟩
    intro re
    obtain ⟨j,S,rs,eq⟩ := fill_origin D big re
    change T = ordinary D j S at eq
    obtain ⟨z,hz⟩ := rot_onto D j (.inl 0)
    have zero : ¬ T z := by
      rw [eq]
      simp [ordinary,gate,hz,(D.exitAt _).mpr rfl]
    have z0 : z = .inl 0 := by
      cases z with
      | inr s => exact (zero True.intro).elim
      | inl i => exact congrArg Sum.inl (Classical.byContradiction zero)
    apply not_full D big rs
    intro i
    obtain ⟨y,hy⟩ := all i
    obtain ⟨x,hx⟩ := rot_onto D j y
    have good : T x := by
      cases x with
      | inr s => trivial
      | inl t =>
        intro e
        have e' : Sum.inl (α := L m) (β := Fin r) t = z := (congrArg Sum.inl e).trans z0.symm
        rw [e',hz] at hx
        rw [← hx,(D.exitAt _).mpr rfl] at hy
        contradiction
    rw [eq] at good
    obtain ⟨w,ew,sw⟩ := good
    rw [hx,hy] at ew
    exact Option.some.inj ew ▸ sw
  · obtain ⟨T,missing,notfull⟩ := extra
    by_cases pres : Presented D T
    · obtain ⟨j,S,e⟩ := pres
      obtain ⟨v,hv⟩ : ∃ v : L m, ∀ y, D.b y ≠ some (.inl v) := by
        apply Classical.byContradiction
        intro hn
        apply all
        intro i
        apply Classical.byContradiction
        intro no
        exact hn ⟨i,fun y h => no ⟨y,h⟩⟩
      let bit := Sum.inl (β := Fin r) v
      let X (q : Q m r) := S q ∧ q ≠ bit
      let Y (q : Q m r) := S q ∨ q = bit
      have miss (Z : Mask m r) (he : ∀ q, q ≠ bit → (Z q ↔ S q)) : ¬ Reach D Z := by
        intro rz
        apply missing
        have eq : ordinary D j Z = ordinary D j S := by
          funext x
          apply propext
          constructor
          · intro ⟨u,eu,zu⟩
            exact ⟨u,eu,(he u (fun h => hv _ (h ▸ eu))).mp zu⟩
          · intro ⟨u,eu,su⟩
            exact ⟨u,eu,(he u (fun h => hv _ (h ▸ eu))).mpr su⟩
        rw [e,←eq]
        exact spins D j (.letter rz)
      have per := full_period_neighbor (X := longPart X) (Y := longPart Y) (q := v)
        (by intro i hi; simp [longPart,X,Y,bit,hi])
        (by simp [longPart,X,bit]) (by simp [longPart,Y,bit])
      rcases per with px | py
      · exact ⟨X,miss X (by intro q h; simp [X,h]),px⟩
      · exact ⟨Y,miss Y (by intro q h; simp [Y,h]),py⟩
    · obtain ⟨v,hv⟩ : ∃ v : L m, ¬ T (.inl v) := by
        apply Classical.byContradiction
        exact fun h => notfull (fun i => Classical.byContradiction (fun n => h ⟨i,n⟩))
      refine ⟨fill T v,?_,hole_period v⟩
      intro re
      obtain ⟨j,S,_,e⟩ := fill_origin D big re
      exact pres (lift_fill D hv ⟨j,S,e⟩)
#print axioms gap_pattern
def rewind (D : Data m r) (j : Nat) (S : Mask m r) : Mask m r :=
  Nat.rec S (fun _ T x => T (back D x)) j

theorem rewind_miss (D : Data m r) (j : Nat) {S : Mask m r} (missing : ¬ Reach D S) :
    ¬ Reach D (rewind D j S) := by
  induction j with
  | zero => exact missing
  | succ j ih =>
    intro re
    apply ih
    have rx := Reach.spin re
    simpa only [rewind,undo] using rx

theorem rewind_long (D : Data m r) (j : Nat) (S : Mask m r) (x : L m) :
    rewind D j S (.inl x) = S (.inl (shift x j)) := by
  induction j generalizing x with
  | zero => rw [shift_zero]; rfl
  | succ j ih => exact (ih (shift x 1)).trans (congrArg (fun z => S (.inl z)) (shift_succ x j).symm)

theorem unshift (a x : L m) : (x + neg a) + a = x := by
  rw [assoc,comm (neg a) a,opposite,Fin.add_zero]

theorem orbit_inj (D : Data m r) {S : Mask m r} (p : FullPeriod (longPart S)) :
    Function.Injective (fun i : L m => rewind D i.val S) := by
  intro i j e
  have shifted (x : L m) : longPart S (x+i) = longPart S (x+j) := by
    have h := congrFun e (.inl x)
    simpa [longPart,rewind_long,shift,Fin.ofNat, Nat.mod_eq_of_lt] using h
  have stable : ∀ x, longPart S (x+(neg i+j)) ↔ longPart S x := by
    intro x
    have h := shifted (x+neg i)
    rw [unshift,assoc] at h
    exact Iff.of_eq h.symm
  have h := p _ stable
  have z := opposite i
  rw [comm i (neg i)] at z
  exact cancel_left (neg i) i j (z.trans h.symm)

def fullMask (s : Fin r → Prop) : Mask m r
  | .inl _ => True
  | .inr x => s x

theorem orbit_not_full (D : Data m r) (big : 2 ≤ m) {S : Mask m r}
    (p : FullPeriod (longPart S)) (j : Nat) : ¬ Full (rewind D j S) := by
  intro all
  have f (x : L m) : longPart S x := by
    let a : L m := Fin.ofNat (m+1) j
    have h := all (x+neg a)
    rw [rewind_long] at h
    change longPart S ((x+neg a)+a) at h
    rwa [unshift] at h
  let one : L m := ⟨1,by omega⟩
  have h := p one (fun x => ⟨fun _ => f x,fun _ => f _⟩)
  have hv := congrArg Fin.val h
  simp [one] at hv

-- A tagged injection is a cardinal lower bound, with no quotient-counting
-- assumptions: the first summand has 2^r members, the second has m+1.
theorem gap_injection (D : Data m r) (big : 2 ≤ m)
    (extra : ∃ T : Mask m r, ¬Reach D T ∧ ¬Full T) :
    ∃ f : ((Fin r → Prop) ⊕ L m) → {S : Mask m r // ¬Reach D S},
      Function.Injective f := by
  obtain ⟨S,ms,p⟩ := gap_pattern D big extra
  let f : ((Fin r → Prop) ⊕ L m) → {T : Mask m r // ¬ Reach D T}
    | .inl t => ⟨fullMask t, fun re => not_full D big re (fun _ => True.intro)⟩
    | .inr i => ⟨rewind D i.val S,rewind_miss D _ ms⟩
  refine ⟨f,?_⟩
  intro x y eq
  have e := congrArg Subtype.val eq
  cases x with
  | inl a =>
    cases y with
    | inl b =>
      apply congrArg Sum.inl
      funext j
      exact congrFun e (.inr j)
    | inr j =>
      change fullMask a = rewind D j.val S at e
      exact (orbit_not_full D big p _ (e ▸ (show Full (fullMask a) from fun _ => True.intro))).elim
  | inr i =>
    cases y with
    | inl b =>
      change rewind D i.val S = fullMask b at e
      exact (orbit_not_full D big p _ (e.symm ▸ (show Full (fullMask b) from fun _ => True.intro))).elim
    | inr j => exact congrArg Sum.inr (orbit_inj D p e)

inductive Node (m r : Nat)
  | core (q : Q m r)
  | final
  | sink

def step (D : Data m r) : Node m r → Bool → Node m r
  | .core q, true => .core (perm D q)
  | .core q, false => match D.b q with
    | none => .final
    | some x => .core x
  | _, _ => .sink

def run (D : Data m r) (w : List Bool) (q : Node m r) := w.foldl (step D) q
def target (D : Data m r) (w : List Bool) (q : Q m r) := run D w (.core q) = .final

theorem sink_loop (D : Data m r) (w : List Bool) : run D w .sink = .sink := by
  induction w with
  | nil => rfl
  | cons a w ih => exact ih

theorem terminal_dead (D : Data m r) (w : List Bool) (hw : w ≠ []) :
    run D w .final = .sink := by
  cases w with
  | nil => contradiction
  | cons a w => exact sink_loop D w

theorem first_seed (D : Data m r) : target D [false] = (fun x => x = .inl 0) := by
  funext x
  apply propext
  rw [← D.exitAt x]
  unfold target run
  cases e : D.b x <;> simp [step,e]

theorem gate_word (D : Data m r) (w : List Bool) (hw : w ≠ []) :
    target D (false::w) = gate D (target D w) := by
  funext x
  change (run D w (step D (.core x) false) = .final) = _
  cases e : D.b x with
  | none => simp [step,e,terminal_dead D w hw,gate]
  | some u => simp [step,e,gate,target]

theorem reach_iff_words (D : Data m r) (T : Mask m r) :
    Reach D T ↔ ∃ w : List Bool, w ≠ [] ∧ target D w = T := by
  constructor
  · intro re
    induction re with
    | blank => exact ⟨[true],by simp,by funext x; simp [target,run,step]⟩
    | seed => exact ⟨[false],by simp,first_seed D⟩
    | spin _ ih =>
      obtain ⟨w,_,e⟩ := ih
      exact ⟨true::w,by simp,by rw [← e]; rfl⟩
    | letter _ ih =>
      obtain ⟨w,hw,e⟩ := ih
      exact ⟨false::w,by simp,by rw [gate_word D w hw,e]⟩
  · intro ⟨w,hw,e⟩
    subst T
    induction w with
    | nil => contradiction
    | cons a w ih =>
      cases w with
      | nil =>
        cases a with
        | true =>
          have e : target D [true] = (fun _ => False) := by funext x; simp [target,run,step]
          rw [e]; exact .blank
        | false => rw [first_seed]; exact .seed
      | cons b w =>
        have hn : b::w ≠ [] := by simp
        cases a with
        | true => exact .spin (ih hn)
        | false => rw [gate_word _ _ hn]; exact .letter (ih hn)

theorem prefix_language (D : Data m r) (start : Q m r) (u v : List Bool)
    (first : run D u (.core start) = .final)
    (both : run D (u++v) (.core start) = .final) : v = [] := by
  apply Classical.byContradiction
  intro hn
  change (u++v).foldl (step D) (.core start) = .final at both
  rw [List.foldl_append] at both
  change run D v (run D u (.core start)) = .final at both
  rw [first, terminal_dead D v hn] at both
  contradiction
#print axioms gap_injection
#print axioms reach_iff_words
#print axioms prefix_language
end NormalGap
