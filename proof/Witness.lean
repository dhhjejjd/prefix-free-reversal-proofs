import NormalGap
namespace Witness
open NormalGap
structure Tape (m : Nat) where
  long : L m → Bool
  short : Fin 3 → Bool
  aux : Bool

def turn (i : L m) (j : Fin 3) (S : Tape m) : Tape m :=
  ⟨fun x => S.long (x+i),fun x => S.short (x+j),S.aux⟩
def emptyTape : Tape m := ⟨fun _ => false,fun _ => false,false⟩
def single : Tape m := ⟨fun i => decide (i=0),fun _ => false,false⟩
def gate (four : Bool) (S : Tape m) : Tape m :=
  ⟨fun x => if x=0 then false else if x=1 then S.short 0 else S.long x,
   fun z => if z=2 then (if four then S.aux else S.short 2) else S.long 1,
   if four then S.short 2 else S.aux⟩
inductive Reach (four : Bool) : Tape m → Prop
  | zero : Reach four emptyTape
  | seed : Reach four single
  | spin {S} : Reach four S → Reach four (turn 1 1 S)
  | letter {S} : Reach four S → Reach four (gate four S)

theorem tape_ext {X Y : Tape m} (a : ∀ i,X.long i=Y.long i)
    (b : ∀ i,X.short i=Y.short i) (c : X.aux=Y.aux) : X=Y := by
  cases X; cases Y; congr <;> apply funext <;> assumption

theorem turn_add (i i' : L m) (j j' : Fin 3) (S : Tape m) :
    turn i j (turn i' j' S) = turn (i+i') (j+j') S := by
  apply tape_ext
  · intro x; exact congrArg S.long (assoc x i i')
  · intro x; exact congrArg S.short (assoc (m:=2) x j j')
  · rfl

theorem turn_zero (S : Tape m) : turn 0 0 S=S := by
  apply tape_ext <;> simp [turn,Fin.add_zero]

theorem finSucc (n t : Nat) : (1 : L n) + Fin.ofNat (n+1) t = Fin.ofNat (n+1) (t+1) := by
  apply Fin.ext
  change (1 % (n+1) + t % (n+1)) % (n+1) = (t+1) % (n+1)
  rw [Nat.mod_add_mod,Nat.add_mod_mod]
  rw [Nat.add_comm]

theorem spins {S : Tape m} {four} (rs : Reach four S) (n : Nat) :
    Reach four (turn (Fin.ofNat (m+1) n) (Fin.ofNat 3 n) S) := by
  induction n with
  | zero => exact (turn_zero S).symm ▸ rs
  | succ n ih =>
    have h := Reach.spin ih
    rw [turn_add,finSucc m n,finSucc 2 n] at h
    exact h

theorem control (cop : (m+1)%3 ≠ 0) {S : Tape m} {four} (rs : Reach four S)
    (i : L m) (j : Fin 3) : Reach four (turn i j S) := by
  have pick : ∃ t : Nat, t % (m+1) = i.val ∧ t%3=j.val := by
    have a := i.isLt
    have b := j.isLt
    by_cases h : i.val%3=j.val
    · exact ⟨i.val,Nat.mod_eq_of_lt a,h⟩
    by_cases h' : (i.val+(m+1))%3=j.val
    · exact ⟨i.val+(m+1),by simp [Nat.mod_eq_of_lt a],h'⟩
    refine ⟨i.val+(m+1)+(m+1),by simp [Nat.mod_eq_of_lt a],?_⟩
    rw [Nat.add_mod] at h'
    rw [Nat.add_mod,Nat.add_mod i.val]
    have d0 : i.val%3=0 ∨ i.val%3=1 ∨ i.val%3=2 := by omega
    have d1 : (m+1)%3=1 ∨ (m+1)%3=2 := by omega
    rcases d0 with d0|d0|d0 <;> rcases d1 with d1|d1 <;> simp [d0,d1] at * <;> omega
  obtain ⟨t,hi,hj⟩ := pick
  have h := spins rs t
  have e : Fin.ofNat (m+1) t=i := Fin.ext hi
  have e' : Fin.ofNat 3 t=j := Fin.ext hj
  rwa [e,e'] at h

theorem unturn (cop : (m+1)%3 ≠ 0) (i : L m) (j : Fin 3) {S : Tape m} {f}
    (rs : Reach f (turn i j S)) : Reach f S := by
  have h := control cop rs (neg i) (neg (m:=2) j)
  rw [turn_add,comm (neg i) i,opposite,comm (m:=2) (neg j) j,opposite (m:=2),turn_zero] at h
  exact h

def wt (f : Fin n → Bool) := (List.finRange n).countP f
def total (S : Tape m) := wt S.long + wt S.short + S.aux.toNat
def score (S : Tape m) := total S * (m+2) + wt S.long
def proper (S : Tape m) := ∃ i, S.long i=false
def admissible (four : Bool) (S : Tape m) := proper S ∧ (four=false → S.aux=false)

theorem wt_turn (f : L m → Bool) (i : L m) : wt (fun x => f (x+i))=wt f := by
  let l := List.finRange (m+1)
  let g := fun x : L m => x+i
  have nd : (l.map g).Nodup := List.Pairwise.map g (fun x y h eq => h
    (cancel_left i x y ((comm i x).trans (eq.trans (comm y i))))) (List.nodup_finRange _)
  have perm : (l.map g).Perm l := (List.perm_ext_iff_of_nodup nd (List.nodup_finRange _)).mpr (by
    intro x
    constructor
    · intro _; exact List.mem_finRange _
    · intro _; exact List.mem_map.mpr ⟨x+neg i,List.mem_finRange _,unshift i x⟩)
  simpa [wt,l,g,List.countP_map,Function.comp_def] using perm.countP_congr (p:=f) (p':=f) (fun _ _ => rfl)

theorem score_turn (i : L m) (j : Fin 3) (S : Tape m) : score (turn i j S)=score S := by
  simp [score,total,turn,wt_turn,wt_turn (m:=2)]

theorem wt_change (f : Fin n → Bool) (y : Fin n) (v : Bool) :
    wt (fun x => if x=y then v else f x) + (f y).toNat = wt f + v.toNat := by
  let l := List.finRange n
  have p := List.perm_cons_erase (List.mem_finRange y)
  let g := fun x => if x=y then v else f x
  have e := p.countP_congr (p:=g) (p':=g) (fun _ _ => rfl)
  have e' := p.countP_congr (p:=f) (p':=f) (fun _ _ => rfl)
  have rest : (l.erase y).countP g = (l.erase y).countP f := List.countP_congr (by
    intro x hx
    have ne : x ≠ y := fun eq => (List.nodup_finRange n).not_mem_erase (eq ▸ hx)
    simp [g,ne])
  change l.countP g + _ = l.countP f + _
  rw [e,e',List.countP_cons,List.countP_cons]
  change ((l.erase y).countP g + _) + _ = ((l.erase y).countP f + _) + _
  rw [rest]
  cases h : f y <;> cases v <;> simp [g,h]

def ante (four : Bool) (T : Tape m) : Tape m :=
  ⟨fun x => if x=1 then T.short 0 else T.long x,
   fun z => if z=0 then T.long 1 else if z=1 then false else (if four then T.aux else T.short 2),
   if four then T.short 2 else T.aux⟩

theorem fin3_cases (x : Fin 3) : x=0 ∨ x=1 ∨ x=2 := by decide +revert
theorem distinct01 (big : 2 ≤ m) : (0 : L m) ≠ 1 := by
  intro e
  have h := congrArg Fin.val e
  change 0 = 1 % (m+1) at h
  rw [Nat.mod_eq_of_lt (by omega)] at h
  omega

theorem antecedent (big : 2 ≤ m) (f) (T : Tape m) (h : T.long 0=false)
    (eq : T.short 0=T.short 1) : gate f (ante f T)=T := by
  apply tape_ext
  · intro x
    by_cases a : x=0
    · simp [gate,a,h]
    · by_cases b : x=1
      · subst x; simp [gate,ante,show m ≠ 0 by omega]
      · simp [gate,ante,a,b]
  · intro x
    rcases fin3_cases x with e|e|e <;> subst x <;> cases f <;> simp [gate,ante,eq]
  · cases f <;> rfl

theorem wt3 (f : Fin 3 → Bool) : wt f = (f 0).toNat+(f 1).toNat+(f 2).toNat := by
  change (List.finRange 3).countP f = _
  have h : List.finRange 3 = [0,1,2] := by decide
  rw [h]
  cases a : f 0 <;> cases b : f 1 <;> cases c : f 2 <;> simp [a,b,c]

theorem weight_ante (f) (T : Tape m) (eq : T.short 0=T.short 1) :
    total (ante f T)+(T.short 0).toNat=total T := by
  have h := wt_change T.long (1 : L m) (T.short 0)
  unfold total
  simp only [wt3]
  rw [eq] at h ⊢
  have arithmetic (a b x y u v : Nat) (h : a+x=b+y) :
      a+(x+u)+v+y=b+(y+y+u)+v ∧ a+(x+v)+u+y=b+(y+y+u)+v := by omega
  cases f
  · simpa [ante,eq] using (arithmetic _ _ _ _ (T.short 2).toNat T.aux.toNat h).1
  · simpa [ante,eq] using (arithmetic _ _ _ _ (T.short 2).toNat T.aux.toNat h).2

theorem weight_bound (f : L m → Bool) : wt f ≤ m+1 := by
  simpa [wt] using (List.countP_le_length (l:=List.finRange (m+1)) (p:=f))

theorem decrease (f) (T : Tape m) (eq : T.short 0=T.short 1)
    (useful : T.short 0=true ∨ T.long 1=true) : score (ante f T)<score T := by
  have a := weight_ante f T eq
  have b := wt_change T.long (1 : L m) (T.short 0)
  have c := weight_bound (ante f T).long
  change wt (ante f T).long + _ = _ at b
  rcases useful with high | low
  · simp [high] at a
    unfold score
    rw [← a,Nat.add_mul]
    simp; omega
  · cases h : T.short 0 with
    | true =>
      simp [h] at a
      unfold score
      rw [← a,Nat.add_mul]
      simp; omega
    | false =>
      simp [h,low] at a b
      unfold score
      rw [a]
      omega

#print axioms control
#print axioms decrease
def pat (a b c : Bool) (i : Fin 3) := if i=0 then a else if i=1 then b else c
def setup (l : L m → Bool) (a b c e : Bool) : Tape m := ⟨l,pat a b c,e⟩
def zeroL (_ : L m) := false
def point (i : L m) (x : L m) := decide (x=i)

theorem turn_short (S : Tape m) (i : L m) (j : Fin 3) (x : Fin 3) :
    (turn i j S).short x = S.short (x+j) := rfl

theorem cycle1 (cop : (m+1)%3≠0) {l : L m → Bool} {a b c e f}
    (h : Reach f (setup l a b c e)) : Reach f (setup l b c a e) := by
  have eq : turn 0 1 (setup l a b c e) = setup l b c a e := by
    apply tape_ext
    · simp [turn,setup,Fin.add_zero]
    · intro i; rcases fin3_cases i with z|z|z <;> subst i <;> rfl
    · rfl
  exact eq ▸ control cop h 0 1

theorem move_point (cop : (m+1)%3≠0) (u v : L m) {a b c e f}
    (h : Reach f (setup (point u) a b c e)) : Reach f (setup (point v) a b c e) := by
  let i := neg v + u
  have vi : v+i=u := by rw [show v+i=(v+neg v)+u from (assoc ..).symm,opposite,comm,Fin.add_zero]
  have eq : turn i 0 (setup (point u) a b c e) = setup (point v) a b c e := by
    apply tape_ext
    · intro x
      have iff : x+i=u ↔ x=v := ⟨fun eq => cancel_left i x v ((comm i x).trans (eq.trans
        (vi.symm.trans (comm v i)))),fun eq => eq ▸ vi⟩
      simp [turn,setup,point,iff]
    · simp [turn,setup,Fin.add_zero]
    · rfl
  exact eq ▸ control cop h i 0

theorem apply_gate {l out : L m → Bool} {a b c e f}
    (h : Reach f (setup l a b c e))
    (same : ∀ x : L m, (if x=0 then false else if x=1 then a else l x) = out x) :
    Reach f (setup out (l 1) (l 1) (if f then e else c) (if f then c else e)) := by
  have eq : gate f (setup l a b c e) = setup out (l 1) (l 1) (if f then e else c) (if f then c else e) := by
    apply tape_ext (Y:=setup out (l 1) (l 1) (if f then e else c) (if f then c else e))
    · exact same
    · intro i; rcases fin3_cases i with z|z|z <;> subst i <;> rfl
    · rfl
  exact eq ▸ Reach.letter h

theorem blank_gate (big : 2≤m) {a b c e f}
    (h : Reach f (setup (zeroL (m:=m)) a b c e)) :
    Reach f (setup (m:=m) (if a then point 1 else zeroL) false false (if f then e else c)
      (if f then c else e)) := by
  apply apply_gate h
  intro x
  by_cases z : x=0
  · subst x; cases a <;> simp [zeroL,point,distinct01 big]
  · cases a <;> by_cases o : x=1 <;> simp [z,o,zeroL,point,show m ≠ 0 by omega]

theorem copy_pair (big : 2≤m) {a b c e f}
    (h : Reach f (setup (point (1 : L m)) a b c e)) :
    Reach f (setup (m:=m) (if a then point 1 else zeroL) true true (if f then e else c)
      (if f then c else e)) := by
  have h' := apply_gate (out:=if a then point 1 else zeroL) h (by
    intro x
    by_cases z : x=0
    · subst x; cases a <;> simp [zeroL,point,distinct01 big]
    · cases a <;> by_cases o : x=1 <;> simp [z,o,zeroL,point,show m ≠ 0 by omega])
  simpa [point] using h'

theorem pure_base (big : 2 ≤ m) (cop : (m+1)%3≠0) (f b e : Bool)
    (aux : f=false → e=false) : Reach f (setup (zeroL (m:=m)) false false b e) := by
  have rZero : Reach f (setup (zeroL (m:=m)) false false false false) := by
    have eq : emptyTape = setup (zeroL (m:=m)) false false false false := by
      apply tape_ext
      · intro x; rfl
      · intro i; rcases fin3_cases i with z|z|z <;> subst i <;> rfl
      · rfl
    exact eq ▸ Reach.zero
  have rSeed : Reach f (setup (point (0 : L m)) false false false false) := by
    have eq : single = setup (point (0 : L m)) false false false false := by
      apply tape_ext
      · intro x; rfl
      · intro i; rcases fin3_cases i with z|z|z <;> subst i <;> rfl
      · rfl
    exact eq ▸ Reach.seed
  have pair : Reach f (setup (zeroL (m:=m)) true true false false) := by
    simpa using copy_pair big (move_point cop 0 1 rSeed)
  have first := blank_gate big (cycle1 cop (cycle1 cop pair))
  cases f with
  | false =>
    have ez := aux rfl
    subst e
    cases b
    · exact rZero
    · simpa using first
  | true =>
    have loneF : Reach true (setup (zeroL (m:=m)) false false false true) := by simpa using first
    have loneS := blank_gate big loneF
    cases b <;> cases e
    · exact rZero
    · exact loneF
    · simpa using loneS
    · have mixed : Reach true (setup (point (1 : L m)) false false false true) := by
        simpa using blank_gate big (cycle1 cop pair)
      let t : L m := ⟨2,by omega⟩
      have tz : t ≠ 0 := by intro h; have := congrArg Fin.val h; simp [t] at this
      have to1 : t ≠ 1 := by
        intro h
        have e := congrArg Fin.val h
        change 2=1%(m+1) at e
        rw [Nat.mod_eq_of_lt (by omega)] at e
        omega
      have save := apply_gate (out:=point t) (move_point cop 1 t mixed) (by
        intro x
        by_cases a : x=0
        · subst x; simp [point,Ne.symm tz]
        · by_cases b : x=1
          · subst x; simp [point,Ne.symm to1]
          · simp [a,b])
      have ready : Reach true (setup (point t) false false true false) := by
        simpa [point,Ne.symm to1] using save
      have triple := copy_pair big (move_point cop t 1 ready)
      simpa using blank_gate big (cycle1 cop (cycle1 cop triple))
theorem adjacent (b : L m → Bool) (zeroAt : ∃ i,b i=false) (oneAt : ∃ i,b i=true) :
    ∃ i, b i=false ∧ b (1+i)=true := by
  classical
  apply Classical.byContradiction
  intro hn
  obtain ⟨h,bh⟩ := zeroAt
  obtain ⟨x,bx⟩ := oneAt
  have walk (j : Nat) : b (shift h j)=false := by
    induction j with
    | zero => simpa [shift_zero] using bh
    | succ j ih =>
      have next : shift h (j+1) = 1 + shift h j := by
        rw [shift_succ]
        change (h+1)+Fin.ofNat (m+1) j = 1+(h+Fin.ofNat (m+1) j)
        rw [comm h 1,assoc]
      cases e : b (1+shift h j)
      · rwa [next]
      · exact False.elim (hn ⟨_,ih,e⟩)
  let d := neg h+x
  have e : Fin.ofNat (m+1) d.val = d := Fin.ext (Nat.mod_eq_of_lt d.isLt)
  have g : shift h d.val = x := by
    rw [shift,e]
    change h+(neg h+x)=x
    rw [← assoc,opposite,comm,Fin.add_zero]
  have f := walk d.val
  rw [g,bx] at f
  contradiction

theorem same_pair (b : Fin 3 → Bool) : ∃ j : Fin 3, b j=b (1+j) := by
  by_cases h : b 0=b 1
  · exact ⟨0,h⟩
  by_cases k : b 1=b 2
  · exact ⟨1,k⟩
  refine ⟨2,?_⟩
  change b 2=b 0
  cases e : b 0 <;> cases f : b 1 <;> cases g : b 2 <;> simp_all

theorem all_proper (big : 2 ≤ m) (cop : (m+1)%3≠0) (f : Bool) (T : Tape m)
    (ad : admissible f T) : Reach f T := by
  induction n : score T using Nat.strongRecOn generalizing T with
  | ind n ih =>
    obtain ⟨zeroAt,extra⟩ := ad
    obtain ⟨j,pair⟩ := same_pair T.short
    have work (i : L m) (h : T.long i=false)
        (useful : T.short j=true ∨ T.long (1+i)=true) : Reach f T := by
      let Z := turn i j T
      have zero : Z.long 0=false := by simpa [Z,turn,comm (0 : L m) i,Fin.add_zero] using h
      have eq : Z.short 0=Z.short 1 := by simpa [Z,turn,comm (m:=2) 0 j,Fin.add_zero] using pair
      have use : Z.short 0=true ∨ Z.long 1=true := by
        simpa [Z,turn,comm (m:=2) 0 j,Fin.add_zero] using useful
      have small := decrease f Z eq use
      rw [show score Z=score T from score_turn i j T,n] at small
      have adm : admissible f (ante f Z) := ⟨⟨0,by simp [ante,distinct01 big,zero]⟩,by
        intro ef; subst f; exact extra rfl⟩
      have prior := ih (score (ante f Z)) small (ante f Z) adm rfl
      have next := Reach.letter prior
      rw [antecedent big f Z zero eq] at next
      exact unturn cop i j next
    by_cases high : T.short j=true
    · obtain ⟨i,hi⟩ := zeroAt
      exact work i hi (Or.inl high)
    by_cases longOne : ∃ i,T.long i=true
    · obtain ⟨i,hi,hy⟩ := adjacent T.long zeroAt longOne
      exact work i hi (Or.inr hy)
    have eq : turn 0 j T = setup zeroL false false (T.short (2+j)) T.aux := by
      apply tape_ext
      · intro x
        cases h : T.long x
        · simpa [turn,setup,zeroL,Fin.add_zero] using h
        · exact False.elim (longOne ⟨x,h⟩)
      · intro x
        have hj : T.short j=false := by cases e : T.short j <;> simp_all
        rcases fin3_cases x with z|z|z <;> subst x <;>
          simp [turn,setup,pat,comm (m:=2) 0 j,Fin.add_zero,hj,← pair]
      · rfl
    apply unturn cop 0 j
    rw [eq]
    exact pure_base big cop f _ _ extra

theorem reachable_iff (big : 2 ≤ m) (cop : (m+1)%3≠0) (f : Bool) (T : Tape m) :
    Reach f T ↔ admissible f T := by
  refine ⟨?_,all_proper big cop f T⟩
  intro h
  induction h with
  | zero => exact ⟨⟨0,rfl⟩,fun _ => rfl⟩
  | seed => exact ⟨⟨1,by simp [single,Ne.symm (distinct01 big)]⟩,fun _ => rfl⟩
  | spin _ ih =>
    obtain ⟨⟨i,hi⟩,aux⟩ := ih
    exact ⟨⟨i+neg 1,by simpa [turn,unshift] using hi⟩,aux⟩
  | letter _ ih => exact ⟨⟨0,by simp [gate]⟩,by intro e; subst f; exact ih.2 rfl⟩

#print axioms reachable_iff
end Witness
