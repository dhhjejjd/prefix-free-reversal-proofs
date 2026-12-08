import ReversalFormal.GuardedSelectorMachine

namespace GuardedSelectorLanguage
open PairCodeMachine GuardedSelectorMachine

variable {L W : ℕ}
abbrev St (L W : ℕ) := State L W

def bits (v : List Bool) : List Bool := v.flatMap (fun b => [false,b])
def guard : List Bool := [true,true,true,true,false]
def trailer : List Bool := [true,true,true]

@[simp] theorem bits_nil : bits []=[] := rfl
@[simp] theorem bits_cons (a : Bool) (v : List Bool) : bits (a::v)=false::a::bits v := rfl
@[simp] theorem bits_append (u v : List Bool) : bits (u++v)=bits u++bits v := by simp [bits, List.flatMap_append]

theorem terminal_two (idx : Fin (L+1)→Option (Fin (W+1))) (u : List Bool) :
    run (table idx) .endTwo u=.final ↔ u=[true,true] := by
  cases u with
  | nil => simp [run]
  | cons a u =>
    cases a
    · change run (table idx) .dead u=.final ↔ _
      rw [run_dead]
      simp
    · cases u with
      | nil => simp [run,table]
      | cons b v =>
        cases b
        · change run (table idx) .dead v=.final ↔ _
          rw [run_dead]
          simp
        · cases v with
          | nil => simp [run,table]
          | cons c v =>
            change run (table idx) .dead v=.final ↔ _
            rw [run_dead]
            simp

theorem tail_language (idx : Fin (L+1)→Option (Fin (W+1))) (u : List Bool) :
    run (table idx) .tail u=.final ↔ ∃ y, u=bits y++trailer := by
  constructor
  · induction u using List.twoStepInduction with
    | nil => simp [run]
    | singleton b =>
      cases b <;> simp [run,table]
    | cons_cons a b u ih _ =>
      intro h
      cases a
      · change run (table idx) .tail u=.final at h
        obtain ⟨y,hy⟩ := ih h
        exact ⟨b::y,by simp [hy]⟩
      · have H : run (table idx) .endTwo (b::u)=.final := h
        obtain ⟨rfl,rfl⟩ := List.cons.inj ((terminal_two idx (b::u)).mp H)
        exact ⟨[],rfl⟩
  · rintro ⟨y,rfl⟩
    induction y with
    | nil => rfl
    | cons b y ih => exact ih

theorem countdown_language (idx : Fin (L+1)→Option (Fin (W+1))) (i : ℕ) (hi : i≤W)
    (u : List Bool) :
    run (table idx) (.read ⟨i,Nat.lt_succ_of_le hi⟩) u=.final ↔
      ∃ x y, x.length=i ∧ u=bits (x++true::y)++trailer := by
  induction i generalizing u with
  | zero =>
    constructor
    · intro h
      cases u with
      | nil => contradiction
      | cons a u =>
        cases a
        · cases u with
          | nil => contradiction
          | cons b u =>
            cases b
            · change run (table idx) .dead u=.final at h
              rw [run_dead] at h
              contradiction
            · change run (table idx) .tail u=.final at h
              obtain ⟨y,rfl⟩ := (tail_language idx u).mp h
              exact ⟨[],y,rfl,rfl⟩
        · change run (table idx) .dead u=.final at h
          rw [run_dead] at h
          contradiction
    · rintro ⟨x,y,l,rfl⟩
      obtain rfl := List.length_eq_zero_iff.mp l
      exact (tail_language idx _).mpr ⟨y,rfl⟩
  | succ i ih =>
    have hsmall : i≤W := by omega
    have base : (⟨i+1,Nat.lt_succ_of_le hi⟩ : Fin (W+1)) =
        Fin.succ ⟨i,by omega⟩ := rfl
    constructor
    · intro h
      cases u with
      | nil => contradiction
      | cons a u =>
        cases a
        · cases u with
          | nil => contradiction
          | cons b u =>
            change run (table idx) (.read ⟨i,Nat.lt_succ_of_le hsmall⟩) u=.final at h
            obtain ⟨x,y,l,rfl⟩ := (ih hsmall u).mp h
            exact ⟨b::x,y,by simp [l],rfl⟩
        · change run (table idx) .dead u=.final at h
          rw [run_dead] at h
          contradiction
    · rintro ⟨x,y,l,rfl⟩
      cases x with
      | nil => simp at l
      | cons b x =>
        change run (table idx) (.read ⟨i,Nat.lt_succ_of_le hsmall⟩)
          (bits (x++true::y)++trailer)=.final
        exact (ih hsmall _).mpr ⟨x,y,by simpa using l,rfl⟩

def term (idx : Fin (L+1)→Option (Fin (W+1))) (q : State L W) (u : List Bool) : Prop :=
  run (table idx) q u=.final

/-- The exact languages of the unary address states, including the
second one of the marker and the compulsory payload bit. -/
theorem addr_language (idx : Fin (L+1)→Option (Fin (W+1))) (i : Fin (W+1)) (u : List Bool) :
    term idx (.addr i) u ↔
      ∃ j x y, i.val+j≤W ∧ x.length=i.val+j ∧
        u=List.replicate j false++[true,true]++bits (x++true::y)++trailer := by
  induction u generalizing i with
  | nil =>
    constructor
    · intro h; contradiction
    · rintro ⟨j,x,y,hj,hx,e⟩
      have z := congrArg List.length e
      simp at z
  | cons a u ih =>
    cases a
    · by_cases e : i.val<W
      · let I := Fin.succ (⟨i.val,e⟩ : Fin W)
        constructor
        · intro h
          have h' : term idx (.addr I) u := by simpa [term,run,table,e,I] using h
          obtain ⟨j,x,y,hj,hx,rfl⟩ := (ih I).mp h'
          exact ⟨j+1,x,y,by simp [I] at hj; omega,by simp [I] at hx; omega,rfl⟩
        · rintro ⟨j,x,y,hj,hx,h⟩
          cases j with
          | zero => simp at h
          | succ j =>
            have eq : u=List.replicate j false++[true,true]++bits (x++true::y)++trailer  := by simpa [List.replicate_succ] using h
            have t := (ih I).mpr ⟨j,x,y,by simp [I]; omega,by simp [I]; omega,eq⟩
            simpa [term,run,table,e,I] using t
      · constructor
        · intro h
          have h' : run (table idx) .dead u=.final := by simpa [term,run,table,e] using h
          rw [run_dead] at h'
          contradiction
        · rintro ⟨j,x,y,hj,hx,h⟩
          have z : j=0 := by omega
          subst j
          simp at h
    · constructor
      · intro h
        cases u with
        | nil => contradiction
        | cons b u =>
          cases b
          · change run (table idx) .dead u=.final at h
            rw [run_dead] at h
            contradiction
          · change run (table idx) (.read i) u=.final at h
            obtain ⟨x,y,l,rfl⟩ := (countdown_language idx i.val (Nat.le_of_lt_succ i.isLt) u).mp h
            exact ⟨0,x,y,by omega,by simpa using l,rfl⟩
      · rintro ⟨j,x,y,hj,hx,h⟩
        cases j with
        | zero =>
          simp at h
          subst u
          exact (countdown_language idx i.val (Nat.le_of_lt_succ i.isLt) _).mpr
            ⟨x,y,by simpa using hx,by simp [List.append_assoc]⟩
        | succ j => simp [List.replicate_succ] at h


theorem unary_split (u : List Bool) :
    (∃ t : ℕ, u=List.replicate t false) ∨
      ∃ t : ℕ, ∃ v : List Bool, u=List.replicate t false++true::v := by
  induction u with
  | nil => exact Or.inl ⟨0,rfl⟩
  | cons a u ih =>
    cases a
    · rcases ih with ⟨t,rfl⟩|⟨t,v,rfl⟩
      · exact Or.inl ⟨t+1,List.replicate_succ.symm⟩
      · exact Or.inr ⟨t+1,v,by simp [List.replicate_succ]⟩
    · exact Or.inr ⟨0,u,rfl⟩

theorem selectorZeros (idx : Fin (L+1)→Option (Fin (W+1))) (i : Fin (L+1)) (t : ℕ) :
    run (table idx) (.sel i) (List.replicate t false) =
      if ht : i.val+t<L+1 then .sel ⟨i.val+t,ht⟩ else .dead := by
  induction t with
  | zero => simp [run,i.isLt]
  | succ t ih =>
    rw [List.replicate_succ',run_append,ih]
    split
    next ht =>
      change (table idx).next (.sel ⟨i.val+t,ht⟩) false=_
      by_cases e : i.val+t<L
      · have ee : i.val+(t+1)<L+1 := by omega
        simp [table,e,ee,Fin.succ,Nat.add_assoc]
      · have ee : ¬i.val+(t+1)<L+1 := by omega
        simp [table,e,ee]
    next ht =>
      change (table idx).next .dead false=_
      have ee : ¬i.val+(t+1)<L+1 := by omega
      simp [table,ee]

theorem selector_language (idx : Fin (L+1)→Option (Fin (W+1))) (i : Fin (L+1)) (u : List Bool) :
    term idx (.sel i) u ↔
      ∃ (t : ℕ) (a : Fin (W+1)) (v : List Bool) (h : i.val+t<L+1),
        idx ⟨i.val+t,h⟩=some a ∧ term idx (.addr a) v ∧
        u=List.replicate t false++true::v := by
  constructor
  · intro accept
    rcases unary_split u with ⟨t,rfl⟩|⟨t,v,rfl⟩
    · unfold term at accept
      rw [selectorZeros] at accept
      split at accept <;> contradiction
    · unfold term at accept
      rw [run_append,selectorZeros] at accept
      split at accept
      next h =>
        cases e : idx ⟨i.val+t,h⟩ with
        | none =>
          have bad : run (table idx) .dead v=.final := by simpa [run,table,e] using accept
          rw [run_dead] at bad
          contradiction
        | some a =>
          exact ⟨t,a,v,h,e,by simpa [term,run,table,e] using accept,rfl⟩
      next h =>
        rw [run_dead] at accept
        contradiction
  · rintro ⟨t,a,v,h,e,inA,rfl⟩
    unfold term
    rw [run_append,selectorZeros,dif_pos h]
    simpa [term,run,table,e] using inA

def preGuard (i : Fin 5) : List Bool := List.replicate (4-i.val) true++[false]

theorem guard_language (idx : Fin (L+1)→Option (Fin (W+1))) (i : Fin 5) (u : List Bool) :
    term idx (.guard i) u ↔ ∃ v, term idx (.sel 0) v ∧ u=preGuard i++v := by
  induction u generalizing i with
  | nil =>
    constructor
    · intro h; contradiction
    · rintro ⟨v,_,eq⟩
      have K := congrArg List.length eq
      simp [preGuard] at K
  | cons a u ih =>
    by_cases h : i.val<4
    · let I : Fin 5 := ⟨i.val+1,by omega⟩
      have pre : preGuard i=true::preGuard I := by
        rw [preGuard,preGuard,show 4-i.val=(4-I.val)+1 by dsimp [I]; omega,List.replicate_succ]
        rfl
      rw [pre]
      cases a
      · constructor
        · intro f
          have nope : run (table idx) .dead u=.final := by simpa [term,run,table,h] using f
          rw [run_dead] at nope
          contradiction
        · rintro ⟨_,_,eq⟩
          simp at eq
      · have E : term idx (.guard i) (true::u) ↔ term idx (.guard I) u := by
          simp [term,run,table,h,I]
        rw [E,ih I]
        simp
    · have pre : preGuard i=[false] := by simp [preGuard,show 4-i.val=0 by omega]
      rw [pre]
      cases a
      · have E : term idx (.guard i) (false::u) ↔ term idx (.sel 0) u := by simp [term,run,table,h]
        rw [E]
        simp
      · constructor
        · intro f
          have nope : run (table idx) .dead u=.final := by simpa [term,run,table,h] using f
          rw [run_dead] at nope
          contradiction
        · rintro ⟨_,_,eq⟩
          simp at eq

theorem exact_language (idx : Fin (L+1)→Option (Fin (W+1))) (u : List Bool) :
    u∈lang (table idx) ↔
      ∃ (t : ℕ) (a : Fin (W+1)) (j : ℕ) (x y : List Bool) (h : t<L+1),
        idx ⟨t,h⟩=some a ∧ a.val+j≤W ∧ x.length=a.val+j ∧
        u=guard++List.replicate t false++[true]++List.replicate j false++[true,true]++
          bits (x++true::y)++trailer := by
  change term idx (.guard 0) u ↔ _
  rw [guard_language]
  constructor
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨t,a,w,hT,e,hA,rfl⟩ := (selector_language idx 0 v).mp hv
    obtain ⟨j,x,y,hj,hx,rfl⟩ := (addr_language idx a w).mp hA
    exact ⟨t,a,j,x,y,by simpa using hT,by simpa using e,hj,hx,
      by simp [preGuard,guard,List.append_assoc]⟩
  · rintro ⟨t,a,j,x,y,ht,e,hj,hx,rfl⟩
    let w := List.replicate j false++[true,true]++bits (x++true::y)++trailer
    have hA := (addr_language idx a w).mpr ⟨j,x,y,hj,hx,rfl⟩
    have hS := (selector_language idx 0 _).mpr
      ⟨t,a,w,by simpa using ht,by simpa using e,hA,rfl⟩
    exact ⟨List.replicate t false++true::w,hS,by simp [preGuard,guard,w,List.append_assoc]⟩

end GuardedSelectorLanguage
#print axioms GuardedSelectorLanguage.exact_language
