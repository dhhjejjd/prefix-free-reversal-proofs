import CanonicalReversal
import Witness
namespace ExactWitness
open CanonicalReversal NormalGap Witness
inductive Pos (m : Nat) (four : Bool)
  | long (i : L m)
  | short (i : Fin 3)
  | aux (enabled : four=true)
  | final
  | sink
deriving DecidableEq

def next : Pos m f → Bool → Pos m f
  | .long i,true => .long (i+1)
  | .long i,false => if i=0 then .final else if i=1 then .short 0 else .long i
  | .short i,true => .short (i+1)
  | .short i,false => if i=2 then (if h : f=true then .aux h else .short 2) else .long 1
  | .aux h,true => .aux h
  | .aux _,false => .short 2
  | _,_ => .sink

def machine (m : Nat) (f : Bool) : Machine Bool (Pos m f) :=
  ⟨.long 0,next,fun q => q=.final⟩
def language (m : Nat) (f : Bool) := accepts (machine m f)
def run (w : List Bool) (q : Pos m f) := w.foldl next q
def mark (T : Tape m) : Pos m f → Bool
  | .long i => T.long i
  | .short i => T.short i
  | .aux _ => T.aux
  | _ => false
def Represents (w : List Bool) (T : Tape m) (f : Bool) :=
  ∀ q : Pos m f, run w q=.final ↔ mark T q=true

theorem spin_marks (T : Tape m) (q : Pos m f) :
    mark (turn 1 1 T) q = mark T (next q true) := by cases q <;> rfl

theorem gate_marks (T : Tape m) (q : Pos m f) :
    mark (Witness.gate f T) q = mark T (next q false) := by
  cases q with
  | long x =>
    by_cases h : x=0 <;> by_cases j : x=1 <;> simp [mark,Witness.gate,next,h,j] <;> split <;> simp_all [mark]
  | short i =>
    rcases fin3_cases i with a|a|a <;> subst i <;> cases f <;> rfl
  | aux h => subst f; rfl
  | final => rfl
  | sink => rfl

theorem rep_blank : Represents [true] (emptyTape (m:=m)) f := by
  intro q; cases q <;> simp [run,next,mark,emptyTape]
theorem rep_seed : Represents [false] (single (m:=m)) f := by
  intro q
  cases q with
  | long x =>
    by_cases h : x=0 <;> by_cases j : x=1 <;> simp [run,next,mark,single,h,j]
  | short x =>
    rcases fin3_cases x with h|h|h <;> subst x <;> cases f <;> simp [run,next,mark,single]
  | aux _ => simp [run,next,mark,single]
  | final => simp [run,next,mark]
  | sink => simp [run,next,mark]

theorem prepend (a : Bool) {w : List Bool} {T : Tape m} (rep : Represents w T f) :
    Represents (a::w) (if a then turn 1 1 T else Witness.gate f T) f := by
  intro q
  cases a
  · simpa only [run,List.foldl_cons,Bool.false_eq_true,if_false,gate_marks] using rep (next q false)
  · simpa only [run,List.foldl_cons,if_true,spin_marks] using rep (next q true)

theorem word_of_moves {T : Tape m} (rs : Witness.Reach f T) :
    ∃ w : List Bool, w ≠ [] ∧ Represents w T f := by
  induction rs with
  | zero => exact ⟨[true],by simp,rep_blank⟩
  | seed => exact ⟨[false],by simp,rep_seed⟩
  | spin _ ih =>
    obtain ⟨w,_,rep⟩ := ih
    exact ⟨true::w,by simp,prepend true rep⟩
  | letter _ ih =>
    obtain ⟨w,_,rep⟩ := ih
    exact ⟨false::w,by simp,prepend false rep⟩

theorem moves_of_word (m : Nat) (f : Bool) (w : List Bool) (hw : w ≠ []) :
    ∃ T : Tape m, Witness.Reach f T ∧ Represents w T f := by
  induction w with
  | nil => contradiction
  | cons a w ih =>
    cases w with
    | nil =>
      cases a
      · exact ⟨_,.seed,rep_seed⟩
      · exact ⟨_,.zero,rep_blank⟩
    | cons b w =>
      obtain ⟨T,h,rep⟩ := ih (by simp)
      cases a
      · exact ⟨_,.letter h,prepend false rep⟩
      · exact ⟨_,.spin h,prepend true rep⟩

theorem run_append (u v : List Bool) (q : Pos m f) : run (u++v) q = run v (run u q) :=
  List.foldl_append
theorem live_long (i : L m) (x : L m) (n : Nat) :
    run (List.replicate n true) (.long x : Pos m f) = .long (shift x n) := by
  induction n generalizing x with
  | zero => rw [shift_zero]; rfl
  | succ n ih =>
    rw [List.replicate_succ,shift_succ]
    exact ih (x+1)
theorem live_short (x : Fin 3) (n : Nat) :
    run (List.replicate n true) (.short x : Pos m f) = .short (shift (m:=2) x n) := by
  induction n generalizing x with
  | zero => rw [shift_zero]; rfl
  | succ n ih =>
    rw [List.replicate_succ,shift_succ]
    exact ih (x+1)
theorem shift_start (x : L m) : shift 0 x.val=x := by
  change 0+Fin.ofNat (m+1) x.val=x
  rw [comm,Fin.add_zero]; exact Fin.ext (Nat.mod_eq_of_lt x.isLt)

theorem accessible (big : 2≤m) (q : Pos m f) :
    ∃ w, run w (.long 0)=q := by
  have long (i : L m) : ∃ w, run w (.long 0 : Pos m f)=.long i :=
    ⟨_,(live_long i 0 i.val).trans (congrArg Pos.long (shift_start i))⟩
  have sh (i : Fin 3) : ∃ w, run w (.long 0 : Pos m f)=.short i := by
    obtain ⟨u,hu⟩ := long 1
    refine ⟨u++[false]++List.replicate i.val true,?_⟩
    rw [run_append,run_append,hu]
    have e : run [false] (.long 1 : Pos m f)=.short 0 := by simp [run,next,Ne.symm (distinct01 big),show m≠0 by omega]
    rw [e,live_short,shift_start]
  cases q with
  | long i => exact long i
  | short i => exact sh i
  | aux ok =>
    subst f
    obtain ⟨w,hw⟩ := sh 2
    exact ⟨w++[false],by rw [run_append,hw]; rfl⟩
  | final => exact ⟨[false],by simp [run,next]⟩
  | sink => exact ⟨[false,true],by simp [run,next]⟩

theorem prefix_free (m : Nat) (f : Bool) : PrefixFree (language m f) := by
  intro u v hu hv
  change run u (.long 0 : Pos m f)=.final at hu
  change run (u++v) (.long 0 : Pos m f)=.final at hv
  rw [run_append,hu] at hv
  cases v with
  | nil => rfl
  | cons a w =>
    have dead (w : List Bool) : run w (.sink : Pos m f)=.sink := by
      induction w with
      | nil => rfl
      | cons b w ih => cases b <;> exact ih
    cases a <;> change run w (.sink : Pos m f)=.final at hv <;> rw [dead] at hv <;> contradiction

theorem residual_eq (big : 2≤m) (u v : List Bool) :
    after (rev (language m f)) u.reverse = after (rev (language m f)) v.reverse ↔
    ∀ q : Pos m f, run u q=.final ↔ run v q=.final := by
  constructor
  · intro e q
    obtain ⟨t,ht⟩ := accessible big q
    have h := congrFun e t.reverse
    simp only [mirror,List.reverse_reverse] at h
    change (run (t++u) (.long 0 : Pos m f)=.final) = (run (t++v) (.long 0)=.final) at h
    simpa only [run_append,ht] using Iff.of_eq h
  · intro eq
    funext t
    rw [mirror,mirror]
    change (run (t.reverse++u) (.long 0 : Pos m f)=.final) = (run (t.reverse++v) (.long 0)=.final)
    rw [run_append,run_append]; exact propext (eq _)

theorem unique_tape {S T : Tape m} {f : Bool} (a : admissible f S) (b : admissible f T)
    (eq : ∀ q : Pos m f, mark S q=true ↔ mark T q=true) : S=T := by
  apply tape_ext
  · intro i; apply Bool.eq_iff_iff.mpr; exact eq (.long i)
  · intro i; apply Bool.eq_iff_iff.mpr; exact eq (.short i)
  · cases f
    · exact (a.2 rfl).trans (b.2 rfl).symm
    · apply Bool.eq_iff_iff.mpr; exact eq (.aux rfl)

abbrev Index (m : Nat) (f : Bool) := Unit ⊕ {T : Tape m // admissible f T}
def describes (w : List Bool) : Index m f → Prop
  | .inl _ => w=[]
  | .inr t => w≠[] ∧ Represents w t.val f

theorem all_index (big : 2≤m) (cop : (m+1)%3≠0) (i : Index m f) :
    ∃ w, describes w i := by
  cases i with
  | inl _ => exact ⟨[],rfl⟩
  | inr t => exact word_of_moves (all_proper big cop f t.val t.property)

theorem all_words (big : 2≤m) (cop : (m+1)%3≠0) (f : Bool) (w : List Bool) :
    ∃ i : Index m f, describes w i := by
  cases w with
  | nil => exact ⟨.inl (),rfl⟩
  | cons c w =>
    obtain ⟨T,re,h⟩ := moves_of_word m f (c::w) (by simp)
    exact ⟨.inr ⟨T,(reachable_iff big cop f T).mp re⟩,by simp,h⟩

theorem classify (big : 2≤m) {i j : Index m f} {u v : List Bool}
    (a : describes u i) (b : describes v j) :
    i=j ↔ after (rev (language m f)) u.reverse = after (rev (language m f)) v.reverse := by
  rw [residual_eq big]
  cases i with
  | inl x =>
    change u=[] at a
    subst u
    cases j with
    | inl y =>
      change v=[] at b; subst v
      simp
    | inr y =>
      have h := (show v ≠ [] ∧ Represents v y.val f from b).2 (.final)
      simp only [mark,Bool.false_eq_true,iff_false] at h
      constructor
      · intro e; cases e
      · intro same; exact False.elim (h ((same .final).mp rfl))
  | inr x =>
    have rx := (show u≠[] ∧ Represents u x.val f from a).2
    cases j with
    | inl y =>
      change v=[] at b; subst v
      constructor
      · intro e; cases e
      · intro same; exact False.elim (Bool.noConfusion ((rx .final).mp ((same .final).mpr rfl)))
    | inr y =>
      have ry := (show v≠[] ∧ Represents v y.val f from b).2
      constructor
      · intro eq q
        have h := congrArg Subtype.val (Sum.inr.inj eq)
        rw [rx q,ry q,h]
      · intro eq
        exact congrArg Sum.inr (Subtype.ext (unique_tape x.property y.property
          (fun q => ((rx q).symm.trans (eq q)).trans (ry q))))

noncomputable def reversal_states (big : 2≤m) (cop : (m+1)%3≠0) (f : Bool) :
    Bijection (State (rev (language m f))) (Index m f) := by
  let g (q : State (rev (language m f))) := Classical.choose (all_words big cop f (representative q).reverse)
  let word (i : Index m f) := Classical.choose (all_index big cop i)
  let d (i : Index m f) := state (rev (language m f)) (word i).reverse
  have hg (q) : describes (representative q).reverse (g q) := Classical.choose_spec _
  have hd (i) : describes (word i) i := Classical.choose_spec (all_index big cop i)
  refine ⟨g,d,?_,?_⟩
  · intro q
    apply Subtype.ext
    have eq := (classify big (hd (g q)) (hg q)).mp rfl
    rw [List.reverse_reverse] at eq
    exact eq.trans (represents q)
  · intro i
    apply (classify big (hg (d i)) (hd i)).mpr
    rw [List.reverse_reverse]
    exact represents (d i)

#print axioms reversal_states
#print axioms prefix_free
end ExactWitness
