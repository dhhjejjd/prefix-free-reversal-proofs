import InputMinimal
namespace RankedWitness
open CanonicalReversal ExactWitness NormalGap Witness
def rank : (n : Nat) → (Fin n → Bool) → Nat
  | 0,_ => 0
  | n+1,b => 2*rank n (fun i => b i.succ) + (b 0).toNat
def bits : (n : Nat) → Nat → Fin n → Bool
  | 0,_,i => Fin.elim0 i
  | n+1,x,i => Fin.cases (decide (x%2=1)) (bits n (x/2)) i

theorem bound (n) (b : Fin n → Bool) : rank n b < 2^n := by
  induction n with
  | zero => simp [rank]
  | succ n ih =>
    have h := ih (fun i => b i.succ)
    simp only [rank,Nat.pow_succ]
    cases b 0 <;> simp <;> omega
theorem bits_rank (n) (b : Fin n → Bool) : bits n (rank n b)=b := by
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    funext i
    induction i using Fin.cases with
    | zero => cases e : b 0 <;> simp [bits,rank,e]
    | succ i =>
      have eq : (rank (n+1) b)/2=rank n (fun i => b i.succ) := by
        simp only [rank]; cases b 0 <;> simp <;> omega
      simp only [bits,Fin.cases_succ,eq]
      exact congrFun (ih _) i
theorem rank_bits (n x) (h : x<2^n) : rank n (bits n x)=x := by
  induction n generalizing x with
  | zero => simp [rank]; simp at h; omega
  | succ n ih =>
    rw [Nat.pow_succ] at h
    have lt : x/2<2^n := by omega
    simp only [rank,bits,Fin.cases_zero,Fin.cases_succ,ih _ lt]
    by_cases e : x%2=1 <;> simp [e] <;> omega
theorem all_true_rank (n) : rank n (fun _ => true)=2^n-1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hp : 0<2^n := Nat.two_pow_pos n
    simp [rank,ih,Nat.pow_succ]; omega
theorem has_hole (n) (b : Fin n → Bool) :
    (∃ i,b i=false) ↔ rank n b < 2^n-1 := by
  have hb := bound n b
  constructor
  · rintro ⟨i,hi⟩
    apply Classical.byContradiction
    intro e
    have eq : rank n b=rank n (fun _ => true) := by rw [all_true_rank]; omega
    have same := congrArg (bits n) eq
    rw [bits_rank,bits_rank] at same
    have := congrFun same i
    simp_all
  · intro h
    apply Classical.byContradiction
    intro none
    have eq : b=fun _ => true := by
      funext i; cases e : b i
      · exact False.elim (none ⟨i,e⟩)
      · rfl
    rw [eq,all_true_rank] at h; omega

def width (f : Bool) : Nat := if f then 16 else 8
def outside (T : Tape m) := rank 3 T.short+8*T.aux.toNat
def count (m : Nat) (f : Bool) := (2^(m+1)-1)*width f+1
def code (i : Index m f) : Nat :=
  match i with
  | .inl _ => 0
  | .inr t => 1+rank (m+1) t.val.long*width f+outside t.val
theorem out_lt {T : Tape m} (h : admissible f T) : outside T < width f := by
  have hb := bound 3 T.short
  change rank 3 T.short < 8 at hb
  cases f
  · simp [outside,width,h.2 rfl]; omega
  · cases e : T.aux <;> simp [outside,width,e] <;> omega
theorem code_lt (i : Index m f) : code i<count m f := by
  cases i with
  | inl _ => simp [code,count]
  | inr t =>
    have hl := (has_hole _ _).mp t.property.1
    have hs := out_lt t.property
    cases f <;> simp [width,code,count] at * <;> omega

def decode (m : Nat) (f : Bool) (x : Nat) : Tape m :=
  ⟨bits (m+1) (x/width f),bits 3 (x%width f%8),decide (8≤x%width f)⟩
theorem decoded_valid (h : x+1<count m f) : admissible f (decode m f x) := by
  have lt : x/width f < 2^(m+1)-1 := by
    cases f <;> simp [count,width] at * <;> omega
  constructor
  · apply (has_hole _ _).mpr
    exact (rank_bits _ _ (Nat.lt_of_lt_of_le lt (Nat.sub_le _ _))).symm ▸ lt
  · intro no; subst f; simp [decode,width]; omega
def uncode (i : Fin (count m f)) : Index m f :=
  match e : i.val with
  | 0 => .inl ()
  | x+1 => .inr ⟨decode m f x,decoded_valid (by have h := i.isLt; omega)⟩

theorem decode_fields {T : Tape m} (h : admissible f T) :
    decode m f (rank (m+1) T.long*width f+outside T)=T := by
  have hs := out_lt h
  have hb := bound 3 T.short
  change rank 3 T.short < 8 at hb
  apply tape_ext
  · intro i
    have eq : (rank (m+1) T.long*width f+outside T)/width f=rank (m+1) T.long := by
      cases f <;> simp [width] at * <;> omega
    simp only [decode,eq,bits_rank]
  · intro i
    have eq : (rank (m+1) T.long*width f+outside T)%width f%8=rank 3 T.short := by
      cases f <;> cases e : T.aux <;> simp [width,outside,e] at * <;> omega
    simp only [decode,eq,bits_rank]
  · cases f <;> cases e : T.aux <;> simp [decode,width,outside,e] at * <;> omega

theorem index_round (i : Index m f) : uncode ⟨code i,code_lt i⟩=i := by
  cases i with
  | inl u => cases u; rfl
  | inr t =>
    unfold uncode
    split
    · rename_i h; simp [code] at h
    · rename_i x h
      apply congrArg Sum.inr; apply Subtype.ext
      have eq : x=rank (m+1) t.val.long*width f+outside t.val := by simp [code] at h; omega
      change decode m f x=t.val
      rw [eq]; exact decode_fields t.property

theorem fin_round (i : Fin (count m f)) : code (uncode i)=i.val := by
  unfold uncode
  split
  · rename_i e; exact e.symm
  · rename_i x e
    have lt : x/width f<2^(m+1) := by
      have h := i.isLt
      cases f <;> simp [count,width] at * <;> omega
    have hs : x%width f%8 < 2^3 := Nat.mod_lt _ (by decide)
    simp only [code,decode,outside,rank_bits _ _ lt,rank_bits _ _ hs]
    rw [e]
    cases f <;> simp only [width,Bool.false_eq_true,if_false,if_true]
    · have h : ¬8≤x%8 := by omega
      simp [h]; omega
    · by_cases h : 8≤x%16 <;> simp [h] <;> omega

noncomputable def reversal_count (big : 2≤m) (cop : (m+1)%3≠0) (f : Bool) :
    Bijection (State (rev (language m f))) (Fin (count m f)) := by
  let B := reversal_states big cop f
  refine ⟨fun q => ⟨code (B.toFun q),code_lt _⟩,fun i => B.fromFun (uncode i),?_,?_⟩
  · intro q; rw [index_round,B.left_inv]
  · intro i; apply Fin.ext; simp [B.right_inv,fin_round]
#print axioms reversal_count
end RankedWitness
