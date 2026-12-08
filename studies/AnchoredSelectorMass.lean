import ReversalFormal.ForcedSelectorPrefix

namespace AnchoredSelectorMass
open SelectorIdealArithmetic SelectorPerturbation ForcedSelectorPrefix
open scoped BigOperators

def normalized (q : ℕ→ℕ) (w : ℕ) : ℚ :=
  ∑ i∈Finset.range w, (3*(q i:ℚ)+1)/(2:ℚ)^(i+1)

theorem prefix_sum (b : ℕ) :
    (∑ i∈Finset.range b, (3*(i:ℚ)+1)/(2:ℚ)^(i+1)) =
      4-(3*(b:ℚ)+4)/2^b := by
  induction b with
  | zero => norm_num
  | succ b ih =>
    rw [Finset.sum_range_succ,ih,Nat.cast_succ,pow_succ]
    have p : (2:ℚ)^b≠0 := by positivity
    field_simp
    <;> ring

theorem tail_sum (b k : ℕ) :
    (∑ i∈Finset.range k, (1:ℚ)/2^(b+i+1)) =
      1/2^b-1/2^(b+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ,ih,show b+(k+1)=b+k+1 by omega,pow_succ]
    have p : (2:ℚ)^(b+k)≠0 := by positivity
    field_simp
    <;> ring

theorem normalized_le (q : ℕ→ℕ) (w b N : ℕ) (hb : b≤w)
    (hpre : ∀ i<b, q i=i) (hN : ∀ i<w, q i≤N) :
    normalized q w ≤ 4+(3*(N:ℚ)+1)/2^b := by
  unfold normalized
  rw [← Nat.add_sub_cancel' hb,Finset.sum_range_add]
  have hp : (∑ i∈Finset.range b, (3*(q i:ℚ)+1)/(2:ℚ)^(i+1)) =
      4-(3*(b:ℚ)+4)/2^b := by
    rw [←prefix_sum]
    exact Finset.sum_congr rfl (fun i hi => by rw [hpre i (Finset.mem_range.mp hi)])
  rw [hp]
  have ht : (∑ i∈Finset.range (w-b), (3*(q (b+i):ℚ)+1)/(2:ℚ)^(b+i+1)) ≤
      (3*(N:ℚ)+1)*∑ i∈Finset.range (w-b), (1:ℚ)/2^(b+i+1) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have il := Finset.mem_range.mp hi
    have he : (q (b+i):ℚ)≤N := by exact_mod_cast hN _ (by omega)
    have hd : (0:ℚ)<2^(b+i+1) := by positivity
    rw [←mul_div_assoc,mul_one]
    apply (div_le_div_iff_of_pos_right hd).mpr
    linarith
  rw [tail_sum] at ht
  have p : (0:ℚ)≤(3*(b:ℚ)+4)/2^b := by positivity
  have e : (0:ℚ)≤(3*(N:ℚ)+1)*(1/2^(b+(w-b))) := by positivity
  rw [mul_sub,mul_one_div] at ht
  linarith

noncomputable def sortedDesc (T : Finset ℕ) {w : ℕ} (c : T.card=w) (i : Fin w) :=
  T.orderEmbOfFin c i.rev

theorem sortedDesc_anti (T : Finset ℕ) {w : ℕ} (c : T.card=w) :
    StrictAnti (sortedDesc T c) := by
  intro i j h
  apply (T.orderEmbOfFin c).strictMono
  simpa only [Fin.rev_lt_rev] using h

theorem sortedDesc_image (T : Finset ℕ) {w : ℕ} (c : T.card=w) :
    Finset.univ.image (sortedDesc T c)=T := by
  ext t
  simp only [Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨i,rfl⟩
    exact Finset.orderEmbOfFin_mem T c _
  · intro h
    have eq : t∈Set.range (T.orderEmbOfFin c) := by rwa [Finset.range_orderEmbOfFin]
    obtain ⟨i,rfl⟩ := eq
    exact ⟨i.rev,by simp [sortedDesc]⟩

theorem anchor_mass {T : Finset ℕ} {w b N : ℕ} (c : T.card=w) (hb : b≤w)
    (anchor : Finset.range b⊆T) (scope : T⊆Finset.range N)
    (scale : 3*N+1≤2^b) :
    (∑ i : Fin w, (3*sortedDesc T c i+1)*2^i.val)≤5*2^w := by
  classical
  let q (i : ℕ) := if h : i<w then T.orderEmbOfFin c ⟨i,h⟩ else 0
  have norm := normalized_le q w b N hb
    (fun i hi => by
      have h : i<w := hi.trans_le hb
      simpa [q,h] using ordered_prefix c anchor ⟨i,h⟩ hi)
    (fun i hi => by
      have m := scope (Finset.orderEmbOfFin_mem T c ⟨i,hi⟩)
      simpa only [q,dif_pos hi] using (Nat.le_of_lt (Finset.mem_range.mp m)))
  have den : (0:ℚ)<2^b := by positivity
  have A : (3*(N:ℚ)+1)/(2:ℚ)^b≤1 := (div_le_one den).mpr (by exact_mod_cast scale)
  have B : normalized q w≤5 := by linarith
  have EQ : ((∑ i : Fin w, ((3*sortedDesc T c i+1)*2^i.val : ℕ)):ℚ) =
      (2:ℚ)^w*normalized q w := by
    unfold normalized
    rw [←Fin.sum_univ_eq_sum_range (fun i => (3*(q i:ℚ)+1)/2^(i+1)),Finset.mul_sum]
    push_cast
    rw [← Equiv.sum_comp Fin.revPerm (fun i : Fin w => (3*(sortedDesc T c i:ℚ)+1)*2^i.val)]
    apply Finset.sum_congr rfl
    intro i _
    change (3*(sortedDesc T c i.rev:ℚ)+1)*2^i.rev.val =
      2^w*((3*(q i.val:ℚ)+1)/2^(i.val+1))
    have e : i.rev.val+(i.val+1)=w := by rw [Fin.val_rev]; omega
    have pe : (2:ℚ)^w=2^i.rev.val*2^(i.val+1) := by nth_rw 1 [←e]; rw [pow_add]
    rw [pe]
    have p : (2:ℚ)^(i.val+1)≠0 := by positivity
    simp [sortedDesc,q,i.isLt]
    field_simp
    <;> ring
  have hZ : ((∑ i : Fin w, ((3*sortedDesc T c i+1)*2^i.val : ℕ)):ℚ) ≤ (5:ℚ)*2^w := by
    rw [EQ,mul_comm 5]
    exact mul_le_mul_of_nonneg_left B (by positivity)
  exact_mod_cast hZ

end AnchoredSelectorMass
#print axioms AnchoredSelectorMass.anchor_mass
