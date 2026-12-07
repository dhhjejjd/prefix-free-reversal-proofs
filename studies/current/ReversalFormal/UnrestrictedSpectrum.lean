import ReversalFormal.LowRankSpectrum
import Mathlib.Data.Finset.Card

namespace ReversalFormal.AlphabetReversal

variable {I : Type} [Fintype I] [DecidableEq I]

theorem singletonBits_inj : Function.Injective (singletonBits (I:=I)) := by
  intro x y E
  have K := congrFun E x
  simpa [singletonBits] using K.symm

theorem singletonBits_ne_zero (x : I) : singletonBits x≠zeroBits := by
  intro H
  have K := congrFun H x
  simp [singletonBits,zeroBits] at K

private noncomputable def forcedMasks (S : Finset I) : Finset (Mask I) := by
  classical
  exact insert zeroBits (S.image singletonBits)

private theorem forcedMasks_card (S : Finset I) : (forcedMasks S).card=S.card+1 := by
  classical
  unfold forcedMasks
  rw [Finset.card_insert_of_notMem,Finset.card_image_of_injective _ singletonBits_inj]
  rintro Q
  obtain ⟨a,_,A⟩ := Finset.mem_image.mp Q
  exact singletonBits_ne_zero a A

private theorem forced_zero (S : Finset I) : zeroBits∈forcedMasks S := by
  classical
  simp [forcedMasks]

private theorem forced_single (S : Finset I) (i : I) (H : i∈S) :
    singletonBits i∈forcedMasks S := by
  classical
  exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem singletonBits H)

theorem representatives_all (t : Nat) (lower : Fintype.card I+1≤t) (upper : t≤2^(Fintype.card I)) :
    ∃ S : Finset (Mask I), S.card=t ∧ zeroBits∈S ∧ ∀ i : I, singletonBits i∈S := by
  classical
  have L : (forcedMasks (Finset.univ : Finset I)).card≤t := by
    rwa [forcedMasks_card,Finset.card_univ]
  have U : t≤(Finset.univ : Finset (Mask I)).card := by
    simpa [Fintype.card_fun] using upper
  obtain ⟨S,S0,_,C⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ _) L U
  exact ⟨S,C,S0 (forced_zero _),fun i => S0 (forced_single _ i (Finset.mem_univ i))⟩

theorem representatives_except (a : I) (t : Nat) (lower : Fintype.card I≤t)
    (upper : t≤2^(Fintype.card I)-1) :
    ∃ S : Finset (Mask I), S.card=t ∧ zeroBits∈S ∧ oneBits∉S ∧
      ∀ i : I, i≠a → singletonBits i∈S := by
  classical
  let J := (Finset.univ : Finset I).erase a
  let F := forcedMasks J
  let U := (Finset.univ : Finset (Mask I)).erase oneBits
  have sub : F ⊆ U := by
    intro X H
    refine Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩
    intro eq
    subst X
    have B : (oneBits : Mask I)∈insert zeroBits (J.image singletonBits) := H
    rcases Finset.mem_insert.mp B with E|B
    · have K := congrFun E a
      simp [oneBits,zeroBits] at K
    · obtain ⟨i,I,W⟩ := Finset.mem_image.mp B
      have N := (Finset.mem_erase.mp I).1
      have K := congrFun W a
      simp [singletonBits,oneBits,Ne.symm N] at K
  have LL : F.card≤t := by
    change (forcedMasks J).card≤t
    rw [forcedMasks_card,show J.card+1=Fintype.card I by
      have H := Finset.card_erase_add_one (Finset.mem_univ a)
      simpa [J] using H]
    exact lower
  have UU : t≤U.card := by
    rw [show U.card=2^(Fintype.card I)-1 by
      simp [U,Finset.card_erase_of_mem (Finset.mem_univ _),Fintype.card_fun]]
    exact upper
  obtain ⟨S,S0,SU,C⟩ := Finset.exists_subsuperset_card_eq sub LL UU
  exact ⟨S,C,S0 (forced_zero _),fun h => (Finset.mem_erase.mp (SU h)).1 rfl,
    fun i N => S0 (forced_single _ i (Finset.mem_erase.mpr ⟨N,Finset.mem_univ _⟩))⟩

theorem high_even_pair (a : I) (t : Nat)
    (lower : Fintype.card I+1≤t) (upper : t≤2^(Fintype.card I)) :
    HasRankTwoPair (Fintype.card I+1) (2*t) := by
  classical
  obtain ⟨S,C,Z,All⟩ := representatives_all (I:=I) t lower upper
  let X := polarBits false (singletonBits a)
  have P : Polar S X := ⟨false,⟨_,All a⟩,rfl⟩
  have sep : ∀ q r : Option I, (∀ Y, (Y=X ∨ Polar S Y) → Y q=Y r) → q=r := by
    intro q r E
    have h (i : I) := E (polarBits false (singletonBits i)) (Or.inr ⟨false,⟨_,All i⟩,rfl⟩)
    cases q with
    | none =>
      cases r with
      | none => rfl
      | some i =>
        have F := h i
        simp [polarBits,singletonBits] at F
    | some i =>
      have F := h i
      cases r <;> simp_all [polarBits,singletonBits,eq_comm]
  have K := two_spectrum S X (some a) none Z
    (by simp [X,polarBits,singletonBits]) (by rfl) sep 0 (Or.inl ⟨rfl,P⟩)
  simpa [C] using K

theorem high_odd_pair (a : I) (t : Nat)
    (lower : Fintype.card I≤t) (upper : t≤2^(Fintype.card I)-1) :
    HasRankTwoPair (Fintype.card I+1) (2*t+1) := by
  classical
  obtain ⟨S,C,Z,N,All⟩ := representatives_except a t lower upper
  let X : Mask (Option I) := polarBits true (oneBits : Mask I)
  have P : ¬Polar S X := by
    rintro ⟨b,Y,W⟩
    have eq := @polar_injective I _ (true,oneBits) (b,Y.val) W
    have K : Y.val=(oneBits : Mask I) := (congrArg (fun z : Bool × Mask I => z.2) eq).symm
    exact N (K ▸ Y.prop)
  have sep : ∀ q r : Option I, (∀ Y, (Y=X ∨ Polar S Y) → Y q=Y r) → q=r := by
    intro q r E
    have QE := E X (Or.inl rfl)
    have h (i : I) (K : i≠a) := E (polarBits false (singletonBits i))
      (Or.inr ⟨false,⟨_,All i K⟩,rfl⟩)
    cases q with
    | none => cases r <;> simp_all [X,polarBits,oneBits]
    | some i =>
      cases r with
      | none => simp [X,polarBits,oneBits] at QE
      | some j =>
        by_cases K : i=a
        · subst i
          by_cases J : j=a
          · rw [J]
          · have F := h j J
            simp [polarBits,singletonBits,J,Ne.symm J] at F
        · have F := h i K
          simpa [polarBits,singletonBits,eq_comm] using F
  have K := two_spectrum S X none (some a) Z rfl
    (by simp [X,polarBits,oneBits]) sep 1 (Or.inr ⟨rfl,P⟩)
  simpa [C] using K

private theorem twice_le_pow (k : Nat) (H : 1≤k) : 2*k≤2^k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases K : 1≤k
    · have A := ih K
      rw [pow_succ]
      omega
    · have E : k=0 := by omega
      subst k
      decide

private theorem even_high_min (k t : Nat) (H : 1≤k) (L : 2^k<2*t) : k+1≤t := by
  have A := twice_le_pow k H
  omega

theorem spectrum_up {n r : Nat} (H : 2≤n) (N : n≤r) (U : r≤2^n) :
    HasRankTwoPair n r := by
  let k := n-1
  have nk : n=k+1 := by unfold k; omega
  have k1 : 1≤k := by unfold k; omega
  let a : Fin k := ⟨0,by omega⟩
  rw [nk] at N U ⊢
  by_cases L : r≤2^k
  · obtain ⟨S,C,Z,All⟩ := representatives_all (I:=Fin k) r (by simpa using N) (by simpa using L)
    simpa [C] using low_spectrum S a Z All
  · have G : 2^k<r := by omega
    rw [pow_succ] at U
    let t := r/2
    have T : r%2+2*t=r := Nat.mod_add_div r 2
    by_cases ev : r%2=0
    · have E : r=2*t := by omega
      have C := high_even_pair a t (by simpa using even_high_min k t k1 (E ▸ G))
        (by simp; omega : t≤2^(Fintype.card (Fin k)))
      simpa [←E] using C
    · have E : r=2*t+1 := by omega
      have lower := twice_le_pow k k1
      have C := high_odd_pair a t (by simp; omega : Fintype.card (Fin k)≤t)
        (by simp; omega : t≤2^(Fintype.card (Fin k))-1)
      simpa [←E] using C

/-- Exact all-n/all-r statement when the finite alphabet is allowed to vary.
This theorem does not quantify over an alphabet of any fixed size. -/
theorem unrestricted_reversal_spectrum (n r : Nat) :
    HasSpectrumPair n r ↔ (n=1 ∧ r=1) ∨ (2≤n ∧ 2≤r ∧ n≤2^r ∧ r≤2^n) := by
  constructor
  · intro H
    have hr := spectrumPair_upper H
    have hn := spectrumPair_upper (spectrumPair_swap H)
    by_cases E : n=1
    · subst n
      exact Or.inl ⟨rfl,spectrumPair_one H⟩
    · have P := spectrumPair_pos H
      have Q := spectrumPair_pos (spectrumPair_swap H)
      have ne : r≠1 := fun R => E (spectrumPair_one (R ▸ spectrumPair_swap H))
      exact Or.inr ⟨by omega,by omega,hn,hr⟩
  · rintro (⟨rfl,rfl⟩|⟨N,R,L,U⟩)
    · exact one_pair
    · by_cases H : n≤r
      · exact (spectrum_up N H U).forget
      · exact spectrumPair_swap (spectrum_up R (by omega) L).forget

end ReversalFormal.AlphabetReversal
