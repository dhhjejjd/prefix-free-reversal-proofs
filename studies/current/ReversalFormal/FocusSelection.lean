import ReversalFormal.FocusedRepair

namespace ReversalFormal.GeneralGates
open ReversalFormal.CoprimeThree (single emptyMask turn turn_zero turn_add)
open ReversalFormal.TopBand (bitCount)
open ReversalFormal.ExitObstructions (occupied mem_occupied)

theorem zero_potential : canonicalPotential (emptyMask : Mask (Pos l d m))=0 := by
  classical
  simp [canonicalPotential,totalWeight,longMass,emptyMask,occupied,bitCount]

theorem occupied_two_lower (T : Mask (Pos l d m)) (x y : Pos l d m)
    (X : T x=true) (Y : T y=true) (N : x≠y) : 2≤canonicalPotential T := by
  classical
  have h : ({x,y} : Finset (Pos l d m)) ⊆ occupied T := by
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact mem_occupied.mpr X
    · exact mem_occupied.mpr Y
  have K := Finset.card_le_card h
  simp [N] at K
  unfold canonicalPotential totalWeight
  omega

theorem occupied_long_lower (T : Mask (Pos l d m)) (x : L l)
    (X : T (.long x)=true) : 2≤canonicalPotential T := by
  classical
  have A : 1≤(occupied T).card := Finset.card_pos.mpr ⟨_,mem_occupied.mpr X⟩
  have B : 1≤longMass T := by
    rw [longMass_card]
    exact Finset.card_pos.mpr ⟨x,by simp [X]⟩
  unfold canonicalPotential totalWeight
  omega

theorem small_focus_shape (T : Mask (Pos l d m)) (TC : CoreOnly T)
    (H : canonicalPotential T<2) :
    T=emptyMask ∨ (∃ i : S d, T=single (.short i)) ∨ (∃ j : Fin m, T=single (.chain j)) := by
  by_cases W : ∃ x, T x=true
  · obtain ⟨x,X⟩ := W
    have single := singleton_of_support T x X (fun y Y => by
      by_contra N
      have := occupied_two_lower T y x Y X N
      omega)
    cases x with
    | long i => exact (Nat.not_lt_of_ge (occupied_long_lower T i X) H).elim
    | short i => exact Or.inr (Or.inl ⟨i,single⟩)
    | chain j => exact Or.inr (Or.inr ⟨j,single⟩)
    | finish => rw [TC.1] at X; contradiction
    | dead => rw [TC.2] at X; contradiction
  · exact Or.inl (empty_of_support T (fun x X => W ⟨x,X⟩))

theorem focus_base_run (P : Spec l d) (q2 : q l d=2) (hd : 3*q l d≤d+1)
    (T : Mask (Pos l d m)) (TC : CoreOnly T) (H : canonicalPotential T<2) :
    CappedCoreRun P m (canonicalPotential T+1) T := by
  rcases small_focus_shape T TC H with rfl|⟨x,rfl⟩|⟨j,rfl⟩
  · exact .empty
  · rw [potential_short_single]
    exact parity_short_single_cap_two P q2 hd x
  · rw [potential_chain_single]
    exact parity_chain_single_cap_two P q2 hd j

theorem small_short_ties (T : Mask (Pos l d m)) (D8 : 8≤d+1)
    (unique : ∀ x y : S d, row T x=true → row T y=true → x=y) (r : Nat) (R : r<2) :
    ∃ j : S d, j.val%2=r ∧ row T j=row T (turn j 2) := by
  let f (n : Nat) := atS d (r+n)
  have V (n : Nat) (H : n≤6) : (f n).val=r+n :=
    at_val _ (by omega)
  have D (a b : Nat) (A : a≤6) (B : b≤6) (h : a≠b) : f a≠f b := by
    intro E
    have K := congrArg Fin.val E
    rw [V _ A,V _ B] at K
    omega
  have F (n : Nat) : turn (f n) 2=f (n+2) := by
    unfold f atS
    rw [turn_add,Nat.add_assoc]
  by_cases t : row T (f 0)=row T (f 2)
  · refine ⟨f 0,?_,by rwa [F]⟩
    rw [V _ (by omega)]
    omega
  · have st : row T (f 0)=true ∨ row T (f 2)=true := by
      cases h0 : row T (f 0) <;> cases h2 : row T (f 2) <;> simp_all
    have h (n : Nat) (hn : n=4 ∨ n=6) : row T (f n)=false := by
      apply Bool.eq_false_iff.mpr
      intro A
      rcases st with B|B
      · exact D n 0 (by omega) (by omega) (by omega) (unique _ _ A B)
      · exact D n 2 (by omega) (by omega) (by omega) (unique _ _ A B)
    refine ⟨f 4,?_,?_⟩
    · rw [V _ (by omega)]
      omega
    · rw [F,h 4 (Or.inl rfl),h 6 (Or.inr rfl)]

theorem focus_physical_coset (P : Spec l d) (g s c : Nat) (E : (c+1)*g=l+1)
    (F : P.pivot.val=g*s) (gp : 0<g) (cp : Nat.Coprime s (c+1))
    (e z : L l) (C : z.val%g=e.val%g) (k : Nat) (K : turn 0 k=e)
    (L2 : 2∣l+1) (OP : P.pivot.val%2=1) (even : e.val%2=0) :
    ∃ i : L c, turn (zeroCoord P g s c E F gp cp i).val k=z ∧ i.val%2=z.val%2 := by
  let A := pivotCosetCoordinates P.pivot.val g s (c+1) e E F gp (by omega) cp
  obtain ⟨i,I⟩ := A.surjective ⟨z,C⟩
  have J : (A i).val=z := congrArg Subtype.val I
  refine ⟨i,?_,?_⟩
  · rw [←J]
    change turn (turn (0:L l) (P.pivot.val*i.val)) k = turn e (P.pivot.val*i.val)
    rw [turn_plus_comm,K]
  · rw [←J]
    exact (pivotCosetCoordinates_parity P.pivot.val g s (c+1) e E F gp (by omega) cp
      L2 OP even i).symm

theorem focus_candidate (P : Spec l d) (g s c : Nat) (E : (c+1)*g=l+1)
    (F : P.pivot.val=g*s) (gp : 0<g) (cp : Nat.Coprime s (c+1)) (Q : q l d=2)
    (q2 : q c d=2) (OP : P.pivot.val%2=1)
    (T : Mask (Pos l d m)) (h : L l) (j : S d) (par : h.val%2=j.val%2)
    (H : T (.long h)=false) (tie : row T j=row T (turn j 2)) :
    ∃ k, let J := zeroCoord P g s c E F gp cp
      turn (0:S d) k=0 ∧ HasLocalPhase (focusProject J k T) ∧
      ∀ z : L l, z.val%g=h.val%g → ∃ i : L c, focusProject J k T (.long i)=T (.long z) := by
  have L2 : 2∣l+1 := Q ▸ Nat.gcd_dvd_left _ _
  have gL : g∣l+1 := ⟨c+1,by rw [←E,Nat.mul_comm]⟩
  obtain ⟨e,eC,e2⟩ := even_representative_of_pivot_coset P g gL ⟨s,F⟩ L2 OP h
  have M : e.val ≡ (0:S d).val [MOD (l+1).gcd (d+1)] := by
    change e.val ≡ (0:S d).val [MOD q l d]
    rw [Q]
    exact e2
  obtain ⟨k,_,K,KS⟩ := (phase_iff e (0:S d)).mp M
  let J := zeroCoord P g s c E F gp cp
  have SH (x : S d) : turn x k=x := by
    calc
      turn x k = turn (turn 0 k) x.val :=
        (congrArg (fun z => turn z k) (CoprimeThree.turn_start x).symm).trans
          (turn_plus_comm 0 x.val k)
      _ = x := by rw [KS,CoprimeThree.turn_start]
  obtain ⟨i,I,iP⟩ := focus_physical_coset P g s c E F gp cp e h eC.symm k K L2 OP e2
  have loc : HasLocalPhase (focusProject J k T) := by
    refine short_tie_at _ q2 i j (iP.trans par) ?_ ?_
    · change T (.long (turn (J i).val k))=false
      rwa [I]
    · change T (.short (turn j k))=T (.short (turn (turn j 2) k))
      rwa [SH,SH]
  refine ⟨k,KS,loc,?_⟩
  intro z zr
  obtain ⟨u,U,_⟩ := focus_physical_coset P g s c E F gp cp e z (zr.trans eC.symm) k K L2 OP e2
  exact ⟨u,congrArg (fun y => T (.long y)) U⟩

theorem project_short_fixed (J : Fin (c+1) ≃ PivotCoset l g 0) (k : Nat)
    (KS : turn (0:S d) k=0) (T : Mask (Pos l d m)) (x : S d) :
    focusProject J k T (.short x)=T (.short x) := by
  change T (.short (turn x k))=T (.short x)
  have E : turn x k=x := calc
    turn x k = turn (turn 0 k) x.val :=
      (congrArg (fun z => turn z k) (CoprimeThree.turn_start x).symm).trans
        (turn_plus_comm 0 x.val k)
    _ = x := by rw [KS,CoprimeThree.turn_start]
  rw [E]

theorem full_has_long_of_small_projection (J : Fin (c+1) ≃ PivotCoset l g 0)
    (k : Nat) (KS : turn (0:S d) k=0) (T : Mask (Pos l d m)) (TC : CoreOnly T)
    (big : 2≤canonicalPotential T) (small : canonicalPotential (focusProject J k T)<2) :
    ∃ x : L l, T (.long x)=true := by
  by_contra! N
  have L (x : L l) : T (.long x)=false := Bool.eq_false_iff.mpr (N x)
  have TC' : CoreOnly (focusProject J k T) := TC
  have sh (x : S d) := project_short_fixed J k KS T x
  rcases small_focus_shape _ TC' small with H|⟨x,H⟩|⟨j,H⟩
  · have A : T=emptyMask := by
      funext z
      cases z with
      | long i => exact L i
      | short i => simpa [single,emptyMask] using (sh i).symm.trans (congrFun H (.short i))
      | chain i => simpa [focusProject,embedZeroBlock,coreTurn,single,emptyMask] using congrFun H (.chain i)
      | finish => exact TC.1
      | dead => exact TC.2
    rw [A,zero_potential] at big
    omega
  · have A : T=single (.short x) := by
      funext z
      cases z with
      | long i => simpa [single] using L i
      | short i => simpa [single,emptyMask] using (sh i).symm.trans (congrFun H (.short i))
      | chain i => simpa [focusProject,embedZeroBlock,coreTurn,single,emptyMask] using congrFun H (.chain i)
      | finish => exact TC.1
      | dead => exact TC.2
    rw [A,potential_short_single] at big
    omega
  · have A : T=single (.chain j) := by
      funext z
      cases z with
      | long i => simpa [single] using L i
      | short i => simpa [single,emptyMask] using (sh i).symm.trans (congrFun H (.short i))
      | chain i => simpa [focusProject,embedZeroBlock,coreTurn,single,emptyMask] using congrFun H (.chain i)
      | finish => exact TC.1
      | dead => exact TC.2
    rw [A,potential_chain_single] at big
    omega

theorem large_aligned_focus (P : Spec l d) (g s c : Nat) (E : (c+1)*g=l+1)
    (F : P.pivot.val=g*s) (gp : 0<g) (cp : Nat.Coprime s (c+1)) (Q : q l d=2)
    (q2 : q c d=2) (OP : P.pivot.val%2=1) (D8 : 8≤d+1)
    (T : Mask (Pos l d m)) (TG : FocusGood g T) (rank : 2≤canonicalPotential T) :
    ∃ k, let J := zeroCoord P g s c E F gp cp
      HasLocalPhase (focusProject J k T) ∧ 2≤canonicalPotential (focusProject J k T) := by
  let J := zeroCoord P g s c E F gp cp
  obtain ⟨h,j,par,H,tie⟩ := find_tie_at T Q TG.2.2
  obtain ⟨k,KS,K,_⟩ := focus_candidate P g s c E F gp cp Q q2 OP T h j par H tie
  by_cases q : 2≤canonicalPotential (focusProject J k T)
  · exact ⟨k,K,q⟩
  · have small : canonicalPotential (focusProject J k T)<2 := by omega
    obtain ⟨x,X⟩ := full_has_long_of_small_projection J k KS T TG.1 rank small
    have unique (a b : S d) (A : row T a=true) (B : row T b=true) : a=b := by
      by_contra L
      have R := occupied_two_lower (focusProject J k T) (.short a) (.short b)
        ((project_short_fixed J k KS T a).trans A) ((project_short_fixed J k KS T b).trans B)
        (fun n => L (Pos.short.inj n))
      omega
    let r : Fin g := ⟨x.val%g,Nat.mod_lt _ gp⟩
    obtain ⟨z,Z,HZ⟩ := TG.2.1 r
    obtain ⟨u,U,TU⟩ := small_short_ties T D8 unique (z.val%2) (Nat.mod_lt _ (by omega))
    obtain ⟨b,_,B,V⟩ := focus_candidate P g s c E F gp cp Q q2 OP T z u U.symm HZ TU
    obtain ⟨i,I⟩ := V x Z.symm
    exact ⟨b,B,occupied_long_lower (focusProject J b T) i (I.trans X)⟩


end ReversalFormal.GeneralGates
