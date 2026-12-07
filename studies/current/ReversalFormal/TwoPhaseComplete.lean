import ReversalFormal.TwoPhaseBoundary

namespace ReversalFormal.GeneralGates
open ReversalFormal
open ReversalFormal.CoprimeThree (turn turn_add turn_inj turn_period single emptyMask)
open ReversalFormal.ExitObstructions (occupied mem_occupied)
open ReversalFormal.TopBand (bitCount)

theorem CappedCoreRun.weaken {P : Spec l d} {X : Mask (Pos l d m)}
    {a b : Nat} (R : CappedCoreRun P m a X) (H : a≤b) :
    CappedCoreRun P m b X := by
  induction R with
  | empty => exact .empty
  | single A => exact .single (A.trans H)
  | spin _ k ih => exact .spin ih k
  | merge _ B ih => exact .merge ih (B.trans H)

private theorem occupied_single (x : Pos l d m) : occupied (single x)={x} := by
  classical
  ext p
  simp [single]

private theorem mass_empty_long (X : Mask (Pos l d m)) (E : ∀ x, X (.long x)=false) :
    longMass X=0 := by simp [longMass,E,bitCount]

theorem potential_short_single (x : S d) :
    canonicalPotential (single (.short x) : Mask (Pos l d m))=1 := by
  unfold canonicalPotential totalWeight
  rw [occupied_single,mass_empty_long _ (fun _ => by simp [single])]
  simp

theorem potential_chain_single (x : Fin m) :
    canonicalPotential (single (.chain x) : Mask (Pos l d m))=1 := by
  unfold canonicalPotential totalWeight
  rw [occupied_single,mass_empty_long _ (fun _ => by simp [single])]
  simp

theorem at_val (n : Nat) (N : n<d+1) : (atS d n).val=n := by
  simp [atS,turn,Nat.mod_eq_of_lt N]

private theorem rotate_short_pair (a b : S d) (k : Nat) :
    rotated (shortTwo (l:=l) (m:=m) (turn a k) (turn b k)) k=shortTwo a b := by
  have e (x y : S d) : turn x k=turn y k ↔ x=y :=
    ⟨turn_inj k,congrArg (fun z => turn z k)⟩
  funext x
  cases x <;> simp [rotated,coreTurn,shortTwo,e]

private theorem rotate_short_single (a : S d) (k : Nat) :
    rotated (single (.short (turn a k)) : Mask (Pos l d m)) k=single (.short a) := by
  have e (x : S d) : turn x k=turn a k ↔ x=a :=
    ⟨turn_inj k,congrArg (fun z => turn z k)⟩
  funext x
  cases x <;> simp [rotated,coreTurn,single,e]

private theorem capped_transport_short (P : Spec l d) (a b : S d) (cap : Nat)
    (R : CappedCoreRun P m cap (single (.short a))) :
    CappedCoreRun P m cap (single (.short b)) := by
  obtain ⟨k,K⟩ := shift_to b a
  have E := rotate_short_single (l:=l) (m:=m) b k
  rw [K] at E
  exact E ▸ R.spin k

theorem short_single_cap_two (P : Spec l d) (idPerm : ∀ x, P.perm.toFun x=x)
    (q2 : q l d=2) (hd : 3*q l d≤d+1) (x : S d) :
    CappedCoreRun P m 2 (single (.short x)) := by
  have D6 : 6≤d+1 := by omega
  have t : tau d=1 := by simp [tau,show d+1≠3 by omega]
  have s : splice l d=atS d 1 := by simp [splice,offset,q2,atS]
  have e (a b : Nat) (A : a<d+1) (B : b<d+1) (N : a≠b) : atS d a≠atS d b :=
    fun E => N (by have W := congrArg Fin.val E; rwa [at_val _ A,at_val _ B] at W)
  have dupEq : dup l d=atS d 2 := by simp [dup,q2,atS]
  have in3 (p : Pos l d m) : gate P p≠.short (atS d 3) := by
    have V : turn (dup l d) (tau d)=atS d 3 := by rw [dupEq,t]; exact turn_add _ _ _
    rw [←V]
    exact fun E => ((gate_short_incoming P m hd _ (basic_distinct hd).1 p).1 E).1 rfl
  have in5 (p : Pos l d m) : gate P p=.short (atS d 5) ↔ p=.short (atS d 4) := by
    have V : turn (atS d 4) (tau d)=atS d 5 := by rw [t]; exact turn_add _ _ _
    have Z : atS d 4≠0 := e 4 0 (by omega) (by omega) (by decide)
    have ND : atS d 4≠dup l d := by rw [dupEq]; exact e 4 2 (by omega) (by omega) (by decide)
    have NS : atS d 4≠splice l d := by rw [s]; exact e 4 1 (by omega) (by omega) (by decide)
    rw [←V,gate_short_incoming P m hd _ Z,shortPre,if_neg NS]
    simp [ND]
  let k := d-2
  have K3 : turn (atS d 3) k=0 := by
    unfold atS
    rw [turn_add,show 3+k=d+1 by dsimp [k]; omega,turn_period]
  have K5 : turn (atS d 5) k=atS d 2 := by
    unfold atS
    rw [turn_add,show 5+k=2+(d+1) by dsimp [k]; omega,←turn_add,turn_period]
  have fromPair := pair02_capped P idPerm q2 hd 2 (by decide) (m:=m)
  have rotatedPair := rotate_short_pair (l:=l) (m:=m) (atS d 3) (atS d 5) k
  rw [K3,K5] at rotatedPair
  have R := rotatedPair ▸ fromPair.spin k
  have E : back P (shortTwo (atS d 3) (atS d 5) : Mask (Pos l d m))=single (.short (atS d 4)) := by
    funext p
    simp [back,shortTwo,single,in3,in5]
  have Q : canonicalPotential (back P (shortTwo (atS d 3) (atS d 5) : Mask (Pos l d m)))≤2 := by
    rw [E,potential_short_single]
    decide
  exact capped_transport_short P _ x 2 (E ▸ CappedCoreRun.merge R Q)

theorem chain_single_cap_two (P : Spec l d) (idPerm : ∀ x, P.perm.toFun x=x)
    (q2 : q l d=2) (hd : 3*q l d≤d+1) (x : Fin m) :
    CappedCoreRun P m 2 (single (.chain x)) := by
  have hm : 0<m := Nat.zero_lt_of_lt x.isLt
  have E : back P (single (.short (turn (splice l d) (tau d))) : Mask (Pos l d m))=
      single (.chain ⟨m-1,by omega⟩) := by
    funext p
    have H := basic_distinct hd
    simp [back,single,gate_short_incoming P m hd _ H.2.2.2.1, shortPre,hm,H.2.2.2.2]
  have Q : canonicalPotential (back P (single (.short (turn (splice l d) (tau d))) : Mask (Pos l d m)))≤2 := by
    rw [E,potential_chain_single]
    decide
  have A := E ▸ CappedCoreRun.merge (short_single_cap_two P idPerm q2 hd _) Q
  have B (n : Nat) (H : n<m) : CappedCoreRun P m 2 (single (.chain ⟨m-1-n,by omega⟩)) := by
    induction n with
    | zero => simpa using A
    | succ n ih =>
      let y : Fin m := ⟨m-1-n,by omega⟩
      have Y : 0<y.val := by dsimp [y]; omega
      have J : back P (single (.chain y))=single (.chain ⟨m-1-(n+1),by omega⟩) := by
        rw [back_chain P m hd y,dif_pos Y]
        congr 2
      have W : canonicalPotential (back P (single (.chain y)))≤2 := by
        rw [J,potential_chain_single]
        decide
      exact J ▸ CappedCoreRun.merge (ih (by omega)) W
  have X : (⟨m-1-(m-1-x.val),by have := x.isLt; omega⟩ : Fin m)=x :=
    Fin.ext (by have := x.isLt; simp; omega)
  have W := B (m-1-x.val) (by omega)
  rwa [X] at W


/-- Away from one occupied short position, two disjoint triples lie
in the cyclic row. If there is at most one other one, one triple is zero. -/
theorem sparse_has_000 (T : Mask (Pos l d m)) (D7 : 7≤d+1)
    (a b : S d) (sub : ∀ x, row T x=true → x=a ∨ x=b) :
    ∃ j : S d, row T j=false ∧ row T (turn j 1)=false ∧ row T (turn j 2)=false := by
  have distinct (u v : Nat) (U : u<d+1) (V : v<d+1) (ne : u≠v) : turn a u≠turn a v := by
    intro E
    rw [←CoprimeThree.turn_start a,turn_plus_comm (0:S d) a.val u,turn_plus_comm (0:S d) a.val v] at E
    have K := congrArg Fin.val (turn_inj a.val E)
    rw [show (turn (0:S d) u).val=u from at_val _ U,
      show (turn (0:S d) v).val=v from at_val _ V] at K
    exact ne K
  have away (n : Nat) (N : n<d+1) (P : n≠0) (W : turn a n≠b) :
      row T (turn a n)=false := by
    apply Bool.eq_false_iff.2
    intro E
    rcases sub _ E with H|H
    · exact distinct n 0 N (by omega) P (by simpa)
    · exact W H
  by_cases H : ∃ n : Nat, 1≤n ∧ n≤3 ∧ turn a n=b
  · obtain ⟨n,A,B,E⟩ := H
    have Z (k : Nat) (K : 4≤k ∧ k≤6) : row T (turn a k)=false :=
      away k (by omega) (by omega) (by rw [←E]; exact distinct k n (by omega) (by omega) (by omega))
    exact ⟨turn a 4,Z 4 (by omega),by rw [turn_add]; exact Z 5 (by omega),
      by rw [turn_add]; exact Z 6 (by omega)⟩
  · have Z (k : Nat) (K : 1≤k ∧ k≤3) : row T (turn a k)=false :=
      away k (by omega) (by omega) (fun V => H ⟨k,K.1,K.2,V⟩)
    exact ⟨turn a 1,Z 1 (by omega),by rw [turn_add]; exact Z 2 (by omega),
      by rw [turn_add]; exact Z 3 (by omega)⟩

theorem adjacent_dimer_cap_three (P : Spec l d) (idPerm : ∀ x, P.perm.toFun x=x)
    (pivot1 : P.pivot=turn 0 1) (q2 : q l d=2) (hd : 3*q l d≤d+1) (a : S d) :
    CappedCoreRun P m 3 (shortTwo a (turn a 1)) := by
  obtain ⟨k,K⟩ := shift_to a 0
  have W : turn (turn a 1) k=atS d 1 := by rw [turn_plus_comm,K]; rfl
  have R := rotate_short_pair (l:=l) (m:=m) a (turn a 1) k
  rw [K,W] at R
  exact R ▸ (single_dimer_cap_three P idPerm pivot1 q2 hd).spin k

theorem singleton_of_support (T : Mask (Pos l d m)) (x : Pos l d m)
    (X : T x=true) (sub : ∀ p, T p=true → p=x) : T=single x := by
  funext p
  apply Bool.eq_iff_iff.2
  simpa only [single,decide_eq_true_eq] using Iff.intro (sub p) (fun E => E.symm ▸ X)

theorem empty_of_support (T : Mask (Pos l d m))
    (sub : ∀ p, T p≠true) : T=emptyMask := by
  funext p
  exact Bool.eq_false_iff.2 (sub p)

theorem pair_of_support (T : Mask (Pos l d m)) (a b : S d)
    (A : row T a=true) (B : row T b=true)
    (sub : ∀ p, T p=true → p=.short a ∨ p=.short b) : T=shortTwo a b := by
  funext p
  apply Bool.eq_iff_iff.2
  simp only [shortTwo,decide_eq_true_eq]
  exact ⟨sub p,fun E => E.elim (fun K => K.symm ▸ A) (fun K => K.symm ▸ B)⟩

theorem support_core (T : Mask (Pos l d m)) (C : CoreOnly T)
    (L : ∀ x : L l, T (.long x)=false) (p : Pos l d m) (P : T p=true) :
    (∃ x : S d, p=.short x ∧ row T x=true) ∨ (∃ i : Fin m, p=.chain i ∧ T (.chain i)=true) := by
  cases p with
  | long u => rw [L] at P; contradiction
  | finish => rw [C.1] at P; contradiction
  | dead => rw [C.2] at P; contradiction
  | short u => exact .inl ⟨u,rfl,P⟩
  | chain i => exact .inr ⟨i,rfl,P⟩

theorem long_empty_two_chain_bits (T : Mask (Pos l d m))
    (C : CoreOnly T) (empty : ∀ x : L l, T (.long x)=false) (i j : Fin m)
    (I : T (.chain i)=true) (J : T (.chain j)=true) (ne : i≠j) :
    2≤canonicalPotential T := by
  classical
  have E : ({.chain i,.chain j} : Finset (Pos l d m)) ⊆ occupied T := by
    intro p K
    simp only [Finset.mem_insert,Finset.mem_singleton] at K
    rcases K with rfl|rfl <;> exact mem_occupied.2 (by assumption)
  have B : 2≤(occupied T).card := by simpa [ne] using Finset.card_le_card E
  unfold canonicalPotential totalWeight
  omega

def LowerResult (P : Spec l d) (T : Mask (Pos l d m)) : Prop :=
  ∃ X, CoreOnly X ∧ HasLocalPhase X ∧ canonicalPotential X+1=canonicalPotential T ∧ BackStep P T X ∧
    ∀ cap, canonicalPotential T+1≤cap → CappedCoreRun P m cap X → CappedCoreRun P m cap T

theorem lift_lower {P : Spec l d} {T : Mask (Pos l d m)}
    (R : ∃ X, CappedBackStep P T X ∧ CoreOnly X ∧ HasLocalPhase X ∧
      canonicalPotential X+1=canonicalPotential T) : LowerResult P T := by
  obtain ⟨X,B,C,L,W⟩ := R
  exact ⟨X,C,L,W,B.1,fun cap H G => B.2 cap (by omega) G⟩

private theorem sparse_core_classification (P : Spec l d) (idPerm : ∀ x, P.perm.toFun x=x)
    (pivot1 : P.pivot=turn 0 1) (q2 : q l d=2) (D4 : 4∣d+1) (hd : 3*q l d≤d+1)
    (L4 : 4≤l+1) (m0 : 0<m) (T : Mask (Pos l d m)) (C : CoreOnly T)
    (empty : ∀ x : L l, T (.long x)=false)
    (small : ∃ a b : S d, ∀ x : S d, row T x=true → x=a ∨ x=b) :
    CappedCoreRun P m (canonicalPotential T+1) T ∨ LowerResult P T := by
  classical
  have raw : 6≤d+1 := by omega
  have DD := D4
  obtain ⟨v,V⟩ := DD
  have D7 : 7≤d+1 := by omega
  obtain ⟨a,b,sub⟩ := small
  by_cases someShort : ∃ x : S d, row T x=true
  · by_cases someChain : ∃ i : Fin m, T (.chain i)=true
    · right
      exact lift_lower (triple_zero_with_buffer_descent P idPerm pivot1 q2 D4 hd L4 m0 T C empty
        (sparse_has_000 T D7 a b sub) someShort someChain)
    · obtain ⟨x,X⟩ := someShort
      by_cases other : ∃ y : S d, row T y=true ∧ y≠x
      · obtain ⟨y,Y,N⟩ := other
        have all (p : Pos l d m) (H : T p=true) : p=.short x ∨ p=.short y := by
          rcases support_core T C empty p H with ⟨z,K,J⟩|⟨i,_,I⟩
          · have Sx := sub x X
            have Sy := sub y Y
            have Sz := sub z J
            rcases Sx with E|E <;> rcases Sy with F|F <;> rcases Sz with G|G
            all_goals first | exact False.elim (N (F.trans E.symm)) | exact Or.inl (K.trans (congrArg Pos.short (G.trans E.symm))) | exact Or.inr (K.trans (congrArg Pos.short (G.trans F.symm)))
          · exact (someChain ⟨i,I⟩).elim
        have E := pair_of_support T x y X Y all
        have potential : canonicalPotential T=2 := E ▸ shortTwo_potential x y N.symm
        by_cases adj : y=turn x 1 ∨ x=turn y 1
        · left
          rw [potential,E]
          rcases adj with D|D
          · rw [D]; exact adjacent_dimer_cap_three P idPerm pivot1 q2 hd x
          · rw [D]
            have W : shortTwo (l:=l) (m:=m) (turn y 1) y=shortTwo y (turn y 1) := by
              funext p; simp [shortTwo,or_comm]
            rw [W]; exact adjacent_dimer_cap_three P idPerm pivot1 q2 hd y
        · by_cases eleven : ∃ j : S d, row T j=true ∧ row T (turn j 2)=true
          · exact Or.inr (lift_lower (empty_long_eleven_descent P idPerm pivot1 q2 D4 hd L4 m0 T C empty eleven))
          · let j := turn x d
            have J : turn j 1=x := by rw [show j=turn x d from rfl,turn_add,turn_period]
            have K : turn j 2=turn x 1 := by rw [show (2:Nat)=1+1 by decide,←turn_add,J]
            have n0 : (turn (0:S d) 1)≠0 := by
              intro E
              have W := congrArg Fin.val E
              change (atS d 1).val=0 at W
              rw [at_val _ (by omega)] at W
              contradiction
            have n1 : turn x 1≠x := by
              intro E
              apply n0
              apply turn_inj x.val
              rw [turn_plus_comm,CoprimeThree.turn_start,E]
            have j0 : row T j=false := by
              apply Bool.eq_false_iff.2
              intro H
              rcases all (.short j) H with A|B
              · have U := Pos.short.inj A
                rw [U] at J
                exact n1 J
              · have U := Pos.short.inj B
                rw [U] at J
                exact adj (.inr J.symm)
            have j2 : row T (turn j 2)=false := by
              apply Bool.eq_false_iff.2
              intro H
              rcases all (.short (turn j 2)) H with A|B
              · exact n1 (K.symm.trans (Pos.short.inj A))
              · exact adj (.inl ((Pos.short.inj B).symm.trans K))
            exact Or.inr (lift_lower (drain_isolated_short_descent P idPerm pivot1 q2 D4 hd L4 m0
              T C empty j j0 (J.symm ▸ X) j2 ⟨y,by rw [J]; exact N,Y⟩ ⟨0,m0⟩
              (Bool.eq_false_iff.2 (fun H => someChain ⟨_,H⟩))))
      · have E := singleton_of_support T (.short x) X (by
          intro p H
          rcases support_core T C empty p H with ⟨z,K,J⟩|⟨i,_,M⟩
          · 
            have G : z=x := Classical.byContradiction (fun E => other ⟨z,J,E⟩)
            exact K.trans (congrArg Pos.short G)
          · exact (someChain ⟨i,M⟩).elim)
        left
        rw [E,potential_short_single]
        exact short_single_cap_two P idPerm q2 hd x
  · by_cases chainOne : ∃ x : Fin m, T (.chain x)=true
    · obtain ⟨i,I⟩ := chainOne
      by_cases chainTwo : ∃ j : Fin m, T (.chain j)=true ∧ j≠i
      · obtain ⟨j,J,N⟩ := chainTwo
        have phi := long_empty_two_chain_bits T C empty i j I J N.symm
        have S0 (x : S d) : row T x=false := Bool.eq_false_iff.2 (fun H => someShort ⟨x,H⟩)
        obtain ⟨Y,A,YC,LY,rank,Y1,Yrest⟩ :=
          zero_long_shuttle P idPerm pivot1 q2 D4 hd m0 0 T C empty (S0 _) (S0 _) i
        rw [I] at Y1
        have subY (x : S d) (H : row Y x=true) : x=turn (0:S d) 1 := by
          by_contra E
          rw [Yrest x E,S0] at H
          contradiction
        have buf : ∃ j : Fin m, Y (.chain j)=true := by
          by_contra H
          have EY := singleton_of_support Y (.short (turn (0:S d) 1)) Y1 (by
            intro p P
            rcases support_core Y YC LY p P with ⟨x,K,X⟩|⟨i,_,J⟩
            · exact K.trans (congrArg Pos.short (subY _ X))
            · exact (H ⟨i,J⟩).elim)
          rw [EY,potential_short_single] at rank
          omega
        have zeros := sparse_has_000 Y D7 (turn 0 1) (turn 0 1) (fun _ H => Or.inl (subY _ H))
        obtain ⟨X,B,CX,L,w⟩ := triple_zero_with_buffer_descent P idPerm pivot1 q2 D4 hd L4 m0
          Y YC LY zeros ⟨_,Y1⟩ buf
        exact Or.inr (lift_lower ⟨X,⟨BackStep.trans P A.1 B.1,
          fun cap H R => A.2 cap H (B.2 cap (rank.symm ▸ H) R)⟩,CX,L,w.trans rank⟩)
      · have E := singleton_of_support T (.chain i) I (by
          intro p H
          rcases support_core T C empty p H with ⟨x,_,J⟩|⟨j,K,J⟩
          · exact (someShort ⟨x,J⟩).elim
          · have F : j=i := Classical.byContradiction (fun M => chainTwo ⟨j,J,M⟩)
            exact K.trans (congrArg Pos.chain F))
        left
        rw [E,potential_chain_single]
        exact chain_single_cap_two P idPerm q2 hd i
    · have E := empty_of_support T (by
        intro p H
        rcases support_core T C empty p H with ⟨x,_,J⟩|⟨i,_,J⟩
        · exact someShort ⟨x,J⟩
        · exact chainOne ⟨i,J⟩)
      left
      rw [E]
      exact .empty


/-- End-to-end bounded construction for the two-phase identity model.
Every locally admissible core mask has an actual reversed accepting-state
preimage word, with no prefix exceeding its target potential plus one. -/
theorem two_phase_local_capped (P : Spec l d) (idPerm : ∀ x, P.perm.toFun x=x)
    (pivot1 : P.pivot=turn 0 1) (q2 : q l d=2) (D4 : 4∣d+1) (hd : 3*q l d≤d+1)
    (L4 : 4≤l+1) (m0 : 0<m) (T : Mask (Pos l d m)) (C : CoreOnly T)
    (loc : HasLocalPhase T) : CappedCoreRun P m (canonicalPotential T+1) T := by
  classical
  have induction' (n : Nat) : ∀ (U : Mask (Pos l d m)), CoreOnly U → HasLocalPhase U →
      canonicalPotential U=n → CappedCoreRun P m (canonicalPotential U+1) U := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro U UC UL eq
      have Branch : CappedCoreRun P m (canonicalPotential U+1) U ∨ LowerResult P U := by
        by_cases H : (∃ x : L l, U (.long x)=true) ∨
            ∀ x y : S d, ∃ z : S d, row U z=true ∧ z≠x ∧ z≠y
        · exact Or.inr (two_phase_buffered_descent_major_cases P idPerm pivot1 q2 D4 hd L4 m0 U UC UL H)
        · push_neg at H
          obtain ⟨noLong,x,y,cover⟩ := H
          have E (x : L l) : U (.long x)=false := Bool.eq_false_iff.mpr (noLong x)
          have small : ∃ a b : S d, ∀ z : S d, row U z=true → z=a ∨ z=b := by
            refine ⟨x,y,?_⟩
            intro z Z
            by_contra! nec
            exact nec.2 (cover z Z nec.1)
          exact sparse_core_classification P idPerm pivot1 q2 D4 hd L4 m0 U UC E small
      rcases Branch with B|⟨X,XC,XL,rank,_,lift⟩
      · exact B
      · have LT : canonicalPotential X<n := by omega
        have Xr := ih _ LT X XC XL rfl
        exact lift _ (by omega) (Xr.weaken (by omega))
  exact induction' _ T C loc rfl

/-- Exact global reachability, in the nontrivial core of the reversed
DFA, for this entire restricted two-phase model. -/
theorem two_phase_reachable_iff_local (P : Spec l d) (idPerm : ∀ x, P.perm.toFun x=x)
    (pivot1 : P.pivot=turn 0 1) (q2 : q l d=2) (D4 : 4∣d+1) (hd : 3*q l d≤d+1)
    (L4 : 4≤l+1) (m0 : 0<m) (T : Mask (Pos l d m)) (C : CoreOnly T) :
    Hit P m T ↔ HasLocalPhase T := by
  constructor
  · rintro ⟨w,W⟩
    have wn : w≠[] := by
      rintro rfl
      have H := congrFun W (.finish : Pos l d m)
      change true=T .finish at H
      rw [C.1] at H
      contradiction
    exact W ▸ reachable_has_local_phase (by omega) P w wn
  · intro L
    exact (two_phase_local_capped P idPerm pivot1 q2 D4 hd L4 m0 T C L).hit


abbrev LocalCore (l d m : Nat) := {T : Mask (Pos l d m) // CoreOnly T ∧ HasLocalPhase T}

/-- The reversed residuals consist of the unique initial mask and the
locally admissible core masks; equality and distinguishability are exact. -/
noncomputable def two_phase_residual_equiv (P : Spec l d) (idPerm : ∀ x, P.perm.toFun x=x)
    (pivot1 : P.pivot=turn 0 1) (q2 : q l d=2) (D4 : 4∣d+1) (hd : 3*q l d≤d+1)
    (L4 : 4≤l+1) (m0 : 0<m) :
    Unit ⊕ LocalCore l d m ≃ Residuals (reverseLang (accepts (machine P m))) := by
  classical
  let R (u : Unit ⊕ LocalCore l d m) : Reached (machine P m) :=
    match u with
    | .inl _ => ⟨(machine P m).final,⟨[],rfl⟩⟩
    | .inr T => ⟨T.val,(two_phase_reachable_iff_local P idPerm pivot1 q2 D4 hd L4 m0 T.val T.prop.1).2 T.prop.2⟩
  have I : Function.Injective R := by
    intro u v E
    have H := congrArg Subtype.val E
    cases u with
    | inl u =>
      cases v with
      | inl v => cases u; cases v; rfl
      | inr v =>
        have K := congrFun H (.finish : Pos l d m)
        change true=v.val .finish at K
        rw [v.prop.1.1] at K
        contradiction
    | inr u =>
      cases v with
      | inl v =>
        have K := congrFun H (.finish : Pos l d m)
        change u.val .finish=true at K
        rw [u.prop.1.1] at K
        contradiction
      | inr v => exact congrArg Sum.inr (Subtype.ext H)
  have S : Function.Surjective R := by
    intro Y
    obtain ⟨w,W⟩ := Y.prop
    by_cases N : w=[]
    · subst w
      exact ⟨.inl (),Subtype.ext W⟩
    · have C : CoreOnly Y.val := W ▸ nonempty_reverse_core P w N
      have L : HasLocalPhase Y.val := W ▸ reachable_has_local_phase (by omega) P w N
      exact ⟨.inr ⟨Y.val,C,L⟩,Subtype.ext rfl⟩
  let e := reverseResiduals P m hd
  exact (Equiv.ofBijective R ⟨I,S⟩).trans ⟨e.toFun,e.invFun,e.left_inv,e.right_inv⟩

/-- A capped core run reads as an ordinary Boolean word with the same
bound on every nonempty prefix, including prefixes inside a rotation. -/
theorem CappedCoreRun.actual_prefix_word {P : Spec l d} {X : Mask (Pos l d m)}
    (R : CappedCoreRun P m cap X) :
    ∃ w : Word, w≠[] ∧ play (machine P m) (machine P m).final w=X ∧
      ∀ k : Nat, 0<k → canonicalPotential (play (machine P m) (machine P m).final (w.take k))≤cap := by
  induction R with
  | empty =>
    have E : play (machine P m) (machine P m).final [true]=emptyMask := by
      funext z; cases z <;> rfl
    refine ⟨[true],by decide,E,fun k K => ?_⟩
    rw [List.take_of_length_le (by simp; omega),E]
    exact (CappedCoreRun.empty (P:=P) (m:=m) (cap:=cap)).inv.2
  | single H =>
    have E : play (machine P m) (machine P m).final [false]=CoprimeThree.single (.long 0) := ReversalFormal.GeneralGates.first_pre P m
    refine ⟨[false],by decide,E,fun k K => ?_⟩
    rw [List.take_of_length_le (by simp; omega),E]
    exact (CappedCoreRun.single (P:=P) (m:=m) H).inv.2
  | @spin Y R k ih =>
    obtain ⟨w,WN,W,F⟩ := ih
    have CY := R.inv.1
    let p := CoprimeThree.pp k
    refine ⟨w++p,by simpa [List.append_eq_nil_iff] using fun h : w=[] ∧ p=[] => WN h.1,?_,?_⟩
    · rw [play_append,W,spin_play_eq P _ CY]
    · intro i I
      by_cases B : i≤w.length
      · rw [List.take_append_of_le_length B]
        exact F i I
      · rw [List.take_append,List.take_of_length_le (by omega : w.length ≤ i),play_append,W]
        change canonicalPotential
          (play (machine P m) Y (List.take (i-w.length) (List.replicate k true)))≤cap
        rw [List.take_replicate,show List.replicate (min (i-w.length) k) true=CoprimeThree.pp _ from rfl,
          spin_play_eq P Y CY,canonical_rotation_conserves]
        exact R.inv.2
  | @merge Y R B ih =>
    obtain ⟨w,WN,W,F⟩ := ih
    refine ⟨w++[false],by simp [List.append_eq_nil_iff],?_,?_⟩
    · rw [play_append,W]
      rfl
    · intro i I
      by_cases H : i≤w.length
      · rw [List.take_append_of_le_length H]
        exact F i I
      · rw [List.take_of_length_le (by rw [List.length_append]; simp; omega),play_append,W]
        exact B

theorem two_phase_local_prefix_word (P : Spec l d) (idPerm : ∀ x, P.perm.toFun x=x)
    (pivot1 : P.pivot=turn 0 1) (q2 : q l d=2) (D4 : 4∣d+1) (hd : 3*q l d≤d+1)
    (L4 : 4≤l+1) (m0 : 0<m) (T : Mask (Pos l d m)) (C : CoreOnly T)
    (loc : HasLocalPhase T) :
    ∃ w : Word, w≠[] ∧ play (machine P m) (machine P m).final w=T ∧
      ∀ k : Nat, 0<k →
        canonicalPotential (play (machine P m) (machine P m).final (w.take k))≤canonicalPotential T+1 :=
  (two_phase_local_capped P idPerm pivot1 q2 D4 hd L4 m0 T C loc).actual_prefix_word

end ReversalFormal.GeneralGates
