import ReversalFormal.RankTradeoff

namespace ReversalFormal.AlphabetReversal

variable {Q A : Type*}

def SupportedBy (S : Finset A) (w : List A) : Prop := ∀ a∈w, a∈S

def restrictAlphabet (D : Machine Q A) (S : Finset A) : Machine Q ↥S where
  start := D.start
  final := D.final
  step q a := D.step q a.val

theorem run_restrict (D : Machine Q A) (S : Finset A) (q : Q) (w : List ↥S) :
    run (restrictAlphabet D S) q w=run D q (w.map Subtype.val) := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih => exact ih (D.step q a.val)

theorem lift_supported_word (S : Finset A) (w : List A) (H : SupportedBy S w) :
    ∃ z : List ↥S, z.map Subtype.val=w := by
  induction w with
  | nil => exact ⟨[],rfl⟩
  | cons a w ih =>
    obtain ⟨z,Z⟩ := ih (fun b hb => H b (List.mem_cons_of_mem _ hb))
    exact ⟨⟨a,H a (List.mem_cons_self ..)⟩::z,by simp [Z]⟩

/-- Keep the labels of one shortest-path predecessor per state. The
predecessor strictly decreases the chosen length, so these edges cannot
accidentally form cycles disconnected from the actual seed. -/
theorem sparse_access_alphabet [Fintype Q] (D : Machine Q A) (H : Accessible D) :
    ∃ S : Finset A, S.card≤Nat.card Q-1 ∧
      ∀ q, ∃ w, run D D.start w=q ∧ SupportedBy S w := by
  classical
  let W (q : Q) (n : Nat) : Prop := ∃ w, run D D.start w=q ∧ w.length=n
  have existsLen (q : Q) : ∃ n, W q n := by
    obtain ⟨w,E⟩ := H q
    exact ⟨w.length,w,E,rfl⟩
  let dist (q : Q) : Nat := Nat.find (existsLen q)
  have parent (q : {q : Q // q≠D.start}) : ∃ p a, D.step p a=q.val ∧ dist p<dist q.val := by
    obtain ⟨w,E,L⟩ := Nat.find_spec (existsLen q.val)
    change w.length=dist q.val at L
    cases w using List.reverseRecOn with
    | nil => exact (q.prop E.symm).elim
    | append_singleton w a =>
      rw [run_append] at E
      refine ⟨run D D.start w,a,E,?_⟩
      have K := Nat.find_min' (existsLen (run D D.start w))
        (show W (run D D.start w) w.length from ⟨w,rfl,rfl⟩)
      change dist (run D D.start w)≤w.length at K
      simp at L
      omega
  choose p a J Dlt using parent
  let S : Finset A := Finset.univ.image a
  have card : S.card≤Nat.card Q-1 := by
    have U := Finset.card_image_le (s:=Finset.univ) (f:=a)
    have K := Fintype.card_subtype_compl (p:=fun q : Q => q=D.start)
    have one : Fintype.card {q // q=D.start}=1 := by
      rw [←Nat.card_eq_fintype_card]; exact Nat.card_unique
    rw [one] at K
    simpa [S,Nat.card_eq_fintype_card,K] using U
  refine ⟨S,card,?_⟩
  have routes (n : Nat) : ∀ q, dist q=n → ∃ w, run D D.start w=q ∧ SupportedBy S w := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro q E
      by_cases B : q=D.start
      · exact ⟨[],B.symm,fun _ M => (List.not_mem_nil M).elim⟩
      · let t : {q : Q // q≠D.start} := ⟨q,B⟩
        have F : dist (p t)<n := (Dlt t).trans_eq E
        obtain ⟨w,Wr,Ws⟩ := ih _ F (p t) rfl
        refine ⟨w++[a t],by rw [run_append,Wr]; exact J t,?_⟩
        intro b hb
        rcases List.mem_append.mp hb with L|L
        · exact Ws b L
        · have Q : b=a t := List.mem_singleton.mp L
          subst b
          exact Finset.mem_image_of_mem a (Finset.mem_univ t)
  exact fun q => routes _ q rfl

/-- At most n−1 labels are needed for source access and r−1 for reverse
access. Preserving the reverse masks also preserves source separation. -/
theorem prune_both_access [Fintype Q] [Fintype A] (D : Machine Q A)
    (H : Accessible D) (J : Separates D) :
    ∃ S : Finset A, S.card≤Nat.card Q-1+(Nat.card (Residual D)-1) ∧
      Accessible (restrictAlphabet D S) ∧ Separates (restrictAlphabet D S) ∧
      Nat.card (Residual (restrictAlphabet D S))=Nat.card (Residual D) := by
  classical
  letI : Fintype {X // Hit D X} := inferInstanceAs (Fintype {X : Mask Q // Hit D X})
  obtain ⟨S,SC,SH⟩ := sparse_access_alphabet D H
  obtain ⟨T,TC,TH⟩ := sparse_access_alphabet (reversedMachine D) (reversedMachine_accessible D)
  let U := S∪T
  let F := restrictAlphabet D U
  have H' : Accessible F := by
    intro q
    obtain ⟨w,W,M⟩ := SH q
    obtain ⟨z,Z⟩ := lift_supported_word U w (fun a ha => Finset.mem_union_left _ (M a ha))
    exact ⟨z,(run_restrict D U _ _).trans (Z.symm ▸ W)⟩
  have Same (X : Mask Q) : Hit F X ↔ Hit D X := by
    constructor
    · rintro ⟨w,W⟩
      refine ⟨w.map Subtype.val,?_⟩
      funext q
      have E := congrFun W q
      change F.final (run F q w)=X q at E
      rw [run_restrict] at E
      exact E
    · intro P
      obtain ⟨w,W,M⟩ := TH ⟨X,P⟩
      have E : applyWord D w.reverse D.final=X := (reversedMachine_run D _ w).symm.trans
        (congrArg Subtype.val W)
      have W' (a : A) (ha : a∈w.reverse) : a∈U :=
        Finset.mem_union_right _ (M a (List.mem_reverse.mp ha))
      obtain ⟨z,Z⟩ := lift_supported_word U w.reverse W'
      refine ⟨z,funext (fun q => ?_)⟩
      change D.final (run F q z)=X q
      rw [run_restrict,Z]
      exact congrFun E q
  have J' : Separates F := by
    intro q r E
    apply rowEvaluation_inj D J
    funext X
    obtain ⟨w,W⟩ := (Same X.val).mpr X.prop
    have h := E w
    change applyWord F w F.final q=applyWord F w F.final r at h
    rw [W] at h
    exact h
  have B := Nat.card_congr (residualEquiv D H)
  refine ⟨U,?_,H',J',?_⟩
  · exact (Finset.card_union_le S T).trans (by rw [←B]; exact Nat.add_le_add SC TC)
  · exact Nat.card_congr ((residualEquiv F H').symm.trans
      ((Equiv.subtypeEquivRight Same).trans (residualEquiv D H)))

theorem compact_rank_witness {n r k : Nat} (C : HasBoundedRankPair n r k) :
    ∃ (Q A : Type) (_ : Fintype Q) (a : Fintype A) (D : Machine Q A),
      Accessible D ∧ Separates D ∧ Nat.card Q=n ∧ Nat.card (Residual D)=r ∧
      ImageRankBound D k ∧ @Fintype.card A a ≤ (n-1)+(r-1) := by
  classical
  obtain ⟨Q,A,q,a,D,H,J,N,R,K⟩ := C
  letI : Fintype Q := q
  letI : Fintype A := a
  obtain ⟨S,SC,H',J',R'⟩ := prune_both_access D H J
  refine ⟨Q,↥S,q,inferInstance,restrictAlphabet D S,H',J',N,R'.trans R,
    fun x => K x.val,?_⟩
  rw [Fintype.card_coe,←N,←R]
  exact SC

end ReversalFormal.AlphabetReversal
