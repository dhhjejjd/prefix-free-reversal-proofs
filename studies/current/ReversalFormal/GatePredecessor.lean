import ReversalFormal.LongOrbitWeights

namespace ReversalFormal.ExitObstructions
variable {Q : Type u} [Fintype Q] (D : DFA Q) (F : PrefixNormalForm D)
noncomputable local instance : DecidableEq (F.CoreState D) := Classical.decEq _

noncomputable def coreWrite (P : Mask (F.CoreState D)) : Mask Q := by
  classical exact fun q => if c : q≠F.acceptState ∧ q≠F.sink then P ⟨q,c⟩ else false

@[simp] theorem coreWrite_core (P : Mask (F.CoreState D)) (q : F.CoreState D) :
    coreWrite D F P q.val=P q := by
  classical
  rw [coreWrite,dif_pos q.prop]
  rfl

@[simp] theorem coreWrite_final (P : Mask (F.CoreState D)) :
    coreWrite D F P F.acceptState=false := by
  classical simp [coreWrite]

@[simp] theorem coreWrite_sink (P : Mask (F.CoreState D)) :
    coreWrite D F P F.sink=false := by
  classical simp [coreWrite]

noncomputable def ordinaryGate (b : Bool) (P : Mask (F.CoreState D)) :
    Mask (F.CoreState D) := F.coreRead D (pre D b (coreWrite D F P))

def reads (b : Bool) (q : F.CoreState D) : Prop :=
  ∃ z : F.CoreState D, D.step z.val b=q.val

theorem ordinaryGate_read (b : Bool) (P : Mask (F.CoreState D)) (z q : F.CoreState D)
    (e : D.step z.val b=q.val) : ordinaryGate D F b P z=P q := by
  change coreWrite D F P (D.step z.val b)=P q
  rw [e,coreWrite_core]

theorem ordinaryGate_exit (b : Bool) (P : Mask (F.CoreState D)) (z : F.CoreState D)
    (e : D.step z.val b=F.acceptState ∨ D.step z.val b=F.sink) :
    ordinaryGate D F b P z=false := by
  change coreWrite D F P (D.step z.val b)=false
  rcases e with e|e <;> simp [e]

theorem nonexit_core (b : Bool) (z : F.CoreState D) (E : z∉exits D F b) :
    ∃ q : F.CoreState D, D.step z.val b=q.val := by
  classical
  have C : ¬(D.step z.val b=F.acceptState ∨ D.step z.val b=F.sink) := by simpa [exits] using E
  exact ⟨⟨_,fun e => C (Or.inl e),fun e => C (Or.inr e)⟩,rfl⟩

theorem ordinaryGate_hit (b : Bool) (P : Mask (F.CoreState D)) (hp : F.CoreHit D P) :
    F.CoreHit D (ordinaryGate D F b P) := by
  classical
  obtain ⟨w,hw,E⟩ := hp
  have sound : play D D.final w=coreWrite D F P := by
    funext q
    by_cases hq : q≠F.acceptState ∧ q≠F.sink
    · exact (congrFun E ⟨q,hq⟩).trans (coreWrite_core D F P ⟨q,hq⟩).symm
    · rcases not_and_or.1 hq with H|H
      · rw [not_not] at H
        rw [H,coreWrite_final]
        exact (F.reverse_core D w hw).1
      · rw [not_not] at H
        rw [H,coreWrite_sink]
        exact (F.reverse_core D w hw).2
  refine ⟨w++[b],by simp,?_⟩
  rw [play_append,sound]
  rfl

theorem ordinaryGate_same_on_reads (b : Bool) (P R : Mask (F.CoreState D))
    (e : ∀ q, reads D F b q → P q=R q) :
    ordinaryGate D F b P=ordinaryGate D F b R := by
  classical
  funext z
  by_cases h : z∈exits D F b
  · have H : D.step z.val b=F.acceptState ∨ D.step z.val b=F.sink := by simpa [exits] using h
    rw [ordinaryGate_exit D F b P z H,ordinaryGate_exit D F b R z H]
  · obtain ⟨q,E⟩ := nonexit_core D F b z h
    rw [ordinaryGate_read D F b P z q E,ordinaryGate_read D F b R z q E,e q ⟨z,E⟩]

theorem ordinaryGate_fiber_iff (b : Bool) (P R : Mask (F.CoreState D)) :
    ordinaryGate D F b P=ordinaryGate D F b R ↔
      ∀ q, reads D F b q → P q=R q := by
  refine ⟨?_,ordinaryGate_same_on_reads D F b P R⟩
  rintro H q ⟨z,e⟩
  have E := congrFun H z
  rwa [ordinaryGate_read D F b P z q e,ordinaryGate_read D F b R z q e] at E

/-- Every prescribed assignment on unread inputs extends to a predecessor;
the exact compatibility conditions are exit holes and equality on fibers. -/
theorem gate_predecessor_iff (b : Bool) (X U : Mask (F.CoreState D)) :
    (∃ P, ordinaryGate D F b P=X ∧ ∀ q, ¬reads D F b q → P q=U q) ↔
      (∀ z∈exits D F b, X z=false) ∧
        (∀ x y, D.step x.val b=D.step y.val b → X x=X y) := by
  classical
  constructor
  · rintro ⟨P,E,_⟩
    refine ⟨fun z hz => ?_,fun x y H => ?_⟩
    · rw [←E]
      exact ordinaryGate_exit D F b P z (by simpa [exits] using hz)
    · rw [←E]
      change coreWrite D F P (D.step x.val b)=coreWrite D F P (D.step y.val b)
      rw [H]
  · rintro ⟨holes,same⟩
    let P (q : F.CoreState D) : Bool :=
      if H : reads D F b q then X (Classical.choose H) else U q
    refine ⟨P,?_,fun q nq => dif_neg nq⟩
    funext z
    by_cases zex : z∈exits D F b
    · exact (ordinaryGate_exit D F b P z (by simpa [exits] using zex)).trans (holes z zex).symm
    · obtain ⟨q,E⟩ := nonexit_core D F b z zex
      have H : reads D F b q := ⟨z,E⟩
      rw [ordinaryGate_read D F b P z q E]
      unfold P
      rw [dif_pos H]
      exact same _ _ ((Classical.choose_spec H).trans E.symm)

/-- A whole predecessor fiber of an unreachable output is unreachable. -/
theorem missing_gate_predecessor (b : Bool) (X P : Mask (F.CoreState D))
    (miss : ¬F.CoreHit D X) (E : ordinaryGate D F b P=X) :
    ¬F.CoreHit D P := by
  intro hit
  exact miss (E ▸ ordinaryGate_hit D F b P hit)

/-- One compatible gate output has precisely one independent Boolean
coordinate for each unread core input. -/
noncomputable def gateFiberEquiv (b : Bool) (X P : Mask (F.CoreState D))
    (E : ordinaryGate D F b P=X) :
    {R // ordinaryGate D F b R=X} ≃ Mask {q // ¬reads D F b q} := by
  classical
  let f : {R // ordinaryGate D F b R=X} → Mask {q // ¬reads D F b q} :=
    fun R q => R.val q.val
  have fi : Function.Injective f := by
    intro R S H
    apply Subtype.ext
    funext q
    by_cases h : reads D F b q
    · exact (ordinaryGate_fiber_iff D F b R.val S.val).1 (R.prop.trans S.prop.symm) q h
    · exact congrFun H ⟨q,h⟩
  have fs : Function.Surjective f := by
    intro U
    let R (q : F.CoreState D) := if h : reads D F b q then P q else U ⟨q,h⟩
    have H : ordinaryGate D F b R=X := by
      apply Eq.trans (ordinaryGate_same_on_reads D F b R P (fun q h => dif_pos h))
      exact E
    exact ⟨⟨R,H⟩,by funext q; exact dif_neg q.prop⟩
  exact Equiv.ofBijective f ⟨fi,fs⟩

theorem gate_fiber_card (b : Bool) (X P : Mask (F.CoreState D))
    (E : ordinaryGate D F b P=X) :
    Nat.card {R // ordinaryGate D F b R=X}=2^Nat.card {q // ¬reads D F b q} := by
  classical
  rw [Nat.card_congr (gateFiberEquiv D F b X P E),Nat.card_fun]
  simp

end ReversalFormal.ExitObstructions
