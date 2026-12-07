import ReversalFormal.InverseFiber

namespace ReversalFormal
namespace AlphabetReversal

universe u v
variable {Q : Type u} {A : Type v}

structure Machine (Q : Type u) (A : Type v) where
  start : Q
  step : Q → A → Q
  final : Mask Q

def run (D : Machine Q A) (q : Q) : List A → Q
  | [] => q
  | a :: w => run D (D.step q a) w

theorem run_append (D : Machine Q A) (q : Q) (w v : List A) :
    run D q (w ++ v) = run D (run D q w) v := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih => exact ih (D.step q a)

def applyWord (D : Machine Q A) (w : List A) (X : Mask Q) : Mask Q :=
  fun q => X (run D q w)

def pre (D : Machine Q A) (a : A) (X : Mask Q) : Mask Q := applyWord D [a] X

theorem applyWord_append (D : Machine Q A) (X : Mask Q) (w v : List A) :
    applyWord D (w ++ v) X = applyWord D w (applyWord D v X) := by
  funext q
  exact congrArg X (run_append D q w v)

def Hit (D : Machine Q A) (X : Mask Q) : Prop :=
  ∃ w, applyWord D w D.final = X

theorem Hit.word {D : Machine Q A} {X : Mask Q} (h : Hit D X) (w : List A) :
    Hit D (applyWord D w X) := by
  obtain ⟨v,rfl⟩ := h
  exact ⟨w ++ v,applyWord_append D _ _ _⟩

def Accessible (D : Machine Q A) : Prop := ∀ q, ∃ w, run D D.start w = q

def reverseLanguage (D : Machine Q A) (w : List A) : Bool :=
  D.final (run D D.start w.reverse)

def Residual (D : Machine Q A) :=
  {L : List A → Bool // ∃ w, (fun v => reverseLanguage D (w ++ v)) = L}

def view (D : Machine Q A) (X : Mask Q) (w : List A) : Bool :=
  X (run D D.start w.reverse)

theorem view_inj (D : Machine Q A) (H : Accessible D) :
    Function.Injective (view D) := by
  intro X Y E
  funext q
  obtain ⟨w,W⟩ := H q
  have J := congrFun E w.reverse
  simpa [view,W] using J

theorem derivative_view (D : Machine Q A) (w : List A) :
    (fun v => reverseLanguage D (w ++ v)) = view D (applyWord D w.reverse D.final) := by
  funext v
  simp only [reverseLanguage,List.reverse_append,run_append,view,applyWord]

noncomputable def residualEquiv (D : Machine Q A) (H : Accessible D) :
    {X // Hit D X} ≃ Residual D :=
  Equiv.ofBijective (fun X => ⟨view D X.val,by
    obtain ⟨w,W⟩ := X.prop
    exact ⟨w.reverse,by simp only [derivative_view,List.reverse_reverse,W]⟩⟩) (by
    constructor
    · intro X Y E
      exact Subtype.ext (view_inj D H (congrArg Subtype.val E))
    · rintro ⟨L,w,W⟩
      exact ⟨⟨_,⟨w.reverse,rfl⟩⟩,Subtype.ext ((derivative_view D w).symm.trans W)⟩)

abbrev AccessiblePart (D : Machine Q A) := {q : Q // ∃ w, run D D.start w = q}

def trim (D : Machine Q A) : Machine (AccessiblePart D) A where
  start := ⟨D.start,⟨[],rfl⟩⟩
  step q a := ⟨D.step q.val a,by
    obtain ⟨w,W⟩ := q.prop
    exact ⟨w ++ [a],by rw [run_append,W]; rfl⟩⟩
  final q := D.final q.val

theorem trim_run (D : Machine Q A) (q : AccessiblePart D) (w : List A) :
    (run (trim D) q w).val = run D q.val w := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih => exact ih ((trim D).step q a)

theorem trim_accessible (D : Machine Q A) : Accessible (trim D) := by
  rintro ⟨q,w,W⟩
  exact ⟨w,Subtype.ext ((trim_run D _ w).trans W)⟩

@[simp] theorem trim_reverseLanguage (D : Machine Q A) (w : List A) :
    reverseLanguage (trim D) w = reverseLanguage D w :=
  congrArg D.final (trim_run D _ w.reverse)

def trim_residual (D : Machine Q A) : Residual (trim D) ≃ Residual D := by
  unfold Residual
  exact Equiv.subtypeEquivRight (by intro L; simp only [trim_reverseLanguage])

noncomputable def arbitraryResidualEquiv (D : Machine Q A) :
    Residual D ≃ {X // Hit (trim D) X} :=
  (trim_residual D).symm.trans (residualEquiv (trim D) (trim_accessible D)).symm

/-- Compatibility of a reverse last step is a condition on its output, not on
its predecessor. -/
theorem last_step_compatibility (D : Machine Q A) (a : A) (X : Mask Q) :
    (∃ Y, pre D a Y = X) ↔ PullbackCompatible (fun q => D.step q a) X := by
  rw [←pullback_exists_iff]
  exact ⟨fun ⟨Y,h⟩ => ⟨Y,congrFun h⟩,fun ⟨Y,h⟩ => ⟨Y,funext h⟩⟩

def PermutationWord (D : Machine Q A) (w : List A) : Prop :=
  Function.Bijective (fun q => run D q w)

def PermOrbit (D : Machine Q A) (X : Mask Q) : Prop :=
  ∃ w, PermutationWord D w ∧ applyWord D w D.final = X

/-- The candidate contains precisely the images allowed by the last singular
letter, followed (in reverse execution) by a permutation suffix. -/
def CollisionCandidate (D : Machine Q A) (X : Mask Q) : Prop :=
  ∃ u a, PermutationWord D u ∧
    PullbackCompatible (fun q => D.step (run D q u) a) X

/-- Exact last-singular decomposition with a genuinely reached predecessor.
In particular, which direction to take the permutation suffix is fixed. -/
theorem hit_last_singular (D : Machine Q A) (X : Mask Q) :
    Hit D X ↔ PermOrbit D X ∨ ∃ u a Y, PermutationWord D u ∧
      ¬Function.Bijective (fun q => D.step q a) ∧ Hit D Y ∧
      applyWord D u (pre D a Y) = X := by
  constructor
  · rintro ⟨w,rfl⟩
    induction w with
    | nil => exact Or.inl ⟨[],Function.bijective_id,rfl⟩
    | cons a w ih =>
      by_cases P : Function.Bijective (fun q => D.step q a)
      · rcases ih with ⟨u,U,E⟩ | ⟨u,b,Y,U,B,R,E⟩
        · exact Or.inl ⟨a::u,U.comp P,by
            change pre D a (applyWord D u D.final) = pre D a (applyWord D w D.final)
            rw [E]⟩
        · exact Or.inr ⟨a::u,b,Y,U.comp P,B,R,by
            change pre D a (applyWord D u (pre D b Y)) = pre D a (applyWord D w D.final)
            rw [E]⟩
      · exact Or.inr ⟨[],a,applyWord D w D.final,Function.bijective_id,P,⟨w,rfl⟩,rfl⟩
  · rintro (⟨w,_,W⟩ | ⟨u,a,Y,_,_,h,rfl⟩)
    · exact ⟨w,W⟩
    · exact (h.word [a]).word u

theorem hit_collision_cover (D : Machine Q A) (X : Mask Q) (h : Hit D X) :
    PermOrbit D X ∨ ∃ u a, PermutationWord D u ∧
      ¬Function.Bijective (fun q => D.step q a) ∧
      PullbackCompatible (fun q => D.step (run D q u) a) X := by
  rcases (hit_last_singular D X).mp h with h | ⟨u,a,Y,U,B,_,rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨u,a,U,B,fun p q E => congrArg Y E⟩

/-- A quotient edge is existential, but paths compose without any need for
the witnesses of adjacent edges to be the same full mask. -/
def ProfileEdge (D : Machine Q A) {P : Type*} (profile : Mask Q → P) (p r : P) : Prop :=
  ∃ a X, profile X = p ∧ profile (pre D a X) = r

def ProfileHit (D : Machine Q A) {P : Type*} (profile : Mask Q → P) :
    P → Prop
  | p => Relation.ReflTransGen (ProfileEdge D profile) (profile D.final) p

def Saturates (D : Machine Q A) {P : Type*} (profile : Mask Q → P) : Prop :=
  ∀ X Y, profile X = profile Y → ∃ w, PermutationWord D w ∧ applyWord D w X = Y

theorem profile_exact (D : Machine Q A) {P : Type*} (profile : Mask Q → P)
    (H : Saturates D profile) (X : Mask Q) :
    Hit D X ↔ ProfileHit D profile (profile X) := by
  constructor
  · rintro ⟨w,rfl⟩
    induction w with
    | nil => exact Relation.ReflTransGen.refl
    | cons a w ih => exact ih.tail ⟨a,applyWord D w D.final,rfl,rfl⟩
  · intro E
    have lift (p : P) (e : ProfileHit D profile p) :
        ∃ Y, Hit D Y ∧ profile Y = p := by
      induction e with
      | refl => exact ⟨D.final,⟨[],rfl⟩,rfl⟩
      | tail _ edge ih =>
          obtain ⟨Y,R,EY⟩ := ih
          obtain ⟨a,Z,EZ,ER⟩ := edge
          obtain ⟨u,_,E⟩ := H Y Z (EY.trans EZ.symm)
          have Zhit : Hit D Z := E ▸ R.word u
          exact ⟨pre D a Z,Zhit.word [a],ER⟩
    obtain ⟨Y,R,E⟩ := lift _ E
    obtain ⟨w,_,W⟩ := H Y X E
    exact W ▸ R.word w

noncomputable def profileResidualEquiv (D : Machine Q A) (acc : Accessible D)
    {P : Type*} (p : Mask Q → P) (H : Saturates D p) :
    Residual D ≃ {X : Mask Q // ProfileHit D p (p X)} :=
  (residualEquiv D acc).symm.trans (Equiv.subtypeEquivRight (profile_exact D p H))

end AlphabetReversal
end ReversalFormal
