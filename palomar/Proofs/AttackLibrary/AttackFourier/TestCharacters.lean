module

public import Proofs.AttackLibrary.AttackFourier.W1

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace AttackFourier

abbrev InnerRest {X : Type*} [Fintype X] (S : Finset X) (s : ↥S) :=
  ↥(outside ({s} : Finset ↥S))

abbrev TestIndex {X Y : Type*} [Fintype X] [AddCommGroup Y]
    (S : Finset X) (s : ↥S) (q : ℕ) :=
  Σ χ : LowCharacter ↥(outside S) Y q, LowCharacter (InnerRest S s) Y (q-charWeight χ.val)

def testChar {X Y : Type*} [Fintype X] [AddCommGroup Y]
    (S : Finset X) (s : ↥S) (q : ℕ) (i : TestIndex (Y:=Y) S s q) : LowCharacter X Y q :=
  ⟨assemble S (assemble ({s}:Finset ↥S) (fun _ => 1) i.2.val) i.1.val, by
    rw [weight_assemble,weight_assemble]
    have hz : charWeight (fun _ : ↥({s}:Finset ↥S) => (1:AddChar Y ℂ)) = 0 := by
      simp [charWeight,support]
    rw [hz,zero_add]
    have hi := i.2.property
    have ho := i.1.property
    omega⟩

theorem innerRest_card {X : Type*} [Fintype X] (S : Finset X) (s : ↥S)
    (q : ℕ) (hS : S.card=q+1) : Fintype.card (InnerRest S s) = q := by
  simp [InnerRest,outside,Finset.card_sdiff,Finset.singleton_subset_iff,hS]

theorem testChar_outside {X Y : Type*} [Fintype X] [AddCommGroup Y]
    (S : Finset X) (s : ↥S) (q : ℕ) (i : TestIndex (Y:=Y) S s q) :
    restrict (outside S) (testChar S s q i).val = i.1.val := by
  exact restrict_assemble_right S _ _

theorem testChar_inside {X Y : Type*} [Fintype X] [AddCommGroup Y]
    (S : Finset X) (s : ↥S) (q : ℕ) (i : TestIndex (Y:=Y) S s q) :
    restrict (outside ({s}:Finset ↥S)) (restrict S (testChar S s q i).val) = i.2.val := by
  change restrict _ (restrict S (assemble S _ _)) = _
  rw [restrict_assemble_left,restrict_assemble_right]

theorem testChar_injective {X Y : Type*} [Fintype X] [AddCommGroup Y]
    (S : Finset X) (s : ↥S) (q : ℕ) :
    Function.Injective (fun i : TestIndex (Y:=Y) S s q => (testChar S s q i).val) := by
  intro i j h
  rcases i with ⟨χ,β⟩
  rcases j with ⟨χ',β'⟩
  have hc : χ=χ' := by
    apply Subtype.ext
    have hr := congrArg (restrict (outside S)) h
    simpa only [testChar_outside] using hr
  cases hc
  have hb : β=β' := by
    apply Subtype.ext
    have hr := congrArg (fun ψ => restrict (outside ({s}:Finset ↥S)) (restrict S ψ)) h
    simpa only [testChar_inside] using hr
  cases hb
  rfl

theorem testChar_at_coordinate {X Y : Type*} [Fintype X] [AddCommGroup Y]
    (S : Finset X) (s : ↥S) (q : ℕ) (i : TestIndex (Y:=Y) S s q) :
    (testChar S s q i).val s.val = 1 := by
  simp [testChar,assemble,s.property]

theorem testChar_eval {X Y : Type*} [Fintype X] [AddCommGroup Y]
    (S : Finset X) (s : ↥S) (q : ℕ) (i : TestIndex (Y:=Y) S s q) (F : X → Y) :
    eval (testChar S s q i).val F =
      eval i.2.val (restrict (outside ({s}:Finset ↥S)) (restrict S F)) *
        eval i.1.val (restrict (outside S) F) := by
  change eval (assemble S _ _) F = _
  rw [eval_split S,restrict_assemble_left,restrict_assemble_right]
  rw [eval_split ({s}:Finset ↥S),restrict_assemble_left,restrict_assemble_right]
  simp [eval]

theorem eval_ignores_trivial_coordinate {X Y : Type*} [Fintype X] [AddCommGroup Y]
    (ψ : CharacterFamily X Y) (x : X) (hx : ψ x=1) :
    DependsOn (outside ({x}:Finset X)) (eval ψ) := by
  intro F G h
  apply eval_depends ψ F G
  intro i hi
  have hne : i ≠ x := by
    intro he
    subst i
    simpa [support,hx] using hi
  exact h i (by simp [outside,hne])

end AttackFourier
