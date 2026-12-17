module

public import Proofs.AttackLibrary.AttackFourier.Definitions

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace AttackFourier

def outside {X : Type*} [Fintype X] (S : Finset X) : Finset X := Finset.univ \ S

def assemble {X Y : Type*} [Fintype X] (S : Finset X) (a : ↥S → Y)
    (b : ↥(outside S) → Y) : X → Y :=
  fun x => if h : x ∈ S then a ⟨x,h⟩ else b ⟨x,by simp [outside,h]⟩

def outsideFunction {X Y : Type*} [Fintype X] (S : Finset X)
    (y0 : ↥S → Y) (g : (X → Y) → ℂ) : (↥(outside S) → Y) → ℂ :=
  fun b => g (assemble S y0 b)

theorem assemble_restrictions {X Y : Type*} [Fintype X] (S : Finset X) (F : X → Y) :
    assemble S (restrict S F) (restrict (outside S) F) = F := by
  funext x
  by_cases h : x ∈ S <;> simp [assemble,restrict,h]

theorem outside_on_event {X Y : Type*} [Fintype X] (S : Finset X)
    (y0 : ↥S → Y) (g : (X → Y) → ℂ) (F : X → Y) (hA : restrict S F = y0) :
    g F = outsideFunction S y0 g (restrict (outside S) F) := by
  rw [← hA]
  unfold outsideFunction
  rw [assemble_restrictions]

end AttackFourier
