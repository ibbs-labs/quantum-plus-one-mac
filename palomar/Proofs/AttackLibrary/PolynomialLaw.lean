module

public import Proofs.AttackLibrary.PolynomialSize
public import Proofs.AttackLibrary.AttackSigning.Game

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace BlockCounting
open AttackFourier Sharpness AttackSigning
variable {F : Type} [Fintype F] [Field F]

def polynomialMass (F : Type) [Fintype F] [Field F] (d : ℕ) (f : F → F) : ℝ :=
  ∑ a : Fin d → F, if (coefficientKey F d a).val=f then
    1/(Fintype.card (Fin d → F):ℝ) else 0

theorem polynomial_expectation (d : ℕ) (f : (F → F) → ℝ) :
    expectation (polynomialMass F d) f =
      expectation uniform (fun a : Fin d → F => f (coefficientKey F d a).val) := by
  simp only [expectation,polynomialMass,Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  simp [ite_smul,uniform]

theorem polynomial_probability (d : ℕ) : probability (polynomialMass F d) := by
  constructor
  · intro f
    apply Finset.sum_nonneg
    intro a ha
    split_ifs <;> positivity
  · have h := polynomial_expectation (F:=F) d (fun _ => (1:ℝ))
    simpa [expectation,uniform,smul_eq_mul,Fintype.card_ne_zero] using h

def polynomialDistribution (F : Type) [Fintype F] [Field F] (d : ℕ) : KeyDistribution F F where
  mass := polynomialMass F d
  nonneg := (polynomial_probability d).1
  total := (polynomial_probability d).2

end BlockCounting
