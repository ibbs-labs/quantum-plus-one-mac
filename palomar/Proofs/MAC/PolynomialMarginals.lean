module

public import Proofs.MAC.PolynomialGameAttack

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace MAC.PolynomialBridge
open BlockCounting Sharpness
variable {F : Type} [Fintype F] [Field F]

omit [Fintype F] in
theorem coefficient_formula (d : ℕ) (c : Fin d → F) :
    (coefficientKey F d c).val = fun x => ∑ j : Fin d, c j * x ^ (j : ℕ) := by
  funext x
  change Polynomial.eval x (∑ j : Fin d, Polynomial.monomial (j : ℕ) (c j)) = _
  rw [Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_monomial]

theorem code_card (d : ℕ) (hd : d ≤ Fintype.card F) :
    Fintype.card (polynomialCode F d) = (Fintype.card F)^d := by
  obtain ⟨S,_,hS⟩ := Finset.exists_subset_card_eq (s:=(Finset.univ : Finset F)) (by simpa using hd : d ≤ _)
  have h := Fintype.card_le_of_surjective _ (polynomial_restriction_onto d S hS.le)
  rw [Fintype.card_fun,Fintype.card_coe,hS] at h
  exact le_antisymm (polynomial_card_le d) h

theorem mass_eq (d : ℕ) (hd : d ≤ Fintype.card F) :
    BlockCounting.polynomialMass F d = cosetMass (polynomialCode F d) 0 := by
  have hc : Fintype.card (Fin d → F) = Fintype.card (polynomialCode F d) := by
    rw [Fintype.card_fun,Fintype.card_fin,code_card d hd]
  let e := Equiv.ofBijective (coefficientKey F d)
    ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨coefficientKey_surjective d,hc⟩)
  funext f
  unfold BlockCounting.polynomialMass cosetMass
  apply Fintype.sum_equiv e
  intro c
  rw [zero_add,hc]
  rfl

theorem sharp_order (d : ℕ) (hd : d+1 ≤ Fintype.card F) :
    AttackFourier.KWise d (BlockCounting.polynomialMass F d) ∧
    ¬ AttackFourier.KWise (d+1) (BlockCounting.polynomialMass F d) := by
  rw [mass_eq d (by omega)]
  refine ⟨polynomial_kwise d,?_⟩
  intro hk
  obtain ⟨S,_,hS⟩ := Finset.exists_subset_card_eq (s:=(Finset.univ : Finset F)) (by simpa using hd : d+1 ≤ _)
  have h := Fintype.card_le_of_surjective _ (restriction_onto _ (d+1) S hS.le hk)
  rw [Fintype.card_fun,Fintype.card_coe,hS,code_card d (by omega)] at h
  exact (not_le_of_gt (pow_lt_pow_right₀ (Fintype.one_lt_card (α:=F)) (Nat.lt_succ_self d))) h

end MAC.PolynomialBridge
