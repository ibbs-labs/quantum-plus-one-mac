module

public import Proofs.PostSigning.Learn

@[expose] public section

open scoped BigOperators ComplexOrder
noncomputable section
attribute [local instance] Classical.propDecidable
namespace BridgeMAC2

theorem coefficient_value (p q : ℕ) [NeZero p] [Fact p.Prime] (c : Fin (2*q) → ZMod p) :
    (BlockCounting.coefficientKey (ZMod p) (2*q) c).val = ChallengeMAC2.polynomialKey p q c := by
  funext x
  simp [BlockCounting.coefficientKey,Polynomial.degreeLTEquiv,ChallengeMAC2.polynomialKey,
    Polynomial.eval_finsetSum,Polynomial.eval_monomial]

theorem polynomialMass_eq (p q : ℕ) [NeZero p] [Fact p.Prime] :
    ChallengeMAC2.polynomialMass p q = BlockCounting.polynomialMass (ZMod p) (2*q) := by
  funext F
  simp only [ChallengeMAC2.polynomialMass,ChallengeMAC2.mapUniform,
    BlockCounting.polynomialMass,coefficient_value]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro c _
  split_ifs <;> simp

theorem polynomial_probability (p q : ℕ) [NeZero p] (hp : p.Prime) :
    (∀ F, 0 ≤ ChallengeMAC2.polynomialMass p q F) ∧
      (∑ F, ChallengeMAC2.polynomialMass p q F)=1 := by
  letI : Fact p.Prime := ⟨hp⟩
  rw [polynomialMass_eq]
  have h := BlockCounting.polynomial_probability (F:=ZMod p) (2*q)
  refine ⟨h.1,?_⟩
  convert h.2 using 1
  apply Finset.sum_congr
  · ext F
    simp
  · intro F _
    rfl

theorem sharpness_attack_clause (p q : ℕ) [NeZero p] (hp : p.Prime) (hsize : 2*q+1 ≤ p) :
    ∃ S : ChallengeMAC2.GameStrategy (ZMod p) (ZMod p) q (q+1),
      ∀ c : Fin (2*q) → ZMod p, ChallengeMAC2.rho p q ≤
        ChallengeMAC2.perKeyWin _ _ S (ChallengeMAC2.polynomialKey p q c) := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨n,s,v,hv⟩ := MAC.Signing.theorem_s_linked p q hsize
  refine ⟨witnessGameFor s v,?_⟩
  intro c
  rw [witnessGameFor_perKey,←coefficient_value p q c]
  exact hv (BlockCounting.coefficientKey (ZMod p) (2*q) c)

end BridgeMAC2
end
