module

public import Definitions.MAC3
public import Proofs.Collections.Conditioning

@[expose] public section

open scoped BigOperators ComplexOrder
noncomputable section
attribute [local instance] Classical.propDecidable
namespace BridgeMAC3
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [AddCommGroup Y]

theorem moments_kwise (k : ℕ) (p : (X → Y) → ℝ) :
    ChallengeMAC3.KWise X Y k p ↔ MAC.Moments.KWiseUniform k p := by
  simp only [ChallengeMAC3.KWise, MAC.Moments.KWiseUniform, MAC.Moments.marginal,
    MAC.Moments.restrictAssignment, funext_iff, one_div_pow]

theorem fourier_kwise (k : ℕ) (p : (X → Y) → ℝ) :
    ChallengeMAC3.KWise X Y k p ↔ MAC.Fourier.KWise k p := by
  have hx : (inferInstance : DecidableEq X) = (fun a b => Classical.propDecidable (a=b)) := Subsingleton.elim _ _
  cases hx
  have hy : (inferInstance : DecidableEq Y) = (fun a b => Classical.propDecidable (a=b)) := Subsingleton.elim _ _
  cases hy
  simp only [ChallengeMAC3.KWise, MAC.Fourier.KWise, MAC.Fourier.marginal,
    MAC.Fourier.restrict, funext_iff, one_div_pow]

theorem probability (p : ChallengeMAC3.KeyDistribution X Y) :
    MAC.Moments.probabilityWeight p.mass := ⟨p.nonneg,p.total⟩
theorem fourier_probability (p : ChallengeMAC3.KeyDistribution X Y) :
    MAC.Fourier.probability p.mass := ⟨p.nonneg,p.total⟩

theorem conditional_eq (p : ChallengeMAC3.KeyDistribution X Y) (k : ℕ) (hk : 1 ≤ k)
    (hp : ChallengeMAC3.KWise X Y k p.mass) (a : X) (y : Y) :
    ChallengeMAC3.conditionalMass X Y p a y = MAC.conditioned p.mass a y := by
  have he := MAC.event_mass_uniform p.mass k ((moments_kwise k p.mass).mp hp) hk a y
  funext g
  change (∑ F, if F a=y ∧ MAC.outside a F=g then p.mass F else 0) / MAC.eventMass p.mass a y = _
  rw [he]
  simp only [MAC.conditioned, div_eq_mul_inv, one_mul, mul_one, inv_inv, mul_comm]

end BridgeMAC3
end
