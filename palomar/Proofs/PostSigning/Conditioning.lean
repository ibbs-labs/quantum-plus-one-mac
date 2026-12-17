module

public import Bridges.PostSigning.Keys

@[expose] public section

open scoped BigOperators ComplexOrder
noncomputable section
attribute [local instance] Classical.propDecidable
namespace SolutionMAC2
open ChallengeMAC2
variable (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [AddCommGroup Y]

theorem lemma53_ii (p : KeyDistribution X Y) (k : ℕ) (hk : 1 ≤ k)
    (hp : KWise X Y k p.mass) (a : X) (y : Y) :
    (∀ g, 0 ≤ conditionalMass X Y p a y g) ∧
    (∑ g, conditionalMass X Y p a y g)=1 ∧
    KWise (Outside X a) Y (k-1) (conditionalMass X Y p a y) ∧
    ∀ h : (Outside X a → Y) → ℝ,
      (∑ F, p.mass F * (if F a=y then h (restrictOutside X Y a F) else 0)) =
        1/(Fintype.card Y:ℝ) * ∑ g, conditionalMass X Y p a y g * h g := by
  have hx : (inferInstance : DecidableEq X) = (fun a b => Classical.propDecidable (a=b)) := Subsingleton.elim _ _
  cases hx
  have hy : (inferInstance : DecidableEq Y) = (fun a b => Classical.propDecidable (a=b)) := Subsingleton.elim _ _
  cases hy
  rw [BridgeMAC2.conditional_eq p k hk hp a y]
  have h := MAC.Reduction.lemma53_ii p.mass (BridgeMAC2.probability p) k hk
    ((BridgeMAC2.moments_kwise k p.mass).mp hp) a y
  refine ⟨h.1.1,h.1.2,?_,?_⟩
  · exact (BridgeMAC2.moments_kwise (k-1) _).mpr h.2.1
  · intro f
    simpa only [ChallengeMAC2.restrictOutside, MAC.outside, mul_ite, mul_zero] using! h.2.2 f

end SolutionMAC2
end
