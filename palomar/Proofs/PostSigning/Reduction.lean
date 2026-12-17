module

public import Bridges.PostSigning.Contraction

@[expose] public section

open scoped BigOperators ComplexOrder
noncomputable section
attribute [local instance] Classical.propDecidable
namespace SolutionMAC2
open ChallengeMAC2
variable (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [AddCommGroup Y]

theorem lemma53_i (q d : ℕ) (c : Coefficients X Y d) (hc : coefficientDegree X Y c q) (a : X) (y : Y) :
    ∃ g : Coefficients (Outside X a) Y d,
      coefficientDegree (Outside X a) Y g (q-1) ∧ (q=0 → g=0) ∧
      ∀ F : X → Y, F a=y →
        explainedPolynomial X Y c a F = polynomialInput (Outside X a) Y g (restrictOutside X Y a F) := by
  refine ⟨BridgeMAC2.contract d a y c,BridgeMAC2.contract_degree q d a y c hc,?_,?_⟩
  · intro hq
    subst q
    exact BridgeMAC2.contract_zero_degree d a y c hc
  · exact BridgeMAC2.contract_evaluation d a y c

end SolutionMAC2
end
