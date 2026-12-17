module

public import Proofs.PostSigning.Conditioning

@[expose] public section

open scoped BigOperators ComplexOrder
noncomputable section
attribute [local instance] Classical.propDecidable
namespace BridgeMAC2
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [AddCommGroup Y]
theorem uniform_kwise (k : ℕ) : ChallengeMAC2.KWise X Y k (ChallengeMAC2.uniformLaw X Y).mass := by
  apply (moments_kwise k _).mpr
  have he : (ChallengeMAC2.uniformLaw X Y).mass = MAC.Moments.uniformWeight (A:=X → Y) := by
    funext F
    exact (one_div _).symm
  rw [he]
  intro S _ z
  exact MAC.Moments.uniform_marginal S z

theorem uniform_event (a : X) (y : Y) :
    ChallengeMAC2.eventMass X Y (ChallengeMAC2.uniformLaw X Y) a y = 1/(Fintype.card Y:ℝ) := by
  exact MAC.event_mass_uniform _ 1 ((moments_kwise 1 _).mp (uniform_kwise 1)) (by omega) a y
end BridgeMAC2

namespace SolutionMAC2
open ChallengeMAC2
attribute [-instance] ZMod.instField in
theorem sanity_conditioning_binary :
    eventMass (Fin 1) (ZMod 2) (uniformLaw _ _) 0 0=1/2 ∧
      (∑ g, conditionalMass (Fin 1) (ZMod 2) (uniformLaw _ _) 0 0 g)=1 := by
  constructor
  · simpa using BridgeMAC2.uniform_event (X:=Fin 1) (Y:=ZMod 2) 0 0
  · exact (lemma53_ii _ _ (uniformLaw _ _) 1 (by omega) (BridgeMAC2.uniform_kwise 1) 0 0).2.1

attribute [-instance] ZMod.instField in
theorem sanity_conditioning_ternary :
    eventMass (Fin 1) (ZMod 3) (uniformLaw _ _) 0 0=1/3 ∧
      (∑ g, conditionalMass (Fin 1) (ZMod 3) (uniformLaw _ _) 0 0 g)=1 := by
  constructor
  · simpa using BridgeMAC2.uniform_event (X:=Fin 1) (Y:=ZMod 3) 0 0
  · exact (lemma53_ii _ _ (uniformLaw _ _) 1 (by omega) (BridgeMAC2.uniform_kwise 1) 0 0).2.1

theorem sanity_kzero_counterexample :
    let p := pointLaw (Fin 1) (ZMod 2) (fun _ => 0)
    KWise (Fin 1) (ZMod 2) 0 p.mass ∧ eventMass _ _ p 0 0=1 ∧
      eventMass _ _ p 0 0 ≠ 1/(Fintype.card (ZMod 2):ℝ) := by
  dsimp only
  have he : eventMass (Fin 1) (ZMod 2) (pointLaw _ _ (fun _ => 0)) 0 0=1 := by
    simpa only [eventMass,pointLaw, MAC.eventMass,MAC.Boundary.keyLaw] using! MAC.Boundary.accepted_event_mass
  refine ⟨?_,he,?_⟩
  · exact (BridgeMAC2.moments_kwise 0 _).mpr
      (MAC.Boundary.probability_zero_wise _ (BridgeMAC2.probability _))
  · rw [he]
    norm_num
end SolutionMAC2
end
