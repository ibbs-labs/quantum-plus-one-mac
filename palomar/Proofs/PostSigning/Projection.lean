module

public import Bridges.PostSigning.Avoiding
public import Bridges.PostSigning.Coefficients

@[expose] public section

open scoped BigOperators ComplexOrder
noncomputable section
attribute [local instance] Classical.propDecidable
namespace BridgeMAC2
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [AddCommGroup Y]

theorem coefficient_split (q d : ℕ) (c : ChallengeMAC2.Coefficients X Y d)
    (hc : ChallengeMAC2.coefficientDegree X Y c q) (a : X) (i : Fin d) :
    ∃ v ∈ MAC.avoiding q a,
      (fun F => ChallengeMAC2.explainedPolynomial X Y c a F i) ∈ MAC.containing q a ∧
      (fun F => ChallengeMAC2.polynomialInput X Y c F i) =
        (fun F => ChallengeMAC2.explainedPolynomial X Y c a F i) + v := by
  let u : (X → Y) → ℂ := ∑ χ ∈ c.support, if χ a ≠ 1 then (c χ i) • MAC.Fourier.eval χ else 0
  let v : (X → Y) → ℂ := ∑ χ ∈ c.support, if χ a ≠ 1 then 0 else (c χ i) • MAC.Fourier.eval χ
  have hu : u ∈ MAC.containing q a := by
    apply Submodule.sum_mem
    intro χ hχ
    split_ifs with ha
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨χ,hc χ hχ,ha,rfl⟩)
    · exact Submodule.zero_mem _
  have hv : v ∈ MAC.avoiding q a := by
    apply Submodule.sum_mem
    intro χ hχ
    split_ifs with ha
    · exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨χ,hc χ hχ,not_not.mp ha,rfl⟩)
  have hue : u = fun F => ChallengeMAC2.explainedPolynomial X Y c a F i := by
    funext F
    simp only [u,ChallengeMAC2.explainedPolynomial,Finset.sum_apply,ite_apply,
      Pi.smul_apply,smul_eq_mul,Pi.zero_apply,value_eq,mul_comm]
  refine ⟨v,hv,hue ▸ hu,?_⟩
  rw [←hue]
  funext F
  simp only [u,v,Pi.add_apply,Finset.sum_apply,←Finset.sum_add_distrib,
    ChallengeMAC2.polynomialInput,ite_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,value_eq]
  apply Finset.sum_congr rfl
  intro χ hχ
  split_ifs <;> simp [mul_comm]
end BridgeMAC2

namespace SolutionMAC2
open ChallengeMAC2
theorem sanity_explained_polynomial (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [AddCommGroup Y] (p : KeyDistribution X Y) (q d : ℕ) (hp : KWise X Y (2*q) p.mass)
    (c : Coefficients X Y d) (hc : coefficientDegree X Y c q) (a : X) :
    ∀ F, 0 < p.mass F → explained X Y p q a (polynomialInput X Y c) F = explainedPolynomial X Y c a F := by
  intro F hF
  funext i
  obtain ⟨v,hv,hu,he⟩ := BridgeMAC2.coefficient_split q d c hc a i
  have h := BridgeMAC2.projection_of_split q p hp a _ _ v hu hv he
  rw [←BridgeMAC2.weighted_explained p q d a (polynomialInput X Y c) i] at h
  exact (BridgeMAC2.weighted_eq_iff p
    (fun G => explained X Y p q a (polynomialInput X Y c) G i)
    (fun G => explainedPolynomial X Y c a G i)).mp h F hF
end SolutionMAC2
end
