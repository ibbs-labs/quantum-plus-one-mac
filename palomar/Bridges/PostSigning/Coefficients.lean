module

public import Bridges.PostSigning.Contraction
public import Bridges.PostSigning.Projection

@[expose] public section

open scoped BigOperators ComplexOrder
noncomputable section
attribute [local instance] Classical.propDecidable
namespace BridgeMAC2
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [AddCommGroup Y]

def pack (q d : ℕ) (c : Fin d → MAC.Fourier.LowCharacter X Y q → ℂ) : ChallengeMAC2.Coefficients X Y d :=
  ∑ ψ, Finsupp.single ψ.val (fun i => c i ψ)

theorem pack_degree (q d : ℕ) (c : Fin d → MAC.Fourier.LowCharacter X Y q → ℂ) :
    ChallengeMAC2.coefficientDegree X Y (pack q d c) q := by
  intro χ hχ
  by_contra hn
  have hz : pack q d c χ = 0 := by
    simp only [pack,Finsupp.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro ψ _
    apply Finsupp.single_eq_of_ne
    intro he
    subst χ
    exact hn ψ.property
  exact Finsupp.mem_support_iff.mp hχ hz

theorem pack_eval (q d : ℕ) (c : Fin d → MAC.Fourier.LowCharacter X Y q → ℂ) (F : X → Y) (i : Fin d) :
    ChallengeMAC2.polynomialInput X Y (pack q d c) F i = ∑ ψ, c i ψ * MAC.Fourier.eval ψ.val F := by
  rw [←polynomialLinear_apply d (pack q d c)]
  rw [pack,map_sum]
  simp only [Finset.sum_apply,polynomialLinear_single,evalTerm,LinearMap.coe_mk,AddHom.coe_mk]
  apply Finset.sum_congr rfl
  intro ψ _
  exact mul_comm _ _

theorem polynomial_vq (q d : ℕ) (c : ChallengeMAC2.Coefficients X Y d)
    (hc : ChallengeMAC2.coefficientDegree X Y c q) (i : Fin d) :
    (fun F => ChallengeMAC2.polynomialInput X Y c F i) ∈ MAC.Fourier.Vq q := by
  have he : (fun F => ChallengeMAC2.polynomialInput X Y c F i) =
      ∑ χ ∈ c.support, (c χ i) • MAC.Fourier.eval χ := by
    funext F
    simp only [ChallengeMAC2.polynomialInput,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,value_eq,mul_comm]
  rw [he]
  apply Submodule.sum_mem
  intro χ hχ
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨χ,hc χ hχ,rfl⟩)

end BridgeMAC2

namespace SolutionMAC2
open ChallengeMAC2
theorem sanity_weighted_span (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [AddCommGroup Y] (p : KeyDistribution X Y) (q d : ℕ) (Ψ : Input X Y d) :
    lowInput X Y p q d Ψ ↔ ∃ c : Coefficients X Y d, coefficientDegree X Y c q ∧
      ∀ F, 0 < p.mass F → Ψ F = polynomialInput X Y c F := by
  have hx : (inferInstance : DecidableEq X) = (fun a b => Classical.propDecidable (a=b)) := Subsingleton.elim _ _
  cases hx
  have hy : (inferInstance : DecidableEq Y) = (fun a b => Classical.propDecidable (a=b)) := Subsingleton.elim _ _
  cases hy
  constructor
  · intro hΨ
    obtain ⟨f,hf,he⟩ := BridgeMAC2.raw_representative p q d Ψ hΨ
    have hex := fun i => MAC.Fourier.span_representation q (fun F => f F i) (hf i)
    choose c hc using hex
    refine ⟨BridgeMAC2.pack q d c,BridgeMAC2.pack_degree q d c,?_⟩
    intro F hF
    rw [←he F hF]
    funext i
    rw [BridgeMAC2.pack_eval]
    exact congrFun (hc i) F
  · rintro ⟨c,hc,he⟩ i
    rw [BridgeMAC2.lowDegree_map]
    refine Submodule.mem_map.mpr ⟨fun F => polynomialInput X Y c F i,BridgeMAC2.polynomial_vq q d c hc i,?_⟩
    apply (BridgeMAC2.weighted_eq_iff p (fun F => polynomialInput X Y c F i) (fun F => Ψ F i)).mpr
    intro F hF
    exact (congrFun (he F hF) i).symm
end SolutionMAC2
end
