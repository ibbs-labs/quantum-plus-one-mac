module

public import Bridges.PostSigning.Avoiding

@[expose] public section

open scoped BigOperators ComplexOrder
noncomputable section
attribute [local instance] Classical.propDecidable
namespace SolutionMAC2
variable (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [AddCommGroup Y]
open ChallengeMAC2

theorem lemma52 (p : KeyDistribution X Y) (q d : ℕ) (hp : KWise X Y (2*q+1) p.mass)
    (Ψ : Input X Y d) (hΨ : lowInput X Y p q d Ψ) (a : X) (y : Y)
    (M : Matrix (Fin d) (Fin d) ℂ) (hM : M.PosSemidef) :
    (∑ F, p.mass F * (if F a=y then quad M (unexplained X Y p q a Ψ F) else 0)) =
      1/(Fintype.card Y:ℝ) * ∑ F, p.mass F * quad M (unexplained X Y p q a Ψ F) := by
  have hx : (inferInstance : DecidableEq X) = (fun a b => Classical.propDecidable (a=b)) := Subsingleton.elim _ _
  cases hx
  have hy : (inferInstance : DecidableEq Y) = (fun a b => Classical.propDecidable (a=b)) := Subsingleton.elim _ _
  cases hy
  have hp' : KWise X Y (2*q) p.mass := fun S hS z => hp S (by omega) z
  obtain ⟨Φ,hΦ,he⟩ := BridgeMAC2.unexplained_representative p q d hp' a Ψ hΨ
  have h := MAC.lemma52 q p.mass (BridgeMAC2.probability p)
    ((BridgeMAC2.moments_kwise (2*q+1) p.mass).mp hp) a y M Φ hΦ
  have hr : (∑ F, p.mass F * (if F a=y then quad M (Φ F) else 0)) =
      1/(Fintype.card Y:ℝ) * ∑ F, p.mass F * quad M (Φ F) := by
    simpa [MAC.Moments.finiteExpectation, Complex.real_smul, BridgeMAC2.quad_real,
      apply_ite, map_sum] using congrArg Complex.re h
  have hs (F : X → Y) : p.mass F * quad M (Φ F) = p.mass F * quad M (unexplained X Y p q a Ψ F) := by
    by_cases hF : 0 < p.mass F
    · rw [he F hF]
    · have hz : p.mass F=0 := le_antisymm (le_of_not_gt hF) (p.nonneg F)
      simp [hz]
  calc
    _ = ∑ F, p.mass F * (if F a=y then quad M (Φ F) else 0) := by
      apply Finset.sum_congr rfl
      intro F _
      split_ifs <;> simp only [hs]
    _ = _ := hr
    _ = _ := by simp only [hs]

end SolutionMAC2
end
