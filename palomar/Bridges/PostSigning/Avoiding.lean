module

public import Bridges.PostSigning.Projection

@[expose] public section

open scoped BigOperators ComplexOrder
noncomputable section
attribute [local instance] Classical.propDecidable
namespace BridgeMAC2
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [AddCommGroup Y]

theorem weighted_explained (p : ChallengeMAC2.KeyDistribution X Y) (q d : ℕ) (a : X)
    (Ψ : ChallengeMAC2.Input X Y d) (i : Fin d) :
    weightedMap p (fun F => ChallengeMAC2.explained X Y p q a Ψ F i) =
      ChallengeMAC2.explainedProjector X Y p q a (weightedMap p (fun F => Ψ F i)) := by
  ext F
  have hs : (Real.sqrt (p.mass F.val):ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr F.property)
  change (Real.sqrt (p.mass F.val):ℂ) *
    (if h : 0 < p.mass F.val then _ / (Real.sqrt (p.mass F.val):ℂ) else 0) = _
  rw [dif_pos F.property]
  exact mul_div_cancel₀ _ hs

theorem unexplained_representative (p : ChallengeMAC2.KeyDistribution X Y) (q d : ℕ)
    (hp : ChallengeMAC2.KWise X Y (2*q) p.mass) (a : X)
    (Ψ : ChallengeMAC2.Input X Y d) (hΨ : ChallengeMAC2.lowInput X Y p q d Ψ) :
    ∃ Φ : (X → Y) → Fin d → ℂ,
      (∀ i, (fun F => Φ F i) ∈ MAC.avoiding q a) ∧
      ∀ F, 0 < p.mass F → Φ F = ChallengeMAC2.unexplained X Y p q a Ψ F := by
  have hx : (inferInstance : DecidableEq X) = (fun a b => Classical.propDecidable (a=b)) := Subsingleton.elim _ _
  cases hx
  have hy : (inferInstance : DecidableEq Y) = (fun a b => Classical.propDecidable (a=b)) := Subsingleton.elim _ _
  cases hy
  obtain ⟨f,hf,he⟩ := raw_representative p q d Ψ hΨ
  let u := fun i => MAC.Coefficients.project q p.mass (MAC.Coefficients.containingSet q a) (fun F => f F i)
  let v := fun i => MAC.Coefficients.project q p.mass (MAC.Coefficients.containingSet q a)ᶜ (fun F => f F i)
  have hwe (i : Fin d) : weightedMap p (fun F => f F i) = weightedMap p (fun F => Ψ F i) := by
    apply (weighted_eq_iff p (fun F => f F i) (fun F => Ψ F i)).mpr
    intro F hF
    exact congrFun (he F hF) i
  have hv (i : Fin d) : weightedMap p (v i) =
      weightedMap p (fun F => ChallengeMAC2.unexplained X Y p q a Ψ F i) := by
    have hs := MAC.Coefficients.project_split q p.mass (fourier_probability p)
      ((fourier_kwise (2*q) p.mass).mp hp) (MAC.Coefficients.containingSet q a) (fun F => f F i) (hf i)
    have hpj := projector_is_mask q p hp a (fun F => f F i) (hf i)
    change _ = weightedMap p ((fun F => Ψ F i) - (fun F => ChallengeMAC2.explained X Y p q a Ψ F i))
    rw [map_sub,weighted_explained,← hwe i,hpj,← map_sub]
    apply congrArg (weightedMap p)
    change v i = (fun F => f F i) - u i
    change u i + v i = (fun F => f F i) at hs
    rw [←hs]
    abel
  refine ⟨fun F i => v i F,fun i => MAC.Coefficients.project_avoiding_mem q p.mass a _,?_⟩
  intro F hF
  funext i
  exact (weighted_eq_iff p (v i) (fun F => ChallengeMAC2.unexplained X Y p q a Ψ F i)).mp (hv i) F hF

theorem quad_real {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (v : ChallengeMAC2.Memory d) :
    ChallengeMAC2.quad M v = (MAC.quadratic M v).re := by
  simp only [ChallengeMAC2.quad,MAC.quadratic,Finset.mul_sum,mul_assoc]

end BridgeMAC2
end
