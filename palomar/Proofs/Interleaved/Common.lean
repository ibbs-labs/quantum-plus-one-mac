module

public import Proofs.Collections.InterleavedBounds
public import Bridges.Interleaved.Memory
public import Bridges.Interleaved.Projection

@[expose] public section

open scoped BigOperators ComplexOrder
open Matrix
noncomputable section
attribute [local instance] Classical.propDecidable
namespace BridgeMAC3
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [AddCommGroup Y]
theorem uniform_kwise (k : ℕ) : ChallengeMAC3.KWise X Y k (ChallengeMAC3.uniformLaw X Y).mass := by
  apply (moments_kwise k _).mpr
  have he : (ChallengeMAC3.uniformLaw X Y).mass = MAC.Moments.uniformWeight (A:=X → Y) := by
    funext F
    exact (one_div _).symm
  rw [he]
  intro S _ z
  exact MAC.Moments.uniform_marginal S z

theorem embed_vq {d D : ℕ} (h : d ≤ D) (q : ℕ) (Φ : (X → Y) → Fin d → ℂ)
    (hΦ : ∀ i, (fun F => Φ F i) ∈ MAC.Fourier.Vq q) (j : Fin D) :
    (fun F => embed h (Φ F) j) ∈ MAC.Fourier.Vq q := by
  by_cases hj : j.val < d
  · simpa only [embed,LinearMap.coe_mk,AddHom.coe_mk,dif_pos hj] using hΦ ⟨j.val,hj⟩
  · simpa only [embed,LinearMap.coe_mk,AddHom.coe_mk,dif_neg hj] using! (MAC.Fourier.Vq (X:=X) (Y:=Y) q).zero_mem

theorem K_eq (q : ℕ) : MAC.Bounds.K q = ChallengeMAC3.K q := by
  induction q with
  | zero => rfl
  | succ q ih => simp only [MAC.Bounds.K,ChallengeMAC3.K,ih]

theorem Kstar_eq (q : ℕ) : MAC.Bounds.Kstar q = ChallengeMAC3.Kstar q := by
  induction q with
  | zero => rfl
  | succ q ih => simp only [MAC.Bounds.Kstar,ChallengeMAC3.Kstar,ih]
theorem psd_columns {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : ρ.PosSemidef) :
    ∑j, ChallengeMAC3.pureDensity (fun i => MacProofs.psdSqrt hρ i j) = ρ := by
  have hm : MacProofs.psdSqrt hρ * (MacProofs.psdSqrt hρ).conjTranspose = ρ := by
    rw [(MacProofs.psdSqrt_posSemidef hρ).isHermitian,MacProofs.psdSqrt_mul_self hρ]
  ext i j
  simpa only [Matrix.sum_apply,ChallengeMAC3.pureDensity,Matrix.mul_apply,Matrix.conjTranspose_apply] using
    congrArg (fun A => A i j) hm

theorem weighted_explained (p : ChallengeMAC3.KeyDistribution X Y) (q d : ℕ) (a : X)
    (Ψ : ChallengeMAC3.Input X Y d) (i : Fin d) :
    weightedMap p (fun F => ChallengeMAC3.explained X Y p q a Ψ F i) =
      ChallengeMAC3.explainedProjector X Y p q a (weightedMap p (fun F => Ψ F i)) := by
  ext F
  have hs : (Real.sqrt (p.mass F.val):ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr F.property)
  change (Real.sqrt (p.mass F.val):ℂ) *
    (if h : 0 < p.mass F.val then _ / (Real.sqrt (p.mass F.val):ℂ) else 0) = _
  rw [dif_pos F.property]
  exact mul_div_cancel₀ _ hs

theorem project_zero (q : ℕ) (p : (X → Y) → ℝ) (S : Finset (MAC.Coefficients.Index X Y q)) :
    MAC.Coefficients.project q p S (fun _ => 0) = fun _ => 0 := by
  funext F
  simp [MAC.Coefficients.project,MAC.Coefficients.expand,MAC.Coefficients.mask,
    MAC.Coefficients.coefficients,MAC.Fourier.expectation]

theorem part_embed {d D : ℕ} (h : d ≤ D) (q : ℕ) (p : (X → Y) → ℝ)
    (S : Finset (MAC.Coefficients.Index X Y q)) (Φ : (X → Y) → Fin d → ℂ) :
    MAC.Coefficients.part q p S (fun F => embed h (Φ F)) =
      fun F => embed h (MAC.Coefficients.part q p S Φ F) := by
  funext F j
  by_cases hj : j.val < d
  · simp only [MAC.Coefficients.part,embed,LinearMap.coe_mk,AddHom.coe_mk,dif_pos hj]
  · simp only [MAC.Coefficients.part,embed,LinearMap.coe_mk,AddHom.coe_mk,dif_neg hj,project_zero]

theorem explained_representative (p : ChallengeMAC3.KeyDistribution X Y) (q d : ℕ)
    (hp : ChallengeMAC3.KWise X Y (2*q) p.mass) (Ψ Φ : ChallengeMAC3.Input X Y d)
    (hΦ : ∀i, (fun F => Φ F i) ∈ MAC.Fourier.Vq q)
    (he : ∀F, 0<p.mass F → Φ F=Ψ F) (a : X) (F : X → Y) (hF : 0<p.mass F) :
    ChallengeMAC3.explained X Y p q a Ψ F =
      MAC.Coefficients.part q p.mass (MAC.Coefficients.containingSet q a) Φ F := by
  have hx : (inferInstance : DecidableEq X) = (fun a b => Classical.propDecidable (a=b)) := Subsingleton.elim _ _
  cases hx
  have hy : (inferInstance : DecidableEq Y) = (fun a b => Classical.propDecidable (a=b)) := Subsingleton.elim _ _
  cases hy
  funext i
  have hr : weightedMap p (fun G => Ψ G i) = weightedMap p (fun G => Φ G i) := by
    apply (weighted_eq_iff p (fun G => Ψ G i) (fun G => Φ G i)).mpr
    intro G hG
    exact congrFun (he G hG).symm i
  have hm := weighted_explained p q d a Ψ i
  rw [hr,projector_is_mask q p hp a _ (hΦ i)] at hm
  have hv := ((weighted_eq_iff p (fun G => ChallengeMAC3.explained X Y p q a Ψ G i)
    (MAC.Coefficients.project q p.mass (MAC.Coefficients.containingSet q a) (fun G => Φ G i))).mp hm) F hF
  simpa only [MAC.Coefficients.part] using hv

theorem representative_energy {d D : ℕ} (h : d ≤ D) (p : ChallengeMAC3.KeyDistribution X Y)
    (Ψ Φ : ChallengeMAC3.Input X Y d) (he : ∀F, 0<p.mass F → Φ F=Ψ F) :
    MAC.Coefficients.jointEnergy p.mass (fun F => embed h (Φ F)) = ChallengeMAC3.inputNormSq X Y p Ψ := by
  have hx : (inferInstance : DecidableEq X) = (fun a b => Classical.propDecidable (a=b)) := Subsingleton.elim _ _
  cases hx
  have hy : (inferInstance : DecidableEq Y) = (fun a b => Classical.propDecidable (a=b)) := Subsingleton.elim _ _
  cases hy
  rw [MAC.Coefficients.jointEnergy_eq]
  unfold ChallengeMAC3.inputNormSq
  apply Finset.sum_congr rfl
  intro F _
  rw [energy_embed]
  by_cases hF : 0<p.mass F
  · rw [he F hF]
    rfl
  · have hz : p.mass F=0 := le_antisymm (le_of_not_gt hF) (p.nonneg F)
    simp only [hz,zero_mul]

open ChallengeMAC3
theorem constant_lowInput (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [AddCommGroup Y] (p : KeyDistribution X Y) (q d : ℕ) :
    lowInput X Y p q d (fun _ _ => 1) := by
  intro i
  apply Submodule.subset_span
  refine ⟨fun _ => 1,?_,?_⟩
  · simp [characterWeight]
  · apply congrArg (weighted X Y p)
    funext F
    simp [characterValue]

theorem constant_norm_one (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [AddCommGroup Y] (p : KeyDistribution X Y) : inputNormSq X Y p (fun _ (_ : Fin 1) => 1) = 1 := by
  simpa only [inputNormSq,normSq,Complex.normSq_one,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,Nat.cast_one,one_smul,mul_one] using p.total

end BridgeMAC3
