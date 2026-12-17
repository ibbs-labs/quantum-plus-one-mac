module

public import Bridges.PostSigning.Verification
public import Bridges.PostSigning.Spans

@[expose] public section

open scoped BigOperators ComplexOrder
noncomputable section
attribute [local instance] Classical.propDecidable
namespace BridgeMAC2
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [AddCommGroup Y]

theorem embed_vq {d D : ℕ} (h : d ≤ D) (q : ℕ) (Φ : (X → Y) → Fin d → ℂ)
    (hΦ : ∀ i, (fun F => Φ F i) ∈ MAC.Fourier.Vq q) (j : Fin D) :
    (fun F => embed h (Φ F) j) ∈ MAC.Fourier.Vq q := by
  by_cases hj : j.val < d
  · simpa only [embed,LinearMap.coe_mk,AddHom.coe_mk,dif_pos hj] using hΦ ⟨j.val,hj⟩
  · simpa only [embed,LinearMap.coe_mk,AddHom.coe_mk,dif_neg hj] using! (MAC.Fourier.Vq (X:=X) (Y:=Y) q).zero_mem

theorem model_of_lowInput (p : ChallengeMAC2.KeyDistribution X Y) (q d N : ℕ)
    (Ψ : ChallengeMAC2.Input X Y d) (hΨ : ChallengeMAC2.lowInput X Y p q d Ψ)
    (T : ChallengeMAC2.VerifyTree X Y d N) :
    ∃ D, ∃ s : MAC.Tree X Y D, ∃ Φ : (X → Y) → Fin D → ℂ,
      MAC.budget s ≤ N ∧ (∀ i, (fun F => Φ F i) ∈ MAC.Fourier.Vq q) ∧
      (∑ F, p.mass F * MAC.run s F (Φ F) (MAC.wins q) ∅) = ChallengeMAC2.averageWinMass X Y q p T Ψ ∧
      MAC.Coefficients.jointEnergy p.mass Φ = ChallengeMAC2.inputNormSq X Y p Ψ := by
  have hx : (inferInstance : DecidableEq X) = (fun a b => Classical.propDecidable (a=b)) := Subsingleton.elim _ _
  cases hx
  have hy : (inferInstance : DecidableEq Y) = (fun a b => Classical.propDecidable (a=b)) := Subsingleton.elim _ _
  cases hy
  obtain ⟨f,hf,he⟩ := raw_representative p q d Ψ hΨ
  let D := treeWidth T
  let s := translate T (le_refl D)
  let h := root_le_width T
  refine ⟨D,s,fun F => embed h (f F),translate_budget T (le_refl D),embed_vq h q f hf,?_,?_⟩
  · apply Finset.sum_congr rfl
    intro F _
    by_cases hF : 0 < p.mass F
    · dsimp only [s]
      rw [translate_run,he F hF]
    · have hz : p.mass F=0 := le_antisymm (le_of_not_gt hF) (p.nonneg F)
      simp only [hz,zero_mul]
  · rw [MAC.Coefficients.jointEnergy_eq]
    unfold ChallengeMAC2.inputNormSq
    apply Finset.sum_congr rfl
    intro F _
    rw [energy_embed]
    by_cases hF : 0 < p.mass F
    · rw [he F hF]
      rfl
    · have hz : p.mass F=0 := le_antisymm (le_of_not_gt hF) (p.nonneg F)
      simp only [hz,zero_mul]

theorem K_eq (q : ℕ) : MAC.Bounds.K q = ChallengeMAC2.K q := by
  induction q with
  | zero => rfl
  | succ q ih => simp only [MAC.Bounds.K,ChallengeMAC2.K,ih]

theorem Kstar_eq (q : ℕ) : MAC.Bounds.Kstar q = ChallengeMAC2.Kstar q := by
  induction q with
  | zero => rfl
  | succ q ih => simp only [MAC.Bounds.Kstar,ChallengeMAC2.Kstar,ih]
end BridgeMAC2

namespace SolutionMAC2
open ChallengeMAC2
variable (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [AddCommGroup Y]

theorem theoremLstar_K (p : KeyDistribution X Y) (q d N : ℕ)
    (hp : KWise X Y (2*q+1) p.mass) (Ψ : Input X Y d) (hΨ : lowInput X Y p q d Ψ)
    (T : VerifyTree X Y d N) :
    averageWinMass X Y q p T Ψ ≤ K q * (N-q:ℕ)/(Fintype.card Y:ℝ) * inputNormSq X Y p Ψ := by
  have hx : (inferInstance : DecidableEq X) = (fun a b => Classical.propDecidable (a=b)) := Subsingleton.elim _ _
  cases hx
  have hy : (inferInstance : DecidableEq Y) = (fun a b => Classical.propDecidable (a=b)) := Subsingleton.elim _ _
  cases hy
  obtain ⟨D,s,Φ,hs,hΦ,he,hn⟩ := BridgeMAC2.model_of_lowInput p q d N Ψ hΨ T
  have hb := MAC.Bounds.theorem51_K q X Y D N s hs p.mass (BridgeMAC2.fourier_probability p)
    ((BridgeMAC2.fourier_kwise (2*q+1) p.mass).mp hp) Φ hΦ
  simpa only [he,hn,BridgeMAC2.K_eq] using hb

theorem theoremLstar_Kstar (p : KeyDistribution X Y) (q d N : ℕ)
    (hp : KWise X Y (2*q+1) p.mass) (Ψ : Input X Y d) (hΨ : lowInput X Y p q d Ψ)
    (T : VerifyTree X Y d N) :
    averageWinMass X Y q p T Ψ ≤ Kstar q * (N-q:ℕ)/(Fintype.card Y:ℝ) * inputNormSq X Y p Ψ := by
  have hx : (inferInstance : DecidableEq X) = (fun a b => Classical.propDecidable (a=b)) := Subsingleton.elim _ _
  cases hx
  have hy : (inferInstance : DecidableEq Y) = (fun a b => Classical.propDecidable (a=b)) := Subsingleton.elim _ _
  cases hy
  obtain ⟨D,s,Φ,hs,hΦ,he,hn⟩ := BridgeMAC2.model_of_lowInput p q d N Ψ hΨ T
  have hb := MAC.Bounds.theorem51_Kstar q X Y D N s hs p.mass (BridgeMAC2.fourier_probability p)
    ((BridgeMAC2.fourier_kwise (2*q+1) p.mass).mp hp) Φ hΦ
  simpa only [he,hn,BridgeMAC2.Kstar_eq] using hb
end SolutionMAC2
end
