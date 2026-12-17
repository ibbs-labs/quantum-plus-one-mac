module

public import Bridges.PostSigning.RejectPaths
public import Bridges.PostSigning.Avoiding

@[expose] public section

open scoped BigOperators ComplexOrder
noncomputable section
attribute [local instance] Classical.propDecidable
namespace BridgeMAC2
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [AddCommGroup Y]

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

theorem explained_representative (p : ChallengeMAC2.KeyDistribution X Y) (q d : ℕ)
    (hp : ChallengeMAC2.KWise X Y (2*q) p.mass) (Ψ Φ : ChallengeMAC2.Input X Y d)
    (hΦ : ∀i, (fun F => Φ F i) ∈ MAC.Fourier.Vq q)
    (he : ∀F, 0<p.mass F → Φ F=Ψ F) (a : X) (F : X → Y) (hF : 0<p.mass F) :
    ChallengeMAC2.explained X Y p q a Ψ F =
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
  have hv := ((weighted_eq_iff p (fun G => ChallengeMAC2.explained X Y p q a Ψ G i)
    (MAC.Coefficients.project q p.mass (MAC.Coefficients.containingSet q a) (fun G => Φ G i))).mp hm) F hF
  simpa only [MAC.Coefficients.part] using hv

theorem representative_energy {d D : ℕ} (h : d ≤ D) (p : ChallengeMAC2.KeyDistribution X Y)
    (Ψ Φ : ChallengeMAC2.Input X Y d) (he : ∀F, 0<p.mass F → Φ F=Ψ F) :
    MAC.Coefficients.jointEnergy p.mass (fun F => embed h (Φ F)) = ChallengeMAC2.inputNormSq X Y p Ψ := by
  have hx : (inferInstance : DecidableEq X) = (fun a b => Classical.propDecidable (a=b)) := Subsingleton.elim _ _
  cases hx
  have hy : (inferInstance : DecidableEq Y) = (fun a b => Classical.propDecidable (a=b)) := Subsingleton.elim _ _
  cases hy
  rw [MAC.Coefficients.jointEnergy_eq]
  unfold ChallengeMAC2.inputNormSq
  apply Finset.sum_congr rfl
  intro F _
  rw [energy_embed]
  by_cases hF : 0<p.mass F
  · rw [he F hF]
    rfl
  · have hz : p.mass F=0 := le_antisymm (le_of_not_gt hF) (p.nonneg F)
    simp only [hz,zero_mul]

theorem list_sum_scale {α : Type} (l : List α) (c : ℝ) (f : α → ℝ) :
    (l.map (fun a => c*f a)).sum = c*(l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons,List.sum_cons,ih,mul_add]

theorem explainedMass_perKey {d N : ℕ} (p : ChallengeMAC2.KeyDistribution X Y) (q : ℕ)
    (T : ChallengeMAC2.VerifyTree X Y d N) (Ψ : ChallengeMAC2.Input X Y d) :
    ChallengeMAC2.explainedMass X Y q p T Ψ =
      ∑F, p.mass F * eventPrefix T (N-q) F (fun a => ChallengeMAC2.explained X Y p q a Ψ F) := by
  unfold ChallengeMAC2.explainedMass eventPrefix eventAt
  simp_rw [MAC.RejectTree.list_sum_fintype]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro F _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  exact list_sum_scale _ _ _

end BridgeMAC2
end
