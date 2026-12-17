module

public import Bridges.PostSigning.ExplainedInput

@[expose] public section

open scoped BigOperators ComplexOrder
noncomputable section
attribute [local instance] Classical.propDecidable
namespace SolutionMAC2
open ChallengeMAC2
variable (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [AddCommGroup Y]

theorem lemma54 (p : KeyDistribution X Y) (q d N : ℕ) (hp : KWise X Y (2*q) p.mass)
    (Ψ : Input X Y d) (hΨ : lowInput X Y p q d Ψ) (T : VerifyTree X Y d N)
    (hT : RejectDistinct T ∅) :
    explainedMass X Y q p T Ψ ≤ (q:ℝ)*inputNormSq X Y p Ψ := by
  have hx : (inferInstance : DecidableEq X) = (fun a b => Classical.propDecidable (a=b)) := Subsingleton.elim _ _
  cases hx
  have hy : (inferInstance : DecidableEq Y) = (fun a b => Classical.propDecidable (a=b)) := Subsingleton.elim _ _
  cases hy
  obtain ⟨f,hf,he⟩ := BridgeMAC2.raw_representative p q d Ψ hΨ
  let D := BridgeMAC2.treeWidth T
  let h : d ≤ D := BridgeMAC2.root_le_width T
  let t := BridgeMAC2.translate T (le_refl D)
  let Φ := fun F => BridgeMAC2.embed h (f F)
  have ht : ∀ps, MAC.RejectPath t ps → ps.Nodup := by
    intro ps hps
    exact (BridgeMAC2.translate_rejectPaths T (le_refl D) ∅ hT ps hps).1
  have hb := MAC.RejectTree.explained_bound t ht q p.mass (BridgeMAC2.fourier_probability p)
    ((BridgeMAC2.fourier_kwise (2*q) p.mass).mp hp) Φ (BridgeMAC2.embed_vq h q f hf)
  calc
    _ ≤ MAC.RejectTree.explainedMass t q p.mass Φ := by
      rw [BridgeMAC2.explainedMass_perKey]
      unfold MAC.RejectTree.explainedMass
      apply Finset.sum_le_sum
      intro F _
      by_cases hF : 0<p.mass F
      · have hu : (fun a => MAC.Coefficients.part q p.mass (MAC.Coefficients.containingSet q a) Φ F) =
            (fun a => BridgeMAC2.embed h (explained X Y p q a Ψ F)) := by
          funext a
          dsimp only [Φ]
          rw [BridgeMAC2.part_embed]
          rw [BridgeMAC2.explained_representative p q d hp Ψ f hf he a F hF]
        have hm : BridgeMAC2.eventPrefix T (N-q) F (fun a => explained X Y p q a Ψ F) =
            MAC.RejectTree.prefixMass (MAC.RejectTree.truncate t (N-q)) F
              (fun a => MAC.Coefficients.part q p.mass (MAC.Coefficients.containingSet q a) Φ F) := by
          rw [hu]
          exact (BridgeMAC2.prefixMass_translate T (le_refl D) (N-q) F _).symm
        rw [hm]
        exact mul_le_mul_of_nonneg_left (MAC.RejectTree.truncated_mass_le t (N-q) F _) (p.nonneg F)
      · have hz : p.mass F=0 := le_antisymm (le_of_not_gt hF) (p.nonneg F)
        simp only [hz,zero_mul,le_refl]
    _ ≤ (q:ℝ)*MAC.Coefficients.jointEnergy p.mass Φ := hb
    _ = _ := by rw [BridgeMAC2.representative_energy h p Ψ f he]

end SolutionMAC2
end
