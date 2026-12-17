module

public import Bridges.Interleaved.Spans

@[expose] public section

open scoped BigOperators ComplexOrder
noncomputable section
set_option maxHeartbeats 800000
attribute [local instance] Classical.propDecidable
namespace BridgeMAC3
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [AddCommGroup Y]

theorem explainedSpace_map (p : ChallengeMAC3.KeyDistribution X Y) (q : ℕ) (a : X) :
    ChallengeMAC3.explainedSpace X Y p q a = (MAC.containing (Y:=Y) q a).map (weightedMap p) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨χ,hχ,ha,rfl⟩
    refine Submodule.mem_map.mpr ⟨MAC.Fourier.eval χ,?_,rfl⟩
    exact Submodule.subset_span ⟨χ,hχ,ha,rfl⟩
  · rw [MAC.containing,Submodule.map_le_iff_le_comap]
    apply Submodule.span_le.mpr
    rintro _ ⟨χ,hχ,ha,rfl⟩
    exact Submodule.subset_span ⟨χ,hχ,ha,rfl⟩

theorem weighted_inner (p : ChallengeMAC3.KeyDistribution X Y) (f g : (X → Y) → ℂ) :
    @inner ℂ _ _ (weightedMap p f) (weightedMap p g) =
      MAC.weightedPair (fun F => (p.mass F:ℂ)) f g := by
  calc
    @inner ℂ _ _ (weightedMap p f) (weightedMap p g) =
        ∑ F : ChallengeMAC3.KeySupport X Y p, (p.mass F.val:ℂ) * (star (f F.val) * g F.val) := by
      rw [PiLp.inner_apply]
      apply Finset.sum_congr rfl
      intro F hF
      change @inner ℂ _ _ ((Real.sqrt (p.mass F.val):ℂ)*f F.val)
        ((Real.sqrt (p.mass F.val):ℂ)*g F.val) = _
      rw [RCLike.inner_apply']
      change star ((Real.sqrt (p.mass F.val):ℂ)*f F.val) *
        ((Real.sqrt (p.mass F.val):ℂ)*g F.val) = _
      have hs : (Real.sqrt (p.mass F.val):ℂ)*(Real.sqrt (p.mass F.val):ℂ) = (p.mass F.val:ℂ) := by
        exact_mod_cast Real.mul_self_sqrt (p.nonneg F.val)
      have hc : star (Real.sqrt (p.mass F.val):ℂ) = (Real.sqrt (p.mass F.val):ℂ) := by simp
      rw [star_mul,hc]
      calc
        _ = ((Real.sqrt (p.mass F.val):ℂ)*(Real.sqrt (p.mass F.val):ℂ)) * (star (f F.val)*g F.val) := by ring
        _ = _ := by rw [hs]
    _ = MAC.weightedPair (fun F => (p.mass F:ℂ)) f g := by
      rw [← Finset.sum_subtype (F:=ChallengeMAC3.supportFintype X Y p)
        (Finset.univ.filter (fun F => 0 < p.mass F)) (by simp)
        (fun F => (p.mass F:ℂ) * (star (f F) * g F))]
      unfold MAC.weightedPair
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro F hF hn
      have hz : p.mass F=0 := by
        have hle : ¬ 0 < p.mass F := by simpa using hn
        exact le_antisymm (le_of_not_gt hle) (p.nonneg F)
      simp [hz]

theorem avoiding_containing_pair_zero (q : ℕ) (p : ChallengeMAC3.KeyDistribution X Y)
    (hp : ChallengeMAC3.KWise X Y (2*q) p.mass) (a : X) (f g : (X → Y) → ℂ)
    (hf : f ∈ MAC.avoiding q a) (hg : g ∈ MAC.containing q a) :
    MAC.weightedPair (fun F => (p.mass F:ℂ)) f g = 0 := by
  have hx : (inferInstance : DecidableEq X) = (fun a b => Classical.propDecidable (a=b)) := Subsingleton.elim _ _
  cases hx
  have hy : (inferInstance : DecidableEq Y) = (fun a b => Classical.propDecidable (a=b)) := Subsingleton.elim _ _
  cases hy
  apply MAC.weightedPair_span _ _ _ ?_ f g hf hg
  rintro _ ⟨ψ,hψ,ha,rfl⟩ _ ⟨χ,hχ,hca,rfl⟩
  have hne : ψ ≠ χ := by intro h; subst χ; exact hca ha
  have h := MAC.Fourier.character_orthonormality q p.mass (fourier_probability p)
    ((fourier_kwise (2*q) p.mass).mp hp) ψ χ hψ hχ
  simpa only [MAC.weightedPair,MAC.Fourier.expectation,Complex.real_smul,if_neg hne] using h

theorem projection_of_split (q : ℕ) (p : ChallengeMAC3.KeyDistribution X Y)
    (hp : ChallengeMAC3.KWise X Y (2*q) p.mass) (a : X) (f u v : (X → Y) → ℂ)
    (hu : u ∈ MAC.containing q a) (hv : v ∈ MAC.avoiding q a) (he : f=u+v) :
    ChallengeMAC3.explainedProjector X Y p q a (weightedMap p f) = weightedMap p u := by
  change ((ChallengeMAC3.explainedSpace X Y p q a).orthogonalProjectionOnto (weightedMap p f) :
    ChallengeMAC3.KeyHilbert X Y p) = weightedMap p u
  apply (ChallengeMAC3.explainedSpace X Y p q a).eq_starProjection_of_mem_of_inner_eq_zero
  · rw [explainedSpace_map]
    exact Submodule.mem_map.mpr ⟨u,hu,rfl⟩
  · intro w hw
    rw [explainedSpace_map] at hw
    obtain ⟨g,hg,rfl⟩ := Submodule.mem_map.mp hw
    rw [← map_sub]
    have he' : f-u=v := by rw [he]; abel
    rw [he',weighted_inner]
    exact avoiding_containing_pair_zero q p hp a v g hv hg

theorem projector_is_mask (q : ℕ) (p : ChallengeMAC3.KeyDistribution X Y)
    (hp : ChallengeMAC3.KWise X Y (2*q) p.mass) (a : X) (f : (X → Y) → ℂ)
    (hf : f ∈ MAC.Fourier.Vq q) :
    ChallengeMAC3.explainedProjector X Y p q a (weightedMap p f) =
      weightedMap p (MAC.Coefficients.project q p.mass (MAC.Coefficients.containingSet q a) f) := by
  have hx : (inferInstance : DecidableEq X) = (fun a b => Classical.propDecidable (a=b)) := Subsingleton.elim _ _
  cases hx
  have hy : (inferInstance : DecidableEq Y) = (fun a b => Classical.propDecidable (a=b)) := Subsingleton.elim _ _
  cases hy
  apply projection_of_split q p hp a f _
    (MAC.Coefficients.project q p.mass (MAC.Coefficients.containingSet q a)ᶜ f)
  · exact MAC.Coefficients.project_containing_mem q p.mass a f
  · exact MAC.Coefficients.project_avoiding_mem q p.mass a f
  · exact (MAC.Coefficients.project_split q p.mass (fourier_probability p)
      ((fourier_kwise (2*q) p.mass).mp hp) _ f hf).symm

end BridgeMAC3
end
