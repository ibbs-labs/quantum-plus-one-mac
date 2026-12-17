module

public import Bridges.PostSigning.Keys

@[expose] public section

open scoped BigOperators ComplexOrder
noncomputable section
attribute [local instance] Classical.propDecidable
namespace BridgeMAC2
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [AddCommGroup Y]

theorem weight_eq (χ : ChallengeMAC2.Characters X Y) :
    ChallengeMAC2.characterWeight X Y χ = MAC.Fourier.charWeight χ := rfl
theorem value_eq (χ : ChallengeMAC2.Characters X Y) (F : X → Y) :
    ChallengeMAC2.characterValue X Y χ F = MAC.Fourier.eval χ F := rfl

def weightedMap (p : ChallengeMAC2.KeyDistribution X Y) :
    ((X → Y) → ℂ) →ₗ[ℂ] ChallengeMAC2.KeyHilbert X Y p where
  toFun := ChallengeMAC2.weighted X Y p
  map_add' f g := by
    ext F
    simp [ChallengeMAC2.weighted, mul_add]
  map_smul' c f := by
    ext F
    simp [ChallengeMAC2.weighted, mul_left_comm]

theorem lowDegree_map (p : ChallengeMAC2.KeyDistribution X Y) (q : ℕ) :
    ChallengeMAC2.lowDegree X Y p q = (MAC.Fourier.Vq (X:=X) (Y:=Y) q).map (weightedMap p) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨χ,hχ,rfl⟩
    refine Submodule.mem_map.mpr ⟨MAC.Fourier.eval χ,?_,rfl⟩
    exact Submodule.subset_span ⟨χ,hχ,rfl⟩
  · rw [MAC.Fourier.Vq,Submodule.map_le_iff_le_comap]
    apply Submodule.span_le.mpr
    rintro _ ⟨χ,hχ,rfl⟩
    exact Submodule.subset_span ⟨χ,hχ,rfl⟩

theorem weighted_eq_iff (p : ChallengeMAC2.KeyDistribution X Y) (f g : (X → Y) → ℂ) :
    ChallengeMAC2.weighted X Y p f = ChallengeMAC2.weighted X Y p g ↔
      ∀ F, 0 < p.mass F → f F = g F := by
  constructor
  · intro h F hF
    have hv := congrArg (fun v : ChallengeMAC2.KeyHilbert X Y p => v ⟨F,hF⟩) h
    have hn : (Real.sqrt (p.mass F):ℂ) ≠ 0 := by
      exact_mod_cast (ne_of_gt (Real.sqrt_pos.2 hF))
    exact mul_left_cancel₀ hn hv
  · intro h
    ext F
    change (Real.sqrt (p.mass F.val):ℂ)*f F.val = (Real.sqrt (p.mass F.val):ℂ)*g F.val
    rw [h F.val F.property]

theorem raw_representative (p : ChallengeMAC2.KeyDistribution X Y) (q d : ℕ)
    (Ψ : ChallengeMAC2.Input X Y d) (hΨ : ChallengeMAC2.lowInput X Y p q d Ψ) :
    ∃ Φ : (X → Y) → Fin d → ℂ,
      (∀ i, (fun F => Φ F i) ∈ MAC.Fourier.Vq q) ∧
      ∀ F, 0 < p.mass F → Φ F = Ψ F := by
  have hh : ∀ i, ∃ f ∈ MAC.Fourier.Vq (X:=X) (Y:=Y) q,
      weightedMap p f = ChallengeMAC2.weighted X Y p (fun F => Ψ F i) := by
    intro i
    exact Submodule.mem_map.mp (by simpa only [lowDegree_map] using hΨ i)
  choose f hf he using hh
  refine ⟨fun F i => f i F,hf,?_⟩
  intro F hF
  funext i
  exact (weighted_eq_iff p _ _).mp (he i) F hF

end BridgeMAC2
end
