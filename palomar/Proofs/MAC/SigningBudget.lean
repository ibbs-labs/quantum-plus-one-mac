module

public import Proofs.MAC.SigningBridge

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace MAC.Fourier
theorem degree_mono {X Y : Type} [Fintype X] [AddCommGroup Y] {s q : ℕ} (h : s≤q) :
    Vq (X := X) (Y := Y) s ≤ Vq q := by
  apply Submodule.span_mono
  rintro g ⟨ψ,hψ,rfl⟩
  exact ⟨ψ,le_trans hψ h,rfl⟩
end MAC.Fourier

namespace MAC.Signing
variable {X Y : Type} [Fintype X] [Fintype Y] [AddCommGroup Y]

theorem post_signing_game_K_at_most {s q n N : ℕ} (hs : s≤q) (a : Strategy X Y s n)
    (p : (X → Y) → ℝ) (hp : Fourier.probability p) (hk : Fourier.KWise (2*q+1) p)
    (v : MAC.Strategy X Y (privateDimension X Y n) N) :
    MAC.success q p (postState a) v ≤ min 1 (Bounds.K q*(N-q : ℕ)/(Fintype.card Y : ℝ)) :=
  Bounds.normalized_input_K q p hp hk (postState a)
    (fun i => Fourier.degree_mono hs (postState_degree a i)) (postState_unit a) v

theorem post_signing_game_Kstar_at_most {s q n N : ℕ} (hs : s≤q) (a : Strategy X Y s n)
    (p : (X → Y) → ℝ) (hp : Fourier.probability p) (hk : Fourier.KWise (2*q+1) p)
    (v : MAC.Strategy X Y (privateDimension X Y n) N) :
    MAC.success q p (postState a) v ≤ min 1 (Bounds.Kstar q*(N-q : ℕ)/(Fintype.card Y : ℝ)) :=
  Bounds.normalized_input_Kstar q p hp hk (postState a)
    (fun i => Fourier.degree_mono hs (postState_degree a i)) (postState_unit a) v

end MAC.Signing
