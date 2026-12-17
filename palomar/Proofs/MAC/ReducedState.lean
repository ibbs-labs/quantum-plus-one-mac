module

public import Proofs.MAC.VectorSplit
public import Proofs.MAC.Conditioning

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace MAC.Reduction
variable {X Y : Type} [Fintype X] [Fintype Y] [AddCommGroup Y]

@[irreducible] def outsideCharacter (a : X) (ψ : Fourier.CharacterFamily X Y) :
    Fourier.CharacterFamily {x : X // x ≠ a} Y := fun x => ψ x.val

theorem outside_support (a : X) (ψ : Fourier.CharacterFamily X Y) :
    Fourier.support (outsideCharacter a ψ) = (Fourier.support ψ).subtype (fun x => x ≠ a) := by
  unfold outsideCharacter Fourier.support
  ext x
  simp

theorem outside_weight (a : X) (ψ : Fourier.CharacterFamily X Y) (ha : ψ a ≠ 1) :
    Fourier.charWeight (outsideCharacter a ψ) + 1 = Fourier.charWeight ψ := by
  have hm : a ∈ Fourier.support ψ := by simp [Fourier.support,ha]
  have he : (Fourier.support ψ).filter (fun x => x ≠ a) = (Fourier.support ψ).erase a := by
    ext x; simp [and_comm,ne_comm]
  unfold Fourier.charWeight
  rw [outside_support,Finset.card_subtype,he,Finset.card_erase_add_one hm]

theorem character_split (a : X) (ψ : Fourier.CharacterFamily X Y) (F : X → Y) :
    Fourier.eval ψ F = ψ a (F a) * Fourier.eval (outsideCharacter a ψ) (MAC.outside a F) := by
  simpa only [Fourier.eval,outsideCharacter,MAC.outside] using
    Fintype.prod_eq_mul_prod_subtype_ne (fun x => ψ x (F x)) a

theorem fill_outside (a : X) (y : Y) (g : {x : X // x ≠ a} → Y) :
    MAC.outside a (MAC.fill a y g) = g := by
  funext x; simp [MAC.outside,MAC.fill,x.property]

theorem fill_accepted (a : X) (y : Y) (F : X → Y) (ha : F a = y) :
    MAC.fill a y (MAC.outside a F) = F := by
  funext x; by_cases hx : x = a <;> simp [MAC.fill,MAC.outside,hx,ha]

theorem character_fill (a : X) (y : Y) (ψ : Fourier.CharacterFamily X Y)
    (g : {x : X // x ≠ a} → Y) :
    Fourier.eval ψ (MAC.fill a y g) = ψ a y * Fourier.eval (outsideCharacter a ψ) g := by
  rw [character_split,fill_outside]
  simp [MAC.fill]

@[irreducible] def restrictState (a : X) (y : Y) (f : (X → Y) → ℂ) :
    ({x : X // x ≠ a} → Y) → ℂ := fun g => f (MAC.fill a y g)

theorem containing_reduces (q : ℕ) (a : X) (y : Y) (f : (X → Y) → ℂ)
    (hf : f ∈ MAC.containing q a) : restrictState a y f ∈ Fourier.Vq (q-1) := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨ψ,hw,ha,rfl⟩ := hg
    have hweight : Fourier.charWeight (outsideCharacter a ψ) ≤ q-1 := by
      have H := outside_weight a ψ ha
      omega
    have hm : Fourier.eval (outsideCharacter a ψ) ∈ Fourier.Vq (q-1) :=
      Submodule.subset_span ⟨outsideCharacter a ψ,hweight,rfl⟩
    have he : restrictState a y (Fourier.eval ψ) = ψ a y • Fourier.eval (outsideCharacter a ψ) := by
      funext g; simp [restrictState,character_fill]
    rw [he]
    exact (Fourier.Vq (q-1)).smul_mem _ hm
  | zero =>
    have he : restrictState a y (0 : (X → Y) → ℂ) = 0 := by funext g; simp [restrictState]
    rw [he]; exact (Fourier.Vq (q-1)).zero_mem
  | add f g _ _ ihf ihg =>
    have he : restrictState a y (f+g) = restrictState a y f + restrictState a y g := by
      funext g; simp [restrictState]
    rw [he]; exact (Fourier.Vq (q-1)).add_mem ihf ihg
  | smul c f _ ih =>
    have he : restrictState a y (c • f) = c • restrictState a y f := by
      funext g; simp [restrictState]
    rw [he]; exact (Fourier.Vq (q-1)).smul_mem _ ih

theorem lemma53_i {d : ℕ} (q : ℕ) (a : X) (y : Y) (Ψ : (X → Y) → Fin d → ℂ)
    (hΨ : ∀ i, (fun F => Ψ F i) ∈ MAC.containing q a) :
    ∃ Φ : ({x : X // x ≠ a} → Y) → Fin d → ℂ,
      (∀ i, (fun g => Φ g i) ∈ Fourier.Vq (q-1)) ∧
      ∀ F, F a = y → Ψ F = Φ (MAC.outside a F) := by
  refine ⟨fun g i => restrictState a y (fun F => Ψ F i) g,?_,?_⟩
  · intro i; exact containing_reduces q a y _ (hΨ i)
  · intro F hF
    funext i
    simp only [restrictState,fill_accepted a y F hF]

theorem lemma53_ii (p : (X → Y) → ℝ) (hp : Moments.probabilityWeight p)
    (k : ℕ) (hk1 : 1 ≤ k) (hk : Moments.KWiseUniform k p) (a : X) (y : Y) :
    Moments.probabilityWeight (MAC.conditioned p a y) ∧
    Moments.KWiseUniform (k-1) (MAC.conditioned p a y) ∧
    ∀ h : ({x : X // x ≠ a} → Y) → ℝ,
      (∑ F, if F a = y then p F * h (MAC.outside a F) else 0) =
        (1 / (Fintype.card Y : ℝ)) * ∑ g, MAC.conditioned p a y g * h g := by
  refine ⟨MAC.conditioned_probability p hp k hk hk1 a y,?_,MAC.conditioning_identity p a y⟩
  cases k with
  | zero => omega
  | succ j => simpa using MAC.conditioned_kwise p j hk a y

end MAC.Reduction
