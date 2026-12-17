module

public import Proofs.MAC.VectorSplit

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace MAC.Coefficients
variable {X Y : Type} [Fintype X] [Fintype Y] [AddCommGroup Y]

@[irreducible] def vectorExpand {d : ℕ} (q : ℕ) (c : Index X Y q → Fin d → ℂ) :
    (X → Y) → Fin d → ℂ := fun F => ∑ ψ, Fourier.eval ψ.val F • c ψ

theorem vectorExpand_coordinate {d : ℕ} (q : ℕ) (c : Index X Y q → Fin d → ℂ)
    (F : X → Y) (i : Fin d) : vectorExpand q c F i = expand q (fun ψ => c ψ i) F := by
  simp only [vectorExpand,expand,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]

theorem vector_represented {d : ℕ} (q : ℕ) (Ψ : (X → Y) → Fin d → ℂ)
    (hΨ : ∀ i, (fun F => Ψ F i) ∈ Fourier.Vq q) :
    ∃ c : Index X Y q → Fin d → ℂ, Ψ = vectorExpand q c := by
  choose c hc using fun i => represented q (fun F => Ψ F i) (hΨ i)
  refine ⟨fun ψ i => c i ψ, ?_⟩
  funext F i
  rw [vectorExpand_coordinate]
  exact congrFun (hc i) F

theorem memory_expand {d : ℕ} (q : ℕ) (c : Index X Y q → Fin d → ℂ)
    (L : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ)) (F : X → Y) :
    L (vectorExpand q c F) = vectorExpand q (fun ψ => L (c ψ)) F := by
  simp only [vectorExpand,map_sum,map_smul]

theorem part_expand {d : ℕ} (q : ℕ) (p : (X → Y) → ℝ)
    (hp : Fourier.probability p) (hk : Fourier.KWise (2*q) p)
    (S : Finset (Index X Y q)) (c : Index X Y q → Fin d → ℂ) :
    part q p S (vectorExpand q c) = vectorExpand q (fun ψ => if ψ ∈ S then c ψ else 0) := by
  funext F i
  simp only [part,vectorExpand_coordinate]
  rw [project_expand q p hp hk]
  congr 2
  funext ψ
  simp only [mask,ite_apply,Pi.zero_apply]

theorem part_memory_commute {d : ℕ} (q : ℕ) (p : (X → Y) → ℝ)
    (hp : Fourier.probability p) (hk : Fourier.KWise (2*q) p)
    (S : Finset (Index X Y q)) (Ψ : (X → Y) → Fin d → ℂ)
    (hΨ : ∀ i, (fun F => Ψ F i) ∈ Fourier.Vq q)
    (L : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ)) :
    part q p S (fun F => L (Ψ F)) = fun F => L (part q p S Ψ F) := by
  obtain ⟨c,rfl⟩ := vector_represented q Ψ hΨ
  simp only [memory_expand,part_expand q p hp hk]
  have hc : (fun ψ : Index X Y q => if ψ ∈ S then L (c ψ) else 0) =
      (fun ψ => L (if ψ ∈ S then c ψ else 0)) := by
    funext ψ
    by_cases h : ψ ∈ S <;> simp [h]
  rw [hc]

theorem expand_mem (q : ℕ) (c : Index X Y q → ℂ) : expand q c ∈ Fourier.Vq q := by
  have hm : mask Finset.univ c = c := by funext ψ; simp [mask]
  rw [← hm]
  apply expand_mask_mem
  intro ψ _
  exact Submodule.subset_span ⟨ψ.val,ψ.property,rfl⟩

theorem memory_preserves_degree {d : ℕ} (q : ℕ) (Ψ : (X → Y) → Fin d → ℂ)
    (hΨ : ∀ i, (fun F => Ψ F i) ∈ Fourier.Vq q)
    (L : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ)) :
    ∀ i, (fun F => L (Ψ F) i) ∈ Fourier.Vq q := by
  obtain ⟨c,rfl⟩ := vector_represented q Ψ hΨ
  intro i
  simp only [memory_expand,vectorExpand_coordinate]
  exact expand_mem q _

theorem project_energy_le (q : ℕ) (p : (X → Y) → ℝ)
    (hp : Fourier.probability p) (hk : Fourier.KWise (2*q) p)
    (S : Finset (Index X Y q)) (f : (X → Y) → ℂ) (hf : f ∈ Fourier.Vq q) :
    Fourier.energy p (project q p S f) ≤ Fourier.energy p f := by
  obtain ⟨c,rfl⟩ := represented q f hf
  rw [project_expand q p hp hk,expand_parseval q p hp hk,expand_parseval q p hp hk]
  apply Finset.sum_le_sum
  intro ψ _
  by_cases h : ψ ∈ S
  · simp [mask,h]
  · simp [mask,h,sq_nonneg]

theorem part_energy_le {d : ℕ} (q : ℕ) (p : (X → Y) → ℝ)
    (hp : Fourier.probability p) (hk : Fourier.KWise (2*q) p)
    (S : Finset (Index X Y q)) (Ψ : (X → Y) → Fin d → ℂ)
    (hΨ : ∀ i, (fun F => Ψ F i) ∈ Fourier.Vq q) :
    jointEnergy p (part q p S Ψ) ≤ jointEnergy p Ψ := by
  unfold jointEnergy
  simp only [part]
  exact Finset.sum_le_sum fun i _ => project_energy_le q p hp hk S _ (hΨ i)

theorem instrument_joint_energy {d : ℕ} (p : (X → Y) → ℝ)
    (Ψ : (X → Y) → Fin d → ℂ) (I : MAC.Instrument d) :
    ∑ i, jointEnergy p (fun F => I.op i (Ψ F)) = jointEnergy p Ψ := by
  simp only [jointEnergy_eq]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro F _
  rw [← Finset.mul_sum,I.complete]

end MAC.Coefficients
