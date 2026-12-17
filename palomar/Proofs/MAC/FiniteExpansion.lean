module

public import Proofs.MAC.CharacterRepresentation
public import Proofs.MAC.Splitting

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace MAC.Coefficients
variable {X Y : Type} [Fintype X] [Fintype Y] [AddCommGroup Y]

abbrev Index (X Y : Type) [Fintype X] [AddCommGroup Y] (q : ℕ) := Fourier.LowCharacter X Y q

@[irreducible] def expand (q : ℕ) (c : Index X Y q → ℂ) (F : X → Y) : ℂ :=
  ∑ ψ, c ψ * Fourier.eval ψ.val F

@[irreducible] def mask {q : ℕ} (S : Finset (Index X Y q)) (c : Index X Y q → ℂ) :
    Index X Y q → ℂ := fun ψ => if ψ ∈ S then c ψ else 0

@[irreducible] def containingSet (q : ℕ) (a : X) : Finset (Index X Y q) :=
  Finset.univ.filter (fun ψ => ψ.val a ≠ 1)

theorem represented (q : ℕ) (f : (X → Y) → ℂ) (hf : f ∈ Fourier.Vq q) :
    ∃ c : Index X Y q → ℂ, f = expand q c := by
  unfold expand
  exact Fourier.span_representation q f hf

theorem expand_add (q : ℕ) (c d : Index X Y q → ℂ) :
    expand q (c+d) = expand q c + expand q d := by
  funext F; simp [expand,add_mul,Finset.sum_add_distrib]

theorem expand_smul (q : ℕ) (c : Index X Y q → ℂ) (z : ℂ) :
    expand q (z • c) = z • expand q c := by
  funext F; simp [expand,Finset.mul_sum,mul_assoc]

theorem mask_split {q : ℕ} (S : Finset (Index X Y q)) (c : Index X Y q → ℂ) :
    mask S c + mask Sᶜ c = c := by
  funext ψ; by_cases h : ψ ∈ S <;> simp [mask,h]

theorem mask_idempotent {q : ℕ} (S : Finset (Index X Y q)) (c : Index X Y q → ℂ) :
    mask S (mask S c) = mask S c := by
  funext ψ; by_cases h : ψ ∈ S <;> simp [mask,h]

theorem mask_commute {q : ℕ} (S T : Finset (Index X Y q)) (c : Index X Y q → ℂ) :
    mask S (mask T c) = mask T (mask S c) := by
  funext ψ; by_cases h : ψ ∈ S <;> by_cases h' : ψ ∈ T <;> simp [mask,h,h']

theorem expand_pair (q : ℕ) (p : (X → Y) → ℝ) (hp : Fourier.probability p)
    (hk : Fourier.KWise (2*q) p) (c d : Index X Y q → ℂ) :
    Fourier.expectation p (fun F => star (expand q c F) * expand q d F) =
      ∑ ψ, star (c ψ) * d ψ := by
  have hex (F : X → Y) : star (expand q c F) * expand q d F =
      ∑ i, ∑ j, (star (c i) * d j) *
        (star (Fourier.eval i.val F) * Fourier.eval j.val F) := by
    rw [expand,expand]
    simp only [star_sum,star_mul,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _; apply Finset.sum_congr rfl
    intro j _; ring
  have ho (i j : Index X Y q) :
      Fourier.expectation p (fun F => star (Fourier.eval i.val F) * Fourier.eval j.val F) =
      if i=j then 1 else 0 := by
    rw [Fourier.character_orthonormality q p hp hk i.val j.val i.property j.property]
    simp only [Subtype.val_inj]
  simp_rw [hex,Fourier.expectation_sum,Fourier.expectation_mul,ho]
  simp

theorem mask_orthogonal (q : ℕ) (p : (X → Y) → ℝ) (hp : Fourier.probability p)
    (hk : Fourier.KWise (2*q) p) (S : Finset (Index X Y q)) (c d : Index X Y q → ℂ) :
    Fourier.expectation p (fun F => star (expand q (mask S c) F) *
      expand q (mask Sᶜ d) F) = 0 := by
  rw [expand_pair q p hp hk]
  apply Finset.sum_eq_zero
  intro ψ _; by_cases h : ψ ∈ S <;> simp [mask,h]

theorem expand_parseval (q : ℕ) (p : (X → Y) → ℝ) (hp : Fourier.probability p)
    (hk : Fourier.KWise (2*q) p) (c : Index X Y q → ℂ) :
    Fourier.energy p (expand q c) = ∑ ψ, ‖c ψ‖^2 := by
  unfold expand
  exact Fourier.finite_parseval q p hp hk (fun ψ : Index X Y q => ψ.val)
    Subtype.val_injective (fun ψ => ψ.property) c

theorem expand_basis (q : ℕ) (i : Index X Y q) :
    expand q (fun j => if j=i then 1 else 0) = Fourier.eval i.val := by
  funext F; simp [expand,ite_mul]

theorem coefficient_extract (q : ℕ) (p : (X → Y) → ℝ) (hp : Fourier.probability p)
    (hk : Fourier.KWise (2*q) p) (c : Index X Y q → ℂ) (i : Index X Y q) :
    Fourier.expectation p (fun F => star (Fourier.eval i.val F) * expand q c F) = c i := by
  rw [← expand_basis q i,expand_pair q p hp hk]
  simp

theorem expand_injective (q : ℕ) (p : (X → Y) → ℝ) (hp : Fourier.probability p)
    (hk : Fourier.KWise (2*q) p) : Function.Injective (expand (X:=X) (Y:=Y) q) := by
  intro c d h
  funext i
  rw [← coefficient_extract q p hp hk c i,← coefficient_extract q p hp hk d i,h]

theorem sum_containing_masks (q : ℕ) (c : Index X Y q → ℂ) (ψ : Index X Y q) :
    (∑ a : X, mask (containingSet q a) c ψ) = (Fourier.charWeight ψ.val : ℂ) * c ψ := by
  simp only [mask,containingSet,Finset.mem_filter,Finset.mem_univ,true_and]
  rw [← Finset.sum_filter]
  simp [Fourier.charWeight,Fourier.support,Finset.sum_const,nsmul_eq_mul]

theorem mask_memory_commute {q d : ℕ} (S : Finset (Index X Y q))
    (c : Index X Y q → Fin d → ℂ) (L : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ)) (ψ : Index X Y q) :
    L (if ψ ∈ S then c ψ else 0) = if ψ ∈ S then L (c ψ) else 0 := by
  by_cases h : ψ ∈ S <;> simp [h]

end MAC.Coefficients
