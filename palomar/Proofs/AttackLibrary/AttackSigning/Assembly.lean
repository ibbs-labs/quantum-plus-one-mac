module

public import Proofs.AttackLibrary.AttackSigning.QueryDegree
public import Proofs.AttackLibrary.AttackSigning.Probability
public import Proofs.AttackLibrary.AttackSigning.Geometry

@[expose] public section

open scoped BigOperators ComplexOrder InnerProductSpace
noncomputable section
namespace AttackSigning
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [AddCommGroup Y]

def initialColumn {q n : ℕ} (s : Strategy X Y q n) (j : Register X Y n) : Hilbert X Y n :=
  (WithLp.equiv 2 _).symm (fun i => MacProofs.psdSqrt s.initial.positive i j)

def measuredAmplitude {q n : ℕ} (s : Strategy X Y q n) (F : Key X Y)
    (o : Output X Y q) (i j : Register X Y n) : ℂ :=
  ∑ k, MacProofs.psdSqrt (s.measurement_positive o) i k * runVector s F (initialColumn s j) q le_rfl k

theorem measuredAmplitude_degree {q n : ℕ} (s : Strategy X Y q n)
    (o : Output X Y q) (i j : Register X Y n) :
    (fun F => measuredAmplitude s F o i j) ∈ AttackFourier.Vq q := by
  have h : (∑ k, (MacProofs.psdSqrt (s.measurement_positive o) i k) •
      (fun F => runVector s F (initialColumn s j) q le_rfl k)) ∈ AttackFourier.Vq q := by
    apply Submodule.sum_mem
    intro k _
    exact (AttackFourier.Vq q).smul_mem _ (runVector_degree s (initialColumn s j) q le_rfl k)
  have he : (∑ k, (MacProofs.psdSqrt (s.measurement_positive o) i k) •
      (fun F => runVector s F (initialColumn s j) q le_rfl k)) =
      (fun F => measuredAmplitude s F o i j) := by
    funext F
    simp only [measuredAmplitude,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [he] at h
  exact h

theorem measuredAmplitude_lowDegree {q n : ℕ} (p : KeyDistribution X Y)
    (s : Strategy X Y q n) (o : Output X Y q) (i j : Register X Y n) :
    weighted X Y p (fun F => measuredAmplitude s F o i j) ∈ lowDegree X Y p q :=
  weighted_mem_lowDegree p q _ (measuredAmplitude_degree s o i j)

def DensityPOVMExpansion : Prop := ∀ (q n : ℕ) (s : Strategy X Y q n)
    (F : Key X Y) (o : Output X Y q),
  outcomeProbability X Y s F o = ∑ i, ∑ j, ‖measuredAmplitude s F o i j‖^2

theorem finite_event_bound {I : Type} [Fintype I] (p : KeyDistribution X Y) (q : ℕ)
    (a : I → Assignment X Y q) (v : I → KeyHilbert X Y p)
    (hv : ∀ i, v i ∈ lowDegree X Y p q) :
    (∑ i, (⟪v i, Pi X Y p (a i).1.val (a i).2 (v i)⟫_ℂ).re) ≤
      operatorBound X Y p q * ∑ i, ‖v i‖^2 := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => event_bound p q (a i) (v i) (hv i))

theorem normalized_event_bound {I : Type} [Fintype I] (p : KeyDistribution X Y) (q : ℕ)
    (a : I → Assignment X Y q) (v : I → KeyHilbert X Y p)
    (hv : ∀ i, v i ∈ lowDegree X Y p q) (hn : ∑ i, ‖v i‖^2 = 1) :
    (∑ i, (⟪v i, Pi X Y p (a i).1.val (a i).2 (v i)⟫_ℂ).re) ≤
      operatorBound X Y p q := by
  simpa [hn] using finite_event_bound p q a v hv

end AttackSigning
