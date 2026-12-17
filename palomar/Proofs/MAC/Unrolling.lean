module

public import Proofs.MAC.ContainingContinuation

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace MAC.Bounds
variable {X Y : Type} [Fintype X] [Fintype Y] [AddCommGroup Y]

def meanRelax {d : ℕ} (s : Tree X Y d) (R q : ℕ) (p : (X → Y) → ℝ)
    (Ψ : (X → Y) → Fin d → ℂ) : ℝ := ∑ F, p F * FirstAccept.relaxed s R q F (Ψ F)

theorem joint_nonneg {d : ℕ} (p : (X → Y) → ℝ) (hp : Fourier.probability p)
    (Ψ : (X → Y) → Fin d → ℂ) : 0 ≤ Coefficients.jointEnergy p Ψ := by
  rw [Coefficients.jointEnergy_eq]
  exact Finset.sum_nonneg fun F _ => mul_nonneg (hp.1 F) (energy_nonneg _)

theorem meanRelax_instrument {d : ℕ} (I : Instrument d) (next : Fin I.outcomes → Tree X Y d)
    (R q : ℕ) (p : (X → Y) → ℝ) (Ψ : (X → Y) → Fin d → ℂ) :
    meanRelax (.instrument I next) R q p Ψ = ∑ i, meanRelax (next i) R q p (fun F => I.op i (Ψ F)) := by
  simp only [meanRelax,FirstAccept.relaxed,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem meanRelax_query {d : ℕ} (a : X) (y : Y) (next : Bool → Tree X Y d)
    (R q : ℕ) (p : (X → Y) → ℝ) (Ψ : (X → Y) → Fin d → ℂ) :
    meanRelax (.query (a,y) next) (R+1) q p Ψ =
      eventPayoff q p a y (next true) Ψ + meanRelax (next false) R q p Ψ := by
  simp only [meanRelax,FirstAccept.relaxed,Finset.sum_add_distrib,mul_add,eventPayoff]

theorem explained_instrument {d : ℕ} (I : Instrument d) (next : Fin I.outcomes → Tree X Y d)
    (q : ℕ) (p : (X → Y) → ℝ) (hp : Fourier.probability p) (hk : Fourier.KWise (2*q) p)
    (Ψ : (X → Y) → Fin d → ℂ) (hΨ : ∀ i, (fun F => Ψ F i) ∈ Fourier.Vq q) :
    RejectTree.explainedMass (.instrument I next) q p Ψ =
      ∑ i, RejectTree.explainedMass (next i) q p (fun F => I.op i (Ψ F)) := by
  simp only [RejectTree.explainedMass,RejectTree.prefixMass,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro F _
  congr 2
  funext a
  exact (congrFun (Coefficients.part_memory_commute q p hp hk
    (Coefficients.containingSet q a) Ψ hΨ (I.op i)) F).symm

theorem explained_query {d : ℕ} (a : X) (y : Y) (next : Bool → Tree X Y d)
    (q : ℕ) (p : (X → Y) → ℝ) (Ψ : (X → Y) → Fin d → ℂ) :
    RejectTree.explainedMass (.query (a,y) next) q p Ψ =
      eventMass p a y (Coefficients.part q p (Coefficients.containingSet q a) Ψ) +
        RejectTree.explainedMass (next false) q p Ψ := by
  simp only [RejectTree.explainedMass,RejectTree.prefixMass,Finset.sum_add_distrib,mul_add,eventMass]

def LocalBound (q R₀ : ℕ) (A B : ℝ) (p : (X → Y) → ℝ) : Prop :=
  ∀ (d : ℕ) (s : Tree X Y d), budget s ≤ R₀+q-1 →
    ∀ (a : X) (y : Y) (Ψ : (X → Y) → Fin d → ℂ),
    (∀ i, (fun F => Ψ F i) ∈ Fourier.Vq q) →
    eventPayoff q p a y s Ψ ≤
      (A/(Fintype.card Y : ℝ))*Coefficients.jointEnergy p Ψ +
        B*eventMass p a y (Coefficients.part q p (Coefficients.containingSet q a) Ψ)

theorem unroll {d : ℕ} (s : Tree X Y d) (R q R₀ : ℕ) (A B : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (p : (X → Y) → ℝ) (hp : Fourier.probability p)
    (hk : Fourier.KWise (2*q) p) (hl : LocalBound q R₀ A B p)
    (Ψ : (X → Y) → Fin d → ℂ) (hΨ : ∀ i, (fun F => Ψ F i) ∈ Fourier.Vq q)
    (hs : budget s ≤ R+q) (hR : R ≤ R₀) :
    meanRelax s R q p Ψ ≤ (A * R / (Fintype.card Y : ℝ))*Coefficients.jointEnergy p Ψ +
      B*RejectTree.explainedMass (RejectTree.truncate s R) q p Ψ := by
  induction s generalizing R Ψ with
  | stop =>
    simp only [meanRelax,FirstAccept.relaxed,mul_zero,Finset.sum_const_zero,
      RejectTree.truncate,RejectTree.explainedMass,RejectTree.prefixMass,add_zero]
    exact mul_nonneg (by positivity) (joint_nonneg p hp Ψ)
  | instrument I next ih =>
    rw [meanRelax_instrument]
    calc
      _ ≤ ∑ i, ((A * R / (Fintype.card Y : ℝ))*Coefficients.jointEnergy p (fun F => I.op i (Ψ F)) +
          B*RejectTree.explainedMass (RejectTree.truncate (next i) R) q p (fun F => I.op i (Ψ F))) := by
        apply Finset.sum_le_sum
        intro i _
        exact ih i R _ (Coefficients.memory_preserves_degree q Ψ hΨ (I.op i))
          ((FirstAccept.instrument_budget I next i).trans hs) hR
      _ = _ := by
        rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,Coefficients.instrument_joint_energy]
        congr 1
        rw [RejectTree.truncate,explained_instrument I _ q p hp hk Ψ hΨ]
  | query pair next ih =>
    obtain ⟨a,y⟩ := pair
    cases R with
    | zero => simp [meanRelax,FirstAccept.relaxed,RejectTree.truncate,
        RejectTree.explainedMass,RejectTree.prefixMass]
    | succ R =>
      rw [meanRelax_query]
      have hbf := FirstAccept.child_budget (a,y) next false
      have hbt := FirstAccept.child_budget (a,y) next true
      have hh := hl d (next true) (by omega) a y Ψ hΨ
      have hi := ih false R Ψ hΨ (by omega) (by omega)
      have hm := explained_query a y (fun b => RejectTree.truncate (next b) R) q p Ψ
      simp only [RejectTree.truncate] at hm ⊢
      rw [hm]
      push_cast
      simp only [div_eq_mul_inv] at hh hi ⊢
      nlinarith [hh,hi]

end MAC.Bounds
