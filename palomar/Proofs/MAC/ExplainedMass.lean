module

public import Proofs.MAC.RejectTree

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace MAC.RejectTree
variable {X Y : Type}

def truncate {d : ℕ} : Tree X Y d → ℕ → Tree X Y d
  | .stop, _ => .stop
  | .instrument I next, n => .instrument I (fun i => truncate (next i) n)
  | .query p next, 0 => .stop
  | .query p next, n+1 => .query p (fun b => truncate (next b) n)

theorem truncate_budget {d : ℕ} (s : Tree X Y d) (n : ℕ) : MAC.budget (truncate s n) ≤ n := by
  induction s generalizing n with
  | stop => exact Nat.zero_le _
  | instrument I next ih => exact Finset.sup_le fun i _ => ih i n
  | query p next ih =>
    cases n with
    | zero => exact le_rfl
    | succ n =>
      change 1 + max (MAC.budget (truncate (next false) n)) (MAC.budget (truncate (next true) n)) ≤ n+1
      have h := max_le (ih false n) (ih true n)
      omega

theorem prefixMass_nonneg {d : ℕ} (s : Tree X Y d) (F : X → Y) (U : X → Fin d → ℂ) :
    0 ≤ prefixMass s F U := by
  induction s generalizing U with
  | stop => exact le_rfl
  | instrument I next ih => exact Finset.sum_nonneg fun i _ => ih i _
  | query p next ih =>
    apply add_nonneg _ (ih false U)
    split_ifs
    · exact MAC.energy_nonneg _
    · exact le_rfl

theorem truncated_mass_le {d : ℕ} (s : Tree X Y d) (n : ℕ) (F : X → Y) (U : X → Fin d → ℂ) :
    prefixMass (truncate s n) F U ≤ prefixMass s F U := by
  induction s generalizing n U with
  | stop => exact le_rfl
  | instrument I next ih => exact Finset.sum_le_sum fun i _ => ih i n _
  | query p next ih =>
    cases n with
    | zero => exact prefixMass_nonneg (.query p next) F U
    | succ n => exact add_le_add_right (ih false n U) _

variable [Fintype X] [Fintype Y] [AddCommGroup Y]

def explainedMass {d : ℕ} (s : Tree X Y d) (q : ℕ) (p : (X → Y) → ℝ)
    (Ψ : (X → Y) → Fin d → ℂ) : ℝ :=
  ∑ F, p F * prefixMass s F
    (fun a => Coefficients.part q p (Coefficients.containingSet q a) Ψ F)

set_option maxHeartbeats 600000 in
theorem explained_bound {d : ℕ} (s : Tree X Y d)
    (hs : ∀ ps, MAC.RejectPath s ps → ps.Nodup)
    (q : ℕ) (p : (X → Y) → ℝ) (hp : Fourier.probability p) (hk : Fourier.KWise (2*q) p)
    (Ψ : (X → Y) → Fin d → ℂ) (hΨ : ∀ i, (fun F => Ψ F i) ∈ Fourier.Vq q) :
    explainedMass s q p Ψ ≤ (q : ℝ) * Coefficients.jointEnergy p Ψ := by
  unfold explainedMass
  calc
    _ ≤ ∑ F, p F * ∑ a : X, MAC.energy (Coefficients.part q p (Coefficients.containingSet q a) Ψ F) := by
      apply Finset.sum_le_sum
      intro F _
      exact mul_le_mul_of_nonneg_left (prefix_bound s hs F _) (hp.1 F)
    _ = ∑ a : X, ∑ F, p F * MAC.energy (Coefficients.part q p (Coefficients.containingSet q a) Ψ F) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = ∑ a : X, Coefficients.jointEnergy p (Coefficients.part q p (Coefficients.containingSet q a) Ψ) := by
      apply Finset.sum_congr rfl
      intro a _
      exact (Coefficients.jointEnergy_eq p (Coefficients.part q p (Coefficients.containingSet q a) Ψ)).symm
    _ ≤ _ := by
      have hb := Coefficients.vector_containing_energy_bound (X := X) (Y := Y) (d := d) q p hp hk Ψ hΨ
      exact hb

theorem lemma54 {d : ℕ} (s : Tree X Y d) (q N : ℕ)
    (p : (X → Y) → ℝ) (hp : Fourier.probability p) (hk : Fourier.KWise (2*q) p)
    (Ψ : (X → Y) → Fin d → ℂ) (hΨ : ∀ i, (fun F => Ψ F i) ∈ Fourier.Vq q) :
    explainedMass (truncate (MAC.normalise s []) (N-q)) q p Ψ ≤
      (q : ℝ) * Coefficients.jointEnergy p Ψ := by
  calc
    _ ≤ explainedMass (MAC.normalise s []) q p Ψ := by
      apply Finset.sum_le_sum
      intro F _
      exact mul_le_mul_of_nonneg_left (truncated_mass_le (MAC.normalise s []) (N-q) F _) (hp.1 F)
    _ ≤ _ := explained_bound (MAC.normalise s [])
      (fun ps h => (MAC.normalise_reject_distinct s [] ps h).1) q p hp hk Ψ hΨ

end MAC.RejectTree
