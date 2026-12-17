module

public import Proofs.MAC.InterleavedNormalise

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace MAC.Interleaved
variable {A X Y : Type} [Fintype A] [Fintype X] [Fintype Y] [AddCommGroup Y]

theorem run_nonneg {n : ℕ} (read : A → Y ⊕ X) (t : Circuit A Y n) (F : X → Y)
    (v : Fin (queryDimension A Y n) → ℂ) (f : Finset (X × Y) → ℝ) (hf : ∀ B,0≤f B) (B) :
    0≤run read t F v f B := by
  induction t generalizing v B with
  | stop => exact mul_nonneg (energy_nonneg v) (hf B)
  | instrument I next ih => exact Finset.sum_nonneg (fun i _ => ih i _ _)
  | quantum next ih => exact ih _ B
  | check mark a y next ih =>
    cases hr : read a with
    | inl z => simpa only [run,hr] using ih (decide (z=y)) v B
    | inr b => simpa only [run,hr] using ih (answer F (b,y)) v _

theorem run_mono {n : ℕ} (read : A → Y ⊕ X) (t : Circuit A Y n) (F : X → Y)
    (v : Fin (queryDimension A Y n) → ℂ) (f g : Finset (X × Y) → ℝ) (h : ∀ B,f B≤g B) (B) :
    run read t F v f B≤run read t F v g B := by
  induction t generalizing v B with
  | stop => exact mul_le_mul_of_nonneg_left (h B) (energy_nonneg v)
  | instrument I next ih => exact Finset.sum_le_sum (fun i _ => ih i _ _)
  | quantum next ih => exact ih _ B
  | check mark a y next ih =>
    cases hr : read a with
    | inl z => simpa only [run,hr] using ih (decide (z=y)) v B
    | inr b => simpa only [run,hr] using ih (answer F (b,y)) v _

theorem run_total {n : ℕ} (read : A → Y ⊕ X) (t : Circuit A Y n) (F : X → Y)
    (v : Fin (queryDimension A Y n) → ℂ) (B) : run read t F v (fun _ => 1) B=energy v := by
  induction t generalizing v B with
  | stop => simp [run]
  | instrument I next ih => simp only [run,ih,I.complete]
  | quantum next ih =>
    rw [run,ih]
    exact (knownBack n read F).sum_comp (fun i => Complex.normSq (v i))
  | check mark a y next ih =>
    cases hr : read a with
    | inl z => simpa only [run,hr] using ih (decide (z=y)) v B
    | inr b => simpa only [run,hr] using ih (answer F (b,y)) v _

theorem run_win_bounds {n : ℕ} (read : A → Y ⊕ X) (t : Circuit A Y n) (q : ℕ) (F : X → Y)
    (v : Fin (queryDimension A Y n) → ℂ) (B) :
    0≤run read t F v (wins q) B ∧ run read t F v (wins q) B≤energy v := by
  constructor
  · apply run_nonneg; intro B; simp only [wins]; split_ifs <;> norm_num
  · rw [← run_total read t F v B]
    apply run_mono; intro B; simp only [wins]; split_ifs <;> norm_num

theorem run_young {n : ℕ} (read : A → Y ⊕ X) (t : Circuit A Y n) (F : X → Y)
    (a : ℝ) (ha : 0<a) (u v : Fin (queryDimension A Y n) → ℂ)
    (f : Finset (X × Y) → ℝ) (hf : ∀ B,0≤f B) (B) :
    run read t F (u+v) f B ≤ (1+1/a)*run read t F u f B+(1+a)*run read t F v f B := by
  induction t generalizing u v B with
  | stop => simpa only [run,add_mul,mul_assoc] using mul_le_mul_of_nonneg_right (MAC.energy_young a ha u v) (hf B)
  | instrument I next ih =>
    simp only [run,map_add,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun i _ => ih i _ _ B)
  | quantum next ih => exact ih _ _ B
  | check mark x y next ih =>
    cases hr : read x with
    | inl z => simpa only [run,hr] using ih (decide (z=y)) u v B
    | inr b => simpa only [run,hr] using ih (answer F (b,y)) u v _

end MAC.Interleaved
