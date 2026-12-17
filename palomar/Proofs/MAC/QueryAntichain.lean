module

public import Proofs.MAC.InterleavedModel

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace MAC.Interleaved
open Coefficients
variable {A X Y : Type} [Fintype A] [Fintype X] [Fintype Y] [AddCommGroup Y]

def queryDepthWeight {n : ℕ} (p : (X → Y) → ℝ) (read : A → Y ⊕ X) :
    Circuit A Y n → ℕ → ((X → Y) → Fin (queryDimension A Y n) → ℂ) → ℝ
  | .stop,_,_ => 0
  | .instrument I next,j,Ψ => ∑ i,queryDepthWeight p read (next i) j (fun F => I.op i (Ψ F))
  | .quantum next,0,Ψ => jointEnergy p Ψ
  | .quantum next,j+1,Ψ => queryDepthWeight p read next j (knownQuery n read Ψ)
  | .check _ a y next,j,Ψ => match read a with
      | .inl z => queryDepthWeight p read (next (decide (z=y))) j Ψ
      | .inr _ => queryDepthWeight p read (next false) j Ψ

theorem query_antichain_bound {n : ℕ} (p : (X → Y) → ℝ) (hp : ∀ F,0≤p F)
    (read : A → Y ⊕ X) (t : Circuit A Y n) :
    ∀ j Ψ,queryDepthWeight p read t j Ψ≤jointEnergy p Ψ := by
  induction t with
  | stop => intro j Ψ; exact joint_nonnegative p hp Ψ
  | instrument I next ih =>
    intro j Ψ
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => ih i j (fun F => I.op i (Ψ F)))
    rw [instrument_joint_energy] at h
    exact h
  | quantum next ih =>
    intro j Ψ
    cases j with
    | zero => exact le_rfl
    | succ j => simpa only [queryDepthWeight,known_query_energy] using ih j (knownQuery n read Ψ)
  | check mark a y next ih =>
    intro j Ψ
    cases hr : read a with
    | inl z => simpa only [queryDepthWeight,hr] using ih (decide (z=y)) j Ψ
    | inr b => simpa only [queryDepthWeight,hr] using ih false j Ψ

theorem query_antichain_nonneg {n : ℕ} (p : (X → Y) → ℝ) (hp : ∀ F,0≤p F)
    (read : A → Y ⊕ X) (t : Circuit A Y n) :
    ∀ j Ψ,0≤queryDepthWeight p read t j Ψ := by
  induction t with
  | stop => intro j Ψ; exact le_rfl
  | instrument I next ih => intro j Ψ; exact Finset.sum_nonneg (fun i _ => ih i j _)
  | quantum next ih =>
    intro j Ψ
    cases j with
    | zero => exact joint_nonnegative p hp Ψ
    | succ j => exact ih j _
  | check mark a y next ih =>
    intro j Ψ
    cases hr : read a with
    | inl z => simpa only [queryDepthWeight,hr] using ih (decide (z=y)) j Ψ
    | inr b => simpa only [queryDepthWeight,hr] using ih false j Ψ

theorem total_query_weight_bound {n : ℕ} (p : (X → Y) → ℝ) (hp : ∀ F,0≤p F)
    (read : A → Y ⊕ X) (t : Circuit A Y n) (r : ℕ) (Ψ) :
    (∑ j∈Finset.range r,queryDepthWeight p read t j Ψ) ≤ (r : ℝ)*jointEnergy p Ψ := by
  have h := Finset.sum_le_sum (s := Finset.range r) (fun j _ => query_antichain_bound p hp read t j Ψ)
  simpa using h

end MAC.Interleaved
