module

public import Proofs.MAC.InterleavedModel

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace MAC.Interleaved
open Coefficients
variable {A X Y : Type} [Fintype A] [Fintype X] [Fintype Y] [AddCommGroup Y]

theorem mass_budget {n : ℕ} (q : ℕ) (p : (X → Y) → ℝ)
    (hp : Fourier.probability p) (hk : Fourier.KWise (2*q) p)
    (read : A → Y ⊕ X) (t : Circuit A Y n) :
    ∀ (s r : ℕ) (U : X → Finset Y) (Ψ : (X → Y) → Fin (queryDimension A Y n) → ℂ),
      s+r≤q → quantumBudget t≤r → Fresh read t U →
      (∀ i,(fun F => Ψ F i)∈Fourier.Vq s) →
      mass true q p read t Ψ ≤ potential q p U Ψ+(r : ℝ)*jointEnergy p Ψ := by
  induction t with
  | stop =>
    intro s r U Ψ hsr hb hf hΨ
    exact add_nonneg (potential_nonneg q p hp.1 U Ψ)
      (mul_nonneg (Nat.cast_nonneg r) (joint_nonnegative p hp.1 Ψ))
  | instrument I next ih =>
    intro s r U Ψ hsr hb hf hΨ
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      ih i s r U (fun F => I.op i (Ψ F)) hsr
        (le_trans (Finset.le_sup (f := fun i => quantumBudget (next i)) (Finset.mem_univ i)) hb)
        (hf i) (memory_preserves_degree s Ψ hΨ (I.op i)))
    rw [Finset.sum_add_distrib,← Finset.mul_sum,
      instrument_conservation q p hp hk U Ψ (fun i => Fourier.degree_mono (by omega) (hΨ i)) I,
      instrument_joint_energy] at h
    exact h
  | quantum next ih =>
    intro s r U Ψ hsr hb hf hΨ
    have hr : 1≤r := by change quantumBudget next+1≤r at hb; omega
    have hs : s≤q-1 := by omega
    have h := ih (s+1) (r-1) U (knownQuery n read Ψ) (by omega)
      (by change quantumBudget next+1≤r at hb; omega) hf (known_query_degree n s read Ψ hΨ)
    have hi := known_query_potential_increment n q read p hp hk Ψ
      (fun i => Fourier.degree_mono hs (hΨ i)) U
    rw [known_query_energy] at h
    have he : ((r-1 : ℕ) : ℝ)+1=(r : ℝ) := by exact_mod_cast Nat.sub_add_cancel hr
    change mass true q p read next (knownQuery n read Ψ) ≤ _
    calc
      _ ≤ potential q p U (knownQuery n read Ψ)+((r-1 : ℕ) : ℝ)*jointEnergy p Ψ := h
      _ ≤ (potential q p U Ψ+jointEnergy p Ψ)+((r-1 : ℕ) : ℝ)*jointEnergy p Ψ := add_le_add_left hi _
      _ = _ := by rw [← he]; ring
  | check mark a y next ih =>
    intro s r U Ψ hsr hb hf hΨ
    have hb' (b : Bool) : quantumBudget (next b)≤r :=
      le_trans (Finset.le_sup (f := fun b => quantumBudget (next b)) (Finset.mem_univ b)) hb
    cases hread : read a with
    | inl z =>
      have hf' : Fresh read (next (decide (z=y))) U := by simpa only [Fresh,hread] using hf
      simpa only [mass,hread] using ih (decide (z=y)) s r U Ψ hsr (hb' _) hf' hΨ
    | inr b =>
      have hf' : y∉U b ∧ Fresh read (next false) (Function.update U b (insert y (U b))) := by
        simpa only [Fresh,hread] using hf
      have h := ih false s r (Function.update U b (insert y (U b))) Ψ hsr (hb' _) hf'.2 hΨ
      have hd := potential_update_drop q p U b y hf'.1 Ψ
      change potential q p U Ψ-potential q p (Function.update U b (insert y (U b))) Ψ=nodeMass q p b y Ψ at hd
      simp only [mass,hread,Bool.true_or,if_true]
      linarith

theorem lemmaM {n s q : ℕ} (hs : s≤q) (p : (X → Y) → ℝ)
    (hp : Fourier.probability p) (hk : Fourier.KWise (2*q) p)
    (read : A → Y ⊕ X) (t : Circuit A Y n) (hb : quantumBudget t≤q-s)
    (hf : Fresh read t (fun _ => ∅))
    (Ψ : (X → Y) → Fin (queryDimension A Y n) → ℂ)
    (hΨ : ∀ i,(fun F => Ψ F i)∈Fourier.Vq s) :
    mass true q p read t Ψ ≤ (q : ℝ)*jointEnergy p Ψ := by
  have h := mass_budget q p hp hk read t s (q-s) (fun _ => ∅) Ψ (by omega) hb hf hΨ
  have hr := root_degree_bound hs p hp hk Ψ hΨ
  have he : (s : ℝ)+((q-s : ℕ) : ℝ)=(q : ℝ) := by exact_mod_cast Nat.add_sub_of_le hs
  calc
    _ ≤ potential q p (fun _ => ∅) Ψ+((q-s : ℕ) : ℝ)*jointEnergy p Ψ := h
    _ ≤ (s : ℝ)*jointEnergy p Ψ+((q-s : ℕ) : ℝ)*jointEnergy p Ψ := add_le_add_left hr _
    _ = _ := by rw [← he]; ring

theorem lemmaM_subset {n s q : ℕ} (hs : s≤q) (p : (X → Y) → ℝ)
    (hp : Fourier.probability p) (hk : Fourier.KWise (2*q) p)
    (read : A → Y ⊕ X) (t : Circuit A Y n) (hb : quantumBudget t≤q-s)
    (hf : Fresh read t (fun _ => ∅))
    (Ψ : (X → Y) → Fin (queryDimension A Y n) → ℂ)
    (hΨ : ∀ i,(fun F => Ψ F i)∈Fourier.Vq s) :
    mass false q p read t Ψ ≤ (q : ℝ)*jointEnergy p Ψ :=
  le_trans (subset_mass_le q p hp.1 read t Ψ) (lemmaM hs p hp hk read t hb hf Ψ hΨ)

end MAC.Interleaved
