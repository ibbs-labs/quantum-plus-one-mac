module

public import Proofs.MAC.PermutationPotential

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace MAC.Interleaved
open Coefficients
variable {X Y : Type} [Fintype X] [Fintype Y] [AddCommGroup Y]

abbrev queryDimension (X Y : Type) [Fintype X] [Fintype Y] (n : ℕ) :=
  Fintype.card (Signing.Register X Y n)

def queryBack (n : ℕ) (F : X → Y) : Equiv (Fin (queryDimension X Y n)) (Fin (queryDimension X Y n)) :=
  (Fintype.equivFin (Signing.Register X Y n)).symm.trans
    ((Signing.oraclePermutation X Y n F).symm.trans (Fintype.equivFin (Signing.Register X Y n)))

def queryAddress (n : ℕ) (i : Fin (queryDimension X Y n)) : Option X :=
  some (((Fintype.equivFin (Signing.Register X Y n)).symm i).1)

def quantumQuery (n : ℕ) (Ψ : (X → Y) → Fin (queryDimension X Y n) → ℂ) :=
  permuteInput (queryBack n) Ψ

theorem query_matches_oracle (n : ℕ) (Ψ : (X → Y) → Fin (queryDimension X Y n) → ℂ)
    (F : X → Y) (i : Fin (queryDimension X Y n)) :
    quantumQuery n Ψ F i = Signing.oracle X Y n F
      ((WithLp.equiv 2 _).symm (fun r => Ψ F (Fintype.equivFin (Signing.Register X Y n) r)))
      ((Fintype.equivFin (Signing.Register X Y n)).symm i) := rfl

theorem query_local (n : ℕ) (b : X) (F : X → Y) (i : Fin (queryDimension X Y n))
    (hi : queryAddress (Y := Y) n i≠some b) (y : Y) :
    queryBack n (Function.update F b y) i=queryBack n F i := by
  have h : ((Fintype.equivFin (Signing.Register X Y n)).symm i).1≠b := by
    simpa only [queryAddress,ne_eq,Option.some.injEq] using hi
  simp [queryBack,Signing.oraclePermutation,Function.update_of_ne h]

theorem query_degree (n k : ℕ) (Ψ : (X → Y) → Fin (queryDimension X Y n) → ℂ)
    (hΨ : ∀ i,(fun F => Ψ F i)∈Fourier.Vq k) :
    ∀ i,(fun F => quantumQuery n Ψ F i)∈Fourier.Vq (k+1) := by
  intro i
  have h := Signing.oracle_preserves_degree k
    (fun F => (WithLp.equiv 2 _).symm (fun r => Ψ F (Fintype.equivFin (Signing.Register X Y n) r)))
    (fun r => hΨ (Fintype.equivFin (Signing.Register X Y n) r))
    ((Fintype.equivFin (Signing.Register X Y n)).symm i)
  exact h

theorem potential_zero {d : ℕ} (p : (X → Y) → ℝ) (U : X → Finset Y)
    (Ψ : (X → Y) → Fin d → ℂ) : potential 0 p U Ψ=0 := by
  simp [potential,coordinatePotential,Bounds.containing_set_zero,Bounds.part_empty,energy]

theorem query_potential_increment (n q : ℕ) (p : (X → Y) → ℝ)
    (hp : Fourier.probability p) (hk : Fourier.KWise (2*q) p)
    (Ψ : (X → Y) → Fin (queryDimension X Y n) → ℂ)
    (hΨ : ∀ i,(fun F => Ψ F i)∈Fourier.Vq (q-1)) (U : X → Finset Y) :
    potential q p U (quantumQuery n Ψ) ≤ potential q p U Ψ+jointEnergy p Ψ := by
  by_cases hq : q=0
  · subst q
    rw [potential_zero,potential_zero,zero_add,jointEnergy_eq]
    exact Finset.sum_nonneg (fun F _ => mul_nonneg (hp.1 F) (energy_nonneg _))
  · have hq1 : 1≤q := by omega
    apply permutation_potential_increment q p hp hk (queryAddress n) (queryBack n) Ψ
    · intro i; exact Fourier.degree_mono (Nat.sub_le q 1) (hΨ i)
    · simpa only [Nat.sub_add_cancel hq1] using! query_degree n (q-1) Ψ hΨ
    · exact query_local n

end MAC.Interleaved
