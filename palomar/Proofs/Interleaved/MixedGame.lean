module

public import Proofs.Interleaved.Bounds

@[expose] public section

open scoped BigOperators ComplexOrder
open Matrix MAC.Interleaved
noncomputable section
attribute [local instance] Classical.propDecidable
namespace BridgeMAC3
open ChallengeMAC3
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [AddCommGroup Y]

theorem split_win {d t N : ℕ} (q : ℕ) (T : InterleavedTree X Y d t N)
    (F : X → Y) (A : Finset (X × Y)) {ι : Type} [Fintype ι]
    (ρ : ι → Matrix (Fin d) (Fin d) ℂ) :
    newWinMass q ∅ T F A (∑ i, ρ i) = ∑ i, newWinMass q ∅ T F A (ρ i) := by
  induction T generalizing A with
  | stop => by_cases h : q+1 ≤ A.card <;> simp [newWinMass,h,Matrix.trace_sum]
  | instrument k dims K c next ih =>
    simp only [newWinMass,Matrix.mul_sum,Matrix.sum_mul]
    simp_rw [ih]
    exact Finset.sum_comm
  | sign m e next ih =>
    simp only [newWinMass,Matrix.mul_sum,Matrix.sum_mul]
    exact ih _ _
  | verify pair a b ia ib =>
    by_cases h : F pair.1 = pair.2
    · simpa only [newWinMass,if_pos h] using ib (A:=if pair.1 ∈ (∅ : Finset X) then A else insert pair A) ρ
    · simpa only [newWinMass,if_neg h] using ia (A:=A) ρ

def col {q N : ℕ} (S : InterleavedStrategy (X:=X) (Y:=Y) q N) (j : Fin S.memory) :=
  fun i => MacProofs.psdSqrt S.positive i j

theorem split_game (p : KeyDistribution X Y) {q N : ℕ} (S : InterleavedStrategy (X:=X) (Y:=Y) q N) :
    interleavedWin p S = ∑ j, ∑ F,p.mass F * newWinMass q ∅ S.tree F ∅ (pureDensity (col S j)) := by
  unfold interleavedWin interleavedPerKeyWin
  have he : S.initial = ∑ j, pureDensity (col S j) := (psd_columns _ S.positive).symm
  simp_rw [he,split_win,Finset.mul_sum]
  exact Finset.sum_comm

theorem norm_col {q N : ℕ} (S : InterleavedStrategy (X:=X) (Y:=Y) q N) :
    ∑ j, normSq (col S j) = 1 := by
  have h := congrArg (fun M => (Matrix.trace M).re) (psd_columns _ S.positive)
  simp only [Matrix.trace_sum,Complex.re_sum,trace_pure,S.trace_one,Complex.one_re] at h
  exact h

theorem column_norm (p : KeyDistribution X Y) {d : ℕ} (v : Fin d → ℂ) :
    inputNormSq X Y p (fun _ => v) = normSq v := by
  simp only [inputNormSq,← Finset.sum_mul,p.total,one_mul]

theorem gameCap (p : KeyDistribution X Y) (q N : ℕ) (hp : KWise X Y (2*q+1) p.mass)
    (S : InterleavedStrategy (X:=X) (Y:=Y) q N) (C : ℝ) (hc : Bound q C) :
    interleavedWin p S ≤ min 1 (C * (N-q:ℕ) / Fintype.card Y) := by
  rw [split_game]
  have hl (j : Fin S.memory) : lowInput X Y p 0 S.memory (fun _ => col S j) := by
    intro i
    have hu := (constant_lowInput X Y p 0 S.memory) i
    have h := Submodule.smul_mem _ (col S j i) hu
    simpa [weighted,mul_comm,mul_assoc] using! h
  refine le_trans (b:=∑ j, min 1 (C * (N-q:ℕ) / Fintype.card Y) * normSq (col S j)) (Finset.sum_le_sum (fun j _ => ?_)) ?_
  · have b := viaH ∅ (Function.Embedding.refl X) (Sum.inr : X → Y ⊕ X) (by intro x; simp) p q 0 S.memory N
      (Nat.zero_le _) hp (fun _ => col S j) (hl j) S.tree C hc
    rw [column_norm] at b
    exact b
  · rw [← Finset.mul_sum,norm_col,mul_one]

theorem average_bounds (p : KeyDistribution X Y) {q N d : ℕ} (T : InterleavedTree X Y d q N)
    (v : Fin d → ℂ) :
    0 ≤ (∑ F,p.mass F * newWinMass q ∅ T F ∅ (pureDensity v)) ∧
    (∑ F,p.mass F * newWinMass q ∅ T F ∅ (pureDensity v)) ≤ normSq v := by
  have h (F : X → Y) := key_bounds ∅ (Function.Embedding.refl X) (Sum.inr : X → Y ⊕ X)
    (by intro x; simp) q T F v
  refine ⟨Finset.sum_nonneg (fun F _ => mul_nonneg (p.nonneg F) (h F).1),?_⟩
  exact (Finset.sum_le_sum (s:=Finset.univ) (fun F _ => mul_le_mul_of_nonneg_left (h F).2.1 (p.nonneg F))).trans_eq
    (column_norm p v)
end BridgeMAC3
open scoped BigOperators ComplexOrder
noncomputable section
attribute [local instance] Classical.propDecidable
namespace SolutionMAC3
open ChallengeMAC3 BridgeMAC3
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [AddCommGroup Y]

theorem theoremC_game (p : KeyDistribution X Y) (q N : ℕ)
    (hp : KWise X Y (2*q+1) p.mass) (S : InterleavedStrategy (X:=X) (Y:=Y) q N) :
    interleavedWin p S ≤ min 1 (K q * (N-q:ℕ) / Fintype.card Y) := by
  have h := gameCap p q N hp S _ (MAC.Interleaved.H_K q)
  rwa [K_eq] at h

theorem theoremC_game_Kstar (p : KeyDistribution X Y) (q N : ℕ)
    (hp : KWise X Y (2*q+1) p.mass) (S : InterleavedStrategy (X:=X) (Y:=Y) q N) :
    interleavedWin p S ≤ min 1 (Kstar q * (N-q:ℕ) / Fintype.card Y) := by
  have h := gameCap p q N hp S _ (MAC.Interleaved.H_Kstar q)
  rwa [Kstar_eq] at h

theorem sanity_probability_direction (p : KeyDistribution X Y) (q N : ℕ)
    (S : InterleavedStrategy (X:=X) (Y:=Y) q N) :
    0 ≤ interleavedWin p S ∧ interleavedWin p S ≤ 1 := by
  rw [split_game]
  exact ⟨Finset.sum_nonneg (fun j _ => (average_bounds p S.tree (col S j)).1),
    (Finset.sum_le_sum (fun j _ => (average_bounds p S.tree (col S j)).2)).trans_eq (norm_col S)⟩

end SolutionMAC3
