module

public import Proofs.MAC.Conditioning

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace MAC
open Moments
variable {X Y V : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [AddCommGroup V] [Module ℝ V]

theorem conditioned_expectation (p : (X → Y) → ℝ) (a : X) (y : Y)
    (h : ({x : X // x ≠ a} → Y) → V) :
    finiteExpectation (conditioned p a y) h = (Fintype.card Y : ℝ) •
      finiteExpectation p (fun F => if F a = y then h (outside a F) else 0) := by
  simp only [finiteExpectation,conditioned,mul_smul,Finset.sum_smul,ite_smul,zero_smul,
    ← Finset.smul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro F _
  by_cases ha : F a = y <;> simp [ha]

theorem local_event_decoupling (p : (X → Y) → ℝ) (hp : probabilityWeight p)
    (k : ℕ) (hk : KWiseUniform (k+1) p) (a : X) (y : Y)
    (h : ({x : X // x ≠ a} → Y) → V)
    (hdep : ∃ S : Finset {x : X // x ≠ a}, S.card ≤ k ∧ DependsOn S h) :
    finiteExpectation p (fun F => if F a = y then h (outside a F) else 0) =
      (1 / (Fintype.card Y : ℝ)) • finiteExpectation p (fun F => h (outside a F)) := by
  haveI : Nonempty Y := ⟨y⟩
  have hm : (Fintype.card Y : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  let U := finiteExpectation (uniformWeight (A:=({x : X // x ≠ a} → Y))) h
  have he (z : Y) : finiteExpectation p (fun F => if F a = z then h (outside a F) else 0) =
      (1 / (Fintype.card Y : ℝ)) • U := by
    have ht := finite_expectation_transfer k (conditioned p a z)
      (conditioned_probability p hp (k+1) hk (by omega) a z)
      (conditioned_kwise p k hk a z) h hdep
    rw [conditioned_expectation] at ht
    have ht' := congrArg (fun v : V => (1 / (Fintype.card Y : ℝ)) • v) ht
    simpa only [smul_smul,one_div,inv_mul_cancel₀ hm,one_smul] using ht'
  have hall : finiteExpectation p (fun F => h (outside a F)) = U := by
    calc
      _ = ∑ z : Y, finiteExpectation p (fun F => if F a = z then h (outside a F) else 0) := by
        simp only [finiteExpectation,smul_ite,smul_zero]
        rw [Finset.sum_comm]
        simp
      _ = ∑ _z : Y, (1 / (Fintype.card Y : ℝ)) • U := by simp_rw [he]
      _ = U := by
        simp only [Finset.sum_const,Finset.card_univ]
        rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
        simp [hm]
  rw [he y,hall]

def fill (a : X) (y : Y) (g : {x : X // x ≠ a} → Y) : X → Y :=
  fun x => if hx : x = a then y else g ⟨x,hx⟩

theorem coordinate_event_decoupling (p : (X → Y) → ℝ) (hp : probabilityWeight p)
    (k : ℕ) (hk : KWiseUniform (k+1) p) (a : X) (y : Y) (f : (X → Y) → V)
    (S : Finset X) (hS : S.card ≤ k) (ha : a ∉ S) (hd : DependsOn S f) :
    finiteExpectation p (fun F => if F a = y then f F else 0) =
      (1 / (Fintype.card Y : ℝ)) • finiteExpectation p f := by
  let h := fun g => f (fill a y g)
  have hF (F : X → Y) : h (outside a F) = f F := by
    apply hd
    intro x hx
    have hxa : x ≠ a := fun e => ha (e ▸ hx)
    simp [fill,outside,hxa]
  have hdep : ∃ T : Finset {x : X // x ≠ a}, T.card ≤ k ∧ DependsOn T h := by
    refine ⟨S.subtype (fun x => x ≠ a),?_,?_⟩
    · rw [Finset.card_subtype]
      exact (Finset.card_filter_le _ _).trans hS
    · intro g j hj
      apply hd
      intro x hx
      have hxa : x ≠ a := fun e => ha (e ▸ hx)
      simpa [fill,hxa] using hj ⟨x,hxa⟩ (by simpa using hx)
  have H := local_event_decoupling p hp k hk a y h hdep
  simpa only [hF] using H

end MAC
