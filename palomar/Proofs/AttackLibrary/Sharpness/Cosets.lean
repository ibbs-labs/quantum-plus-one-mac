module

public import Proofs.AttackLibrary.Sharpness.DualDistance
public import Proofs.AttackLibrary.AttackSigning.QueryDegree
public import Mathlib.Tactic.Abel

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace Sharpness
open AttackSigning
variable {X Y : Type} [Fintype X] [Fintype Y]
  [AddCommGroup Y]

def cosetDistribution (C : AddSubgroup (X → Y)) (a : X → Y) : KeyDistribution X Y :=
  ⟨cosetMass C a, (coset_probability C a).1, (coset_probability C a).2⟩

theorem marginal_coset_sum (C : AddSubgroup (X → Y)) (a : X → Y)
    (S : Finset X) (y : ↥S → Y) :
    AttackFourier.marginal S (cosetMass C a) y =
      ∑ c : C, if AttackFourier.restrict S (a+c.val)=y then (1/(Fintype.card C : ℝ)) else 0 := by
  have h := coset_expectation C a (fun F => if AttackFourier.restrict S F=y then (1:ℝ) else 0)
  simpa [AttackFourier.expectation, AttackFourier.marginal, AttackFourier.uniform, mul_ite] using h

theorem marginal_coset_shift (C : AddSubgroup (X → Y)) (a : X → Y)
    (S : Finset X) (y : ↥S → Y) :
    AttackFourier.marginal S (cosetMass C a) y =
      AttackFourier.marginal S (cosetMass C 0) (y - AttackFourier.restrict S a) := by
  rw [marginal_coset_sum, marginal_coset_sum]
  apply Finset.sum_congr rfl
  intro c hc
  have hr : AttackFourier.restrict S (a+c.val) = AttackFourier.restrict S a + AttackFourier.restrict S c.val := rfl
  have he : AttackFourier.restrict S (a+c.val)=y ↔
      AttackFourier.restrict S c.val = y - AttackFourier.restrict S a := by
    rw [hr, eq_sub_iff_add_eq, add_comm]
  simp only [zero_add, he]

theorem coset_kwise (C : AddSubgroup (X → Y)) (a : X → Y) (t : ℕ) :
    AttackFourier.KWise t (cosetMass C a) ↔ AttackFourier.KWise t (cosetMass C 0) := by
  constructor
  · intro h S hS y
    have hh := h S hS (y+AttackFourier.restrict S a)
    rw [marginal_coset_shift] at hh
    simpa only [add_sub_cancel_right] using hh
  · intro h S hS y
    rw [marginal_coset_shift]
    exact h S hS _

theorem coset_dual_distance (C : AddSubgroup (X → Y)) (a : X → Y) (t : ℕ) :
    AttackFourier.KWise t (cosetMass C a) ↔
      ∀ ψ : AttackFourier.CharacterFamily X Y, annihilates C ψ → ψ ≠ 1 → t+1 ≤ AttackFourier.charWeight ψ := by
  rw [coset_kwise, dual_distance]

def outputShift (a : X → Y) (q : ℕ) : Output X Y q ≃ Output X Y q where
  toFun o i := ((o i).1, (o i).2 + a (o i).1)
  invFun o i := ((o i).1, (o i).2 - a (o i).1)
  left_inv o := by funext i; simp
  right_inv o := by funext i; simp

theorem wins_shift (a F : X → Y) (q : ℕ) (o : Output X Y q) :
    wins X Y q (a+F) (outputShift a q o) ↔ wins X Y q F o := by
  simp only [wins, outputShift, Equiv.coe_fn_mk, Pi.add_apply]
  constructor
  · rintro ⟨hi,he⟩
    refine ⟨hi,fun i => ?_⟩
    have hh := he i
    exact add_left_cancel (hh.trans (add_comm _ _))
  · rintro ⟨hi,he⟩
    exact ⟨hi,fun i => by rw [he i,add_comm]⟩

theorem unitaryMatrix_trans {n : ℕ}
    (U V : Hilbert X Y n ≃ₗᵢ[ℂ] Hilbert X Y n) :
    unitaryMatrix X Y (U.trans V) = unitaryMatrix X Y V * unitaryMatrix X Y U := by
  ext i j
  exact unitary_coordinates V (U (EuclideanSpace.single j 1)) i

theorem conjugate_trans {n : ℕ}
    (U V : Hilbert X Y n ≃ₗᵢ[ℂ] Hilbert X Y n)
    (ρ : Matrix (Register X Y n) (Register X Y n) ℂ) :
    conjugate X Y (U.trans V) ρ = conjugate X Y V (conjugate X Y U ρ) := by
  simp only [conjugate, unitaryMatrix_trans, Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem oracle_cancel_shift (a F : X → Y) (n : ℕ) :
    (oracle X Y n (a+F)).trans (oracle X Y n (-a)) = oracle X Y n F := by
  ext v i
  simp [oracle, LinearIsometryEquiv.piLpCongrLeft_apply, oraclePermutation,
    LinearEquiv.piCongrLeft', Equiv.piCongrLeft', sub_eq_add_neg, add_assoc, add_left_comm]

def shiftStrategy {q n : ℕ} (a : X → Y) (s : Strategy X Y q n) : Strategy X Y q n where
  initial := s.initial
  gates k := if k.val=0 then s.gates k else (oracle X Y n (-a)).trans (s.gates k)
  measurement o := s.measurement ((outputShift a q).symm o)
  measurement_positive o := s.measurement_positive _
  measurement_complete := by
    rw [Equiv.sum_comp (outputShift a q).symm s.measurement]
    exact s.measurement_complete

theorem shifted_runState {q n : ℕ} (a F : X → Y) (s : Strategy X Y q n)
    (k : ℕ) (hk : k ≤ q) :
    runState X Y (shiftStrategy a s) (a+F) k hk = runState X Y s F k hk := by
  induction k with
  | zero => simp [runState, shiftStrategy]
  | succ k ih =>
    simp only [runState]
    rw [ih (Nat.le_of_succ_le hk)]
    change conjugate X Y ((oracle X Y n (-a)).trans (s.gates ⟨k+1, _⟩))
      (conjugate X Y (oracle X Y n (a+F)) (runState X Y s F k _)) = _
    rw [conjugate_trans, ← conjugate_trans (oracle X Y n (a+F)) (oracle X Y n (-a)),
      oracle_cancel_shift]

theorem shifted_outcome {q n : ℕ} (a F : X → Y) (s : Strategy X Y q n)
    (o : Output X Y q) :
    outcomeProbability X Y (shiftStrategy a s) (a+F) (outputShift a q o) =
      outcomeProbability X Y s F o := by
  simp only [outcomeProbability, finalState, shifted_runState]
  simp [shiftStrategy]

def payoff {q n : ℕ} (p : KeyDistribution X Y) (s : Strategy X Y q n)
    (W : Key X Y → Output X Y q → ℝ) : ℝ :=
  ∑ F, p.mass F * ∑ o, W F o * outcomeProbability X Y s F o

theorem coset_payoff_transport {q n : ℕ} (C : AddSubgroup (X → Y)) (a : X → Y)
    (s : Strategy X Y q n) (W : Key X Y → Output X Y q → ℝ)
    (hW : ∀ F o, W (a+F) (outputShift a q o) = W F o) :
    payoff (cosetDistribution C a) (shiftStrategy a s) W =
      payoff (cosetDistribution C 0) s W := by
  change AttackFourier.expectation (cosetMass C a)
    (fun F => ∑ o, W F o * outcomeProbability X Y (shiftStrategy a s) F o) =
    AttackFourier.expectation (cosetMass C 0)
    (fun F => ∑ o, W F o * outcomeProbability X Y s F o)
  rw [coset_expectation, coset_expectation]
  apply Finset.sum_congr rfl
  intro c hc
  simp only [zero_add]
  congr 1
  rw [← Equiv.sum_comp (outputShift a q)]
  simp only [hW, shifted_outcome]

theorem coset_success_transport {q n : ℕ} (C : AddSubgroup (X → Y)) (a : X → Y)
    (s : Strategy X Y q n) :
    success X Y (cosetDistribution C a) (shiftStrategy a s) =
      success X Y (cosetDistribution C 0) s := by
  have h := coset_payoff_transport C a s
    (fun F o => if wins X Y q F o then 1 else 0)
    (by intro F o; simp only [wins_shift])
  simpa only [payoff, success, ite_mul, one_mul, zero_mul] using h

theorem coset_payoff_between {q n : ℕ} (C : AddSubgroup (X → Y)) (a b : X → Y)
    (s : Strategy X Y q n) (W : Key X Y → Output X Y q → ℝ)
    (hW : ∀ F o, W (a+F) (outputShift a q o) = W F o) :
    payoff (cosetDistribution C (a+b)) (shiftStrategy a s) W =
      payoff (cosetDistribution C b) s W := by
  change AttackFourier.expectation (cosetMass C (a+b))
    (fun F => ∑ o, W F o * outcomeProbability X Y (shiftStrategy a s) F o) =
    AttackFourier.expectation (cosetMass C b)
    (fun F => ∑ o, W F o * outcomeProbability X Y s F o)
  rw [coset_expectation, coset_expectation]
  apply Finset.sum_congr rfl
  intro c hc
  dsimp only
  rw [add_assoc]
  congr 1
  rw [← Equiv.sum_comp (outputShift a q)]
  simp only [hW, shifted_outcome]

def payoffValues (p : KeyDistribution X Y) (q : ℕ)
    (W : Key X Y → Output X Y q → ℝ) : Set ℝ :=
  {r | r=0 ∨ ∃ n, ∃ s : Strategy X Y q n, r = payoff p s W}

theorem coset_payoff_values (C : AddSubgroup (X → Y)) (a : X → Y) (q : ℕ)
    (W : Key X Y → Output X Y q → ℝ)
    (hW : ∀ b F o, W (b+F) (outputShift b q o) = W F o) :
    payoffValues (cosetDistribution C a) q W = payoffValues (cosetDistribution C 0) q W := by
  ext r
  constructor
  · rintro (hr | ⟨n,s,hr⟩)
    · exact Or.inl hr
    · refine Or.inr ⟨n,shiftStrategy (-a) s,?_⟩
      have h := coset_payoff_between C (-a) a s W (hW (-a))
      simpa only [neg_add_cancel] using hr.trans h.symm
  · rintro (hr | ⟨n,s,hr⟩)
    · exact Or.inl hr
    · exact Or.inr ⟨n,shiftStrategy a s,hr.trans (coset_payoff_transport C a s W (hW a)).symm⟩

theorem coset_payoff_optimum (C : AddSubgroup (X → Y)) (a : X → Y) (q : ℕ)
    (W : Key X Y → Output X Y q → ℝ)
    (hW : ∀ b F o, W (b+F) (outputShift b q o) = W F o) :
    sSup (payoffValues (cosetDistribution C a) q W) =
      sSup (payoffValues (cosetDistribution C 0) q W) := by
  rw [coset_payoff_values C a q W hW]

theorem coset_optimum (C : AddSubgroup (X → Y)) (a : X → Y) (q : ℕ) :
    OPT X Y (cosetDistribution C a) q = OPT X Y (cosetDistribution C 0) q := by
  have h := coset_payoff_optimum C a q
    (fun F o => if wins X Y q F o then 1 else 0)
    (by intro b F o; simp only [wins_shift])
  simpa only [OPT, achievable, payoffValues, payoff, success, ite_mul, one_mul, zero_mul] using h

def correctnessFlags (F : X → Y) {q : ℕ} (o : Output X Y q) : Fin (q+1) → Prop :=
  fun i => F (o i).1 = (o i).2

theorem correctnessFlags_shift (a F : X → Y) {q : ℕ} (o : Output X Y q) :
    correctnessFlags (a+F) (outputShift a q o) = correctnessFlags F o := by
  funext i
  apply propext
  change a (o i).1 + F (o i).1 = (o i).2 + a (o i).1 ↔ F (o i).1 = (o i).2
  rw [add_comm ((o i).2) (a (o i).1), add_left_cancel_iff]

theorem correctness_only_optimum (C : AddSubgroup (X → Y)) (a : X → Y) (q : ℕ)
    (R : (Fin (q+1) → Prop) → ℝ) :
    sSup (payoffValues (cosetDistribution C a) q (fun F o => R (correctnessFlags F o))) =
      sSup (payoffValues (cosetDistribution C 0) q (fun F o => R (correctnessFlags F o))) := by
  apply coset_payoff_optimum
  intro b F o
  rw [correctnessFlags_shift]

end Sharpness
