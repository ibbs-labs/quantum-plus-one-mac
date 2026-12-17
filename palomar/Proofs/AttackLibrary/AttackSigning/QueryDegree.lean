module

public import Proofs.AttackLibrary.AttackSigning.Basic
public import Proofs.AttackLibrary.AttackFourier.Degree

@[expose] public section

open scoped BigOperators ComplexOrder
noncomputable section
namespace AttackSigning
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [AddCommGroup Y]

theorem constant_degree (k : ℕ) (c : ℂ) : (fun _ : Key X Y => c) ∈ AttackFourier.Vq k := by
  have h : AttackFourier.eval (1 : AttackFourier.CharacterFamily X Y) ∈ AttackFourier.Vq k := by
    apply AttackFourier.eval_mem
    simp [AttackFourier.charWeight, AttackFourier.support]
  have he : c • AttackFourier.eval (1 : AttackFourier.CharacterFamily X Y) = (fun _ => c) := by
    funext F
    simp [AttackFourier.eval]
  rw [← he]
  exact (AttackFourier.Vq k).smul_mem c h

theorem euclidean_sum_apply {I J : Type} [Fintype J] (s : Finset I)
    (v : I → EuclideanSpace ℂ J) (j : J) : (∑ i ∈ s, v i) j = ∑ i ∈ s, v i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [Finset.sum_insert,hi,PiLp.add_apply,ih]

theorem unitary_coordinates {n : ℕ} (U : Hilbert X Y n ≃ₗᵢ[ℂ] Hilbert X Y n)
    (v : Hilbert X Y n) (i : Register X Y n) :
    U v i = ∑ j, (unitaryMatrix X Y U i j) * v j := by
  have he : (∑ j, v j • EuclideanSpace.single j (1 : ℂ)) = v := by
    simpa using (EuclideanSpace.basisFun (Register X Y n) ℂ).sum_repr v
  have h := congrArg (fun w => U w i) he
  simpa [unitaryMatrix, map_sum, map_smul, mul_comm,euclidean_sum_apply,PiLp.smul_apply] using h.symm

theorem gate_preserves_degree {n : ℕ} (k : ℕ)
    (U : Hilbert X Y n ≃ₗᵢ[ℂ] Hilbert X Y n) (v : Key X Y → Hilbert X Y n)
    (hv : ∀ i, (fun F => v F i) ∈ AttackFourier.Vq k) :
    ∀ i, (fun F => U (v F) i) ∈ AttackFourier.Vq k := by
  intro i
  have h : (∑ j, (unitaryMatrix X Y U i j) • (fun F => v F j)) ∈ AttackFourier.Vq k := by
    apply Submodule.sum_mem
    intro j _
    exact (AttackFourier.Vq k).smul_mem _ (hv j)
  have he : (∑ j, (unitaryMatrix X Y U i j) • (fun F => v F j)) =
      (fun F => U (v F) i) := by
    funext F
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,unitary_coordinates]
  rw [he] at h
  exact h

theorem oracle_coordinates {n : ℕ} (F : Key X Y) (v : Hilbert X Y n)
    (i : Register X Y n) : oracle X Y n F v i = v (i.1,i.2.1-F i.1,i.2.2) := rfl

theorem oracle_preserves_degree {n : ℕ} (k : ℕ) (v : Key X Y → Hilbert X Y n)
    (hv : ∀ i, (fun F => v F i) ∈ AttackFourier.Vq k) :
    ∀ i, (fun F => oracle X Y n F (v F) i) ∈ AttackFourier.Vq (k+1) := by
  classical
  intro i
  have hm : (∑ y : Y, fun F => AttackFourier.coordinateIndicator i.1 y F *
      v F (i.1,i.2.1-y,i.2.2)) ∈ AttackFourier.Vq (k+1) := by
    apply Submodule.sum_mem
    intro y _
    simpa [Nat.add_comm] using AttackFourier.degree_mul 1 k _ _
      (AttackFourier.coordinate_indicator_mem i.1 y) (hv (i.1,i.2.1-y,i.2.2))
  have he : (∑ y : Y, fun F => AttackFourier.coordinateIndicator i.1 y F *
      v F (i.1,i.2.1-y,i.2.2)) = (fun F => oracle X Y n F (v F) i) := by
    funext F
    simp [AttackFourier.coordinateIndicator, oracle_coordinates, eq_comm]
  rw [he] at hm
  exact hm

def runVector {q n : ℕ} (s : Strategy X Y q n) (F : Key X Y) (v : Hilbert X Y n) :
    (k : ℕ) → k ≤ q → Hilbert X Y n
  | 0, _ => s.gates ⟨0,Nat.zero_lt_succ q⟩ v
  | k+1, hk => s.gates ⟨k+1,Nat.lt_succ_of_le hk⟩
      (oracle X Y n F (runVector s F v k (Nat.le_of_succ_le hk)))

theorem runVector_degree {q n : ℕ} (s : Strategy X Y q n) (v : Hilbert X Y n)
    (k : ℕ) (hk : k ≤ q) :
    ∀ i, (fun F => runVector s F v k hk i) ∈ AttackFourier.Vq k := by
  induction k with
  | zero => intro i; exact constant_degree (X:=X) (Y:=Y) 0 (s.gates ⟨0,Nat.zero_lt_succ q⟩ v i)
  | succ k ih =>
    exact gate_preserves_degree (k+1) _ _
      (oracle_preserves_degree k _ (ih (Nat.le_of_succ_le hk)))

def weightedLinear (p : KeyDistribution X Y) : (Key X Y → ℂ) →ₗ[ℂ] KeyHilbert X Y p where
  toFun := weighted X Y p
  map_add' f g := by ext F; simp [weighted, mul_add]
  map_smul' c f := by ext F; simp [weighted, mul_left_comm]

theorem weighted_mem_lowDegree (p : KeyDistribution X Y) (k : ℕ)
    (f : Key X Y → ℂ) (hf : f ∈ AttackFourier.Vq k) :
    weighted X Y p f ∈ lowDegree X Y p k := by
  change weightedLinear p f ∈ lowDegree X Y p k
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨χ,hχ,rfl⟩ := hf
    exact character_mem p k χ hχ
  | zero => simpa using (lowDegree X Y p k).zero_mem
  | add f g hf hg ihf ihg => simpa using (lowDegree X Y p k).add_mem ihf ihg
  | smul c f hf ih => simpa using (lowDegree X Y p k).smul_mem c ih

theorem finalVector_lowDegree {q n : ℕ} (p : KeyDistribution X Y) (s : Strategy X Y q n)
    (v : Hilbert X Y n) (i : Register X Y n) :
    weighted X Y p (fun F => runVector s F v q le_rfl i) ∈ lowDegree X Y p q :=
  weighted_mem_lowDegree p q _ (runVector_degree s v q le_rfl i)

end AttackSigning
