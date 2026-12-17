module

public import Bridges.PostSigning.Tensor
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

open scoped BigOperators ComplexOrder Kronecker
open Matrix
noncomputable section
attribute [local instance] Classical.propDecidable
namespace BridgeMAC2

theorem tensorLift_equiv {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] (e : γ ≃ α × β) (π : α ≃ α) :
    tensorLift e (equivMatrix π) =
      equivMatrix ((e.trans (Equiv.prodCongr π (Equiv.refl β))).trans e.symm) := by
  ext i j
  change (if (e i).1 = π (e j).1 then (1:ℂ) else 0) *
      (if (e i).2 = (e j).2 then (1:ℂ) else 0) =
    (if i = e.symm (π (e j).1,(e j).2) then (1:ℂ) else 0)
  simp only [Equiv.eq_symm_apply]
  simp only [Prod.ext_iff]
  split_ifs <;> simp_all

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [AddCommGroup Y]

abbrev enlargedMemory (n : ℕ) := n * Fintype.card (MAC.Signing.Register X Y n)

def purificationIndex (n : ℕ) : MAC.Signing.Register X Y (enlargedMemory (X:=X) (Y:=Y) n) ≃
    MAC.Signing.PurifiedRegister X Y n where
  toFun i := ((i.1,i.2.1,(finProdFinEquiv.symm i.2.2).1),
    (Fintype.equivFin (MAC.Signing.Register X Y n)).symm (finProdFinEquiv.symm i.2.2).2)
  invFun ij := (ij.1.1,ij.1.2.1,finProdFinEquiv (ij.1.2.2,(Fintype.equivFin (MAC.Signing.Register X Y n)) ij.2))
  left_inv := by
    rintro ⟨x,y,k⟩
    simp
    exact finProdFinEquiv.apply_symm_apply k
  right_inv := by rintro ⟨⟨x,y,k⟩,j⟩; simp

theorem challengeOracle_equiv (n : ℕ) (F : X → Y) :
    ChallengeMAC2.oracle X Y n F = equivMatrix (MAC.Signing.oraclePermutation X Y n F) := by
  ext i j
  change (if i.1=j.1 ∧ i.2.1=j.2.1+F j.1 ∧ i.2.2=j.2.2 then (1:ℂ) else 0) =
    (if i=(j.1,j.2.1+F j.1,j.2.2) then (1:ℂ) else 0)
  simp only [Prod.ext_iff]

theorem purification_oracle (n : ℕ) (F : X → Y) :
    ChallengeMAC2.oracle X Y (enlargedMemory (X:=X) (Y:=Y) n) F =
      tensorLift (purificationIndex (X:=X) (Y:=Y) n)
        (MAC.Signing.unitaryMatrix X Y (MAC.Signing.oracle X Y n F)) := by
  simp only [oracle_matrix,challengeOracle_equiv,tensorLift_equiv]
  apply congrArg equivMatrix
  apply Equiv.ext
  intro i
  apply (purificationIndex n).injective
  simp only [Equiv.trans_apply,Equiv.apply_symm_apply]
  rfl

theorem purification_norm {q n : ℕ} (s : MAC.Signing.Strategy X Y q n) :
    ∑ a : MAC.Signing.Register X Y (enlargedMemory (X:=X) (Y:=Y) n),
      Complex.normSq (MacProofs.psdSqrt s.initial.positive (purificationIndex n a).1 (purificationIndex n a).2) = 1 := by
  calc
    _ = ∑ ij : MAC.Signing.PurifiedRegister X Y n, Complex.normSq (MacProofs.psdSqrt s.initial.positive ij.1 ij.2) := by
      apply Fintype.sum_equiv (purificationIndex n)
      intro a
      rfl
    _ = (Matrix.trace (MacProofs.psdSqrt s.initial.positive * (MacProofs.psdSqrt s.initial.positive).conjTranspose)).re := by
      rw [Fintype.sum_prod_type,MAC.Signing.factor_trace]
      simp only [Complex.normSq_eq_norm_sq]
    _ = 1 := by
      rw [(MacProofs.psdSqrt_posSemidef s.initial.positive).isHermitian,MacProofs.psdSqrt_mul_self s.initial.positive,s.initial.trace_one]
      rfl

def purifiedSigning {q n : ℕ} (s : MAC.Signing.Strategy X Y q n) :
    ChallengeMAC2.Signing X Y q (enlargedMemory (X:=X) (Y:=Y) n) where
  initial := pureOn (fun a => MacProofs.psdSqrt s.initial.positive (purificationIndex n a).1 (purificationIndex n a).2)
  positive := pureOn_positive _
  trace_one := by rw [pureOn_trace,purification_norm]; rfl
  unitary i := tensorLift (purificationIndex n) (MAC.Signing.unitaryMatrix X Y (s.gates i))
  left_unitary i := tensorLift_left _ _ (MAC.Signing.unitaryMatrix_star_mul (s.gates i))
  right_unitary i := tensorLift_right _ _ (MAC.Signing.unitaryMatrix_star_mul (s.gates i))

theorem tensorLift_vector {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] (e : γ ≃ α × β)
    (U : Matrix α α ℂ) (A : Matrix α β ℂ) :
    tensorLift e U *ᵥ (fun j => A (e j).1 (e j).2) = fun j => (U*A) (e j).1 (e j).2 := by
  funext j
  exact tensorLift_action e U A j

theorem purifiedSigning_state {q n : ℕ} (s : MAC.Signing.Strategy X Y q n)
    (F : X → Y) (k : ℕ) (hk : k ≤ q) :
    ChallengeMAC2.signingState X Y (purifiedSigning s) F k hk =
      pureOn (fun a => MAC.Signing.vectorMatrix s F k hk (purificationIndex n a).1 (purificationIndex n a).2) := by
  induction k with
  | zero =>
      simp only [ChallengeMAC2.signingState,purifiedSigning,pureOn_mul,
        tensorLift_vector,MAC.Signing.vectorMatrix_zero]
  | succ k ih =>
      rw [ChallengeMAC2.signingState,ih,purification_oracle,MAC.Signing.vectorMatrix_succ]
      change tensorLift _ _ * tensorLift _ _ * pureOn _ * (tensorLift _ _).conjTranspose *
        (tensorLift _ _).conjTranspose = _
      rw [Matrix.mul_assoc (tensorLift _ _) (tensorLift _ _) (pureOn _)]
      rw [Matrix.mul_assoc (tensorLift _ _) _ (tensorLift _ _).conjTranspose]
      rw [pureOn_mul,pureOn_mul,tensorLift_vector,tensorLift_vector]

end BridgeMAC2
end
