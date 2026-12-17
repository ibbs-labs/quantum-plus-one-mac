module

public import Proofs.AttackLibrary.AttackAssembly.QueryEigen
public import Proofs.AttackLibrary.AttackAssembly.Pure

@[expose] public section

open scoped BigOperators ComplexOrder InnerProductSpace
open Finset Matrix AttackSigning
noncomputable section
namespace AttackAssembly
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [AddCommGroup Y] {q n : ℕ}

def memoryState (x0 : X) (a : Fin n → ℂ) : Hilbert X Y n :=
  ∑ b, a b • EuclideanSpace.single (memoryIndex (Y:=Y) x0 b) 1

def circuitGates (U : ℕ → Hilbert X Y n ≃ₗᵢ[ℂ] Hilbert X Y n)
    (k : Fin (q+1)) : Hilbert X Y n ≃ₗᵢ[ℂ] Hilbert X Y n :=
  if k.val=0 then U 0 else (U (k.val-1)).symm.trans (U k.val)

theorem runVector_circuit (s : Strategy X Y q n) (x0 : X) (a : Fin n → ℂ)
    (U : ℕ → Hilbert X Y n ≃ₗᵢ[ℂ] Hilbert X Y n)
    (hg : s.gates = circuitGates U) (F : Key X Y) (phase : ℕ → Fin n → ℂ)
    (he : ∀ k, k<q → ∀ b,
      oracle X Y n F (U k (EuclideanSpace.single (memoryIndex (Y:=Y) x0 b) 1)) =
        phase k b • U k (EuclideanSpace.single (memoryIndex (Y:=Y) x0 b) 1))
    (k : ℕ) (hk : k≤q) :
    runVector s F (memoryState x0 a) k hk =
      U k (memoryState x0 (fun b => a b * ∏ j ∈ range k, phase j b)) := by
  induction k with
  | zero => simp [runVector,hg,circuitGates]
  | succ k ih =>
    rw [runVector,hg]
    simp only [circuitGates,Fin.val_mk,Nat.add_eq_zero_iff,Nat.one_ne_zero,and_false,
      ↓reduceIte,Nat.add_sub_cancel,LinearIsometryEquiv.trans_apply]
    rw [ih (by omega)]
    have hor : oracle X Y n F
        (U k (memoryState x0 (fun b => a b * ∏ j ∈ range k, phase j b))) =
        U k (memoryState x0 (fun b => a b * ∏ j ∈ range (k+1), phase j b)) := by
      simp only [memoryState,map_sum,map_smul,prod_range_succ]
      apply sum_congr rfl
      intro b _
      rw [he k (by omega) b,smul_smul]
      congr 1
      ring
    rw [hor,LinearIsometryEquiv.symm_apply_apply]

theorem finalVector_circuit (s : Strategy X Y q n) (x0 : X) (a : Fin n → ℂ)
    (U : ℕ → Hilbert X Y n ≃ₗᵢ[ℂ] Hilbert X Y n)
    (hg : s.gates = circuitGates U) (F : Key X Y) (phase : ℕ → Fin n → ℂ)
    (he : ∀ k, k<q → ∀ b,
      oracle X Y n F (U k (EuclideanSpace.single (memoryIndex (Y:=Y) x0 b) 1)) =
        phase k b • U k (EuclideanSpace.single (memoryIndex (Y:=Y) x0 b) 1))
    (hq : U q = LinearIsometryEquiv.refl ℂ _) :
    runVector s F (memoryState x0 a) q (le_refl q) =
      memoryState x0 (fun b => a b * ∏ j ∈ range q, phase j b) := by
  rw [runVector_circuit s x0 a U hg F phase he q (le_refl q),hq]
  rfl

end AttackAssembly
