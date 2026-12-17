module

public import Proofs.MAC.LearningMemory

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace MAC.Learning
variable {X Y : Type} [Fintype X] [Fintype Y] [AddCommGroup Y]

def prepare {q : ℕ} (x₀ : X) (a : Fin q → X) (k : ℕ) :
    AttackSigning.Register X Y (memorySize q Y) ≃ AttackSigning.Register X Y (memorySize q Y) :=
  if h : k<q then Equiv.prodCongr (Equiv.swap x₀ (a ⟨k,h⟩)) (Equiv.refl _) else Equiv.refl _

theorem prepare_basis {q : ℕ} (x₀ : X) (a : Fin q → X) (j : Fin q) (y : Y) (t : Memory q Y) :
    prepare x₀ a j.val (basisIndex x₀ y t) = basisIndex (a j) y t := by
  simp [prepare,j.isLt,basisIndex]

theorem prepare_symm_basis {q : ℕ} (x₀ : X) (a : Fin q → X) (j : Fin q) (y : Y) (t : Memory q Y) :
    (prepare x₀ a j.val).symm (basisIndex (a j) y t) = basisIndex x₀ y t := by
  apply (prepare x₀ a j.val).injective
  simp only [Equiv.apply_symm_apply,prepare_basis]

def gateEquiv {q : ℕ} (x₀ : X) (a : Fin q → X) (k : Fin (q+1)) :
    AttackSigning.Register X Y (memorySize q Y) ≃ AttackSigning.Register X Y (memorySize q Y) :=
  if h : k.val=0 then prepare x₀ a 0 else
    ((prepare x₀ a (k.val-1)).symm.trans (store ⟨k.val-1,by omega⟩)).trans (prepare x₀ a k.val)

def gate {q : ℕ} (x₀ : X) (a : Fin q → X) (k : Fin (q+1)) :
    AttackSigning.Hilbert X Y (memorySize q Y) ≃ₗᵢ[ℂ] AttackSigning.Hilbert X Y (memorySize q Y) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (gateEquiv (Y := Y) x₀ a k)

theorem gate_basis {q : ℕ} (x₀ : X) (a : Fin q → X) (k : Fin (q+1))
    (i : AttackSigning.Register X Y (memorySize q Y)) :
    gate x₀ a k (EuclideanSpace.single i 1) = EuclideanSpace.single (gateEquiv x₀ a k i) 1 := by
  exact EuclideanSpace.piLpCongrLeft_single _ _ _

theorem learns {q : ℕ} (x₀ : X) (a : Fin q → X)
    (s : AttackSigning.Strategy X Y q (memorySize q Y))
    (hg : s.gates = gate x₀ a) (F : X → Y) (k : ℕ) (hk : k≤q) :
    AttackSigning.runVector s F (EuclideanSpace.single (basisIndex x₀ 0 (0 : Memory q Y)) 1) k hk =
      EuclideanSpace.single (prepare x₀ a k (basisIndex x₀ 0 (learned a F k))) 1 := by
  induction k with
  | zero => simp [AttackSigning.runVector,hg,gate_basis,gateEquiv,learned_zero]
  | succ k ih =>
    have hlt : k<q := by omega
    rw [AttackSigning.runVector,ih (by omega),hg]
    rw [prepare_basis x₀ a ⟨k,hlt⟩,AttackSigning.oracle_basis]
    change gate x₀ a ⟨k+1,by omega⟩
      (EuclideanSpace.single (basisIndex (a ⟨k,hlt⟩) (0+F (a ⟨k,hlt⟩)) (learned a F k)) 1) = _
    rw [zero_add,gate_basis]
    simp only [gateEquiv,Equiv.trans_apply,Nat.add_sub_cancel,Nat.add_eq_zero_iff,
      Nat.one_ne_zero,and_false,↓reduceDIte]
    rw [prepare_symm_basis x₀ a ⟨k,hlt⟩,store_basis,
      learned_at_index a F ⟨k,hlt⟩,learned_update a F ⟨k,hlt⟩]

theorem learns_all {q : ℕ} (x₀ : X) (a : Fin q → X)
    (s : AttackSigning.Strategy X Y q (memorySize q Y))
    (hg : s.gates = gate x₀ a) (F : X → Y) :
    AttackSigning.runVector s F (EuclideanSpace.single (basisIndex x₀ 0 (0 : Memory q Y)) 1) q le_rfl =
      EuclideanSpace.single (basisIndex x₀ 0 (F ∘ a)) 1 := by
  simpa [prepare,learned_all] using learns x₀ a s hg F q le_rfl

end MAC.Learning
