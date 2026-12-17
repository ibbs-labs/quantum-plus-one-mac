module

public import Proofs.MAC.LearningCircuit

@[expose] public section

open scoped BigOperators ComplexOrder
noncomputable section
attribute [local instance] Classical.propDecidable
namespace MAC.Learning

def basisEffect {R I : Type} [Fintype R] [DecidableEq R] (label : R → I) (o : I) : Matrix R R ℂ :=
  Matrix.diagonal (fun i => if label i=o then 1 else 0)

theorem basisEffect_positive {R I : Type} [Fintype R] [DecidableEq R] (label : R → I) (o : I) :
    (basisEffect label o).PosSemidef := by
  apply Matrix.PosSemidef.diagonal
  intro i
  change (0 : ℂ) ≤ if label i=o then 1 else 0
  split_ifs <;> norm_num

theorem basisEffect_complete {R I : Type} [Fintype R] [DecidableEq R] [Fintype I] (label : R → I) :
    ∑ o, basisEffect label o = 1 := by
  ext i j
  by_cases h : i=j
  · subst j; simp [basisEffect,Matrix.diagonal_apply,Matrix.one_apply,Matrix.sum_apply]
  · simp [basisEffect,Matrix.diagonal_apply,Matrix.one_apply,h,Matrix.sum_apply]

theorem basisEffect_trace {R I : Type} [Fintype R] [DecidableEq R] (label : R → I) (i : R) (o : I) :
    (Matrix.trace ((AttackAssembly.outer (fun j => (EuclideanSpace.single i (1 : ℂ)) j)) *
      basisEffect label o)).re = if label i=o then 1 else 0 := by
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,AttackAssembly.outer,basisEffect,
    Matrix.diagonal_apply,PiLp.single_apply]
  simp only [mul_ite,ite_mul,zero_mul,mul_zero,apply_ite,star_one,star_zero,
    one_mul,Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rw [Finset.sum_eq_single i]
  · simp only [ite_true]; split_ifs <;> norm_num
  · intro j _ h; simp [h]
  · simp

variable {X Y : Type} [Fintype X] [Fintype Y] [AddCommGroup Y]

def readOutput {q : ℕ} (s : Fin (q+1) → X) (i : AttackSigning.Register X Y (memorySize q Y)) :
    AttackSigning.Output X Y q := fun j => (s j,Fin.cases i.2.1
      ((Fintype.equivFin (Memory q Y)).symm i.2.2) j)

def learningStrategy {q : ℕ} (s : Fin (q+1) → X) : AttackSigning.Strategy X Y q (memorySize q Y) where
  initial := AttackAssembly.pureDensity (EuclideanSpace.single (basisIndex (s 0) 0 (0 : Memory q Y)) 1)
    (by simp)
  gates := gate (s 0) (fun j => s j.succ)
  measurement := basisEffect (readOutput s)
  measurement_positive := basisEffect_positive _
  measurement_complete := basisEffect_complete _

theorem learning_probability {q : ℕ} (s : Fin (q+1) → X) (F : X → Y)
    (o : AttackSigning.Output X Y q) :
    AttackSigning.outcomeProbability X Y (learningStrategy s) F o =
      if readOutput s (basisIndex (s 0) 0 (fun j => F (s j.succ)))=o then 1 else 0 := by
  unfold AttackSigning.outcomeProbability AttackSigning.finalState
  rw [AttackAssembly.runState_pure _
    (EuclideanSpace.single (basisIndex (s 0) 0 (0 : Memory q Y)) 1) rfl,
    learns_all _ _ _ rfl]
  have h := basisEffect_trace (readOutput s) (basisIndex (s 0) 0 (fun j => F (s j.succ))) o
  by_cases he : readOutput s (basisIndex (s 0) 0 (fun j => F (s j.succ)))=o
  · simpa only [he,if_true,learningStrategy,Function.comp_def] using h
  · simpa only [he,if_false,learningStrategy,Function.comp_def] using h

end MAC.Learning
