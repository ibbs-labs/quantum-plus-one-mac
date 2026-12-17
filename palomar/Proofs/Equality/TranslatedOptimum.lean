module

public import Proofs.Equality.ExactOne

@[expose] public section

noncomputable section
attribute [local instance] Classical.propDecidable
namespace BlockCounting
open MacBounds MacSubgroup MacCircuit
variable {Y : Type} [Fintype Y] [AddCommGroup Y]

theorem zeroSum_one_exact_coset (hm : 2 ≤ Fintype.card Y) (a : Fin 3 → Y) :
    codeOpt (zeroSum (I:=Fin 3) (Y:=Y)) a 1 =
      (3*(Fintype.card Y:ℝ)-2)/(Fintype.card Y:ℝ)^2 := by
  calc
    _ = codeOpt (zeroSum (I:=Fin 3) (Y:=Y)) 0 1 := coset_optimum _ a 1
    _ = _ := zeroSum_one_exact hm

end BlockCounting
