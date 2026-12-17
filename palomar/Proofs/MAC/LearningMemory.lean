module

public import Proofs.MAC.PolynomialGameAttack

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace MAC.Learning
variable {X Y : Type} [Fintype X] [Fintype Y] [AddCommGroup Y]

abbrev Memory (q : ℕ) (Y : Type) := Fin q → Y
abbrev memorySize (q : ℕ) (Y : Type) [Fintype Y] := Fintype.card (Memory q Y)

def swapPair {q : ℕ} (j : Fin q) (z : Y × Memory q Y) : Y × Memory q Y :=
  (z.2 j,Function.update z.2 j z.1)

theorem swapPair_involutive {q : ℕ} (j : Fin q) : Function.Involutive (swapPair (Y := Y) j) := by
  rintro ⟨y,t⟩
  apply Prod.ext
  · simp [swapPair]
  · funext i
    by_cases h : i=j <;> simp [swapPair,h]

def swapCell {q : ℕ} (j : Fin q) : (Y × Memory q Y) ≃ (Y × Memory q Y) :=
  ⟨swapPair j,swapPair j,swapPair_involutive j,swapPair_involutive j⟩

def registerDecode (q : ℕ) : AttackSigning.Register X Y (memorySize q Y) ≃ X × Y × Memory q Y :=
  Equiv.prodCongr (Equiv.refl X) (Equiv.prodCongr (Equiv.refl Y) (Fintype.equivFin (Memory q Y)).symm)

def store {q : ℕ} (j : Fin q) :
    AttackSigning.Register X Y (memorySize q Y) ≃ AttackSigning.Register X Y (memorySize q Y) :=
  (registerDecode (X := X) (Y := Y) q).trans
    ((Equiv.prodCongr (Equiv.refl X) (swapCell j)).trans (registerDecode q).symm)

def basisIndex {q : ℕ} (x : X) (y : Y) (t : Memory q Y) : AttackSigning.Register X Y (memorySize q Y) :=
  (x,y,Fintype.equivFin (Memory q Y) t)

theorem store_basis {q : ℕ} (j : Fin q) (x : X) (y : Y) (t : Memory q Y) :
    store (X := X) j (basisIndex x y t) = basisIndex x (t j) (Function.update t j y) := by
  simp [store,registerDecode,swapCell,basisIndex]
  rfl

def learned {q : ℕ} (a : Fin q → X) (F : X → Y) (k : ℕ) : Memory q Y :=
  fun i => if i.val<k then F (a i) else 0

theorem learned_zero {q : ℕ} (a : Fin q → X) (F : X → Y) : learned a F 0 = 0 := by
  funext i; simp [learned]

theorem learned_at_index {q : ℕ} (a : Fin q → X) (F : X → Y) (j : Fin q) : learned a F j.val j = 0 := by
  simp [learned]

theorem learned_update {q : ℕ} (a : Fin q → X) (F : X → Y) (j : Fin q) :
    Function.update (learned a F j.val) j (F (a j)) = learned a F (j.val+1) := by
  funext i
  by_cases h : i=j
  · subst i; simp [learned]
  · have hi : i.val ≠ j.val := fun e => h (Fin.ext e)
    simp only [Function.update_of_ne h,learned]
    have he : (i.val<j.val) = (i.val<j.val+1) := propext (by omega)
    simp only [he]

theorem learned_all {q : ℕ} (a : Fin q → X) (F : X → Y) : learned a F q = F ∘ a := by
  funext i; simp [learned,i.isLt]

end MAC.Learning
