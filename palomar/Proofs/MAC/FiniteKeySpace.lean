module

public import Proofs.MAC.ContinuationEstimate
public import Mathlib.Data.Fintype.Pi

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace MAC.KeySpace
variable {O I Y : Type} [Fintype O] [Fintype I] [Fintype Y]

@[irreducible] def keys (O Y : Type) [Fintype O] [Fintype Y] : Finset (O → Y) :=
  Fintype.piFinset (fun _ => Finset.univ)

theorem mem_keys (F : O → Y) : F ∈ keys O Y := by
  unfold keys
  exact Fintype.mem_piFinset.mpr fun _ => Finset.mem_univ _

theorem keys_eq_univ (inst : Fintype (O → Y)) : keys O Y = @Finset.univ (O → Y) inst := by
  ext F
  simp only [mem_keys,Finset.mem_univ]

@[irreducible] def average (p f : (O → Y) → ℝ) : ℝ :=
  ∑ F ∈ keys O Y, p F * f F

theorem average_eq_sum (p f : (O → Y) → ℝ) (inst : Fintype (O → Y)) :
    average p f = ∑ F ∈ @Finset.univ (O → Y) inst, p F * f F := by
  unfold average
  rw [keys_eq_univ inst]

def keyEquiv (e : O ≃ I) : (O → Y) ≃ (I → Y) where
  toFun F i := F (e.symm i)
  invFun G o := G (e o)
  left_inv F := by funext o; simp
  right_inv G := by funext i; simp

theorem average_transport (e : O ≃ I) (p f : (I → Y) → ℝ) :
    average (fun F => p (keyEquiv e F)) (fun F => f (keyEquiv e F)) = average p f := by
  unfold average
  apply Finset.sum_bij (fun F _ => keyEquiv e F)
  · intro F _; exact mem_keys _
  · intro F _ G _ h; exact (keyEquiv e).injective h
  · intro G _; exact ⟨(keyEquiv e).symm G,mem_keys _,by simp⟩
  · intro F _; rfl

theorem average_mul (p f : (O → Y) → ℝ) (c : ℝ) :
    average p (fun F => c * f F) = c * average p f := by
  unfold average
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro F _; ring

theorem average_congr (p f g : (O → Y) → ℝ) (h : ∀ F, f F=g F) :
    average p f = average p g := by
  unfold average
  exact Finset.sum_congr rfl fun F _ => congrArg (fun z => p F*z) (h F)

end MAC.KeySpace
