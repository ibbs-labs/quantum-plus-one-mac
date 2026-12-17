module

public import Proofs.MAC.PolynomialMarginals

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace MAC.PolynomialBridge

def polynomialKey (p q : ℕ) (c : Fin (2*q) → ZMod p) (x : ZMod p) : ZMod p :=
  ∑ j : Fin (2*q), c j * x ^ (j : ℕ)

def polynomialMass (p q : ℕ) [NeZero p] (f : ZMod p → ZMod p) : ℝ :=
  ∑ c : Fin (2*q) → ZMod p, if polynomialKey p q c = f then
    1/(Fintype.card (Fin (2*q) → ZMod p) : ℝ) else 0

def KWise (X Y : Type) [Fintype X] [Fintype Y] (k : ℕ) (p : (X → Y) → ℝ) : Prop :=
  MAC.Fourier.KWise k p

structure GameStrategy (X Y : Type) [Fintype X] [Fintype Y] [AddCommGroup Y] (q N : ℕ) where
  n : ℕ
  signing : MAC.Signing.Strategy X Y q n
  verify : MAC.Strategy X Y (MAC.Signing.privateDimension X Y n) N

def perKeyWin (X Y : Type) [Fintype X] [Fintype Y] [AddCommGroup Y] {q N : ℕ}
    (S : GameStrategy X Y q N) (F : X → Y) : ℝ :=
  MAC.run S.verify.tree F (MAC.Signing.postState S.signing F) (MAC.wins q) ∅

def rho (p q : ℕ) : ℝ := (p.choose q : ℝ)*((p : ℝ)-1)^q/(p : ℝ)^(2*q)

theorem pushforward (p q : ℕ) [NeZero p] [Fact p.Prime] :
    polynomialMass p q = BlockCounting.polynomialMass (ZMod p) (2*q) := by
  funext f
  unfold polynomialMass BlockCounting.polynomialMass
  apply Finset.sum_congr rfl
  intro c _
  have he : (BlockCounting.coefficientKey (ZMod p) (2*q) c).val = polynomialKey p q c :=
    coefficient_formula _ c
  rw [he]
  split_ifs <;> rfl

theorem theoremS_game (p q : ℕ) [NeZero p] (hp : p.Prime) (hsize : 2*q+1 ≤ p) :
    (∀ F, 0 ≤ polynomialMass p q F) ∧ (∑ F, polynomialMass p q F)=1 ∧
    KWise (ZMod p) (ZMod p) (2*q) (polynomialMass p q) ∧
    ¬ KWise (ZMod p) (ZMod p) (2*q+1) (polynomialMass p q) ∧
    ∃ S : GameStrategy (ZMod p) (ZMod p) q (q+1),
      ∀ c : Fin (2*q) → ZMod p, rho p q ≤ perKeyWin _ _ S (polynomialKey p q c) := by
  letI : Fact p.Prime := ⟨hp⟩
  rw [pushforward]
  have hprob := BlockCounting.polynomial_probability (F:=ZMod p) (2*q)
  have hind := sharp_order (F:=ZMod p) (2*q) (by simpa only [ZMod.card] using hsize)
  refine ⟨hprob.1,?_,hind.1,hind.2,?_⟩
  · convert hprob.2 using 3
  obtain ⟨n,s,v,hw⟩ := MAC.Signing.theorem_s_linked p q hsize
  refine ⟨⟨n,s,v⟩,?_⟩
  intro c
  have h := hw (BlockCounting.coefficientKey (ZMod p) (2*q) c)
  have he : (BlockCounting.coefficientKey (ZMod p) (2*q) c).val = polynomialKey p q c :=
    coefficient_formula _ c
  rw [he] at h
  exact h

end MAC.PolynomialBridge
