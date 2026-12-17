module

public import Proofs.Collections.InterleavedBounds
public import Proofs.MAC.TheoremSGame
public import Bridges.PostSigning.Keys
public import Bridges.PostSigning.Witness

@[expose] public section

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace BridgeMAC2
open ChallengeMAC2

attribute [-instance] ZMod.instField in
theorem coefficient_law (p q : ℕ) [NeZero p] :
    polynomialMass p q = MAC.PolynomialBridge.polynomialMass p q := by
  funext F
  unfold polynomialMass mapUniform MAC.PolynomialBridge.polynomialMass
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro c _
  simp only [polynomialKey,MAC.PolynomialBridge.polynomialKey,ite_div,zero_div]
  rfl

end BridgeMAC2

namespace SolutionMAC2
open ChallengeMAC2 BridgeMAC2

attribute [-instance] ZMod.instField in
theorem theoremS_game (p q : ℕ) [NeZero p] (hp : p.Prime) (hsize : 2*q+1 ≤ p) :
    (∀ F, 0 ≤ polynomialMass p q F) ∧ (∑ F, polynomialMass p q F)=1 ∧
    KWise (ZMod p) (ZMod p) (2*q) (polynomialMass p q) ∧
    ¬ KWise (ZMod p) (ZMod p) (2*q+1) (polynomialMass p q) ∧
    ∃ S : GameStrategy (ZMod p) (ZMod p) q (q+1),
      ∀ c : Fin (2*q) → ZMod p, rho p q ≤ perKeyWin _ _ S (polynomialKey p q c) := by
  obtain ⟨hn,ht,hi,hfail,S,hS⟩ := MAC.PolynomialBridge.theoremS_game p q hp hsize
  rw [coefficient_law]
  refine ⟨hn,?_,(fourier_kwise _ _).mpr hi,fun h => hfail ((fourier_kwise _ _).mp h),
    witnessGameFor S.signing S.verify,?_⟩
  · exact ht
  · intro c
    rw [witnessGameFor_perKey]
    exact hS c

end SolutionMAC2
