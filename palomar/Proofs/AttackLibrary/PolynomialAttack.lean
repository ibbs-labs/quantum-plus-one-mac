module

public import Proofs.AttackLibrary.PolynomialLaw
public import Proofs.AttackLibrary.FullKeyAttack
public import Mathlib.Data.ZMod.Basic

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace BlockCounting
open AttackFourier Sharpness AttackSigning
variable {F : Type} [Fintype F] [Field F]

def attackRatio (m q : ℕ) : ℝ :=
  (m.choose q:ℝ)*((m:ℝ)-1)^q/(m:ℝ)^(2*q)

theorem polynomial_attack_pointwise (q : ℕ) (hsize : q+1 ≤ Fintype.card F) :
    ∃ n : ℕ, ∃ A : Strategy F F q n, ∀ c : polynomialCode F (2*q),
      attackRatio (Fintype.card F) q ≤
        ∑ o, if wins F F q c.val o then outcomeProbability F F A c.val o else 0 := by
  let C := polynomialCode F (2*q)
  let n := Fintype.card (ExactCharacters F q)
  let e := (Fintype.equivFin (ExactCharacters F q)).symm
  let ψ : Fin n → CharacterFamily F F := fun b => (e b).val
  have hn : 0<n := exact_character_count_pos q (by omega)
  have hw (b : Fin n) : charWeight (ψ b) ≤ q := le_of_eq (e b).property
  have hi : Function.Injective (fun b => restrictedCharacter C (ψ b)) := by
    intro b c hbc
    apply e.injective
    apply Subtype.ext
    have h := low_restriction_injective C q (polynomial_kwise (2*q))
      (a₁:=⟨ψ b,hw b⟩) (a₂:=⟨ψ c,hw c⟩) hbc
    exact congrArg (fun z : LowCharacter F F q => z.val) h
  obtain ⟨s⟩ := Function.Embedding.nonempty_of_card_le (α:=Fin (q+1)) (β:=F)
    (by simpa only [Fintype.card_fin] using hsize)
  obtain ⟨A,hA⟩ := full_key_attack C hn s ψ hw hi
  refine ⟨n,A,?_⟩
  intro c
  apply le_trans _ (hA c)
  have hcount : n=(Fintype.card F).choose q*(Fintype.card F-1)^q := exact_character_count q
  have hm : 1 ≤ Fintype.card F := Nat.succ_le_of_lt Fintype.card_pos
  have hcard : (Fintype.card C:ℝ) ≤ (Fintype.card F:ℝ)^(2*q) := by
    exact_mod_cast polynomial_card_le (F:=F) (2*q)
  have hpos : (0:ℝ)<(Fintype.card C:ℝ) := by exact_mod_cast Fintype.card_pos
  calc
    attackRatio (Fintype.card F) q = (n:ℝ)/(Fintype.card F:ℝ)^(2*q) := by
      rw [hcount]
      simp only [attackRatio,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub hm,Nat.cast_one]
    _ ≤ (n:ℝ)/(Fintype.card C:ℝ) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg n) hpos hcard

theorem polynomial_attack_optimum (q : ℕ) (hsize : q+1 ≤ Fintype.card F) :
    attackRatio (Fintype.card F) q ≤ OPT F F (polynomialDistribution F (2*q)) q := by
  obtain ⟨n,A,hA⟩ := polynomial_attack_pointwise (F:=F) q hsize
  apply le_trans _ (success_le_OPT (polynomialDistribution F (2*q)) A)
  change _ ≤ expectation (polynomialMass F (2*q))
    (fun f => ∑ o, if wins F F q f o then outcomeProbability F F A f o else 0)
  rw [polynomial_expectation]
  have hc : expectation (uniform : (Fin (2*q) → F) → ℝ)
      (fun _ => attackRatio (Fintype.card F) q) = attackRatio (Fintype.card F) q := by
    simp [expectation,uniform,smul_eq_mul,Fintype.card_ne_zero]
  rw [← hc]
  apply Finset.sum_le_sum
  intro a ha
  exact mul_le_mul_of_nonneg_left (hA (coefficientKey F (2*q) a)) (by unfold uniform; positivity)

theorem theorem_s_attack (p q : ℕ) [Fact p.Prime] (hq : 1 ≤ q) (hsize : q+1 ≤ p) :
    letI : DecidableEq (ZMod p) := fun a b => Classical.propDecidable (a=b)
    attackRatio p q ≤ OPT (ZMod p) (ZMod p) (polynomialDistribution (ZMod p) (2*q)) q ∧
      ∃ n : ℕ, ∃ A : Strategy (ZMod p) (ZMod p) q n,
        ∀ c : polynomialCode (ZMod p) (2*q), attackRatio p q ≤
          ∑ o, if wins (ZMod p) (ZMod p) q c.val o then
            outcomeProbability (ZMod p) (ZMod p) A c.val o else 0 := by
  letI : DecidableEq (ZMod p) := fun a b => Classical.propDecidable (a=b)
  have hs : q+1 ≤ Fintype.card (ZMod p) := by simpa using hsize
  constructor
  · simpa using polynomial_attack_optimum (F:=ZMod p) q hs
  · simpa using polynomial_attack_pointwise (F:=ZMod p) q hs

end BlockCounting
