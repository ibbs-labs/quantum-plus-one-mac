module

public import Bridges.PostSigning.Spans

@[expose] public section

open scoped BigOperators ComplexOrder
noncomputable section
attribute [local instance] Classical.propDecidable
namespace BridgeMAC2
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [AddCommGroup Y]

def evalTerm (d : ℕ) (χ : ChallengeMAC2.Characters X Y) :
    ChallengeMAC2.Memory d →ₗ[ℂ] ChallengeMAC2.Input X Y d where
  toFun v := fun F i => ChallengeMAC2.characterValue X Y χ F * v i
  map_add' v w := by ext F i; simp [mul_add]
  map_smul' c v := by ext F i; simp [mul_left_comm]
def polynomialLinear (d : ℕ) : ChallengeMAC2.Coefficients X Y d →ₗ[ℂ] ChallengeMAC2.Input X Y d :=
  Finsupp.lsum ℂ (evalTerm d)
theorem polynomialLinear_apply (d : ℕ) (c : ChallengeMAC2.Coefficients X Y d) :
    polynomialLinear d c = ChallengeMAC2.polynomialInput X Y c := by
  ext F i
  simp [polynomialLinear,Finsupp.lsum_apply,Finsupp.sum,evalTerm,ChallengeMAC2.polynomialInput]
theorem polynomialLinear_single (d : ℕ) (χ : ChallengeMAC2.Characters X Y) (v : ChallengeMAC2.Memory d) :
    polynomialLinear d (Finsupp.single χ v) = evalTerm d χ v := by
  exact Finsupp.lsum_single ℂ (evalTerm d) χ v

def contract (d : ℕ) (a : X) (y : Y) : ChallengeMAC2.Coefficients X Y d →ₗ[ℂ]
    ChallengeMAC2.Coefficients (ChallengeMAC2.Outside X a) Y d :=
  Finsupp.lsum ℂ (fun χ => if χ a ≠ 1 then
    χ a y • (Finsupp.lsingle (MAC.Reduction.outsideCharacter a χ) :
      ChallengeMAC2.Memory d →ₗ[ℂ] ChallengeMAC2.Coefficients (ChallengeMAC2.Outside X a) Y d)
    else 0)

theorem contract_apply (d : ℕ) (a : X) (y : Y) (c : ChallengeMAC2.Coefficients X Y d)
    (χ : ChallengeMAC2.Characters (ChallengeMAC2.Outside X a) Y) :
    contract d a y c χ = ∑ ψ ∈ c.support,
      if ψ a ≠ 1 then ψ a y • (Finsupp.single (MAC.Reduction.outsideCharacter a ψ) (c ψ)) χ else 0 := by
  simp only [contract,Finsupp.lsum_apply,Finsupp.sum,Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro ψ hψ
  split_ifs <;> simp [Finsupp.single_apply,smul_ite]

theorem contract_degree (q d : ℕ) (a : X) (y : Y) (c : ChallengeMAC2.Coefficients X Y d)
    (hc : ChallengeMAC2.coefficientDegree X Y c q) :
    ChallengeMAC2.coefficientDegree (ChallengeMAC2.Outside X a) Y (contract d a y c) (q-1) := by
  have hx : (inferInstance : DecidableEq X) = (fun a b => Classical.propDecidable (a=b)) := Subsingleton.elim _ _
  cases hx
  have hy : (inferInstance : DecidableEq Y) = (fun a b => Classical.propDecidable (a=b)) := Subsingleton.elim _ _
  cases hy
  intro χ hχ
  by_contra hbad
  have hz : contract d a y c χ = 0 := by
    rw [contract_apply]
    apply Finset.sum_eq_zero
    intro ψ hψ
    by_cases ha : ψ a ≠ 1
    · have hne : MAC.Reduction.outsideCharacter a ψ ≠ χ := by
        intro he
        have hw := MAC.Reduction.outside_weight a ψ ha
        have hb := hc ψ hψ
        rw [he] at hw
        simp only [weight_eq] at hb hbad
        omega
      simp [ha,Finsupp.single_apply,hne,Ne.symm hne]
    · simp [ha]
  exact (Finsupp.mem_support_iff.mp hχ) hz

theorem contract_zero_degree (d : ℕ) (a : X) (y : Y) (c : ChallengeMAC2.Coefficients X Y d)
    (hc : ChallengeMAC2.coefficientDegree X Y c 0) : contract d a y c = 0 := by
  ext χ i
  rw [contract_apply]
  simp only [Finset.sum_apply,Finsupp.zero_apply,Pi.zero_apply]
  apply Finset.sum_eq_zero
  intro ψ hψ
  by_cases ha : ψ a ≠ 1
  · have hw := MAC.Reduction.outside_weight a ψ ha
    have hb := hc ψ hψ
    simp only [weight_eq] at hb
    omega
  · simp [ha]

theorem contract_evaluation (d : ℕ) (a : X) (y : Y) (c : ChallengeMAC2.Coefficients X Y d)
    (F : X → Y) (hF : F a=y) :
    ChallengeMAC2.explainedPolynomial X Y c a F =
      ChallengeMAC2.polynomialInput (ChallengeMAC2.Outside X a) Y (contract d a y c)
        (ChallengeMAC2.restrictOutside X Y a F) := by
  have hx : (inferInstance : DecidableEq X) = (fun a b => Classical.propDecidable (a=b)) := Subsingleton.elim _ _
  cases hx
  have hy : (inferInstance : DecidableEq Y) = (fun a b => Classical.propDecidable (a=b)) := Subsingleton.elim _ _
  cases hy
  rw [← polynomialLinear_apply]
  unfold contract
  rw [Finsupp.lsum_apply]
  simp only [Finsupp.sum,map_sum]
  ext i
  simp only [ChallengeMAC2.explainedPolynomial,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro ψ hψ
  by_cases ha : ψ a ≠ 1
  · rw [if_pos ha,if_pos ha]
    simp only [LinearMap.smul_apply,Finsupp.lsingle_apply,map_smul,
      polynomialLinear_single,Pi.smul_apply,smul_eq_mul]
    change ChallengeMAC2.characterValue X Y ψ F * c ψ i =
      ψ a y * (ChallengeMAC2.characterValue (ChallengeMAC2.Outside X a) Y
        (MAC.Reduction.outsideCharacter a ψ) (MAC.outside a F) * c ψ i)
    rw [value_eq,value_eq,MAC.Reduction.character_split a ψ F,hF]
    ring
  · simp [ha]

end BridgeMAC2
end
