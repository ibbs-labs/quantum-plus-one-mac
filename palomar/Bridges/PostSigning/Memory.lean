module

public import Proofs.Collections.VerificationBounds
public import Definitions.MAC2

@[expose] public section

open scoped BigOperators ComplexOrder
open Matrix
noncomputable section
attribute [local instance] Classical.propDecidable
namespace BridgeMAC2

def embed {d D : ℕ} (_h : d ≤ D) : (Fin d → ℂ) →ₗ[ℂ] (Fin D → ℂ) where
  toFun v i := if hi : i.val < d then v ⟨i.val,hi⟩ else 0
  map_add' v w := by ext i; dsimp; split_ifs <;> simp
  map_smul' c v := by ext i; dsimp; split_ifs <;> simp

def restrict {d D : ℕ} (h : d ≤ D) : (Fin D → ℂ) →ₗ[ℂ] (Fin d → ℂ) where
  toFun v i := v (Fin.castLE h i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def complement {d D : ℕ} (h : d ≤ D) : (Fin D → ℂ) →ₗ[ℂ] (Fin D → ℂ) :=
  LinearMap.id - (embed h).comp (restrict h)

@[simp] theorem restrict_embed {d D : ℕ} (h : d ≤ D) (v : Fin d → ℂ) :
    restrict h (embed h v) = v := by
  ext i
  simp [restrict,embed,i.isLt]

@[simp] theorem complement_embed {d D : ℕ} (h : d ≤ D) (v : Fin d → ℂ) :
    complement h (embed h v) = 0 := by
  simp [complement,LinearMap.sub_apply,LinearMap.comp_apply]

@[simp] theorem embed_castAdd (d k : ℕ) (h : d ≤ d+k) (v : Fin d → ℂ) (i : Fin d) :
    embed h v (Fin.castAdd k i) = v i := by
  simp [embed,i.isLt]

@[simp] theorem embed_natAdd (d k : ℕ) (h : d ≤ d+k) (v : Fin d → ℂ) (i : Fin k) :
    embed h v (Fin.natAdd d i) = 0 := by
  have hi : ¬ d+i.val < d := by omega
  simp [embed,hi]

@[simp] theorem energy_embed {d D : ℕ} (h : d ≤ D) (v : Fin d → ℂ) :
    MAC.energy (embed h v) = MAC.energy v := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  simp only [MAC.energy,Fin.sum_univ_add,embed_castAdd,embed_natAdd,Complex.normSq_zero,
    Finset.sum_const_zero,add_zero]

theorem energy_split {d D : ℕ} (h : d ≤ D) (v : Fin D → ℂ) :
    MAC.energy (complement h v) + MAC.energy (restrict h v) = MAC.energy v := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  have hc (i : Fin d) : complement h v (Fin.castAdd k i)=0 := by
    simp [complement,restrict,embed,i.isLt]
  have hs (i : Fin k) : complement h v (Fin.natAdd d i)=v (Fin.natAdd d i) := by
    simp [complement,LinearMap.sub_apply,LinearMap.comp_apply]
  simp only [MAC.energy,Fin.sum_univ_add,hc,hs,Complex.normSq_zero,Finset.sum_const_zero,zero_add]
  have hr (i : Fin d) : restrict h v i = v (Fin.castAdd k i) := rfl
  simp only [hr]
  exact add_comm _ _

def matrixMap {d e : ℕ} (K : Matrix (Fin e) (Fin d) ℂ) : (Fin d → ℂ) →ₗ[ℂ] (Fin e → ℂ) where
  toFun := K.mulVec
  map_add' v w := by ext i; simp [Matrix.mulVec,dotProduct,mul_add,Finset.sum_add_distrib]
  map_smul' c v := by
    ext i
    simp [Matrix.mulVec,dotProduct,Finset.mul_sum,mul_left_comm,mul_assoc]

def quadraticMap {d : ℕ} (v : Fin d → ℂ) : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] ℂ where
  toFun M := star v ⬝ᵥ M *ᵥ v
  map_add' M N := by simp [Matrix.mulVec,dotProduct,add_mul,mul_add,Finset.sum_add_distrib]
  map_smul' c M := by
    simp [Matrix.mulVec,dotProduct,Finset.mul_sum,mul_left_comm,mul_assoc]

theorem energy_cast {d : ℕ} (v : Fin d → ℂ) :
    (MAC.energy v : ℂ) = star v ⬝ᵥ v := by
  simp only [MAC.energy,Complex.ofReal_sum,Complex.normSq_eq_conj_mul_self,dotProduct,Pi.star_apply]
  all_goals rfl

theorem energy_matrix {d e : ℕ} (K : Matrix (Fin e) (Fin d) ℂ) (v : Fin d → ℂ) :
    (MAC.energy (K *ᵥ v):ℂ) = quadraticMap v (K.conjTranspose*K) := by
  rw [energy_cast,Matrix.star_mulVec,←Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec]
  all_goals rfl

theorem kraus_energy {d k : ℕ} (dims : Fin k → ℕ)
    (K : (i : Fin k) → Matrix (Fin (dims i)) (Fin d) ℂ)
    (complete : ∑ i, (K i).conjTranspose*K i=1) (v : Fin d → ℂ) :
    ∑ i, MAC.energy (K i *ᵥ v) = MAC.energy v := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp_rw [energy_matrix]
  rw [←map_sum,complete]
  simpa only [quadraticMap,LinearMap.coe_mk,AddHom.coe_mk,Matrix.one_mulVec] using (energy_cast v).symm

def paddedInstrument {d k D : ℕ} (h : d ≤ D) (dims : Fin k → ℕ)
    (hdims : ∀ i, dims i ≤ D) (K : (i : Fin k) → Matrix (Fin (dims i)) (Fin d) ℂ)
    (complete : ∑ i, (K i).conjTranspose*K i=1) : MAC.Instrument D where
  outcomes := k+1
  op := Fin.cases (complement h) (fun i => (embed (hdims i)).comp ((matrixMap (K i)).comp (restrict h)))
  complete v := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cases_zero,Fin.cases_succ,LinearMap.comp_apply,energy_embed]
    change MAC.energy (complement h v) + ∑ i, MAC.energy (K i *ᵥ (restrict h v)) = _
    rw [kraus_energy dims K complete]
    exact energy_split h v

theorem trace_pure {d : ℕ} (v : Fin d → ℂ) :
    (Matrix.trace (ChallengeMAC2.pureDensity v)).re = MAC.energy v := by
  simp only [Matrix.trace,ChallengeMAC2.pureDensity,MAC.energy,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h := congrArg Complex.re (@Complex.normSq_eq_conj_mul_self (v i))
  simpa only [Complex.ofReal_re,mul_comm] using! h.symm

theorem pure_kraus {d e : ℕ} (K : Matrix (Fin e) (Fin d) ℂ) (v : Fin d → ℂ) :
    K * ChallengeMAC2.pureDensity v * K.conjTranspose = ChallengeMAC2.pureDensity (K *ᵥ v) := by
  ext i j
  simp only [Matrix.mul_apply,ChallengeMAC2.pureDensity,Matrix.conjTranspose_apply,
    Matrix.mulVec,dotProduct,star_sum,StarMul.star_mul,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

end BridgeMAC2
end
