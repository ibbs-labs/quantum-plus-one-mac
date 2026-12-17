module

public import Proofs.AttackLibrary.AttackAssembly.Linear

@[expose] public section

open scoped BigOperators ComplexOrder InnerProductSpace
open Finset Matrix AttackSigning
noncomputable section
attribute [local instance] Classical.propDecidable
namespace AttackAssembly

def queryScale (Y : Type) [Fintype Y] : ℂ := ((Real.sqrt (Fintype.card Y:ℝ))⁻¹:ℝ)

theorem queryScale_sq (Y : Type) [Fintype Y] :
    queryScale Y ^ 2=(Fintype.card Y:ℂ)⁻¹ := by
  have hs : (Real.sqrt (Fintype.card Y:ℝ))^2=(Fintype.card Y:ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hi : ((Real.sqrt (Fintype.card Y:ℝ))⁻¹)^2=(Fintype.card Y:ℝ)⁻¹ := by rw [inv_pow,hs]
  change (((Real.sqrt (Fintype.card Y:ℝ))⁻¹:ℝ):ℂ)^2 = _
  rw [← Complex.ofReal_pow,hi,Complex.ofReal_inv]
  rfl

theorem star_character_sub {Y : Type} [Fintype Y] [AddCommGroup Y]
    (χ : AddChar Y ℂ) (z a : Y) : star (χ (z-a))=χ a*star (χ z) := by
  simp only [Complex.star_def,AddChar.map_sub_eq_div,map_div₀]
  rw [← RCLike.inv_eq_conj (AddChar.norm_apply χ a),div_inv_eq_mul,mul_comm]

def queryEigen {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [AddCommGroup Y]
    {n : ℕ} (x : X) (χ : AddChar Y ℂ) (b : Fin n) : Hilbert X Y n :=
  (WithLp.equiv 2 _).symm (fun i => if i.1=x ∧ i.2.2=b then queryScale Y*star (χ i.2.1) else 0)

theorem queryEigen_inner {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [AddCommGroup Y]
    {n : ℕ} (x x' : X) (χ χ' : AddChar Y ℂ) (b c : Fin n) :
    ⟪queryEigen x χ b,queryEigen x' χ' c⟫_ℂ=
      if x=x' ∧ b=c then ∑ z,star (queryScale Y*star (χ z))*(queryScale Y*star (χ' z)) else 0 := by
  classical
  simp only [queryEigen,WithLp.equiv_symm_apply,EuclideanSpace.inner_toLp_toLp,dotProduct,Pi.star_apply,
    Fintype.sum_prod_type]
  by_cases hx : x=x' <;> by_cases hb : b=c
  · subst x';subst c
    simp [apply_ite,ite_and,mul_comm]
  · simp [apply_ite,ite_and,hb]
  · simp [apply_ite,ite_and,hx]
  · simp [apply_ite,ite_and,hx,hb]

theorem queryEigen_unit {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [AddCommGroup Y]
    {n : ℕ} (x : X) (χ : AddChar Y ℂ) (b : Fin n) :
    ⟪queryEigen x χ b,queryEigen x χ b⟫_ℂ=1 := by
  rw [queryEigen_inner,if_pos ⟨rfl,rfl⟩]
  have ht (z : Y) : star (queryScale Y*star (χ z))*(queryScale Y*star (χ z))=
      (Fintype.card Y:ℂ)⁻¹ := by
    have hc : χ z*star (χ z)=1 := by
      simp [Complex.star_def,Complex.mul_conj',AddChar.norm_apply]
    simp only [Complex.star_def,map_mul,Complex.conj_conj]
    have hscale : (starRingEnd ℂ) (queryScale Y)=queryScale Y := by simp [queryScale]
    rw [hscale]
    calc
      _ = queryScale Y^2*(χ z*star (χ z)) := by simp only [Complex.star_def];ring
      _ = (Fintype.card Y:ℂ)⁻¹ := by rw [hc,queryScale_sq];simp
  simp_rw [ht]
  have hm : (Fintype.card Y:ℂ)≠0 := by exact_mod_cast (Fintype.card_ne_zero (α:=Y))
  simp [hm]

theorem queryEigen_orthonormal {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    [AddCommGroup Y] {n : ℕ} (xs : Fin n → X) (cs : Fin n → AddChar Y ℂ) :
    Orthonormal ℂ (fun b => queryEigen (xs b) (cs b) b) := by
  rw [orthonormal_iff_ite]
  intro b c
  by_cases h : b=c
  · subst c
    simpa using queryEigen_unit (xs b) (cs b) b
  · rw [queryEigen_inner]
    simp [h]

theorem queryEigen_oracle {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [AddCommGroup Y] {n : ℕ} (F : Key X Y) (x : X) (χ : AddChar Y ℂ) (b : Fin n) :
    oracle X Y n F (queryEigen x χ b)=χ (F x) • queryEigen x χ b := by
  ext i
  rw [oracle_coordinates]
  rcases i with ⟨a,z,c⟩
  by_cases ha : a=x
  · subst a
    by_cases hb : c=b
    · subst c
      simp only [queryEigen,WithLp.equiv_symm_apply,PiLp.toLp_apply,PiLp.smul_apply,smul_eq_mul,if_pos,
        and_self,star_character_sub]
      ring
    · simp [queryEigen,hb]
  · simp [queryEigen,ha]

def memoryIndex {X Y : Type} [AddCommGroup Y] {n : ℕ} (x0 : X) : Fin n ↪ Register X Y n where
  toFun b := (x0,0,b)
  inj' := by intro b c h;exact congrArg (fun i : Register X Y n => i.2.2) h

theorem preparation_exists {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [AddCommGroup Y] {n : ℕ} (x0 : X) (xs : Fin n → X) (cs : Fin n → AddChar Y ℂ) :
    ∃ U : Hilbert X Y n ≃ₗᵢ[ℂ] Hilbert X Y n,
      ∀ b, U (EuclideanSpace.single (memoryIndex (Y:=Y) x0 b) 1)=queryEigen (xs b) (cs b) b :=
  unitary_match (memoryIndex x0) _ (queryEigen_orthonormal xs cs)

end AttackAssembly
