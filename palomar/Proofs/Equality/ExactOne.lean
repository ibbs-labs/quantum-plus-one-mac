module

public import Proofs.Equality.ZeroSumBound
public import Proofs.Equality.Singleton
public import Proofs.MacExact.Upper

@[expose] public section

open scoped BigOperators ComplexOrder InnerProductSpace
noncomputable section
attribute [local instance] Classical.propDecidable
namespace BlockCounting
open MacBounds MacSubgroup MacCircuit MacExact
variable {X Y : Type} [Fintype X] [Fintype Y] [AddCommGroup Y]

theorem low_pointwise_bound (q : ℕ) (p : KeyDistribution X Y)
    (hk : KWise (2*q) p.mass) (g : (X → Y) → ℂ) (hg : g ∈ Vq q) (F : X → Y) :
    ‖g F‖^2 ≤ (Fintype.card (LowCharacter X Y q):ℝ)*energy p.mass g := by
  obtain ⟨c,rfl,he⟩ := span_parseval q p.mass (probability_mass p _) hk g hg
  rw [he]
  exact coefficient_cauchy_schwarz c (fun ψ => eval ψ.val F) (fun ψ => eval_norm ψ.val F)

theorem low_event_bound (q : ℕ) (hq : 1 ≤ q) (p : KeyDistribution X Y)
    (hk : KWise (2*q) p.mass) (S : Finset X) (hS : S.card=q+1)
    (y : ↥S → Y) (g : (X → Y) → ℂ) (hg : g ∈ Vq q) :
    eventEnergy p.mass S y g ≤
      ((Fintype.card (LowCharacter X Y q):ℝ)/(Fintype.card Y:ℝ)^(q+1))*energy p.mass g := by
  have hb := low_pointwise_bound q p hk g hg
  calc
    eventEnergy p.mass S y g ≤ marginal S p.mass y *
        ((Fintype.card (LowCharacter X Y q):ℝ)*energy p.mass g) := by
      unfold eventEnergy expectation marginal
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro F hF
      by_cases he : MacBounds.restrict S F=y
      · simpa [he] using mul_le_mul_of_nonneg_left (hb F) (p.nonneg F)
      · simp [he]
    _ = _ := by
      rw [hk S (by omega) y,hS]
      simp only [one_div_pow]
      ring

theorem scalar_compression_bound (p : KeyDistribution X Y) (q : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ (S : Finset X), S.card=q+1 → ∀ (y : ↥S → Y) (g : (X → Y) → ℂ),
      g ∈ Vq q → eventEnergy p.mass S y g ≤ B*energy p.mass g)
    (a : Assignment X Y q) : ‖compression X Y p q a‖ ≤ B := by
  let A := (Pi X Y p a.1.val a.2).comp (P X Y p q)
  have ha : ‖A‖ ≤ Real.sqrt B := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro v
    have hv : P X Y p q v ∈ lowDegree X Y p q :=
      ((lowDegree X Y p q).orthogonalProjectionOnto v).property
    obtain ⟨g,hg,he⟩ := lowDegree_representation p q _ hv
    have h : ‖Pi X Y p a.1.val a.2 (P X Y p q v)‖^2 ≤ B*‖P X Y p q v‖^2 := by
      rw [← he,event_norm_sq,weighted_energy]
      exact hb a.1.val a.1.property a.2 g hg
    have hp := P_norm_le p q v
    have hsq : ‖P X Y p q v‖^2 ≤ ‖v‖^2 := by
      nlinarith [norm_nonneg (P X Y p q v),norm_nonneg v]
    have hh := mul_le_mul_of_nonneg_left hsq hB
    change ‖Pi X Y p a.1.val a.2 (P X Y p q v)‖ ≤ _
    have hbound : ‖Pi X Y p a.1.val a.2 (P X Y p q v)‖^2 ≤ (Real.sqrt B*‖v‖)^2 := by
      rw [mul_pow,Real.sq_sqrt hB]
      exact h.trans hh
    nlinarith [norm_nonneg (Pi X Y p a.1.val a.2 (P X Y p q v)),
      mul_nonneg (Real.sqrt_nonneg B) (norm_nonneg v)]
  have he : (ContinuousLinearMap.adjoint A).comp A=compression X Y p q a := by
    simp only [A,ContinuousLinearMap.adjoint_comp,P_adjoint,Pi_adjoint]
    ext v
    simp only [ContinuousLinearMap.comp_apply,compression,Pi_idempotent]
  rw [← he,ContinuousLinearMap.norm_adjoint_comp_self]
  nlinarith [norm_nonneg A,Real.sqrt_nonneg B,Real.sq_sqrt hB]

theorem low_dimension_upper (q : ℕ) (hq : 1 ≤ q) (p : KeyDistribution X Y)
    (hX : q+1 ≤ Fintype.card X) (hk : KWise (2*q) p.mass) :
    OPT X Y p q ≤ (Fintype.card (LowCharacter X Y q):ℝ)/(Fintype.card Y:ℝ)^(q+1) := by
  apply le_trans (OPT_operator_bound p q hX)
  obtain ⟨a,ha⟩ := operatorBound_is_max p q hX
  rw [← ha]
  exact scalar_compression_bound p q _ (by positivity) (low_event_bound q hq p hk) a

theorem zeroSum_one_exact (hm : 2 ≤ Fintype.card Y) :
    codeOpt (zeroSum (I:=Fin 3) (Y:=Y)) 0 1 =
      (3*(Fintype.card Y:ℝ)-2)/(Fintype.card Y:ℝ)^2 := by
  letI : DecidableEq (Fin 3) := Classical.decEq _
  letI : DecidableEq Y := Classical.decEq _
  have h := (zeroSum_exact (Y:=Y) 1 hm).1
  have hl := (zeroSum_optimum_lower (Y:=Y) 1 (by omega) hm 0).2.2
  have hu := low_dimension_upper 1 (by omega) (cosetDistribution (zeroSum (I:=Fin 3)) 0)
    (by simp) h
  have hNq := low_character_count (I:=Fin 3) (Y:=Y) 1
  norm_num [Finset.sum_range_succ] at hNq
  have hN : (Fintype.card (LowCharacter (Fin 3) Y 1):ℝ)=3*(Fintype.card Y:ℝ)-2 := by
    have hN' : (Fintype.card (LowCharacter (Fin 3) Y 1):ℚ)=3*(Fintype.card Y:ℚ)-2 := by
      linarith
    exact_mod_cast hN'
  rw [hN] at hu
  have hm0 : (Fintype.card Y:ℝ) ≠ 0 := by exact_mod_cast (show Fintype.card Y ≠ 0 by omega)
  have he : u 1 (Fintype.card Y)+((Fintype.card Y:ℝ)-1)/(Fintype.card Y:ℝ)^2 =
      (3*(Fintype.card Y:ℝ)-2)/(Fintype.card Y:ℝ)^2 := by
    unfold u
    norm_num
    field_simp
    ring
  rw [he] at hl
  exact le_antisymm hu hl

end BlockCounting
