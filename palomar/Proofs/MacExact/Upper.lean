module

public import Proofs.MacExact.Linear
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section

open scoped BigOperators ComplexOrder InnerProductSpace
open Finset Matrix MacCircuit MacBounds
noncomputable section
namespace MacExact
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [AddCommGroup Y]

theorem probability_mass (p : KeyDistribution X Y) (i : Fintype (Key X Y)) :
    @probability (Key X Y) i p.mass := by
  refine ⟨p.nonneg,?_⟩
  convert p.total using 1
  apply Finset.sum_congr (by ext F;simp)
  intro F _
  rfl

theorem weighted_energy (p : KeyDistribution X Y) (g : Key X Y→ℂ) :
    ‖weighted X Y p g‖^2=energy p.mass g := by
  rw [weighted_norm]
  unfold energy expectation
  apply Finset.sum_congr (by ext F;simp)
  intro F _
  rfl

theorem lowDegree_representation (p : KeyDistribution X Y) (q : ℕ)
    (v : KeyHilbert X Y p) (hv : v∈lowDegree X Y p q) :
    ∃ g : Key X Y → ℂ, g∈Vq q ∧ weighted X Y p g=v := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨χ,hχ,rfl⟩ := hv
    exact ⟨eval χ,Submodule.subset_span ⟨χ,hχ,rfl⟩,rfl⟩
  | zero => exact ⟨0,(Vq q).zero_mem,by ext F;simp [weighted]⟩
  | add v w hv hw ihv ihw =>
    obtain ⟨g,hg,rfl⟩ := ihv
    obtain ⟨f,hf,rfl⟩ := ihw
    exact ⟨g+f,(Vq q).add_mem hg hf,(weightedLinear p).map_add g f⟩
  | smul c v hv ih =>
    obtain ⟨g,hg,rfl⟩ := ih
    exact ⟨c • g,(Vq q).smul_mem c hg,(weightedLinear p).map_smul c g⟩

theorem event_norm_sq (p : KeyDistribution X Y) (S : Finset X) (y : ↥S→Y)
    (g : Key X Y → ℂ) :
    ‖Pi X Y p S y (weighted X Y p g)‖^2=eventEnergy p.mass S y g := by
  classical
  rw [Pi_weighted,weighted_norm]
  unfold eventEnergy expectation
  apply Finset.sum_congr (by ext F;simp)
  intro F _
  have he : keyEvent X Y S y F ↔ MacBounds.restrict S F=y := by
    exact funext_iff.symm
  by_cases h : keyEvent X Y S y F
  · simp [h,he.mp h]
  · simp [h,not_congr he |>.mp h]

theorem Pi_low_norm_sq (p : KeyDistribution X Y) (q : ℕ)
    (hq : 1≤q) (hX : q+1≤Fintype.card X) (hm : 2≤Fintype.card Y)
    (hk : KWise (2*q+1) p.mass) (a : Assignment X Y q)
    (v : KeyHilbert X Y p) (hv : v∈lowDegree X Y p q) :
    ‖Pi X Y p a.1.val a.2 v‖^2 ≤ u q (Fintype.card Y)*‖v‖^2 := by
  obtain ⟨g,hg,rfl⟩ := lowDegree_representation p q v hv
  rw [event_norm_sq,weighted_energy]
  exact theoremW_proof q hq hX hm p.mass (probability_mass p _) hk a.1.val a.1.property a.2 g hg

theorem P_norm_le (p : KeyDistribution X Y) (q : ℕ) (v : KeyHilbert X Y p) :
    ‖P X Y p q v‖≤‖v‖ := by
  change ‖(lowDegree X Y p q).orthogonalProjectionOnto v‖≤‖v‖
  calc
    _ ≤ ‖(lowDegree X Y p q).orthogonalProjectionOnto‖*‖v‖ :=
      (lowDegree X Y p q).orthogonalProjectionOnto.le_opNorm v
    _ ≤ 1*‖v‖ := mul_le_mul_of_nonneg_right
      (lowDegree X Y p q).orthogonalProjectionOnto_norm_le (norm_nonneg v)
    _ = _ := one_mul _

theorem P_adjoint (p : KeyDistribution X Y) (q : ℕ) :
    ContinuousLinearMap.adjoint (P X Y p q)=P X Y p q := by
  exact (isSelfAdjoint_starProjection (lowDegree X Y p q)).adjoint_eq

theorem Pi_adjoint (p : KeyDistribution X Y) (S : Finset X) (y : ↥S→Y) :
    ContinuousLinearMap.adjoint (Pi X Y p S y)=Pi X Y p S y := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro v w
  simp only [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Pi.star_apply]
  apply sum_congr rfl
  intro F _
  by_cases h : keyEvent X Y S y F.val <;> simp [Pi_apply,h]

theorem compression_le_u (p : KeyDistribution X Y) (q : ℕ)
    (hq : 1≤q) (hX : q+1≤Fintype.card X) (hm : 2≤Fintype.card Y)
    (hk : KWise (2*q+1) p.mass) (a : Assignment X Y q) :
    ‖compression X Y p q a‖≤u q (Fintype.card Y) := by
  let A := (Pi X Y p a.1.val a.2).comp (P X Y p q)
  have hu := u_nonneg q (Fintype.card Y) hm
  have ha : ‖A‖≤Real.sqrt (u q (Fintype.card Y)) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro v
    have hv : P X Y p q v∈lowDegree X Y p q :=
      ((lowDegree X Y p q).orthogonalProjectionOnto v).property
    have h := Pi_low_norm_sq p q hq hX hm hk a _ hv
    have hp := P_norm_le p q v
    have hs := Real.sq_sqrt hu
    have hnn := norm_nonneg (P X Y p q v)
    have hnnv := norm_nonneg v
    have hsq : ‖P X Y p q v‖^2≤‖v‖^2 := by nlinarith
    have hh := mul_le_mul_of_nonneg_left hsq hu
    change ‖Pi X Y p a.1.val a.2 (P X Y p q v)‖≤_
    have hbound : ‖Pi X Y p a.1.val a.2 (P X Y p q v)‖^2≤
        (Real.sqrt (u q (Fintype.card Y))*‖v‖)^2 := by
      rw [mul_pow,Real.sq_sqrt hu]
      exact h.trans hh
    nlinarith [norm_nonneg (Pi X Y p a.1.val a.2 (P X Y p q v)),
      mul_nonneg (Real.sqrt_nonneg (u q (Fintype.card Y))) (norm_nonneg v)]
  have he : (ContinuousLinearMap.adjoint A).comp A=compression X Y p q a := by
    simp only [A,ContinuousLinearMap.adjoint_comp,P_adjoint,Pi_adjoint]
    ext v
    simp only [ContinuousLinearMap.comp_apply,compression,Pi_idempotent]
  rw [← he,ContinuousLinearMap.norm_adjoint_comp_self]
  nlinarith [norm_nonneg A,Real.sqrt_nonneg (u q (Fintype.card Y)),Real.sq_sqrt hu]

theorem OPT_le_u (p : KeyDistribution X Y) (q : ℕ)
    (hq : 1≤q) (hX : q+1≤Fintype.card X) (hm : 2≤Fintype.card Y)
    (hk : KWise (2*q+1) p.mass) : OPT X Y p q≤u q (Fintype.card Y) := by
  apply le_trans ((MacCircuit.theoremV (X:=X) (Y:=Y) hm p q hq).2 hX)
  obtain ⟨a,ha⟩ := operatorBound_is_max p q hX
  rw [← ha]
  exact compression_le_u p q hq hX hm hk a

end MacExact
