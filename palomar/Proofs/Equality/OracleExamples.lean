module

public import Proofs.Equality.Optimality
public import Proofs.MacBounds.Uniform

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace SolutionMAC
open ChallengeMAC
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [AddCommGroup Y]

theorem uniformLaw_mass : (uniformLaw X Y).mass = uniform := by
  funext F
  simp [uniformLaw, lawOfMap, uniform]

theorem uniformLaw_kwise (k : ℕ) : KWise k (uniformLaw X Y).mass := by
  rw [uniformLaw_mass, BridgeCore.kwise_eq, BridgeCore.uniform_eq]
  have h := MacBounds.uniform_kwise (X:=X) (Y:=Y) k
  have hi (i j : Fintype (X → Y)) :
      @MacBounds.uniform (X → Y) i = @MacBounds.uniform (X → Y) j := by
    rw [Subsingleton.elim i j]
  convert h using 2

theorem sanity_threewise_two_points : ∃ p : KeyDistribution (Fin 2) (ZMod 2), KWise 3 p.mass := by
  refine ⟨uniformLaw _ _, ?_⟩
  rw [uniformLaw_mass]
  exact MacBounds.uniform_kwise 3

theorem sanity_kwise_small_domain (p : KeyDistribution X Y) (k : ℕ) (hk : Fintype.card X < k)
    (hp : KWise k p.mass) : p.mass = uniform := by
  funext F
  have h := MacExact.kwise_small_domain (BridgeCore.law p) k hp (Nat.le_of_lt hk) F
  simpa [uniform, Fintype.card_fun, one_div_pow] using! h

theorem sanity_OPT_bounds (p : KeyDistribution X Y) (q : ℕ) : 0 ≤ OPT X Y p q ∧ OPT X Y p q ≤ 1 := by
  rw [BridgeCore.optimum_eq]
  exact MacCircuit.OPT_bounds (BridgeCore.law p) q

attribute [-instance] ZMod.instField in
theorem sanity_uniform_binary_q1 : OPT (Fin 2) (ZMod 2) (uniformLaw (Fin 2) (ZMod 2)) 1 = 3/4 := by
  rw [theoremW_eq (uniformLaw _ _) 1 (by decide) (by decide) (by decide)
    (by rw [uniformLaw_mass]; exact MacBounds.uniform_kwise 3)]
  norm_num [u]

attribute [-instance] ZMod.instField in
theorem sanity_uniform_binary_q2 : OPT (Fin 3) (ZMod 2) (uniformLaw (Fin 3) (ZMod 2)) 2 = 7/8 := by
  rw [theoremW_eq (uniformLaw _ _) 2 (by decide) (by decide) (by decide)
    (by rw [uniformLaw_mass]; exact MacBounds.uniform_kwise 5)]
  norm_num [u]

attribute [-instance] ZMod.instField in
theorem sanity_W_hypotheses (q : ℕ) :
    KWise (2*q+1) (uniformLaw (Fin (q+1)) (ZMod 2)).mass ∧
    ∃ n : ℕ, Nonempty (Strategy (Fin (q+1)) (ZMod 2) q n) := by
  constructor
  · exact uniformLaw_kwise (X:=Fin (q+1)) (Y:=ZMod 2) (2*q+1)
  · obtain ⟨n,s,_⟩ := MacExact.lemmaL_per_key (X:=Fin (q+1)) (Y:=ZMod 2) q
      (by simp) (by decide)
    exact ⟨n,⟨BridgeCore.strategyBack s⟩⟩

theorem sanity_weighted_span (p : KeyDistribution X Y) (q : ℕ) :
    (∀ g ∈ Vq (X:=X) (Y:=Y) q, weighted X Y p g ∈ lowDegree X Y p q) ∧
    (∀ v ∈ lowDegree X Y p q, ∃ g ∈ Vq (X:=X) (Y:=Y) q, weighted X Y p g = v) := by
  constructor
  · intro g hg
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨χ,hχ,rfl⟩ := hg
      exact Submodule.subset_span ⟨χ,hχ,rfl⟩
    | zero =>
      have hz := (lowDegree X Y p q).zero_mem
      simpa only [show weighted X Y p 0 = 0 by ext F; simp [weighted]] using hz
    | add g f hg hf ihg ihf =>
      have he : weighted X Y p (g+f) = weighted X Y p g + weighted X Y p f :=
        (MacCircuit.weightedLinear (BridgeCore.law p)).map_add g f
      rw [he]
      exact (lowDegree X Y p q).add_mem ihg ihf
    | smul c g hg ih =>
      have he : weighted X Y p (c • g) = c • weighted X Y p g :=
        (MacCircuit.weightedLinear (BridgeCore.law p)).map_smul c g
      rw [he]
      exact (lowDegree X Y p q).smul_mem c ih
  · intro v hv
    exact MacExact.lowDegree_representation (BridgeCore.law p) q v hv

theorem sanity_oracle_basis (n : ℕ) (F : Key X Y) (x : X) (z : Y) (a : Fin n) :
    oracle X Y n F (EuclideanSpace.single (x,z,a) 1) =
      EuclideanSpace.single (x,z+F x,a) 1 := by
  exact MacCircuit.oracle_basis n F (x,z,a)

theorem sanity_count_u (q m : ℕ) (hm : 1 ≤ m) :
    count q m / (m:ℚ)^(q+1) = uRat q m := by
  have hm0 : (m:ℚ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have he : (1:ℚ)-1/m = (m-1)/m := by field_simp
  simp only [count, uRat, he, div_pow]
  rw [sub_div, div_self (pow_ne_zero _ hm0)]
end SolutionMAC
