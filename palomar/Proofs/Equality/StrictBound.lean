module

public import Proofs.Equality.BlockInjection
public import Proofs.MacSubgroup.ReachableAttack
public import Proofs.MacBounds.Constants
public import Proofs.MacBinomial.Binomial

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace BlockCounting
open MacBounds MacSubgroup MacCircuit
variable {X Y : Type} [Fintype X] [Fintype Y] [AddCommGroup Y]

theorem exact_dual_word (C : AddSubgroup (X → Y)) (q : ℕ)
    (h : KWise (2*q) (cosetMass C 0)) (hn : ¬ KWise (2*q+1) (cosetMass C 0)) :
    ∃ δ : CharacterFamily X Y, annihilates C δ ∧ δ ≠ 1 ∧ charWeight δ=2*q+1 := by
  by_contra he
  apply hn
  apply dual_distance_reverse C (2*q+1)
  intro δ ha hne
  have hl := dual_distance_forward C (2*q) h δ ha hne
  have hd : charWeight δ ≠ 2*q+1 := by
    intro hd
    exact he ⟨δ,ha,hne,hd⟩
  omega

theorem outside_weight (S : Finset X) (δ : CharacterFamily X Y)
    (hS : S ⊆ support δ) : charWeight (outside S δ) = charWeight δ-S.card := by
  have he : (support (outside S δ)).image Subtype.val = support δ \ S := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      apply Finset.mem_sdiff.mpr
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩, y.property⟩
    · intro hx
      obtain ⟨hd,hs⟩ := Finset.mem_sdiff.mp hx
      exact Finset.mem_image.mpr ⟨⟨x,hs⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hd).2⟩,rfl⟩
  have hc := congrArg Finset.card he
  rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_sdiff_of_subset hS] at hc
  exact hc

theorem dual_word_projection (C : AddSubgroup (X → Y)) (q : ℕ)
    (δ : CharacterFamily X Y) (ha : annihilates C δ) (hw : charWeight δ=2*q+1) :
    ∃ S : Finset X, S ⊆ support δ ∧ S.card=q+1 ∧ 1 ≤ (projectionLevel C S q).card := by
  have hs : q+1 ≤ (support δ).card := by change q+1 ≤ charWeight δ; omega
  obtain ⟨S,hS,hcard⟩ := Finset.exists_subset_card_eq hs
  refine ⟨S,hS,hcard,?_⟩
  apply Nat.succ_le_of_lt
  apply Finset.card_pos.mpr
  refine ⟨outside S δ,Finset.mem_filter.mpr ⟨?_,?_⟩⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,δ,ha,rfl⟩
  · rw [outside_weight S δ hS,hw,hcard]
    omega

theorem ball_count_cast (q m : ℕ) (hm : 1 ≤ m) :
    (ball (q+1) q m : ℝ) = (count q m : ℝ) := by
  have hb : (ball (q+1) q m : ℚ)=count q m := by
    have hh := MacBinomial.count_identity q ((m:ℚ)-1)
    have he : (1:ℚ)+((m:ℚ)-1)=m := by ring
    simpa only [ball,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub hm,Nat.cast_one,
      MacBinomial.partialBinomial,MacBinomial.countValue,he,count] using hh
  exact_mod_cast hb

theorem subgroup_attack_lower (C : AddSubgroup (X → Y)) (q : ℕ) (hq : 1 ≤ q)
    (h : KWise (2*q) (cosetMass C 0)) (S : Finset X) (hS : S.card=q+1) (a : X → Y) :
    ((ball (q+1) q (Fintype.card Y) + (projectionLevel C S q).card : ℕ) : ℝ) /
      (Fintype.card Y:ℝ)^(q+1) ≤ OPT X Y (cosetDistribution C a) q := by
  have hk : KWise (q+1) (cosetMass C 0) := by
    intro U hU b
    exact h U (by omega) b
  have hb := trivial_block_injection_lower_bound C S q hq h
  rw [hS] at hb
  have hr : ((ball (q+1) q (Fintype.card Y)+(projectionLevel C S q).card:ℕ):ℝ) ≤
      ((blockReach C q S 1).card:ℝ) := by exact_mod_cast hb
  exact (div_le_div_of_nonneg_right hr (by positivity)).trans
    (reachable_character_attack C q S hS hk 1 a)

theorem strict_bound (C : AddSubgroup (X → Y)) (q : ℕ) (hq : 1 ≤ q)
    (hm : 2 ≤ Fintype.card Y) (h : KWise (2*q) (cosetMass C 0))
    (hn : ¬ KWise (2*q+1) (cosetMass C 0)) :
    ∃ δ : CharacterFamily X Y, ∃ S : Finset X,
      annihilates C δ ∧ charWeight δ=2*q+1 ∧ S ⊆ support δ ∧ S.card=q+1 ∧
      1 ≤ (projectionLevel C S q).card ∧
      ∀ a : X → Y,
        (((ball (q+1) q (Fintype.card Y)+(projectionLevel C S q).card:ℕ):ℝ) /
          (Fintype.card Y:ℝ)^(q+1) ≤ OPT X Y (cosetDistribution C a) q) ∧
        u q (Fintype.card Y) < OPT X Y (cosetDistribution C a) q := by
  obtain ⟨δ,ha,hne,hw⟩ := exact_dual_word C q h hn
  obtain ⟨S,hsub,hS,hA⟩ := dual_word_projection C q δ ha hw
  refine ⟨δ,S,ha,hw,hsub,hS,hA,?_⟩
  intro a
  have hl := subgroup_attack_lower C q hq h S hS a
  refine ⟨hl,?_⟩
  rw [u_eq_count q _ hm, ← ball_count_cast q _ (by omega)]
  have hd : (0:ℝ)<(Fintype.card Y:ℝ)^(q+1) := by
    apply pow_pos
    exact_mod_cast (show 0<Fintype.card Y by omega)
  apply lt_of_lt_of_le _ hl
  apply (div_lt_div_iff_of_pos_right hd).mpr
  rw [Nat.cast_add]
  have hp : (0:ℝ)<((projectionLevel C S q).card:ℝ) := by exact_mod_cast (show 0<(projectionLevel C S q).card by omega)
  linarith

end BlockCounting
