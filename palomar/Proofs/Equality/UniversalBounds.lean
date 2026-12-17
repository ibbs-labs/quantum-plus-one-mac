module

public import Proofs.Equality.StrictBound

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace BlockCounting
open MacBounds MacSubgroup MacCircuit
variable {X Y : Type} [Fintype X] [Fintype Y] [AddCommGroup Y]

theorem exact_2q_has_dual_word (C : AddSubgroup (X → Y)) (q : ℕ)
    (h : KWise (2*q) (cosetMass C 0)) (hn : ¬ KWise (2*q+1) (cosetMass C 0)) :
    ∃ δ : CharacterFamily X Y, annihilates C δ ∧ charWeight δ=2*q+1 := by
  obtain ⟨δ,ha,_,hw⟩ := exact_dual_word C q h hn
  exact ⟨δ,ha,hw⟩

theorem strict_bound_forall (C : AddSubgroup (X → Y)) (q : ℕ) (hq : 1 ≤ q)
    (hm : 2 ≤ Fintype.card Y) (h : KWise (2*q) (cosetMass C 0))
    (δ : CharacterFamily X Y) (ha : annihilates C δ) (hw : charWeight δ=2*q+1)
    (S : Finset X) (hsub : S ⊆ support δ) (hS : S.card=q+1) :
    1 ≤ (projectionLevel C S q).card ∧
      ∀ a : X → Y,
        (((ball (q+1) q (Fintype.card Y)+(projectionLevel C S q).card:ℕ):ℝ) /
          (Fintype.card Y:ℝ)^(q+1) ≤ OPT X Y (cosetDistribution C a) q) ∧
        u q (Fintype.card Y) < OPT X Y (cosetDistribution C a) q := by
  have hA : 1 ≤ (projectionLevel C S q).card := by
    apply Nat.succ_le_of_lt
    apply Finset.card_pos.mpr
    refine ⟨outside S δ,Finset.mem_filter.mpr ⟨?_,?_⟩⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,δ,ha,rfl⟩
    · rw [outside_weight S δ hsub,hw,hS]; omega
  refine ⟨hA,?_⟩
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
  have hp : (0:ℝ)<((projectionLevel C S q).card:ℝ) := by
    exact_mod_cast (show 0<(projectionLevel C S q).card by omega)
  linarith

end BlockCounting
