module

public import Proofs.MAC.LearnHuntGame

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace MAC.Learning
variable {X Y : Type} [Fintype X] [Fintype Y] [AddCommGroup Y]

theorem guess_mass {q : ℕ} (p : (X → Y) → ℝ) (hp : Moments.KWiseUniform (q+1) p)
    (b : X) (ys : Finset Y) :
    ∑ F, p F * (if F b ∈ ys then (1 : ℝ) else 0) = ys.card / (Fintype.card Y : ℝ) := by
  have hi : ∀ F : X → Y, (if F b ∈ ys then (1 : ℝ) else 0) =
      ∑ y ∈ ys, if F b=y then 1 else 0 := by
    intro F; simp
  simp_rw [hi,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [mul_ite,mul_one,mul_zero]
  change (∑ y ∈ ys, eventMass p b y) = _
  simp_rw [event_mass_uniform p (q+1) hp (by omega)]
  simp [div_eq_mul_inv]

def guesses (h : ℕ) : List Y := Finset.univ.toList.take h

theorem guesses_nodup (h : ℕ) : (guesses (Y := Y) h).Nodup :=
  (Finset.nodup_toList _).take

theorem guesses_length (h : ℕ) : (guesses (Y := Y) h).length = min h (Fintype.card Y) := by
  simp [guesses]

theorem min_ratio (h m : ℕ) (hm : 0<m) :
    (min h m : ℕ) / (m : ℝ) = min 1 ((h : ℝ)/m) := by
  have hm' : (0 : ℝ)<m := by exact_mod_cast hm
  by_cases hh : h≤m
  · rw [Nat.min_eq_left hh,min_eq_right ((div_le_one hm').mpr (by exact_mod_cast hh))]
  · have hmh : m≤h := by omega
    rw [Nat.min_eq_right hmh,min_eq_left ((one_le_div hm').mpr (by exact_mod_cast hmh)),div_self (ne_of_gt hm')]

theorem learn_and_hunt {q N : ℕ} (hN : q≤N) (s : Fin (q+1) ↪ X)
    (p : (X → Y) → ℝ) (hp : Moments.probabilityWeight p) (hk : Moments.KWiseUniform (q+1) p) :
    ∃ n, ∃ a : Signing.Strategy X Y q n,
      ∃ v : MAC.Strategy X Y (Signing.privateDimension X Y n) N,
        success q p (Signing.postState a) v = min 1 (((N-q : ℕ) : ℝ)/(Fintype.card Y : ℝ)) := by
  let ys := guesses (Y := Y) (N-q)
  let a : Signing.Strategy X Y q (memorySize q Y) := Signing.fromAttack (learningStrategy s)
  let v₀ := huntStrategy s ys
  have hb : q+ys.length≤N := by
    dsimp [ys]; rw [guesses_length]; omega
  let v : MAC.Strategy X Y (Signing.privateDimension X Y (memorySize q Y)) N :=
    ⟨v₀.tree,le_trans v₀.bound hb⟩
  refine ⟨memorySize q Y,a,v,?_⟩
  change (∑ F,p F*run (huntStrategy s ys).tree F
    (Signing.postState (Signing.fromAttack (learningStrategy s)) F) (wins q) ∅) = _
  simp_rw [huntStrategy_pointwise]
  have he := guess_mass p hk (s 0) ys.toFinset
  simp only [List.mem_toFinset] at he
  rw [he,List.toFinset_card_of_nodup (guesses_nodup _)]
  rw [guesses_length,min_ratio _ _ (Fintype.card_pos)]

end MAC.Learning
