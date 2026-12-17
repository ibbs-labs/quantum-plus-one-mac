module

public import Proofs.AttackLibrary.AttackFourier.Counting
public import Proofs.AttackLibrary.AttackFourier.Split
public import Proofs.AttackLibrary.AttackFourier.Binomial

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace AttackFourier

def outsideCoeff {X Y : Type*} [Fintype X] [Fintype Y] [AddCommGroup Y]
    (S : Finset X) (q : ℕ) (y0 : ↥S → Y) (c : LowCharacter X Y q → ℂ)
    (χ : LowCharacter ↥(outside S) Y q) : ℂ :=
  ∑ ψ : LowCharacter ↥S Y (q-charWeight χ.val),
    c ((lowSplitEquiv (Y:=Y) S q).symm ⟨χ,ψ⟩) * eval ψ.val y0

def blockEnergy {X Y : Type*} [Fintype X] [Fintype Y] [AddCommGroup Y]
    (S : Finset X) (q : ℕ) (c : LowCharacter X Y q → ℂ)
    (χ : LowCharacter ↥(outside S) Y q) : ℝ :=
  ∑ ψ : LowCharacter ↥S Y (q-charWeight χ.val),
    ‖c ((lowSplitEquiv (Y:=Y) S q).symm ⟨χ,ψ⟩)‖^2

def outsideMass {X Y : Type*} [Fintype X] [Fintype Y] [AddCommGroup Y]
    (S : Finset X) (q : ℕ) (y0 : ↥S → Y) (c : LowCharacter X Y q → ℂ) (r : ℕ) : ℝ :=
  ∑ χ : LowCharacter ↥(outside S) Y q,
    if charWeight χ.val=r then ‖outsideCoeff S q y0 c χ‖^2 else 0

theorem outside_mass_nonneg {X Y : Type*} [Fintype X] [Fintype Y] [AddCommGroup Y]
    (S : Finset X) (q : ℕ) (y0 : ↥S → Y) (c : LowCharacter X Y q → ℂ) (r : ℕ) :
    0 ≤ outsideMass S q y0 c r := by
  apply Finset.sum_nonneg
  intro χ hχ
  split_ifs <;> positivity

set_option maxHeartbeats 2000000 in
theorem outside_coefficient_bound {X Y : Type*} [Fintype X] [Fintype Y] [AddCommGroup Y]
    (S : Finset X) (q : ℕ) (hS : S.card=q+1) (hm : 2 ≤ Fintype.card Y)
    (y0 : ↥S → Y) (c : LowCharacter X Y q → ℂ) (χ : LowCharacter ↥(outside S) Y q) :
    ‖outsideCoeff S q y0 c χ‖^2 / (weight q (charWeight χ.val) (Fintype.card Y):ℝ) ≤
      blockEnergy S q c χ := by
  have hcs := coefficient_cauchy_schwarz
    (fun ψ : LowCharacter ↥S Y (q-charWeight χ.val) => c ((lowSplitEquiv (Y:=Y) S q).symm ⟨χ,ψ⟩))
    (fun ψ => eval ψ.val y0) (fun ψ => eval_norm ψ.val y0)
  have hcardQ := paper_weight_count (I:=↥S) (Y:=Y) q (charWeight χ.val)
    ((Fintype.card_coe S).trans hS)
  have hcard : (Fintype.card (LowCharacter ↥S Y (q-charWeight χ.val)):ℝ) =
      (weight q (charWeight χ.val) (Fintype.card Y):ℝ) := by
    have hcast := congrArg (fun z : ℚ => (z:ℝ)) hcardQ
    simp only [Rat.cast_natCast] at hcast
    refine Eq.trans ?_ hcast
    apply congrArg (fun n : ℕ => (n:ℝ))
    exact congrArg
      (fun inst : Fintype (LowCharacter ↥S Y (q-charWeight χ.val)) => @Fintype.card _ inst)
      (Subsingleton.elim _ _)
  have hw : (0:ℝ) < (weight q (charWeight χ.val) (Fintype.card Y):ℝ) := by
    exact_mod_cast (weight_positive q (charWeight χ.val) (Fintype.card Y) hm).1
  rw [hcard] at hcs
  apply (div_le_iff₀ hw).2
  simpa only [outsideCoeff,blockEnergy,mul_comm] using hcs

theorem regroup_energy {X Y : Type*} [Fintype X] [Fintype Y] [AddCommGroup Y]
    (S : Finset X) (q : ℕ) (c : LowCharacter X Y q → ℂ) :
    (∑ ψ, ‖c ψ‖^2) = ∑ χ : LowCharacter ↥(outside S) Y q, blockEnergy S q c χ := by
  have h := Fintype.sum_equiv (lowSplitEquiv (Y:=Y) S q)
    (fun ψ => ‖c ψ‖^2) (fun p => ‖c ((lowSplitEquiv (Y:=Y) S q).symm p)‖^2)
    (fun ψ => by simp)
  simpa only [Fintype.sum_sigma,blockEnergy] using h

theorem regroup_outside {X Y : Type*} [Fintype X] [Fintype Y] [AddCommGroup Y]
    (S : Finset X) (q : ℕ) (y0 : ↥S → Y) (c : LowCharacter X Y q → ℂ)
    (F : X → Y) (hA : restrict S F=y0) :
    (∑ ψ, c ψ * eval ψ.val F) =
      ∑ χ : LowCharacter ↥(outside S) Y q, outsideCoeff S q y0 c χ * eval χ.val (restrict (outside S) F) := by
  have h := Fintype.sum_equiv (lowSplitEquiv (Y:=Y) S q)
    (fun ψ => c ψ * eval ψ.val F)
    (fun p => c ((lowSplitEquiv (Y:=Y) S q).symm p) * eval ((lowSplitEquiv (Y:=Y) S q).symm p).val F)
    (fun ψ => by simp)
  rw [h, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro χ hχ
  simp only [lowSplit_join_eval,hA,outsideCoeff,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro ψ hψ
  ring

theorem mass_weight_regroup {X Y : Type*} [Fintype X] [Fintype Y] [AddCommGroup Y]
    (S : Finset X) (q : ℕ) (y0 : ↥S → Y) (c : LowCharacter X Y q → ℂ)
    (d : ℕ → ℝ) :
    (∑ r ∈ Finset.range (q+1), outsideMass S q y0 c r / d r) =
      ∑ χ : LowCharacter ↥(outside S) Y q, ‖outsideCoeff S q y0 c χ‖^2 / d (charWeight χ.val) := by
  simp only [outsideMass,Finset.sum_div]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro χ hχ
  rw [Finset.sum_eq_single (charWeight χ.val)]
  · simp
  · intro r hr hne
    simp [Ne.symm hne]
  · intro hnot
    exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le χ.property)))

theorem W1 {X Y : Type*} [Fintype X] [Fintype Y] [AddCommGroup Y]
    (q : ℕ) (hq : 1 ≤ q) (p : (X → Y) → ℝ) (hp : probability p) (hk : KWise (2*q) p)
    (S : Finset X) (hS : S.card=q+1) (hm : 2 ≤ Fintype.card Y) (y0 : ↥S → Y)
    (g : (X → Y) → ℂ) (hg : g ∈ Vq q) :
    ∃ c : LowCharacter X Y q → ℂ,
      (g = fun F => ∑ ψ, c ψ * eval ψ.val F) ∧
      (∀ F, restrict S F=y0 → g F =
        ∑ χ : LowCharacter ↥(outside S) Y q, outsideCoeff S q y0 c χ * eval χ.val (restrict (outside S) F)) ∧
      (∑ r ∈ Finset.range (q+1), outsideMass S q y0 c r / (weight q r (Fintype.card Y):ℝ)) ≤ energy p g := by
  obtain ⟨c,hg',he⟩ := span_parseval q p hp hk g hg
  refine ⟨c,hg',?_,?_⟩
  · intro F hA
    rw [hg']
    exact regroup_outside S q y0 c F hA
  · rw [he,mass_weight_regroup,regroup_energy S q c]
    apply Finset.sum_le_sum
    intro χ hχ
    exact outside_coefficient_bound S q hS hm y0 c χ

end AttackFourier
