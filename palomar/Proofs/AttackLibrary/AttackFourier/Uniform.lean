module

public import Proofs.AttackLibrary.AttackFourier.Split

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace AttackFourier

theorem uniform_probability {A : Type*} [Fintype A] [Nonempty A] :
    probability (uniform (A:=A)) := by
  exact AttackMoments.uniform_probability

theorem uniform_kwise {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y] (k : ℕ) :
    KWise k (uniform (A:=X → Y)) := by
  intro S hS a
  exact AttackMoments.uniform_marginal S a

theorem kwise_mono {X Y : Type*} [Fintype X] [Fintype Y]
    {k l : ℕ} (p : (X → Y) → ℝ) (h : k ≤ l) (hl : KWise l p) : KWise k p := by
  intro S hS a
  exact hl S (hS.trans h) a

theorem uniform_mean {A : Type*} [Fintype A] (f : A → ℝ) :
    expectation uniform f = (Fintype.card A:ℝ)⁻¹ * ∑ a, f a := by
  simp only [expectation,uniform,smul_eq_mul,one_div,Finset.mul_sum]

theorem uniform_equiv {A B : Type*} [Fintype A] [Fintype B]
    (e : A ≃ B) (f : A → ℝ) :
    expectation uniform f = expectation uniform (fun b => f (e.symm b)) := by
  rw [uniform_mean,uniform_mean,Fintype.card_congr e]
  congr 1
  exact Fintype.sum_equiv e f (fun b => f (e.symm b)) (fun a => by simp)

theorem uniform_product {A B : Type*} [Fintype A] [Fintype B]
    (f : A → ℝ) (g : B → ℝ) :
    expectation uniform (fun ab : A × B => f ab.1 * g ab.2) =
      expectation uniform f * expectation uniform g := by
  have hs : (∑ ab : A × B, f ab.1*g ab.2) = (∑ a, f a)*(∑ b, g b) := by
    rw [Fintype.sum_prod_type,Finset.sum_mul_sum]
  rw [uniform_mean,uniform_mean,uniform_mean,Fintype.card_prod,Nat.cast_mul,mul_inv_rev,hs]
  ring

theorem uniform_one {A : Type*} [Fintype A] [Nonempty A] :
    expectation uniform (fun _ : A => (1:ℝ)) = 1 := by
  rw [uniform_mean]
  simp [Fintype.card_ne_zero]

theorem uniform_point {A : Type*} [Fintype A] (a : A) :
    expectation uniform (fun x => if x=a then (1:ℝ) else 0) = (Fintype.card A:ℝ)⁻¹ := by
  rw [uniform_mean]
  simp

def assignmentSplitEquiv {X Y : Type*} [Fintype X] (S : Finset X) :
    (X → Y) ≃ (↥S → Y) × (↥(outside S) → Y) where
  toFun F := (restrict S F, restrict (outside S) F)
  invFun ab := assemble S ab.1 ab.2
  left_inv F := assemble_restrictions S F
  right_inv ab := by
    apply Prod.ext
    · exact restrict_assemble_left S ab.1 ab.2
    · exact restrict_assemble_right S ab.1 ab.2

theorem assignmentSplitEquiv_symm {X Y : Type*} [Fintype X] (S : Finset X)
    (ab : (↥S → Y) × (↥(outside S) → Y)) :
    (assignmentSplitEquiv (Y:=Y) S).symm ab = assemble S ab.1 ab.2 := by
  rfl

set_option maxHeartbeats 2000000 in
theorem independent_event_energy {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y]
    (S : Finset X) (y0 : ↥S → Y) (g : (X → Y) → ℂ)
    (hg : DependsOn (outside S) g) :
    eventEnergy uniform S y0 g = (Fintype.card (↥S → Y):ℝ)⁻¹ * energy uniform g := by
  let h : (↥(outside S) → Y) → ℂ := outsideFunction S y0 g
  have hh (a : ↥S → Y) (b : ↥(outside S) → Y) : g (assemble S a b) = h b := by
    apply hg
    intro x hx
    have ha := congrFun (restrict_assemble_right S a b) ⟨x,hx⟩
    have hb := congrFun (restrict_assemble_right S y0 b) ⟨x,hx⟩
    exact ha.trans hb.symm
  have he : energy uniform g = expectation uniform (fun b => ‖h b‖^2) := by
    unfold energy
    rw [uniform_equiv (assignmentSplitEquiv (Y:=Y) S)]
    simp_rw [assignmentSplitEquiv_symm,hh]
    have hp := uniform_product (fun _ : ↥S → Y => (1:ℝ)) (fun b => ‖h b‖^2)
    have ho : expectation (uniform (A:=↥S → Y)) (fun _ => (1:ℝ)) = 1 := uniform_one
    rw [ho] at hp
    simpa only [one_mul] using hp
  rw [he]
  unfold eventEnergy
  rw [uniform_equiv (assignmentSplitEquiv (Y:=Y) S)]
  simp_rw [assignmentSplitEquiv_symm,restrict_assemble_left,hh]
  have hp := uniform_product (fun a : ↥S → Y => if a=y0 then (1:ℝ) else 0) (fun b => ‖h b‖^2)
  have hpoint : expectation (uniform (A:=↥S → Y)) (fun a => if a=y0 then (1:ℝ) else 0) =
      (Fintype.card (↥S → Y):ℝ)⁻¹ := by
    rw [uniform_mean]
    simp
  rw [hpoint] at hp
  simpa only [ite_mul,one_mul,zero_mul] using hp

theorem expectation_real_cast {A : Type*} [Fintype A] (p : A → ℝ) (f : A → ℝ) :
    ((expectation p f : ℝ):ℂ) = expectation p (fun a => (f a:ℂ)) := by
  simp only [expectation,smul_eq_mul,Complex.ofReal_sum,Complex.ofReal_mul,Complex.real_smul]

end AttackFourier
