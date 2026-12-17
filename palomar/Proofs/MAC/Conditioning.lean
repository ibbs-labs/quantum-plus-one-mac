module

public import Proofs.MAC.Moments
public import Proofs.MAC.Prefix

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace MAC
open Moments
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

def outside (a : X) (F : X → Y) : {x : X // x ≠ a} → Y := fun x => F x

def eventMass (p : (X → Y) → ℝ) (a : X) (y : Y) : ℝ :=
  ∑ F, if F a = y then p F else 0

def conditioned (p : (X → Y) → ℝ) (a : X) (y : Y)
    (g : {x : X // x ≠ a} → Y) : ℝ :=
  (Fintype.card Y : ℝ) * ∑ F, if F a = y ∧ outside a F = g then p F else 0

theorem event_mass_uniform (p : (X → Y) → ℝ) (k : ℕ)
    (hk : KWiseUniform k p) (hk1 : 1 ≤ k) (a : X) (y : Y) :
    eventMass p a y = 1 / (Fintype.card Y : ℝ) := by
  have H := hk {a} (by simpa using hk1) (fun _ => y)
  have he (F : X → Y) : restrictAssignment {a} F = (fun _ => y) ↔ F a = y := by
    constructor
    · intro h; exact congrFun h ⟨a,by simp⟩
    · intro h; funext x
      have hx : x.val = a := Finset.mem_singleton.mp x.property
      simpa [restrictAssignment,hx] using h
  simpa [marginal,eventMass,he] using H

theorem conditioned_sum (p : (X → Y) → ℝ) (a : X) (y : Y) :
    ∑ g, conditioned p a y g = (Fintype.card Y : ℝ) * eventMass p a y := by
  simp only [conditioned,← Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro F _
  by_cases h : F a = y <;> simp [h,eventMass]

theorem conditioned_probability (p : (X → Y) → ℝ) (hp : probabilityWeight p)
    (k : ℕ) (hk : KWiseUniform k p) (hk1 : 1 ≤ k) (a : X) (y : Y) :
    probabilityWeight (conditioned p a y) := by
  haveI : Nonempty Y := ⟨y⟩
  have hm : (Fintype.card Y : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  constructor
  · intro g
    apply mul_nonneg (Nat.cast_nonneg _)
    apply Finset.sum_nonneg
    intro F _; split_ifs <;> simp_all [hp.1 F]
  · rw [conditioned_sum,event_mass_uniform p k hk hk1 a y]
    field_simp

theorem conditioning_identity (p : (X → Y) → ℝ) (a : X) (y : Y)
    (h : ({x : X // x ≠ a} → Y) → ℝ) :
    (∑ F, if F a = y then p F * h (outside a F) else 0) =
      (1 / (Fintype.card Y : ℝ)) * ∑ g, conditioned p a y g * h g := by
  haveI : Nonempty Y := ⟨y⟩
  have hm : (Fintype.card Y : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [conditioned,mul_assoc,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro F _
  by_cases hF : F a = y
  · simp [hF,hm]
  · simp [hF]

theorem conditioned_marginal (p : (X → Y) → ℝ) (a : X) (y : Y)
    (S : Finset {x : X // x ≠ a}) (b : ↥S → Y) :
    marginal S (conditioned p a y) b = (Fintype.card Y : ℝ) *
      ∑ F, if F a = y ∧ restrictAssignment S (outside a F) = b then p F else 0 := by
  unfold marginal conditioned
  have hf (c : Prop) [Decidable c] (z : ℝ) :
      (if c then (Fintype.card Y : ℝ) * z else 0) =
        (Fintype.card Y : ℝ) * (if c then z else 0) := by split_ifs <;> simp
  simp_rw [hf]
  rw [← Finset.mul_sum]
  congr 1
  have H := fiber_expectation (outside a) (fun F => if F a = y then p F else 0)
    (fun g => if restrictAssignment S g = b then (1 : ℝ) else 0)
  calc
    _ = ∑ g : ({x : X // x ≠ a} → Y),
      (∑ F : (X → Y), if outside a F = g then (if F a = y then p F else 0) else 0) •
        (if restrictAssignment S g = b then (1 : ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro g _
      by_cases hg : restrictAssignment S g = b
      · simp only [hg,if_pos,smul_eq_mul,mul_one]
        apply Finset.sum_congr rfl
        intro F _
        by_cases ha : F a = y <;> by_cases ho : outside a F = g <;> simp [ha,ho]
      · simp [hg]
    _ = ∑ F : (X → Y), (if F a = y then p F else 0) •
      (if restrictAssignment S (outside a F) = b then (1 : ℝ) else 0) := H.symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro F _
      by_cases ha : F a = y <;> by_cases hb : restrictAssignment S (outside a F) = b <;>
        simp [ha,hb]

def liftSet (a : X) (S : Finset {x : X // x ≠ a}) : Finset X :=
  S.map ⟨Subtype.val,Subtype.val_injective⟩

theorem not_mem_lift (a : X) (S : Finset {x : X // x ≠ a}) : a ∉ liftSet a S := by
  simp only [liftSet,Finset.mem_map,Function.Embedding.coeFn_mk,not_exists,not_and]
  intro x _ hx
  exact x.property hx

theorem mem_lift (a : X) (S : Finset {x : X // x ≠ a}) (x : X) (hx : x ≠ a) :
    x ∈ liftSet a S ↔ (⟨x,hx⟩ : {x : X // x ≠ a}) ∈ S := by
  simp only [liftSet,Finset.mem_map,Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨z,hz,he⟩
    have he' : z = ⟨x,hx⟩ := Subtype.ext he
    simpa [he'] using hz
  · intro h; exact ⟨⟨x,hx⟩,h,rfl⟩

def jointAssignment (a : X) (y : Y) (S : Finset {x : X // x ≠ a}) (b : ↥S → Y) :
    ↥(insert a (liftSet a S)) → Y := fun x =>
  if hx : x.val = a then y else
    b ⟨⟨x.val,hx⟩,(mem_lift a S x.val hx).mp
      ((Finset.mem_insert.mp x.property).resolve_left hx)⟩

theorem joint_fiber (a : X) (y : Y) (S : Finset {x : X // x ≠ a})
    (b : ↥S → Y) (F : X → Y) :
    restrictAssignment (insert a (liftSet a S)) F = jointAssignment a y S b ↔
      F a = y ∧ restrictAssignment S (outside a F) = b := by
  constructor
  · intro H
    constructor
    · have h := congrFun H ⟨a,by simp⟩
      simpa [restrictAssignment,jointAssignment] using h
    · funext x
      have hm : x.val.val ∈ liftSet a S := (mem_lift a S _ x.val.property).mpr x.property
      have h := congrFun H ⟨x.val.val,Finset.mem_insert_of_mem hm⟩
      simpa [restrictAssignment,jointAssignment,x.val.property,outside] using h
  · rintro ⟨Ha,Hb⟩
    funext x
    by_cases hx : x.val = a
    · simp [restrictAssignment,jointAssignment,hx,Ha]
    · have hm := (mem_lift a S x.val hx).mp
        ((Finset.mem_insert.mp x.property).resolve_left hx)
      have h := congrFun Hb ⟨⟨x.val,hx⟩,hm⟩
      simpa [restrictAssignment,jointAssignment,hx,outside] using h

theorem conditioned_kwise (p : (X → Y) → ℝ) (k : ℕ)
    (hk : KWiseUniform (k+1) p) (a : X) (y : Y) :
    KWiseUniform k (conditioned p a y) := by
  haveI : Nonempty Y := ⟨y⟩
  have hm : (Fintype.card Y : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  intro S hS b
  rw [conditioned_marginal]
  have hcard : (insert a (liftSet a S)).card = S.card + 1 := by
    rw [Finset.card_insert_of_notMem (not_mem_lift a S)]
    simp [liftSet]
  have H := hk (insert a (liftSet a S)) (by rw [hcard]; omega) (jointAssignment a y S b)
  simp only [marginal,joint_fiber,hcard] at H
  rw [H,pow_succ]
  field_simp

end MAC
