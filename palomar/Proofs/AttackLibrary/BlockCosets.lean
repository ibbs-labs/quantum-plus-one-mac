module

public import Proofs.AttackLibrary.BlockInjection

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace BlockCounting
open AttackFourier Sharpness
variable {X Y : Type} [Fintype X] [Fintype Y] [AddCommGroup Y]

def outsideCoset (C : AddSubgroup (X → Y)) (S : Finset X)
    (ρ : CharacterFamily X Y) : Finset (CharacterFamily {x : X // x ∉ S} Y) :=
  Finset.univ.filter (fun u => ∃ ψ : CharacterFamily X Y,
    annihilates C ψ ∧ outside S (ρ * ψ) = u)

theorem restricted_mul (C : AddSubgroup (X → Y)) (ρ ψ : CharacterFamily X Y) :
    restrictedCharacter C (ρ * ψ) = restrictedCharacter C ρ * restrictedCharacter C ψ := by
  ext c
  simp [restrictedCharacter, globalChar, eval, Finset.prod_mul_distrib]

theorem restricted_div (C : AddSubgroup (X → Y)) (ρ ψ : CharacterFamily X Y) :
    restrictedCharacter C (ρ / ψ) = restrictedCharacter C ρ / restrictedCharacter C ψ := by
  ext c
  simpa only [AddChar.div_apply'] using! eval_quotient ρ ψ c.val

theorem annihilates_iff_restricted_one (C : AddSubgroup (X → Y)) (ψ : CharacterFamily X Y) :
    annihilates C ψ ↔ restrictedCharacter C ψ = 1 := by
  constructor
  · intro h; ext c; exact h c
  · intro h c; exact congrArg (fun χ : AddChar C ℂ => χ c) h

theorem restricted_extend_inside (C : AddSubgroup (X → Y)) (S : Finset X)
    (β : CharacterFamily ↥S Y) :
    restrictedCharacter C (extend (fun x => x ∈ S) β) = outputCharacter C S β := by
  ext c
  change (∏ x : X, (extend (fun x => x ∈ S) β x) (c.val x)) =
    ∏ x : ↥S, β x (c.val x.val)
  calc
    _ = ∏ x ∈ S, (extend (fun x => x ∈ S) β x) (c.val x) := by
      symm
      apply Finset.prod_subset (Finset.subset_univ S)
      intro x hx hn
      simp [extend,hn]
    _ = ∏ x : ↥S, β x (c.val x.val) := by
      rw [Finset.prod_subtype (p:=fun x => x ∈ S) S (fun _ => Iff.rfl)]
      apply Finset.prod_congr rfl
      intro x hx
      simp [extend,x.property]

theorem outsideCoset_self (C : AddSubgroup (X → Y)) (S : Finset X)
    (ρ : CharacterFamily X Y) : outside S ρ ∈ outsideCoset C S ρ := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, 1, ?_, ?_⟩
  · intro c; simp [eval]
  · simp

theorem outsideCoset_eq_of_mem (C : AddSubgroup (X → Y)) (S : Finset X)
    (ρ τ : CharacterFamily X Y) (h : outside S τ ∈ outsideCoset C S ρ) :
    outsideCoset C S τ = outsideCoset C S ρ := by
  obtain ⟨δ,ha,he⟩ := (Finset.mem_filter.mp h).2
  ext u
  simp only [outsideCoset,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨ψ,hψ,hu⟩
    refine ⟨δ*ψ,?_,?_⟩
    · rw [annihilates_iff_restricted_one,restricted_mul,
        (annihilates_iff_restricted_one C δ).mp ha,
        (annihilates_iff_restricted_one C ψ).mp hψ,one_mul]
    · rw [← hu]; funext x
      have hx := congrFun he x
      change ρ x.val * (δ x.val * ψ x.val) = τ x.val * ψ x.val
      change ρ x.val * δ x.val = τ x.val at hx
      rw [← mul_assoc,hx]
  · rintro ⟨ψ,hψ,hu⟩
    refine ⟨ψ/δ,?_,?_⟩
    · rw [annihilates_iff_restricted_one,restricted_div,
        (annihilates_iff_restricted_one C ψ).mp hψ,
        (annihilates_iff_restricted_one C δ).mp ha,div_one]
    · rw [← hu]; funext x
      have hx := congrFun he x
      change τ x.val * (ψ x.val / δ x.val) = ρ x.val * ψ x.val
      change ρ x.val * δ x.val = τ x.val at hx
      rw [← hx]; simp [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm]

theorem inBlock_iff_outside_mem (C : AddSubgroup (X → Y)) (S : Finset X)
    (hs : Function.Surjective (restrictionMap C S)) (ρ τ : CharacterFamily X Y) :
    InBlock C S (restrictedCharacter C ρ) (restrictedCharacter C τ) ↔
      outside S τ ∈ outsideCoset C S ρ := by
  constructor
  · intro h
    obtain ⟨β,hβ⟩ := (block_factor C S hs _ _).mp h
    let v := extend (fun x => x ∈ S) β
    have hv : restrictedCharacter C (ρ * v) = restrictedCharacter C τ := by
      rw [restricted_mul,restricted_extend_inside]; exact hβ
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,τ/(ρ*v),?_,?_⟩
    · rw [annihilates_iff_restricted_one,restricted_div,hv]; simp
    · funext x
      change ρ x.val * (τ x.val / (ρ x.val * v x.val)) = τ x.val
      have hz : v x.val = 1 := by simp [v,extend,x.property]
      rw [hz,mul_one]; simp [div_eq_mul_inv,mul_comm,mul_left_comm]
  · intro h
    obtain ⟨δ,ha,he⟩ := (Finset.mem_filter.mp h).2
    intro c hc
    rw [AddChar.div_apply']
    change eval τ c.val / eval ρ c.val = 1
    have hprod : eval τ c.val = eval (ρ*δ) c.val := by
      apply Finset.prod_congr rfl
      intro x hx
      by_cases hS : x ∈ S
      · have hz : c.val x = 0 := congrFun hc ⟨x,hS⟩
        simp [hz]
      · have hz := congrFun he ⟨x,hS⟩
        exact congrArg (fun χ : AddChar Y ℂ => χ (c.val x)) hz.symm
    have hm := congrArg (fun χ : AddChar C ℂ => χ c) (restricted_mul C ρ δ)
    change eval (ρ*δ) c.val = eval ρ c.val * eval δ c.val at hm
    rw [hprod,hm,ha c,mul_one]
    exact div_self ((globalChar ρ).val_isUnit c.val).ne_zero

theorem block_correspondence (C : AddSubgroup (X → Y)) (q : ℕ) (hq : 1 ≤ q)
    (h : KWise (2*q) (cosetMass C 0)) (S : Finset X) (hS : S.card=q+1)
    (ρ τ : CharacterFamily X Y) :
    InBlock C S (restrictedCharacter C ρ) (restrictedCharacter C τ) ↔
      outsideCoset C S ρ = outsideCoset C S τ := by
  rw [inBlock_iff_outside_mem C S (restriction_onto C (2*q) S (by omega) h)]
  constructor
  · intro he; exact (outsideCoset_eq_of_mem C S ρ τ he).symm
  · intro he; rw [he]; exact outsideCoset_self C S τ

end BlockCounting
