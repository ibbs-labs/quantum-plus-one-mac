module

public import Bridges.Equality.CharacterBlocks
public import Proofs.Equality.BlockAttacks

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace BridgeA
open MacBounds MacSubgroup BlockCounting
variable {X Y : Type} [Fintype X] [Fintype Y] [AddCommGroup Y]

theorem block_factor_all (C : AddSubgroup (X → Y)) (S : Finset X) (ξ χ : AddChar C ℂ) :
    InBlock C S ξ χ ↔ ∃ β : CharacterFamily S Y, ξ * outputCharacter C S β=χ := by
  constructor
  · intro h
    let f := restrictionMap C S
    have hk : ∀ c, f.rangeRestrict c=0 → (χ/ξ) c=1 := by
      intro c hc
      exact h c (congrArg Subtype.val hc)
    obtain ⟨φ,hφ⟩ := factor_character f.rangeRestrict f.rangeRestrict_surjective (χ/ξ) hk
    obtain ⟨β,hβ⟩ := character_restriction_onto f.range φ
    refine ⟨β,?_⟩
    have he : outputCharacter C S β=χ/ξ := by
      ext c
      have hb := congrArg (fun θ : AddChar f.range ℂ => θ (f.rangeRestrict c)) hβ
      have hh := congrArg (fun θ : AddChar C ℂ => θ c) hφ
      change (globalChar β) (f c) = φ (f.rangeRestrict c) at hb
      change φ (f.rangeRestrict c) = (χ/ξ) c at hh
      exact hb.trans hh
    rw [he,mul_comm ξ,div_mul_cancel]
  · rintro ⟨β,rfl⟩ c hc
    simp only [mul_div_cancel_left,outputCharacter,AddChar.compAddMonoidHom_apply,hc,AddChar.map_zero_eq_one]

theorem inBlock_outside_all (C : AddSubgroup (X → Y)) (S : Finset X) (ρ τ : CharacterFamily X Y) :
    InBlock C S (restrictedCharacter C ρ) (restrictedCharacter C τ) ↔
      outside S τ ∈ outsideCoset C S ρ := by
  constructor
  · intro h
    obtain ⟨β,hβ⟩ := (block_factor_all C S _ _).mp h
    let v := extend (fun x => x ∈ S) β
    have hv : restrictedCharacter C (ρ*v) = restrictedCharacter C τ := by
      rw [restricted_mul,restricted_extend_inside]; exact hβ
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,τ/(ρ*v),?_,?_⟩
    · rw [annihilates_iff_restricted_one,restricted_div,hv]; simp
    · funext x
      change ρ x.val * (τ x.val / (ρ x.val * v x.val)) = τ x.val
      have hz : v x.val=1 := by simp [v,extend,x.property]
      rw [hz,mul_one]; simp [div_eq_mul_inv,mul_comm,mul_left_comm]
  · intro h
    obtain ⟨δ,ha,he⟩ := (Finset.mem_filter.mp h).2
    intro c hc
    rw [AddChar.div_apply']
    change eval τ c.val / eval ρ c.val=1
    have hprod : eval τ c.val=eval (ρ*δ) c.val := by
      apply Finset.prod_congr rfl
      intro x hx
      by_cases hS : x∈S
      · have hz : c.val x=0 := congrFun hc ⟨x,hS⟩
        simp [hz]
      · have hz := congrFun he ⟨x,hS⟩
        exact congrArg (fun χ : AddChar Y ℂ => χ (c.val x)) hz.symm
    have hm := congrArg (fun χ : AddChar C ℂ => χ c) (restricted_mul C ρ δ)
    change eval (ρ*δ) c.val=eval ρ c.val * eval δ c.val at hm
    rw [hprod,hm,ha c,mul_one]
    exact div_self ((globalChar ρ).val_isUnit c.val).ne_zero

theorem block_restriction_bijective_all (C : AddSubgroup (X → Y)) (S : Finset X)
    (q : ℕ) (h : KWise (2*q) (cosetMass C 0)) (ρ : CharacterFamily X Y) :
    Function.Bijective (fun ψ : AmbientBlock C S q ρ =>
      (⟨restrictedCharacter C ψ.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (inBlock_outside_all C S ρ ψ.val).mpr ψ.property.2,
        ψ.val,ψ.property.1,rfl⟩⟩ : ↥(blockReach C q S (restrictedCharacter C ρ)))) := by
  constructor
  · intro ψ φ he
    apply Subtype.ext
    have hh := low_restriction_injective C q h
      (a₁:=⟨ψ.val,ψ.property.1⟩) (a₂:=⟨φ.val,φ.property.1⟩) (congrArg Subtype.val he)
    exact congrArg (fun z : LowCharacter X Y q => z.val) hh
  · intro χ
    obtain ⟨hb,ψ,hw,he⟩ := (Finset.mem_filter.mp χ.property).2
    have hm : outside S ψ ∈ outsideCoset C S ρ := by
      apply (inBlock_outside_all C S ρ ψ).mp
      rw [he]; exact hb
    refine ⟨⟨ψ,hw,hm⟩,?_⟩
    apply Subtype.ext; exact he

theorem block_formula_all (C : AddSubgroup (X → Y)) (q : ℕ)
    (h : KWise (2*q) (cosetMass C 0)) (S : Finset X) (hS : S.card=q+1)
    (ρ : CharacterFamily X Y) :
    (blockReach C q S (restrictedCharacter C ρ)).card =
      ∑ u ∈ (outsideCoset C S ρ).filter (fun u => charWeight u ≤ q),
        ball (q+1) (q-charWeight u) (Fintype.card Y) := by
  have hb := Fintype.card_congr (Equiv.ofBijective _ (block_restriction_bijective_all C S q h ρ))
  have hc := Fintype.card_congr (blockSplitEquiv C S q ρ)
  rw [Fintype.card_coe] at hb
  rw [← hb,hc]
  change Fintype.card (Σ u : {u : CharacterFamily {x : X // x ∉ S} Y //
    u ∈ outsideCoset C S ρ ∧ charWeight u ≤ q}, LowCharacter S Y (q-charWeight u.val)) = _
  rw [Fintype.card_sigma]
  simp_rw [low_character_card,hS]
  exact (Finset.sum_subtype
    (p:=fun u => u ∈ outsideCoset C S ρ ∧ charWeight u ≤ q)
    ((outsideCoset C S ρ).filter (fun u => charWeight u ≤ q))
    (fun _ => Finset.mem_filter)
    (fun u => ball (q+1) (q-charWeight u) (Fintype.card Y))).symm

theorem matching_coset (C : AddSubgroup (X → Y)) (S : Finset X)
    (ξ : AddChar C ℂ) (ρ : CharacterFamily X Y) (hρ : restrictedCharacter C ρ=ξ) :
    ChallengeMAC.matchingCoset C S ξ = ↑(outsideCoset C S ρ) := by
  ext u
  change u ∈ ChallengeMAC.matchingCoset C S ξ ↔ u ∈ outsideCoset C S ρ
  constructor
  · rintro ⟨r,⟨r₀,hr₀,s,hs,d,hd,rfl⟩,hu⟩
    rw [BridgeC.restricted_character_eq] at hr₀
    have hr : restrictedCharacter C r₀=restrictedCharacter C ρ := hr₀.trans hρ.symm
    have hd' : annihilates C d := hd
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,r₀/ρ*d,?_,?_⟩
    · apply (annihilates_iff_restricted_one C _).mpr
      rw [restricted_mul,restricted_div,hr,(annihilates_iff_restricted_one C d).mp hd']
      simp
    · rw [← hu]
      funext x
      have hx : s x.val=1 := hs x.val x.property
      change ρ x.val * (r₀ x.val / ρ x.val * d x.val) = (r₀ x.val * s x.val) * d x.val
      rw [hx,mul_one]
      rw [← mul_assoc,mul_comm (ρ x.val) (r₀ x.val / ρ x.val),div_mul_cancel]
  · intro h
    obtain ⟨d,hd,he⟩ := (Finset.mem_filter.mp h).2
    refine ⟨ρ*1*d,?_,?_⟩
    · refine ⟨ρ,?_,1,?_,d,hd,rfl⟩
      · rw [BridgeC.restricted_character_eq]; exact hρ
      · intro x hx; rfl
    · change outside S (ρ*1*d)=u
      simpa only [mul_one] using he

theorem formula_sum (C : AddSubgroup (X → Y)) (S : Finset X) (q : ℕ)
    (ξ : AddChar C ℂ) (ρ : CharacterFamily X Y) (hρ : restrictedCharacter C ρ=ξ) :
    ChallengeMAC.blockFormulaSum C S q ξ =
      ∑ u ∈ (outsideCoset C S ρ).filter (fun u => charWeight u ≤ q),
        ball (q+1) (q-charWeight u) (Fintype.card Y) := by
  let U := (outsideCoset C S ρ).filter (fun u => charWeight u ≤ q)
  have hU (u : CharacterFamily {x : X // x ∉ S} Y) :
      (u ∈ ChallengeMAC.matchingCoset C S ξ ∧ ChallengeMAC.outsideWeight X Y u ≤ q) ↔ u ∈ U := by
    rw [matching_coset C S ξ ρ hρ]
    simp only [U,Finset.mem_coe,Finset.mem_filter]
    rfl
  unfold ChallengeMAC.blockFormulaSum
  rw [finsum_eq_sum_of_fintype]
  change (∑ u, if u ∈ ChallengeMAC.matchingCoset C S ξ ∧ ChallengeMAC.outsideWeight X Y u ≤ q
    then ChallengeMAC.nu (q+1) (Fintype.card Y) (q-ChallengeMAC.outsideWeight X Y u) else 0) = _
  calc
    _ = ∑ u, if u ∈ U then ball (q+1) (q-charWeight u) (Fintype.card Y) else 0 := by
      apply Finset.sum_congr rfl
      intro u hu
      by_cases hmem : u ∈ U
      · rw [if_pos ((hU u).mpr hmem),if_pos hmem]
        rfl
      · rw [if_neg (fun h => hmem ((hU u).mp h)),if_neg hmem]
    _ = ∑ u ∈ U, ball (q+1) (q-charWeight u) (Fintype.card Y) := by
      rw [← Finset.sum_filter]
      simp
end BridgeA
end
