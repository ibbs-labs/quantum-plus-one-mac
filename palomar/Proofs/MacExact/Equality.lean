module

public import Proofs.MacExact.Lower
public import Proofs.MacExact.Upper

@[expose] public section

open scoped BigOperators
open MacCircuit MacBounds
noncomputable section
namespace MacExact
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [AddCommGroup Y]

theorem kwise_small_domain (p : KeyDistribution X Y) (k : ℕ)
    (hk : KWise k p.mass) (hX : Fintype.card X≤k) (F : Key X Y) :
    p.mass F=(1/(Fintype.card Y:ℝ))^(Fintype.card X) := by
  classical
  have h := hk Finset.univ (by simpa using hX) (restrict Finset.univ F)
  unfold marginal at h
  have he (G : Key X Y) : restrict Finset.univ G=restrict Finset.univ F ↔ G=F := by
    constructor
    · intro e
      funext x
      exact congrFun e ⟨x,Finset.mem_univ x⟩
    · intro e;rw [e]
  simp_rw [he] at h
  simpa using h

theorem theoremW_eq (p : KeyDistribution X Y) (q : ℕ)
    (hq : 1≤q) (hX : q+1≤Fintype.card X) (hm : 2≤Fintype.card Y)
    (hk : KWise (2*q+1) p.mass) :
    OPT X Y p q=u q (Fintype.card Y) :=
  le_antisymm (OPT_le_u p q hq hX hm hk) (lemmaL p q hX hm)

theorem theoremW_full (p : KeyDistribution X Y) (q : ℕ)
    (hq : 1≤q) (hX : q+1≤Fintype.card X) (hm : 2≤Fintype.card Y)
    (hk : KWise (2*q+1) p.mass) :
    (∀ (S : Finset X), S.card=q+1 → ∀ (y : ↥S→Y) (g : Key X Y→ℂ),
      g∈Vq q → eventEnergy p.mass S y g≤u q (Fintype.card Y)*energy p.mass g) ∧
    OPT X Y p q=u q (Fintype.card Y) := by
  constructor
  · intro S hS y g hg
    exact theoremW_proof q hq hX hm p.mass (probability_mass p _) hk S hS y g hg
  · exact theoremW_eq p q hq hX hm hk

theorem corollary36 (p : KeyDistribution X Y) (hX : 2≤Fintype.card X)
    (hm : 2≤Fintype.card Y) (hk : KWise 3 p.mass) :
    OPT X Y p 1=(2*(Fintype.card Y:ℝ)-1)/(Fintype.card Y:ℝ)^2 := by
  rw [theoremW_eq p 1 (by omega) hX hm hk]
  have h0 : (Fintype.card Y:ℝ)≠0 := by exact_mod_cast (show Fintype.card Y≠0 by omega)
  norm_num only [u, Nat.reduceAdd]
  field_simp
  <;> ring

theorem corollary37 (p : KeyDistribution X Y) (hX : 3≤Fintype.card X)
    (hm : 2≤Fintype.card Y) (hk : KWise 5 p.mass) :
    OPT X Y p 2=(3*(Fintype.card Y:ℝ)^2-3*(Fintype.card Y:ℝ)+1)/(Fintype.card Y:ℝ)^3 := by
  rw [theoremW_eq p 2 (by omega) hX hm hk]
  have h0 : (Fintype.card Y:ℝ)≠0 := by exact_mod_cast (show Fintype.card Y≠0 by omega)
  norm_num only [u, Nat.reduceAdd]
  field_simp
  <;> ring

theorem corollary37_impossible (p : KeyDistribution X Y) (hX : Fintype.card X<3)
    (hm : 2≤Fintype.card Y) : OPT X Y p 2=0 :=
  (MacCircuit.theoremV (X:=X) (Y:=Y) hm p 2 (by omega)).1 hX

end MacExact
