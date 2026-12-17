module

public import Proofs.MAC.Avoiding

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace MAC
open Moments
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [AddCommGroup Y]

def containing (q : ℕ) (a : X) : Submodule ℂ ((X → Y) → ℂ) :=
  Submodule.span ℂ {g | ∃ ψ : Fourier.CharacterFamily X Y,
    Fourier.charWeight ψ ≤ q ∧ ψ a ≠ 1 ∧ g = Fourier.eval ψ}

theorem split_members (q : ℕ) (a : X) (f : (X → Y) → ℂ) (hf : f ∈ Fourier.Vq q) :
    ∃ u ∈ containing q a, ∃ v ∈ avoiding q a, f = u+v := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨ψ,hψ,rfl⟩ := hg
    by_cases ha : ψ a = 1
    · exact ⟨0,(containing q a).zero_mem,Fourier.eval ψ,
        Submodule.subset_span ⟨ψ,hψ,ha,rfl⟩,by simp⟩
    · exact ⟨Fourier.eval ψ,Submodule.subset_span ⟨ψ,hψ,ha,rfl⟩,
        0,(avoiding q a).zero_mem,by simp⟩
  | zero => exact ⟨0,(containing q a).zero_mem,0,(avoiding q a).zero_mem,by simp⟩
  | add f g _ _ ihf ihg =>
    obtain ⟨u,hu,v,hv,hf⟩ := ihf
    obtain ⟨u',hu',v',hv',hg⟩ := ihg
    refine ⟨u+u',(containing q a).add_mem hu hu',v+v',(avoiding q a).add_mem hv hv',?_⟩
    rw [hf,hg]; abel
  | smul c f _ ih =>
    obtain ⟨u,hu,v,hv,hf⟩ := ih
    exact ⟨c • u,(containing q a).smul_mem c hu,c • v,(avoiding q a).smul_mem c hv,
      by rw [hf,smul_add]⟩

end MAC
