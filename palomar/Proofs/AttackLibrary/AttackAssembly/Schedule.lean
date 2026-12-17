module

public import Proofs.AttackLibrary.AttackAssembly.QueryEigen

@[expose] public section

open scoped BigOperators
open Finset AttackFourier
noncomputable section
namespace AttackAssembly

theorem low_has_trivial {Y : Type} [AddCommGroup Y] (q : ℕ)
    (β : Fin (q+1) → AddChar Y ℂ) (hβ : charWeight β ≤ q) :
    ∃ j, β j = 1 := by
  classical
  by_contra hn
  have ha : ∀ j, β j ≠ 1 := by simpa using hn
  have he : support β = univ := by ext j;simp [support,ha]
  have : charWeight β = q+1 := by simp [charWeight,he]
  omega

theorem exists_query_schedule {X Y : Type} [Fintype X] [Fintype Y] [AddCommGroup Y]
    (q : ℕ) (s : Fin (q+1) → X) (β : Fin (q+1) → AddChar Y ℂ)
    (hβ : charWeight β ≤ q) :
    ∃ xs : Fin q → X, ∃ cs : Fin q → AddChar Y ℂ,
      ∀ F : X → Y, (∏ j, cs j (F (xs j))) = eval β (F ∘ s) := by
  classical
  obtain ⟨a,ha⟩ := low_has_trivial q β hβ
  refine ⟨fun j => s (a.succAbove j),fun j => β (a.succAbove j),?_⟩
  intro F
  symm
  simpa [eval,ha,Function.comp_def] using
    Fin.prod_univ_succAbove (fun j => β j (F (s j))) a

end AttackAssembly
