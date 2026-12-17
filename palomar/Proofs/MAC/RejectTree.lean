module

public import Proofs.MAC.ReducedState

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace MAC.RejectTree
variable {X Y : Type} [DecidableEq X] [DecidableEq Y]

def leaves {d : ℕ} : Tree X Y d →
    List (List (X × Y) × ((Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ)))
  | .stop => [([],LinearMap.id)]
  | .instrument I next => (List.ofFn fun i => (leaves (next i)).map
      (fun l => (l.1,l.2.comp (I.op i)))).flatten
  | .query p next => (leaves (next false)).map (fun l => (p::l.1,l.2))

theorem complete {d : ℕ} (s : Tree X Y d) (v : Fin d → ℂ) :
    ((leaves s).map (fun l => MAC.energy (l.2 v))).sum = MAC.energy v := by
  induction s generalizing v with
  | stop => simp [leaves]
  | instrument I next ih =>
    simp only [leaves,List.map_flatten,List.sum_flatten,List.map_ofFn,List.sum_ofFn,
      List.map_map,Function.comp_def,LinearMap.comp_apply]
    simpa only [ih] using I.complete v
  | query p next ih => simpa only [leaves,List.map_map,Function.comp_def] using ih false v

theorem path_of_mem {d : ℕ} (s : Tree X Y d)
    (l : List (X × Y) × ((Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ))) (hl : l ∈ leaves s) :
    MAC.RejectPath s l.1 := by
  induction s generalizing l with
  | stop => simp only [leaves,List.mem_singleton] at hl; subst l; exact .stop
  | instrument I next ih =>
    simp only [leaves] at hl
    obtain ⟨L,hL,hm⟩ := List.mem_flatten.mp hl
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp hL
    rw [← hi] at hm
    obtain ⟨r,hr,he⟩ := List.mem_map.mp hm
    rw [← he]
    exact .instrument I next i (ih i r hr)
  | query p next ih =>
    simp only [leaves,List.mem_map] at hl
    obtain ⟨l,hl,rfl⟩ := hl
    exact .query p next (ih false l hl)

def prefixMass {d : ℕ} : Tree X Y d → (X → Y) → (X → Fin d → ℂ) → ℝ
  | .stop, _, _ => 0
  | .instrument I next, F, U => ∑ i, prefixMass (next i) F (fun a => I.op i (U a))
  | .query p next, F, U =>
      (if F p.1 = p.2 then MAC.energy (U p.1) else 0) + prefixMass (next false) F U

def traceMass {d : ℕ} (ps : List (X × Y)) (K : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ))
    (F : X → Y) (U : X → Fin d → ℂ) : ℝ :=
  (ps.map (fun p => if F p.1 = p.2 then MAC.energy (K (U p.1)) else 0)).sum

theorem trace_comp {d : ℕ} (ps : List (X × Y))
    (K L : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ)) (F : X → Y) (U : X → Fin d → ℂ) :
    traceMass ps (K.comp L) F U = traceMass ps K F (fun a => L (U a)) := rfl

theorem prefix_decomposition {d : ℕ} (s : Tree X Y d) (F : X → Y) (U : X → Fin d → ℂ) :
    prefixMass s F U = ((leaves s).map (fun l => traceMass l.1 l.2 F U)).sum := by
  induction s generalizing U with
  | stop => simp [prefixMass,leaves,traceMass]
  | instrument I next ih =>
    simp only [prefixMass,leaves,List.map_flatten,List.sum_flatten,List.map_ofFn,List.sum_ofFn,
      List.map_map,Function.comp_def,trace_comp]
    exact Finset.sum_congr rfl fun i _ => ih i _
  | query p next ih =>
    simp only [prefixMass,leaves,List.map_map,Function.comp_def,traceMass,List.map_cons,List.sum_cons]
    rw [List.sum_map_add]
    by_cases h : F p.1 = p.2
    · simp only [h,if_true]
      rw [complete]
      exact congrArg (fun z => MAC.energy (U p.1) + z) (ih false U)
    · simp only [h,if_false,List.map_const',List.sum_replicate,smul_zero,zero_add]
      exact ih false U

theorem list_sum_map_mono {A : Type} (l : List A) (f g : A → ℝ)
    (h : ∀ a ∈ l, f a ≤ g a) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons]
    exact add_le_add (h a (by simp)) (ih (fun b hb => h b (by simp [hb])))

theorem list_sum_finset {A : Type} [DecidableEq A] (l : List A) (hl : l.Nodup) (f : A → ℝ) :
    (l.map f).sum = ∑ a ∈ l.toFinset, f a := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h := List.nodup_cons.mp hl
    simp only [List.map_cons,List.sum_cons,List.toFinset_cons]
    rw [Finset.sum_insert (by simpa using h.1),ih h.2]

theorem trace_bound [Fintype X] [Fintype Y] {d : ℕ} (ps : List (X × Y)) (hps : ps.Nodup)
    (K : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ)) (F : X → Y) (U : X → Fin d → ℂ) :
    traceMass ps K F U ≤ ∑ a : X, MAC.energy (K (U a)) := by
  unfold traceMass
  rw [list_sum_finset ps hps]
  calc
    _ ≤ ∑ p : X × Y, if F p.1 = p.2 then MAC.energy (K (U p.1)) else 0 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intro p _ _; split_ifs
      · exact MAC.energy_nonneg _
      · exact le_rfl
    _ = _ := by rw [Fintype.sum_prod_type]; simp

theorem list_sum_fintype {A I : Type} [Fintype I] (l : List A) (f : A → I → ℝ) :
    (l.map (fun a => ∑ i, f a i)).sum = ∑ i, (l.map (fun a => f a i)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons,List.sum_cons,ih,Finset.sum_add_distrib]

theorem prefix_bound [Fintype X] [Fintype Y] {d : ℕ} (s : Tree X Y d)
    (hs : ∀ ps, MAC.RejectPath s ps → ps.Nodup) (F : X → Y) (U : X → Fin d → ℂ) :
    prefixMass s F U ≤ ∑ a : X, MAC.energy (U a) := by
  rw [prefix_decomposition]
  calc
    _ ≤ ((leaves s).map (fun l => ∑ a : X, MAC.energy (l.2 (U a)))).sum := by
      apply list_sum_map_mono
      intro l hl
      exact trace_bound l.1 (hs _ (path_of_mem s l hl)) l.2 F U
    _ = _ := by rw [list_sum_fintype]; simp only [complete]

end MAC.RejectTree
