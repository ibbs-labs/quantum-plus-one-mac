module

public import Proofs.MAC.Normalise

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace MAC
variable {X Y : Type} [DecidableEq X] [DecidableEq Y]

def indicator (F : X → Y) (h : Transcript X Y) : ℝ :=
  if Consistent F h then 1 else 0

theorem consistent_append (F : X → Y) (h t : Transcript X Y) :
    Consistent F (h ++ t) ↔ Consistent F h ∧ Consistent F t := by
  simp only [Consistent,List.mem_append]
  constructor
  · intro H; exact ⟨fun a b hab => H a b (Or.inl hab),fun a b hab => H a b (Or.inr hab)⟩
  · rintro ⟨H,J⟩ a b (hab|hab)
    · exact H a b hab
    · exact J a b hab

theorem indicator_append (F : X → Y) (h t : Transcript X Y) :
    indicator F (h++t) = indicator F h * indicator F t := by
  classical
  simp only [indicator,consistent_append]
  split_ifs <;> simp_all

theorem indicator_cons (F : X → Y) (p : X × Y) (b : Bool) (h : Transcript X Y) :
    indicator F ((p,b)::h) = (if answer F p = b then 1 else 0) * indicator F h := by
  classical
  have hc : Consistent F ((p,b)::h) ↔ answer F p = b ∧ Consistent F h := by
    simp only [Consistent,List.mem_cons,Prod.mk.injEq]
    constructor
    · intro H; exact ⟨H p b (Or.inl ⟨rfl,rfl⟩),fun a c hm => H a c (Or.inr hm)⟩
    · rintro ⟨H,J⟩ a c (⟨rfl,rfl⟩|hm)
      · exact H
      · exact J a c hm
  simp only [indicator,hc]
  split_ifs <;> simp_all

def leaves {d : ℕ} : Tree X Y d → List (Transcript X Y × ((Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ)))
  | .stop => [([],LinearMap.id)]
  | .instrument I next => (List.ofFn fun i => (leaves (next i)).map
      (fun l => (l.1,l.2.comp (I.op i)))).flatten
  | .query p next =>
      (leaves (next false)).map (fun l => ((p,false)::l.1,l.2)) ++
      (leaves (next true)).map (fun l => ((p,true)::l.1,l.2))

def leafMass {d : ℕ} (s : Tree X Y d) (F : X → Y) (v : Fin d → ℂ) : ℝ :=
  ((leaves s).map (fun l => indicator F l.1 * energy (l.2 v))).sum

theorem leafMass_stop {d : ℕ} (F : X → Y) (v : Fin d → ℂ) :
    leafMass (Tree.stop : Tree X Y d) F v = energy v := by
  simp [leafMass,leaves,indicator,Consistent]

theorem leafMass_instrument {d : ℕ} (I : Instrument d) (next : Fin I.outcomes → Tree X Y d)
    (F : X → Y) (v : Fin d → ℂ) :
    leafMass (.instrument I next) F v = ∑ i, leafMass (next i) F (I.op i v) := by
  simp [leafMass,leaves,List.map_flatten,List.sum_flatten,List.map_ofFn,List.sum_ofFn,
    List.map_map,Function.comp_def,LinearMap.comp_apply]

theorem leafMass_query {d : ℕ} (p : X × Y) (next : Bool → Tree X Y d)
    (F : X → Y) (v : Fin d → ℂ) :
    leafMass (.query p next) F v = leafMass (next (answer F p)) F v := by
  cases ha : answer F p <;>
    simp [leafMass,leaves,List.map_map,Function.comp_def,indicator_cons,ha]

theorem complete_leaf_mass {d : ℕ} (s : Tree X Y d) (F : X → Y) (v : Fin d → ℂ) :
    leafMass s F v = energy v := by
  induction s generalizing v with
  | stop => exact leafMass_stop F v
  | instrument I next ih => rw [leafMass_instrument]; simpa only [ih] using I.complete v
  | query p next ih => rw [leafMass_query]; exact ih _ v

theorem prefix_consistency {d : ℕ} (s : Tree X Y d) (F : X → Y)
    (h : Transcript X Y) (K : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ)) (v : Fin d → ℂ) :
    ((leaves s).map (fun l => indicator F (l.1 ++ h) * energy (l.2 (K v)))).sum =
      indicator F h * energy (K v) ∧
    ((leaves s).map (fun l => indicator F l.1 * energy (l.2 (K v)))).sum = energy (K v) := by
  constructor
  · simp only [indicator_append]
    have hfactor : ∀ l : Transcript X Y × ((Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ)),
        indicator F l.1 * indicator F h * energy (l.2 (K v)) =
        indicator F h * (indicator F l.1 * energy (l.2 (K v))) := by intro l; ring
    simp_rw [hfactor]
    rw [List.sum_map_mul_left]
    exact congrArg (fun z => indicator F h * z) (complete_leaf_mass s F (K v))
  · exact complete_leaf_mass s F (K v)

end MAC
