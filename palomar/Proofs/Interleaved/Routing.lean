module

public import Proofs.Interleaved.Common

@[expose] public section

open scoped BigOperators ComplexOrder
open Matrix MAC.Interleaved
noncomputable section
attribute [local instance] Classical.propDecidable
namespace BridgeMAC3
open ChallengeMAC3
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [AddCommGroup Y]

abbrev D (X Y : Type) [Fintype X] [Fintype Y] (n : ℕ) := queryDimension (Option X) Y n

def rd (r : X → Y ⊕ Z) : Option X → Y ⊕ Z
  | none => .inl 0
  | some x => r x

def front {d L : ℕ} (h : d ≤ L) : Fin d ↪ Fin L :=
  ⟨Fin.castLE h, Fin.castLE_injective h⟩

def route {d L : ℕ} (h : d ≤ L) (a : Fin d ↪ Fin L) : Equiv.Perm (Fin L) :=
  Equiv.extendSubtype (((Equiv.ofInjective (front h) (front h).injective)).symm.trans (Equiv.ofInjective a a.injective))

theorem route_at {d L : ℕ} (h : d ≤ L) (a : Fin d ↪ Fin L) (i : Fin d) :
    route h a (front h i) = a i := by
  let f := (Equiv.ofInjective (front h) (front h).injective)
  let g := (Equiv.ofInjective a a.injective)
  change (f.symm.trans g).extendSubtype (front h i) = _
  rw [Equiv.extendSubtype_apply_of_mem _ _ (Set.mem_range_self i)]
  change (g (f.symm (f i))).val = _
  rw [Equiv.symm_apply_apply]
  rfl

def slot {d m n : ℕ} (e : Fin d ≃ Register X Y m) (hm : m ≤ n) : Fin d ↪ Fin (D X Y n) where
  toFun i := Fintype.equivFin (MAC.Signing.Register (Option X) Y n)
    (some (e i).1, (e i).2.1, Fin.castLE hm (e i).2.2)
  inj' := by
    intro i j hij
    apply e.injective
    have h := (Fintype.equivFin (MAC.Signing.Register (Option X) Y n)).injective hij
    simp only [Prod.mk.injEq,Option.some.injEq] at h
    exact Prod.ext h.1 (Prod.ext h.2.1 (Fin.castLE_injective hm h.2.2))

def shuffle {L : ℕ} (u : Equiv.Perm (Fin L)) : MAC.Instrument L where
  outcomes := 1
  op _ := { toFun := fun v i => v (u i), map_add' := by intros; rfl, map_smul' := by intros; rfl }
  complete v := by
    rw [Fin.sum_univ_one]
    exact Equiv.sum_comp u (fun i => Complex.normSq (v i))

def pull {d m : ℕ} (e : Fin d ≃ Register X Y m) (F : X → Y) : Equiv.Perm (Fin d) :=
  e.trans ((MAC.Signing.oraclePermutation X Y m F).symm.trans e.symm)

theorem pulled {d m : ℕ} (e : Fin d ≃ Register X Y m) (F : X → Y) (v : Fin d → ℂ) (i : Fin d) :
    (oracleOn X Y m e F *ᵥ v) i = v (pull e F i) := by
  have he (j : Fin d) : oracleOn X Y m e F i j = if pull e F i = j then 1 else 0 := by
    have hi : pull e F i = j ↔ e i = MAC.Signing.oraclePermutation X Y m F (e j) := by
      simp only [pull,Equiv.trans_apply,Equiv.symm_apply_eq]
    simp only [hi,oracleOn,oracle,MAC.Signing.oraclePermutation,Equiv.coe_fn_mk,Prod.ext_iff]
  simp [mulVec,dotProduct,he]

theorem slot_back {d m n : ℕ} (e : Fin d ≃ Register X Y m) (hm : m ≤ n)
    (r : X → Y ⊕ Z) (g : Z → Y) (i : Fin d) :
    knownBack n (rd r) g (slot e hm i) = slot e hm (pull e (fun x => knownRead (rd r) g (some x)) i) := by
  simp only [knownBack,queryBack,slot,Function.Embedding.coeFn_mk,Equiv.trans_apply,
    Equiv.symm_apply_apply,pull,Equiv.apply_symm_apply]
  rfl

theorem routed {d m n : ℕ} (e : Fin d ≃ Register X Y m) (hm : m ≤ n)
    (h : d ≤ D X Y n) (r : X → Y ⊕ Z) (g : Z → Y) (v : Fin d → ℂ) :
    (fun i => embed h v ((route h (slot e hm)).symm
      (knownBack n (rd r) g (route h (slot e hm) i)))) =
    embed h (oracleOn X Y m e (fun x => knownRead (rd r) g (some x)) *ᵥ v) := by
  let F := fun x => knownRead (rd r) g (some x)
  let u := route h (slot e hm)
  let b := u.trans ((knownBack n (rd r) g).trans u.symm)
  have hb (j : Fin d) : b (front h j) = front h (pull e F j) := by
    change u.symm (knownBack n (rd r) g (u (front h j))) = _
    apply u.symm_apply_eq.mpr
    unfold u
    rw [route_at,route_at,slot_back]
  funext i
  change embed h v (b i) = _
  by_cases hi : i.val < d
  · let j : Fin d := ⟨i.val,hi⟩
    have hij : i = front h j := rfl
    rw [hij,hb]
    simpa [embed,front] using (pulled e F v j).symm
  · have hn : ¬ (b i).val < d := by
      intro he
      let k : Fin d := ⟨(b i).val,he⟩
      have heq : i = front h ((pull e F).symm k) := by
        apply b.injective
        rw [hb,Equiv.apply_symm_apply]
        rfl
      exact hi (heq.symm ▸ (show (front h ((pull e F).symm k)).val < d from (pull e F).symm k |>.isLt))
    simp [embed,hn,hi]
end BridgeMAC3
