module

public import Proofs.AttackLibrary.AttackFourier.Representation
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Sigma

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace AttackFourier

def wordSupport {I A : Type*} [Fintype I] [One A] (f : I → A) : Finset I :=
  Finset.univ.filter (fun i => f i ≠ 1)

def fixedSupportEquiv {I A : Type*} [Fintype I] [One A] (s : Finset I) :
    {f : I → A // wordSupport f = s} ≃ (↥s → {a : A // a ≠ 1}) where
  toFun f i := ⟨f.val i.val, by
    have h : i.val ∈ wordSupport f.val := by rw [f.property]; exact i.property
    simpa only [wordSupport, Finset.mem_filter, Finset.mem_univ, true_and] using h⟩
  invFun f := ⟨(fun i => if h : i ∈ s then (f ⟨i,h⟩).val else 1), by
    ext i
    by_cases h : i ∈ s
    · simp only [wordSupport, Finset.mem_filter, Finset.mem_univ, true_and, dif_pos h]
      exact iff_of_true (f ⟨i,h⟩).property h
    · simp [wordSupport,h]⟩
  left_inv f := by
    apply Subtype.ext
    funext i
    by_cases h : i ∈ s
    · simp [h]
    · have hf : f.val i = 1 := by
        have hn : i ∉ wordSupport f.val := by rw [f.property]; exact h
        simpa [wordSupport] using hn
      simp [h,hf]
  right_inv f := by
    funext i
    apply Subtype.ext
    simp [i.property]

theorem fixed_support_count {I A : Type*} [Fintype I] [Fintype A] [One A] (s : Finset I) :
    Fintype.card {f : I → A // wordSupport f = s} = (Fintype.card A - 1)^s.card := by
  rw [Fintype.card_congr (fixedSupportEquiv (A:=A) s), Fintype.card_fun]
  have hc : Fintype.card {a : A // a ≠ 1} = Fintype.card A - 1 := by
    simpa using (Fintype.card_subtype_compl (fun a : A => a=1))
  rw [hc, Fintype.card_coe]

def levelSupportEquiv {I A : Type*} [Fintype I] [One A] (r : ℕ) :
    {f : I → A // (wordSupport f).card = r} ≃
      Σ s : {s : Finset I // s.card = r}, {f : I → A // wordSupport f = s.val} where
  toFun f := ⟨⟨wordSupport f.val,f.property⟩,⟨f.val,rfl⟩⟩
  invFun f := ⟨f.2.val, by rw [f.2.property]; exact f.1.property⟩
  left_inv f := rfl
  right_inv f := by
    rcases f with ⟨⟨s,hs⟩,⟨f,hf⟩⟩
    change wordSupport f = s at hf
    subst s
    rfl

theorem exact_weight_count {I A : Type*} [Fintype I] [Fintype A] [One A] (r : ℕ) :
    Fintype.card {f : I → A // (wordSupport f).card = r} =
      (Fintype.card I).choose r * (Fintype.card A - 1)^r := by
  rw [Fintype.card_congr (levelSupportEquiv (I:=I) (A:=A) r), Fintype.card_sigma]
  calc
    (∑ s : {s : Finset I // s.card=r}, Fintype.card {f : I → A // wordSupport f=s.val}) =
        ∑ _s : {s : Finset I // s.card=r}, (Fintype.card A-1)^r := by
      apply Finset.sum_congr rfl
      intro s hs
      rw [fixed_support_count, s.property]
    _ = _ := by simp [Fintype.card_finset_len]

def boundedWeightEquiv {I A : Type*} [Fintype I] [One A] (k : ℕ) :
    {f : I → A // (wordSupport f).card ≤ k} ≃
      Σ r : Fin (k+1), {f : I → A // (wordSupport f).card = r.val} where
  toFun f := ⟨⟨(wordSupport f.val).card, Nat.lt_succ_of_le f.property⟩,⟨f.val,rfl⟩⟩
  invFun f := ⟨f.2.val, by rw [f.2.property]; exact Nat.le_of_lt_succ f.1.isLt⟩
  left_inv f := rfl
  right_inv f := by
    rcases f with ⟨⟨r,hr⟩,⟨f,hf⟩⟩
    change (wordSupport f).card = r at hf
    subst r
    rfl

theorem bounded_weight_count {I A : Type*} [Fintype I] [Fintype A] [One A] (k : ℕ) :
    Fintype.card {f : I → A // (wordSupport f).card ≤ k} =
      ∑ r ∈ Finset.range (k+1), (Fintype.card I).choose r * (Fintype.card A-1)^r := by
  rw [Fintype.card_congr (boundedWeightEquiv (I:=I) (A:=A) k), Fintype.card_sigma]
  simp_rw [exact_weight_count]
  exact Fin.sum_univ_eq_sum_range
    (fun r : ℕ => (Fintype.card I).choose r * (Fintype.card A-1)^r) (k+1)

theorem low_character_count {I Y : Type*} [Fintype I] [Fintype Y] [AddCommGroup Y] (k : ℕ) :
    (Fintype.card (LowCharacter I Y k):ℚ) =
      ∑ r ∈ Finset.range (k+1), ((Fintype.card I).choose r:ℚ)*((Fintype.card Y:ℚ)-1)^r := by
  have hc := bounded_weight_count (I:=I) (A:=AddChar Y ℂ) k
  change Fintype.card (LowCharacter I Y k) = _ at hc
  rw [character_count] at hc
  have hm : 1 ≤ Fintype.card Y := Fintype.card_pos
  exact_mod_cast hc

theorem paper_weight_count {I Y : Type*} [Fintype I] [Fintype Y] [AddCommGroup Y]
    (q r : ℕ) (hI : Fintype.card I = q+1) :
    (Fintype.card (LowCharacter I Y (q-r)):ℚ) = weight q r (Fintype.card Y) := by
  rw [low_character_count]
  simp only [weight,hI]

theorem paper_weightPrime_count {I Y : Type*} [Fintype I] [Fintype Y] [AddCommGroup Y]
    (q r : ℕ) (hI : Fintype.card I = q) :
    (Fintype.card (LowCharacter I Y (q-r)):ℚ) = weightPrime q r (Fintype.card Y) := by
  rw [low_character_count]
  simp only [weightPrime,hI]

end AttackFourier
