module

public import Bridges.PostSigning.Memory

@[expose] public section

open scoped BigOperators ComplexOrder
noncomputable section
attribute [local instance] Classical.propDecidable
namespace BridgeMAC2
variable {X Y : Type} [DecidableEq X] [DecidableEq Y]

def treeWidth {d N : ℕ} : ChallengeMAC2.VerifyTree X Y d N → ℕ
  | .stop d _ => d
  | .instrument _ _ _ _ next => max d (Finset.univ.sup (fun i => treeWidth (next i)))
  | .query _ reject accept => max d (max (treeWidth reject) (treeWidth accept))

theorem root_le_width {d N : ℕ} (T : ChallengeMAC2.VerifyTree X Y d N) : d ≤ treeWidth T := by
  cases T <;> simp only [treeWidth] <;> omega

def translate {d N : ℕ} (T : ChallengeMAC2.VerifyTree X Y d N) {D : ℕ}
    (h : treeWidth T ≤ D) : MAC.Tree X Y D :=
  match T with
  | .stop _ _ => .stop
  | .instrument k dims K complete next =>
      let hn : ∀ i, treeWidth (next i) ≤ D := fun i =>
        (Finset.le_sup (f:=fun j => treeWidth (next j)) (Finset.mem_univ i)).trans ((le_max_right _ _).trans h)
      let hi := (le_max_left _ _).trans h
      let ho : ∀ i, dims i ≤ D := fun i => (root_le_width (next i)).trans (hn i)
      .instrument (paddedInstrument hi dims ho K complete)
        (Fin.cases .stop (fun i => translate (next i) (hn i)))
  | .query pair reject accept =>
      let hr := (le_max_left _ _).trans ((le_max_right _ _).trans h)
      let ha := (le_max_right _ _).trans ((le_max_right _ _).trans h)
      .query pair (fun b => if b then translate accept ha else translate reject hr)

theorem translate_budget {d N : ℕ} (T : ChallengeMAC2.VerifyTree X Y d N) {D : ℕ}
    (h : treeWidth T ≤ D) : MAC.budget (translate T h) ≤ N := by
  induction T generalizing D with
  | stop d N => simp [translate,MAC.budget]
  | instrument k dims K complete next ih =>
      simp only [translate,MAC.budget]
      apply Finset.sup_le
      intro j _
      refine Fin.cases ?_ (fun i => ?_) j
      · simp [MAC.budget]
      · exact ih i _
  | query pair reject accept ihr iha =>
      simp only [translate,MAC.budget,Bool.false_eq_true,↓reduceIte]
      have hr := ihr ((le_max_left _ _).trans ((le_max_right _ _).trans h))
      have ha := iha ((le_max_right _ _).trans ((le_max_right _ _).trans h))
      omega

theorem translate_run {d N : ℕ} (T : ChallengeMAC2.VerifyTree X Y d N) {D : ℕ}
    (h : treeWidth T ≤ D) (q : ℕ) (F : X → Y) (A : Finset (X × Y)) (v : Fin d → ℂ) :
    MAC.run (translate T h) F (embed ((root_le_width T).trans h) v) (MAC.wins q) A =
      ChallengeMAC2.winMass q T F A (ChallengeMAC2.pureDensity v) := by
  induction T generalizing D A with
  | stop d N =>
      by_cases hw : q+1 ≤ A.card
      · simp [translate,MAC.run,MAC.wins,ChallengeMAC2.winMass,hw,energy_embed,trace_pure]
      · simp [translate,MAC.run,MAC.wins,ChallengeMAC2.winMass,hw]
  | instrument k dims K complete next ih =>
      simp only [translate,MAC.run,Fin.sum_univ_succ,paddedInstrument,Fin.cases_zero,Fin.cases_succ,
        complement_embed,LinearMap.comp_apply,restrict_embed,ChallengeMAC2.winMass]
      simp only [MAC.energy,Pi.zero_apply,Complex.normSq_zero,Finset.sum_const_zero,zero_mul,zero_add]
      apply Finset.sum_congr rfl
      intro i _
      rw [ih i,pure_kraus]
      rfl
  | query pair reject accept ihr iha =>
      by_cases hb : F pair.1 = pair.2
      · simp [translate,MAC.run,MAC.answer,MAC.record,ChallengeMAC2.winMass,hb,iha]
      · simp [translate,MAC.run,MAC.answer,MAC.record,ChallengeMAC2.winMass,hb,ihr]

end BridgeMAC2
end
