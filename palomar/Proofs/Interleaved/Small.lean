module

public import Proofs.Interleaved.BasicSolutions

@[expose] public section

open scoped BigOperators ComplexOrder
noncomputable section
attribute [local instance] Classical.propDecidable
namespace SolutionMAC3
open ChallengeMAC3 BridgeMAC3
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [AddCommGroup Y]

theorem sanity_guess_once : guessingMass 0 guessOnceI = 1/2 := by
  have hw (F : Fin 1 → ZMod 2) :
      newWinMass 0 ∅ guessOnceI F ∅ (1 : Matrix (Fin 1) (Fin 1) ℂ) = if F 0=0 then 1 else 0 := by
    by_cases h : F 0 = 0 <;> simp [guessOnceI,newWinMass,h,Matrix.trace]
  have b := MAC.event_mass_uniform (uniformLaw (Fin 1) (ZMod 2)).mass 1
    ((moments_kwise 1 _).mp (uniform_kwise 1)) (by omega) 0 0
  simp only [guessingMass,hw,mul_ite,mul_one,mul_zero]
  simpa [MAC.eventMass] using b

theorem sanity_guess_twice : guessingMass 0 guessTwiceI = 1 := by
  have hw (F : Fin 1 → ZMod 2) :
      newWinMass 0 ∅ guessTwiceI F ∅ (1 : Matrix (Fin 1) (Fin 1) ℂ) = 1 := by
    have h (y : ZMod 2) : y=0 ∨ y=1 := by fin_cases y <;> first | exact Or.inl rfl | exact Or.inr rfl
    rcases h (F 0) with hy|hy <;> simp [guessTwiceI,newWinMass,hy,Matrix.trace]
  simp only [guessingMass,hw,mul_one,KeyDistribution.total]

theorem sanity_known_oracle (K : Finset X) (fK : Known X K → Y) (x : X) (hx : x ∈ K) (n : ℕ) :
    (∀ g : Unknown X K → Y,
      pointOracle X Y n (completeKey X Y K fK g) x = pointShift Y n (fK ⟨x,hx⟩)) ∧
    (pointShift Y n (fK ⟨x,hx⟩)).conjTranspose * pointShift Y n (fK ⟨x,hx⟩)=1 ∧
    pointShift Y n (fK ⟨x,hx⟩) * (pointShift Y n (fK ⟨x,hx⟩)).conjTranspose=1 := by
  let y := fK ⟨x,hx⟩
  let e : (Y × Fin n) ≃ (Y × Fin n) := Equiv.prodCongr (Equiv.addRight y) (Equiv.refl _)
  have h (i j : Y × Fin n) : pointShift Y n y i j = if i = e j then 1 else 0 := by
    simp [pointShift,Prod.ext_iff,e]
  have hl : (pointShift Y n y).conjTranspose * pointShift Y n y = 1 := by
    ext i j
    simp [Matrix.mul_apply,h,ite_mul,Matrix.one_apply,eq_comm]
  exact ⟨fun g => by simp [pointOracle,completeKey,hx],hl,mul_eq_one_comm.mp hl⟩

theorem sanity_zero_degree_mass (K : Finset X) (fK : Known X K → Y)
    (p : KeyDistribution (Unknown X K) Y) (d t N : ℕ)
    (T : InterleavedTree X Y d t N) (Ψ : Input (Unknown X K) Y d) :
    Mass 0 K fK p T Ψ = 0 := by
  have hz (a : Unknown X K) : explainedSpace (Unknown X K) Y p 0 a = ⊥ := by
    apply le_bot_iff.mp
    apply Submodule.span_le.mpr
    rintro v ⟨χ,hχ,ha,_⟩
    have hpos : 0 < characterWeight (Unknown X K) Y χ :=
      Finset.card_pos.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩⟩
    omega
  have he (a : Unknown X K) (v : KeyHilbert (Unknown X K) Y p) :
      explainedProjector (Unknown X K) Y p 0 a v = 0 := by
    have hm : explainedProjector (Unknown X K) Y p 0 a v ∈ explainedSpace (Unknown X K) Y p 0 a :=
      ((explainedSpace (Unknown X K) Y p 0 a).orthogonalProjectionOnto v).property
    rwa [hz,Submodule.mem_bot] at hm
  have hn (u : RejectNode (Y:=Y) K) : nodeMass 0 p u = 0 := by
    simp [nodeMass,normSq,explained,he]
  unfold Mass
  induction allRejectNodes K fK T Ψ with
  | nil => rfl
  | cons u l ih => simp only [List.map_cons,List.sum_cons,hn,ih,zero_add]

end SolutionMAC3
