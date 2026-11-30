import NlsGge.Signed.SpectralRemainderEnergyAbs
import NlsGge.Signed.FiniteGapLimitPsi

/-! R49: FP-03 unit clauses (4)-(5), the exact energy identity at period one, from the period-`L` theorem at `L = 1`. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory Filter Set
open NlsGge.Pilot NlsGge.Birkhoff NlsGge.Sobolev38
open NlsGge.Signed NlsGge.Signed.Periodic NlsGge.InfiniteVolume NlsGge.SpectralFoundations
open NlsGge.Hierarchy.Positive NlsGge.Signed.Periodic.CP7PhysicalPeriodProbe NlsGge.GKDefinitionDesign

namespace NlsGge.InfiniteVolume.Moments.ReferenceReserves

theorem unit_clause_four_five {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {σ : ℕ → ℝ}
    (hσ : IsConvexReference p b σ) {s : ℝ} (hs1 : 1 / 2 < s) (hs2 : s < 1 - 1 / p)
    (u : SmoothPeriodic 1)
    (h : Summable (fun j : ℕ => |σ j * periodCharge j 1 u.val.toFun|) ∨
      {n : ℤ | physicalFourier (unitL2 1 u) n ≠ 0}.Finite ∨
      NlsGge.ThirdConsultation.finiteGap (unitL2 1 u)) :
    Summable (fun j : ℕ => |σ j * periodCharge j 1 u.val.toFun|) ∧
    Summable (fun n : ℤ => (convexEWeight (lt_trans zero_lt_two hp) hσ s).toFun (freq 1 n) *
      ‖fourierSeq38 (unitL2 1 u) n‖ ^ 2) ∧
    Summable (fun n : ℤ => evenSeries σ (2 * Real.pi * n) * ‖physicalBirkhoff (unitL2 1 u) n‖ ^ 2) ∧
    ∑' j : ℕ, σ j * periodCharge j 1 u.val.toFun =
      ∑' n : ℤ, evenSeries σ (2 * Real.pi * n) * ‖physicalBirkhoff (unitL2 1 u) n‖ ^ 2 +
        ∑' n : ℤ, gapRemainderTermE02_38 (evenSeries σ) (unitL2 1 u) n := by
  have h' : Summable (fun j : ℕ => |σ j * periodCharge j 1 u.val.toFun|) ∨
      {n : ℤ | smoothFourierCoefficients 1 u n ≠ 0}.Finite ∨
      NlsGge.ThirdConsultation.finiteGap (unitL2 1 u) := by
    rcases h with h | h | h
    · exact Or.inl h
    · refine Or.inr (Or.inl (h.subset fun n hn => ?_))
      intro hz
      apply hn
      have := physicalFourier_unitL2 1 one_pos u n
      rw [hz] at this
      simpa using this.symm
    · exact Or.inr (Or.inr h)
  obtain ⟨hB, η, hW⟩ := hσ
  have hσ : IsConvexReference p b σ := ⟨hB, η, hW⟩
  have hσ₁ : IsConvexReference p (b / 1) (scaledCoefficients 1 σ) :=
    ⟨hB / 1, η / 1, (convexReference_physical_period 1 one_pos p b hp hb σ hB η hW).2.1⟩
  have hsc := (convexReference_physical_period 1 one_pos p b hp hb σ hB η hW).1
  have habs := absolute_charge_of_alternatives hp hb hσ 1 one_pos u h'
  have hE1 := carrier_summable_of_absolute hp hb hσ hs1 hs2 1 one_pos u hσ₁ habs
  obtain ⟨c1, c2, c3, -, -, -, c7, c8⟩ := physical_clause_four_five hp hb hσ hs1 hs2 1 one_pos u h'
  have hact : ∀ n : ℤ, physicalAction 1 u n = ‖physicalBirkhoff (unitL2 1 u) n‖ ^ 2 := by
    intro n
    unfold physicalAction physicalPhi
    simp
  have hSn : ∀ n : ℤ, evenSeries σ (2 * Real.pi * n / 1) = evenSeries σ (2 * Real.pi * n) := by
    intro n; rw [div_one]
  have hweq : ∀ n : ℤ, (convexEWeight (lt_trans zero_lt_two hp) hσ₁ s).toFun (freq 1 n) =
      (convexEWeight (lt_trans zero_lt_two hp) hσ s).toFun (freq 1 n) := by
    intro n
    show evenSeries (scaledCoefficients 1 σ) (freq 1 n) * (1 + (freq 1 n / (2 * Real.pi)) ^ 2) ^ (-s) =
      evenSeries σ (freq 1 n) * (1 + (freq 1 n / (2 * Real.pi)) ^ 2) ^ (-s)
    rw [hsc, inv_one, one_mul, div_one]
  refine ⟨habs, hE1.congr fun n => by rw [hweq n], ?_, ?_⟩
  · refine c3.congr fun n => ?_
    rw [hact n, hSn n]
  · have := c8
    simp only [hact, hSn] at this c7
    rw [this, c7, remainderLFP_one_eq]

end NlsGge.InfiniteVolume.Moments.ReferenceReserves
