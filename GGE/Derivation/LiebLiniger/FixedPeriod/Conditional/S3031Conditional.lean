/-
CONDITIONAL `LLFP-S3-031` (support-only, not rooted, no ledger credit; providers EXT-BIRKHOFF / NLS-UNIT stay OPEN):
"Extend continuous tests from the common compact interval".  Frozen source
`handoff/llfp/source/lieb_liniger_fixed_period_consolidated_20261012T215332Z.tex` l.582-603 (`sp:thm:rootlimit`):

  fixed-label weak convergence may be tested against EVERY continuous function on `K_m`, even if no bounded extension was
  initially supplied:  for `F : K_m -> C` continuous,
  `eps * sum_{a : p_a = xi_m} F(k_a)  ->  int_{G_m} F d sigma_E`   (`eps ↓ 0`, `L` and `E` fixed),
  where `K_m = [xi_m - 2 sqrt(M/L), xi_m + 2 sqrt(M/L)]` is the common compact interval of S3-030 (`labelInterval D m`).

Objects as in S3-029 / S3-030 (`D : Actions`, `L = D.L`, `E = D.E`, `M = D.mass`, `xi_m = D.frequency m`, `labeledRootMeasure D m eps`
the quantum measure `eps * sum_{a : p_a = xi_m} delta_{k_a}`, `sigma_E = reflectedGapMeasure D.L u_E`, `G_m = reflectedGap D.L u_E m`).
A continuous test on the compact interval is `F : C(labelInterval D m, ℂ)`; the limit measure on the subtype is the `Subtype.val`-comap
of `sigma_E|_{G_m}` (legitimate: `sigma_E|_{G_m}` is supported in `K_m` by S3-030).

Proof (record skeleton, no Tietze).  `K_m = [lo, hi]` (`lo <= hi`); the interval clamp `Set.projIcc lo hi : R -> K_m` is continuous and
fixes `K_m`; `F ∘ clamp` is a bounded (compactness of `K_m`) continuous function on `R` extending `F` (`extendTest`).  Every measure `nu`
supported in `K_m` satisfies `∫_{K_m} F d(nu.comap val) = ∫ (F ∘ clamp) d nu` (measurable `K_m`, `nu.restrict K_m = nu`).  Apply S3-029
(bounded continuous tests; all masses) to the extension: `∫ (F ∘ clamp) d(labeled measure_eps) -> ∫ (F ∘ clamp) d(sigma_E|_{G_m})`;
the quantum measures are supported in `K_m` for every `eps` (S3-030, contract-free) and `sigma_E|_{G_m}` is supported in `K_m` (S3-030,
conditional), so both sides are the `K_m`-integrals of `F`.  The discrete form follows from `∫ g d(eps * sum delta_{k_a}) = eps * sum g(k_a)`.
Corollary for a plain continuous `F : R -> C` (not necessarily bounded): its restriction to `K_m` is a continuous test, and
`∫_{K_m} F|_{K_m} d(nu.comap val) = ∫ F d nu` for every `nu` supported in `K_m`.

Contract fields used: none of its own; `LLFPExtBirkhoffContract` (BK5 `sobolev`, BK6 `action`) is consumed only through S3-029 and
S3-030 (-> S3-028 -> S3-025 ..., S2-009).  The extension, the quantum-measure support and all identities are contract-free.
No `M > 0` hypothesis: `M = 0` is the zero-measure branch (S3-029 `_allMass` pattern).  See `S3031.NOTES.md`.
-/
import LiebLiniger.FixedPeriod.Conditional.S3030Conditional

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory Set Filter
open NlsGge.Pilot NlsGge.SpectralFoundations NlsGge.Birkhoff
open LiebLiniger.FixedPeriod LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open LiebLiniger.FixedPeriod.CellAveragingCandidate LiebLiniger.FixedPeriod.PhysicalQuantiles
open scoped Topology ENNReal BoundedContinuousFunction

section Extension

theorem labelInterval_left_le_right (D : Actions) (m : ℤ) :
    D.frequency m - 2 * Real.sqrt (D.mass / D.L) ≤ D.frequency m + 2 * Real.sqrt (D.mass / D.L) := by
  have := Real.sqrt_nonneg (D.mass / D.L)
  linarith

instance labelInterval_compactSpace (D : Actions) (m : ℤ) : CompactSpace (labelInterval D m) :=
  isCompact_iff_compactSpace.mp (labelInterval_isCompact D m)

/-- The interval clamp `x ↦ min hi (max lo x)` onto `K_m = [lo, hi]` (continuous retraction of `R` onto `K_m`; no Tietze). -/
def labelClamp (D : Actions) (m : ℤ) : C(ℝ, labelInterval D m) :=
  ⟨Set.projIcc _ _ (labelInterval_left_le_right D m), continuous_projIcc⟩

theorem labelClamp_of_mem (D : Actions) (m : ℤ) {x : ℝ} (hx : x ∈ labelInterval D m) :
    labelClamp D m x = ⟨x, hx⟩ :=
  Set.projIcc_of_mem (labelInterval_left_le_right D m) hx

/-- The bounded continuous extension `F ∘ clamp : R →ᵇ ℂ` of a continuous test `F` on the compact interval `K_m`
(bounded by compactness of `K_m`, `BoundedContinuousFunction.mkOfCompact`). -/
def extendTest (D : Actions) (m : ℤ) (F : C(labelInterval D m, ℂ)) : ℝ →ᵇ ℂ :=
  (BoundedContinuousFunction.mkOfCompact F).compContinuous (labelClamp D m)

theorem extendTest_apply (D : Actions) (m : ℤ) (F : C(labelInterval D m, ℂ)) (x : ℝ) :
    extendTest D m F x = F (labelClamp D m x) := rfl

/-- The extension agrees with `F` on `K_m`. -/
theorem extendTest_of_mem (D : Actions) (m : ℤ) (F : C(labelInterval D m, ℂ)) {x : ℝ} (hx : x ∈ labelInterval D m) :
    extendTest D m F x = F ⟨x, hx⟩ := by
  rw [extendTest_apply, labelClamp_of_mem D m hx]

/-- A continuous test on `K_m` is the restriction of the extension; the `K_m`-integral against `nu.comap val` is the integral of the
extension against any `nu` supported in `K_m`. -/
theorem integral_comap_of_supported (D : Actions) (m : ℤ) {ν : Measure ℝ} (hν : MeasureSupportedIn ν (labelInterval D m))
    (F : ℝ → ℂ) :
    ∫ x : labelInterval D m, F x ∂(Measure.comap Subtype.val ν) = ∫ x, F x ∂ν := by
  rw [integral_subtype_comap (labelInterval_isClosed D m).measurableSet F,
    Measure.restrict_eq_self_of_ae_mem hν.ae_mem]

theorem integral_comap_eq_extend (D : Actions) (m : ℤ) {ν : Measure ℝ} (hν : MeasureSupportedIn ν (labelInterval D m))
    (F : C(labelInterval D m, ℂ)) :
    ∫ x : labelInterval D m, F x ∂(Measure.comap Subtype.val ν) = ∫ x, extendTest D m F x ∂ν := by
  rw [← integral_comap_of_supported D m hν (extendTest D m F)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  exact (extendTest_of_mem D m F x.2).symm.trans (by rfl)

end Extension

section Quantum

/-- `∫_{K_m} F d(labeled measure_eps.comap val) = eps * sum_{a : p_a = xi_m} F(k_a)` (the atoms lie in `K_m`; contract-free). -/
theorem integral_comap_labeledRootMeasure (D : Actions) (m : ℤ) {ε : ℝ} (hε : 0 < ε) (F : C(labelInterval D m, ℂ)) :
    ∫ x : labelInterval D m, F x ∂(Measure.comap Subtype.val (labeledRootMeasure D m ε)) =
      (ε : ℂ) * ∑ a : labeledIndexSet D ε m, F ⟨D.roots ε hε a, root_mem_labelInterval D m hε a.2⟩ := by
  rw [integral_comap_eq_extend D m (labeledRootMeasure_supportedIn D m ε) F,
    integral_labeledRootMeasure D m hε (extendTest D m F), Complex.real_smul]
  congr 1
  rw [← Finset.sum_coe_sort (labeledIndexSet D ε m)
    (fun a => extendTest D m F (D.roots ε hε a))]
  exact Finset.sum_congr rfl fun a _ => extendTest_of_mem D m F _

end Quantum

section Limit

variable (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)

/-- Bounded continuous tests, all masses: S3-029 for `M > 0`; for `M = 0` both sides are `0`. -/
theorem LLFPS3031_bounded_integral_tendsto (D : Actions) (hB : LLFPExtBirkhoffContract Φ) (θ : ℤ → ℝ) (m : ℤ)
    (F : ℝ →ᵇ ℂ) :
    Tendsto (fun e : ℝ => ∫ x, F x ∂(labeledRootMeasure D m e)) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ x, F x ∂((reflectedGapMeasure D.L (LLFPS2001InverseBirkhoff D.L Φ D.E θ)).restrict
        (reflectedGap D.L (LLFPS2001InverseBirkhoff D.L Φ D.E θ) m)))) := by
  rcases (tsum_nonneg D.nonnegative : 0 ≤ D.mass).eq_or_lt with h0 | hM
  · have hσ := LLFPS3029_sigma_zero Φ D hB θ h0.symm
    rw [hσ, Measure.restrict_zero]
    simp only [labeledRootMeasure_eq_zero_of_mass_zero D h0.symm m, integral_zero_measure]
    exact tendsto_const_nhds
  · exact LLFPS3029_integral_tendsto Φ D hB θ hM m F

/-- **`LLFP-S3-031` (headline, measure form), CONDITIONAL on `LLFP-EXT-BIRKHOFF`** (BK5 `sobolev`, BK6 `action`, only through
S3-029 / S3-030; no new field).  For every nonnegative admissible `E` (carrier `D : Actions`, `L = D.L > 0`), every phases `theta`,
every label `m`, and EVERY continuous `F : K_m -> ℂ` on the compact interval `K_m = labelInterval D m` (no bounded extension supplied):
`∫_{K_m} F d(labeled measure_eps) = eps * sum_{a : p_a = xi_m} F(k_a)  ->  ∫_{K_m} F d(sigma_E|_{G_m})` as `eps ↓ 0`
(measures on `K_m` are the `Subtype.val`-comaps; `sigma_E|_{G_m}` is supported in `K_m` by S3-030). -/
theorem LLFPS3031_conditional (D : Actions) (hB : LLFPExtBirkhoffContract Φ) (θ : ℤ → ℝ) (m : ℤ)
    (F : C(labelInterval D m, ℂ)) :
    Tendsto (fun e : ℝ => ∫ x : labelInterval D m, F x ∂(Measure.comap Subtype.val (labeledRootMeasure D m e)))
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ x : labelInterval D m, F x ∂(Measure.comap Subtype.val
        ((reflectedGapMeasure D.L (LLFPS2001InverseBirkhoff D.L Φ D.E θ)).restrict
          (reflectedGap D.L (LLFPS2001InverseBirkhoff D.L Φ D.E θ) m))))) := by
  have hsup := (LLFPS3030_conditional Φ D hB θ m).2.2
  rw [integral_comap_eq_extend D m hsup F]
  refine (LLFPS3031_bounded_integral_tendsto Φ D hB θ m (extendTest D m F)).congr' ?_
  filter_upwards with e
  rw [integral_comap_eq_extend D m (labeledRootMeasure_supportedIn D m e) F]

/-- **`LLFP-S3-031`, discrete form of the record** (CONDITIONAL on `LLFP-EXT-BIRKHOFF`): for every continuous `F : K_m -> ℂ`,
`eps * sum_{a : p_a = xi_m} F(k_a) -> ∫_{K_m} F d(sigma_E|_{G_m})` as `eps ↓ 0` (`F` evaluated at the roots, which lie in `K_m` by
S3-030's contract-free `root_mem_labelInterval`; for `eps <= 0`, where no roots exist, the function is the junk value `0`). -/
theorem LLFPS3031_conditional_sum (D : Actions) (hB : LLFPExtBirkhoffContract Φ) (θ : ℤ → ℝ) (m : ℤ)
    (F : C(labelInterval D m, ℂ)) :
    Tendsto (fun e : ℝ =>
        if h : 0 < e then
          (e : ℂ) * ∑ a : labeledIndexSet D e m, F ⟨D.roots e h a, root_mem_labelInterval D m h a.2⟩
        else 0)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ x : labelInterval D m, F x ∂(Measure.comap Subtype.val
        ((reflectedGapMeasure D.L (LLFPS2001InverseBirkhoff D.L Φ D.E θ)).restrict
          (reflectedGap D.L (LLFPS2001InverseBirkhoff D.L Φ D.E θ) m))))) := by
  refine (LLFPS3031_conditional Φ D hB θ m F).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with e he
  have he' : 0 < e := he
  rw [integral_comap_labeledRootMeasure D m he' F]
  simp only [he', dite_true]

/-- **`LLFP-S3-031`, plain continuous tests** (CONDITIONAL on `LLFP-EXT-BIRKHOFF`): "even if no bounded extension was initially
supplied".  For every continuous `F : R -> ℂ` (not necessarily bounded) and every label `m`,
`∫ F d(labeled measure_eps) -> ∫ F d(sigma_E|_{G_m})` as `eps ↓ 0`. -/
theorem LLFPS3031_conditional_continuous (D : Actions) (hB : LLFPExtBirkhoffContract Φ) (θ : ℤ → ℝ) (m : ℤ)
    (F : ℝ → ℂ) (hF : Continuous F) :
    Tendsto (fun e : ℝ => ∫ x, F x ∂(labeledRootMeasure D m e)) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ x, F x ∂((reflectedGapMeasure D.L (LLFPS2001InverseBirkhoff D.L Φ D.E θ)).restrict
        (reflectedGap D.L (LLFPS2001InverseBirkhoff D.L Φ D.E θ) m)))) := by
  have hsup := (LLFPS3030_conditional Φ D hB θ m).2.2
  let G : C(labelInterval D m, ℂ) := ⟨fun x => F x, hF.comp continuous_subtype_val⟩
  have h := LLFPS3031_conditional Φ D hB θ m G
  have e1 : ∀ ν : Measure ℝ, MeasureSupportedIn ν (labelInterval D m) →
      ∫ x : labelInterval D m, G x ∂(Measure.comap Subtype.val ν) = ∫ x, F x ∂ν :=
    fun ν hν => integral_comap_of_supported D m hν F
  rw [e1 _ hsup] at h
  refine h.congr' ?_
  filter_upwards with e
  exact e1 _ (labeledRootMeasure_supportedIn D m e)

/-- Discrete form for a plain continuous `F : R -> ℂ`: `eps * sum_{a : p_a = xi_m} F(k_a) -> ∫ F d(sigma_E|_{G_m})`. -/
theorem LLFPS3031_conditional_continuous_sum (D : Actions) (hB : LLFPExtBirkhoffContract Φ) (θ : ℤ → ℝ) (m : ℤ)
    (F : ℝ → ℂ) (hF : Continuous F) :
    Tendsto (fun e : ℝ => if h : 0 < e then (e : ℂ) * ∑ a ∈ labeledIndexSet D e m, F (D.roots e h a) else 0)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ x, F x ∂((reflectedGapMeasure D.L (LLFPS2001InverseBirkhoff D.L Φ D.E θ)).restrict
        (reflectedGap D.L (LLFPS2001InverseBirkhoff D.L Φ D.E θ) m)))) := by
  have hsup := (LLFPS3030_conditional Φ D hB θ m).2.2
  let G : C(labelInterval D m, ℂ) := ⟨fun x => F x, hF.comp continuous_subtype_val⟩
  have h := LLFPS3031_conditional_sum Φ D hB θ m G
  have e2 : ∫ x : labelInterval D m, G x ∂(Measure.comap Subtype.val
      ((reflectedGapMeasure D.L (LLFPS2001InverseBirkhoff D.L Φ D.E θ)).restrict
        (reflectedGap D.L (LLFPS2001InverseBirkhoff D.L Φ D.E θ) m))) = ∫ x, F x ∂((reflectedGapMeasure D.L
          (LLFPS2001InverseBirkhoff D.L Φ D.E θ)).restrict (reflectedGap D.L (LLFPS2001InverseBirkhoff D.L Φ D.E θ) m)) :=
    integral_comap_of_supported D m hsup F
  rw [e2] at h
  refine h.congr' ?_
  filter_upwards with e
  by_cases he : 0 < e
  · simp only [he, dite_true]
    congr 1
    exact Finset.sum_coe_sort (labeledIndexSet D e m) (fun a => F (D.roots e he a))
  · simp only [he, dite_false]

end Limit

end LiebLiniger.FixedPeriod.Conditional
