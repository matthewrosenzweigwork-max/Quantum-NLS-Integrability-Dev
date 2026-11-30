import NlsGge.InfiniteVolume.Nls.BorelClassMeasurable

/-!
# NS-08: integer cells and the local energy event


Spatial stationarity transfers the first moment to each integer cell. All
energy integrals remain nonnegative extended integrals until finiteness is proved.
-/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology

namespace NlsGge.InfiniteVolume.Nls

/-- Add adjacent spatial intervals; endpoints are Lebesgue null. -/
theorem lintegral_Icc_adjacent (f : ℝ → ℝ≥0∞) {l c r : ℝ}
    (hl : l ≤ c) (hr : c ≤ r) :
    (∫⁻ x in Set.Icc l r, f x) =
      (∫⁻ x in Set.Icc l c, f x) + ∫⁻ x in Set.Icc c r, f x := by
  rw [← restrict_Ico_eq_restrict_Icc, ← Set.Ico_union_Ico_eq_Ico hl hr]
  rw [lintegral_union measurableSet_Ico
    (Set.disjoint_left.mpr (fun x hx hy => not_lt_of_ge hy.1 hx.2))]
  rw [restrict_Ico_eq_restrict_Icc, restrict_Ico_eq_restrict_Icc]

/-- Partition the positive half of a centered window into unit cells. -/
theorem lintegral_Icc_zero_nat (f : ℝ → ℝ≥0∞) (n : ℕ) :
    (∫⁻ x in Set.Icc (0 : ℝ) n, f x) =
      ∑ k ∈ Finset.range n, ∫⁻ x in Set.Icc (k : ℝ) ((k : ℝ) + 1), f x := by
  induction n with
  | zero => simp only [Nat.cast_zero, Set.Icc_self, Measure.restrict_singleton,
      measure_singleton, zero_smul, lintegral_zero_measure, Finset.range_zero, Finset.sum_empty]
  | succ n ih =>
    rw [Nat.cast_succ, lintegral_Icc_adjacent f (Nat.cast_nonneg n) (by linarith),
      ih, Finset.sum_range_succ]

/-- Partition the negative half with the inverse-shift indexing of PB-11. -/
theorem lintegral_Icc_neg_nat_zero (f : ℝ → ℝ≥0∞) (n : ℕ) :
    (∫⁻ x in Set.Icc (-(n : ℝ)) 0, f x) =
      ∑ k ∈ Finset.range n, ∫⁻ x in Set.Icc (-((k : ℝ) + 1)) (-(k : ℝ)), f x := by
  induction n with
  | zero => simp only [Nat.cast_zero, neg_zero, Set.Icc_self, Measure.restrict_singleton,
      measure_singleton, zero_smul, lintegral_zero_measure, Finset.range_zero, Finset.sum_empty]
  | succ n ih =>
    rw [Nat.cast_succ, lintegral_Icc_adjacent f (c := -(n : ℝ)) (by linarith)
      (neg_nonpos.mpr (Nat.cast_nonneg n)), ih, Finset.sum_range_succ, add_comm]

/-- All integer spatial shifts preserve a law invariant under the unit shift. -/
theorem measurePreserving_pathShift_int (P : Measure SmoothNlsPath)
    (hshift : MeasurePreserving (pathShift 0 1 0) P P) (k : ℤ) :
    MeasurePreserving (pathShift 0 (k : ℝ) 0) P P := by
  have hinv : MeasurePreserving (pathShift 0 (-1) 0) P P := by
    have h := hshift.symm (pathShiftHomeomorph 0 1 0).toMeasurableEquiv
    have heq : ((pathShiftHomeomorph 0 1 0).toMeasurableEquiv.symm :
        SmoothNlsPath → SmoothNlsPath) = pathShift 0 (-1) 0 := by
      funext u
      change pathShift (-0) (-1) (-0) u = _
      rw [neg_zero]
    rw [heq] at h
    exact h
  induction k using Int.induction_on with
  | zero =>
    rw [Int.cast_zero, show pathShift 0 0 0 = id from funext pathShift_zero]
    exact MeasurePreserving.id P
  | succ k ih =>
    have h := hshift.comp ih
    have heq : pathShift 0 1 0 ∘ pathShift 0 ((k : ℤ) : ℝ) 0 =
        pathShift 0 (((k : ℤ) + 1 : ℤ) : ℝ) 0 := by
      funext u
      simp only [Function.comp_apply, pathShift_comp, zero_add, Int.cast_add,
        Int.cast_one]
      congr 1
      ring
    rw [heq] at h
    exact h
  | pred k ih =>
    have h := hinv.comp ih
    have heq : pathShift 0 (-1) 0 ∘ pathShift 0 ((-(k : ℤ) : ℤ) : ℝ) 0 =
        pathShift 0 (((-(k : ℤ)) - 1 : ℤ) : ℝ) 0 := by
      funext u
      simp only [Function.comp_apply, pathShift_comp, zero_add, Int.cast_sub,
        Int.cast_neg, Int.cast_one]
      congr 1
      ring
    rw [heq] at h
    exact h

/-- A unit cell integral of the translated path is the original translated cell. -/
theorem cellEnergy_pathShift (p a b y t : ℝ) (u : SmoothNlsPath) :
    (∫⁻ x in Set.Icc (0 : ℝ) 1,
      PositiveEnergy.energy p a b (evaluate t (pathShift 0 y 0 u)) x) =
    ∫⁻ x in Set.Icc y (y + 1), PositiveEnergy.energy p a b (evaluate t u) x := by
  simp_rw [energy_evaluate_pathShift, add_zero]
  have h := (measurePreserving_add_right (volume : Measure ℝ) y).setLIntegral_comp_emb
    (Homeomorph.addRight y).measurableEmbedding
    (fun x => PositiveEnergy.energy p a b (evaluate t u) x) (Set.Icc 0 1)
  simpa only [Set.image_add_const_Icc, zero_add, add_comm 1 y] using h

/-- The extended-valued cell observable on a bounded time interval. -/
def cellTimeEnergy (p a b τ₀ τ₁ : ℝ) (u : SmoothNlsPath) : ℝ≥0∞ :=
  ∫⁻ t in Set.Icc τ₀ τ₁, ∫⁻ x in Set.Icc (0 : ℝ) 1,
    PositiveEnergy.energy p a b (evaluate t u) x

/-- No local-finiteness assumption is needed to measure the cell observable. -/
theorem measurable_cellTimeEnergy (p a b τ₀ τ₁ : ℝ) :
    Measurable (cellTimeEnergy p a b τ₀ τ₁) := by
  have h : Measurable (fun q : (SmoothNlsPath × ℝ) × ℝ =>
      pathDensityHat p a b (q.1.1, (q.1.2, q.2))) :=
    (measurable_pathDensityHat p a b).comp
      ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  exact (h.lintegral_prod_right' (ν := volume.restrict (Set.Icc (0 : ℝ) 1))).lintegral_prod_right'

/-- Integer cells have the same expected energy as the source cell. -/
theorem expected_cellEnergy_eq (p a b τ₀ τ₁ : ℝ) (P : Measure SmoothNlsPath)
    (hshift : MeasurePreserving (pathShift 0 1 0) P P) (k : ℤ) :
    (∫⁻ u, (∫⁻ t in Set.Icc τ₀ τ₁, ∫⁻ x in Set.Icc (k : ℝ) ((k : ℝ) + 1),
      PositiveEnergy.energy p a b (evaluate t u) x) ∂P) =
      ∫⁻ u, cellTimeEnergy p a b τ₀ τ₁ u ∂P := by
  have heq (u : SmoothNlsPath) :
      (∫⁻ t in Set.Icc τ₀ τ₁, ∫⁻ x in Set.Icc (k : ℝ) ((k : ℝ) + 1),
        PositiveEnergy.energy p a b (evaluate t u) x) =
      cellTimeEnergy p a b τ₀ τ₁ (pathShift 0 (k : ℝ) 0 u) := by
    unfold cellTimeEnergy
    exact lintegral_congr (fun t => (cellEnergy_pathShift p a b k t u).symm)
  simp_rw [heq]
  exact (measurePreserving_pathShift_int P hshift k).lintegral_comp
    (measurable_cellTimeEnergy p a b τ₀ τ₁)

/-- Measurability of a spatial window jointly in path and time. -/
theorem measurable_spatialWindowEnergy (p a b l r : ℝ) :
    Measurable (fun q : SmoothNlsPath × ℝ =>
      ∫⁻ x in Set.Icc l r, PositiveEnergy.energy p a b (evaluate q.2 q.1) x) := by
  have h : Measurable (fun q : (SmoothNlsPath × ℝ) × ℝ =>
      pathDensityHat p a b (q.1.1, (q.1.2, q.2))) :=
    (measurable_pathDensityHat p a b).comp
      ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  exact h.lintegral_prod_right'

/-- Measurability of each space-time rectangle integral on path space. -/
theorem measurable_timeWindowEnergy (p a b τ₀ τ₁ l r : ℝ) :
    Measurable (fun u : SmoothNlsPath => ∫⁻ t in Set.Icc τ₀ τ₁,
      ∫⁻ x in Set.Icc l r, PositiveEnergy.energy p a b (evaluate t u) x) :=
  (measurable_spatialWindowEnergy p a b l r).lintegral_prod_right'

/-- Expected rectangle energies add across an adjacent spatial boundary. -/
theorem expected_windowEnergy_adjacent (p a b τ₀ τ₁ : ℝ)
    (P : Measure SmoothNlsPath) {l c r : ℝ} (hl : l ≤ c) (hr : c ≤ r) :
    (∫⁻ u, (∫⁻ t in Set.Icc τ₀ τ₁, ∫⁻ x in Set.Icc l r,
      PositiveEnergy.energy p a b (evaluate t u) x) ∂P) =
    (∫⁻ u, (∫⁻ t in Set.Icc τ₀ τ₁, ∫⁻ x in Set.Icc l c,
      PositiveEnergy.energy p a b (evaluate t u) x) ∂P) +
    ∫⁻ u, (∫⁻ t in Set.Icc τ₀ τ₁, ∫⁻ x in Set.Icc c r,
      PositiveEnergy.energy p a b (evaluate t u) x) ∂P := by
  have heq (u : SmoothNlsPath) :
      (∫⁻ t in Set.Icc τ₀ τ₁, ∫⁻ x in Set.Icc l r,
        PositiveEnergy.energy p a b (evaluate t u) x) =
      (∫⁻ t in Set.Icc τ₀ τ₁, ∫⁻ x in Set.Icc l c,
        PositiveEnergy.energy p a b (evaluate t u) x) +
      ∫⁻ t in Set.Icc τ₀ τ₁, ∫⁻ x in Set.Icc c r,
        PositiveEnergy.energy p a b (evaluate t u) x := by
    simp_rw [lintegral_Icc_adjacent _ hl hr]
    exact lintegral_add_left
      ((measurable_spatialWindowEnergy p a b l c).comp measurable_prodMk_left) _
  simp_rw [heq]
  exact lintegral_add_left (measurable_timeWindowEnergy p a b τ₀ τ₁ l c) _

/-- Every centered integer rectangle has finite expected energy. -/
theorem expected_centeredWindowEnergy_lt_top (p a b τ₀ τ₁ : ℝ)
    (P : Measure SmoothNlsPath)
    (hshift : MeasurePreserving (pathShift 0 1 0) P P)
    (hcell : (∫⁻ u, cellTimeEnergy p a b τ₀ τ₁ u ∂P) < ⊤) (n : ℕ) :
    (∫⁻ u, (∫⁻ t in Set.Icc τ₀ τ₁, ∫⁻ x in Set.Icc (-(n : ℝ)) (n : ℝ),
      PositiveEnergy.energy p a b (evaluate t u) x) ∂P) < ⊤ := by
  let E : ℝ → ℝ → ℝ≥0∞ := fun l r => ∫⁻ u, (∫⁻ t in Set.Icc τ₀ τ₁,
    ∫⁻ x in Set.Icc l r, PositiveEnergy.energy p a b (evaluate t u) x) ∂P
  have hsplit {l c r : ℝ} (hl : l ≤ c) (hr : c ≤ r) :
      E l r = E l c + E c r :=
    expected_windowEnergy_adjacent p a b τ₀ τ₁ P hl hr
  have hunit (k : ℤ) : E k ((k : ℝ) + 1) < ⊤ := by
    dsimp only [E]
    rw [expected_cellEnergy_eq p a b τ₀ τ₁ P hshift k]
    exact hcell
  have hzero : E 0 0 = 0 := by
    simp only [E, Set.Icc_self, Measure.restrict_singleton, measure_singleton,
      zero_smul, lintegral_zero_measure, lintegral_zero]
  have hpos : ∀ n : ℕ, E 0 n < ⊤ := by
    intro n
    induction n with
    | zero => simpa only [Nat.cast_zero, hzero] using (ENNReal.zero_lt_top)
    | succ n ih =>
      rw [Nat.cast_succ]
      change E 0 ((n : ℝ) + 1) < ⊤
      rw [hsplit (c := (n : ℝ))
        (Nat.cast_nonneg n) (by linarith)]
      exact ENNReal.add_lt_top.mpr ⟨ih, hunit (n : ℤ)⟩
  have hneg : ∀ n : ℕ, E (-(n : ℝ)) 0 < ⊤ := by
    intro n
    induction n with
    | zero => simpa only [Nat.cast_zero, neg_zero, hzero] using (ENNReal.zero_lt_top)
    | succ n ih =>
      rw [Nat.cast_succ]
      change E (-((n : ℝ) + 1)) 0 < ⊤
      rw [hsplit (c := -(n : ℝ))
        (by linarith) (neg_nonpos.mpr (Nat.cast_nonneg n))]
      have h := hunit (-(n : ℤ) - 1)
      simp only [Int.cast_sub, Int.cast_neg, Int.cast_natCast, Int.cast_one] at h
      have heq : -(n : ℝ) - 1 + 1 = -(n : ℝ) := by ring
      rw [heq] at h
      have heq' : -(n : ℝ) - 1 = -((n : ℝ) + 1) := by ring
      rw [heq'] at h
      exact ENNReal.add_lt_top.mpr ⟨h, ih⟩
  rw [expected_windowEnergy_adjacent p a b τ₀ τ₁ P (c := 0)
    (neg_nonpos.mpr (Nat.cast_nonneg n)) (Nat.cast_nonneg n)]
  exact ENNReal.add_lt_top.mpr ⟨hneg n, hpos n⟩

/-- The stationary first moment gives local space-time energy on one full event. -/
theorem ae_localEnergyIntegrable_of_stationary_energy_moment (p a b : ℝ)
    (P : Measure SmoothNlsPath)
    (hshift : MeasurePreserving (pathShift 0 1 0) P P)
    (hcell : ∀ τ₀ τ₁ : ℝ, τ₀ ≤ τ₁ →
      (∫⁻ u, cellTimeEnergy p a b τ₀ τ₁ u ∂P) < ⊤) :
    ∀ᵐ u ∂P, LocalEnergyIntegrable (pathDensity p a b u) := by
  have hfinite (n : ℕ) :
      (∫⁻ u, (∫⁻ z in Set.Icc (-(n : ℝ), -(n : ℝ)) ((n : ℝ), (n : ℝ)),
        pathDensity p a b u z) ∂P) < ⊤ := by
    have hprod (u : SmoothNlsPath) :
        AEMeasurable (pathDensity p a b u) ((volume : Measure ℝ).prod volume) := by
      simpa only [← Measure.volume_eq_prod] using
        (measurable_pathDensity p a b u).aemeasurable
    simp_rw [show Set.Icc (-(n : ℝ), -(n : ℝ)) ((n : ℝ), (n : ℝ)) =
      Set.Icc (-(n : ℝ)) (n : ℝ) ×ˢ Set.Icc (-(n : ℝ)) (n : ℝ) from by
        ext z; exact and_and_and_comm,
      Measure.volume_eq_prod, setLIntegral_prod _ (hprod _).restrict]
    exact expected_centeredWindowEnergy_lt_top p a b (-(n : ℝ)) n P hshift
      (hcell _ _ (by linarith [Nat.cast_nonneg (α := ℝ) n])) n
  have hcommon : ∀ᵐ u ∂P, ∀ n : ℕ,
      (∫⁻ z in Set.Icc (-(n : ℝ), -(n : ℝ)) ((n : ℝ), (n : ℝ)),
        pathDensity p a b u z) < ⊤ := by
    apply ae_all_iff.mpr
    intro n
    exact ae_lt_top (measurable_rectIntegral p a b _) (hfinite n).ne
  filter_upwards [hcommon] with u hu
  refine ⟨(measurable_pathDensity p a b u).aemeasurable, fun R _ => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_ge R
  apply lt_of_le_of_lt (lintegral_mono_set ?_) (hu n)
  intro z hz
  exact ⟨⟨(neg_le_neg hn).trans hz.1.1, (neg_le_neg hn).trans hz.1.2⟩,
    ⟨hz.2.1.trans hn, hz.2.2.trans hn⟩⟩

/-- The centered spatial window is exactly the two cell sums used by PB-11. -/
theorem centeredWindowEnergy_eq_cellSums (p a b t : ℝ) (u : SmoothNlsPath) (n : ℕ) :
    (∫⁻ x in Set.Icc (-(n : ℝ)) (n : ℝ),
      PositiveEnergy.energy p a b (evaluate t u) x) =
      (∑ k ∈ Finset.range n, ∫⁻ x in Set.Icc (0 : ℝ) 1,
        PositiveEnergy.energy p a b (evaluate t (pathShift 0 (k : ℝ) 0 u)) x) +
      ∑ k ∈ Finset.range n, ∫⁻ x in Set.Icc (0 : ℝ) 1,
        PositiveEnergy.energy p a b (evaluate t (pathShift 0 (-((k : ℝ) + 1)) 0 u)) x := by
  rw [lintegral_Icc_adjacent _ (c := 0)
    (neg_nonpos.mpr (Nat.cast_nonneg n)) (Nat.cast_nonneg n),
    lintegral_Icc_zero_nat, lintegral_Icc_neg_nat_zero, add_comm]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro k _
    exact (cellEnergy_pathShift p a b k t u).symm
  · apply Finset.sum_congr rfl
    intro k _
    rw [cellEnergy_pathShift]
    have heq : -((k : ℝ) + 1) + 1 = -(k : ℝ) := by ring
    rw [heq]

/-- The corresponding space-time identity, before any finite real conversion. -/
theorem centeredTimeEnergy_eq_cellSums (p a b τ₀ τ₁ : ℝ)
    (u : SmoothNlsPath) (n : ℕ) :
    (∫⁻ t in Set.Icc τ₀ τ₁, ∫⁻ x in Set.Icc (-(n : ℝ)) (n : ℝ),
      PositiveEnergy.energy p a b (evaluate t u) x) =
      (∑ k ∈ Finset.range n, cellTimeEnergy p a b τ₀ τ₁ (pathShift 0 (k : ℝ) 0 u)) +
      ∑ k ∈ Finset.range n,
        cellTimeEnergy p a b τ₀ τ₁ (pathShift 0 (-((k : ℝ) + 1)) 0 u) := by
  have hm (v : SmoothNlsPath) : Measurable (fun t : ℝ =>
      ∫⁻ x in Set.Icc (0 : ℝ) 1, PositiveEnergy.energy p a b (evaluate t v) x) :=
    (measurable_pathDensity p a b v).lintegral_prod_right'
  simp_rw [centeredWindowEnergy_eq_cellSums]
  rw [lintegral_add_left (Finset.measurable_sum _ (fun k _ => hm _)),
    lintegral_finsetSum _ (fun k _ => hm _), lintegral_finsetSum _ (fun k _ => hm _)]
  rfl

/-- Iterating a spatial shift adds its displacement, on the same path carrier. -/
theorem pathShift_spatial_iterate (y : ℝ) (n : ℕ) (u : SmoothNlsPath) :
    (pathShift 0 y 0)^[n] u = pathShift 0 ((n : ℝ) * y) 0 u := by
  induction n with
  | zero =>
    simp only [Function.iterate_zero_apply, Nat.cast_zero, zero_mul, pathShift_zero]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, pathShift_comp]
    simp only [zero_add, Nat.cast_succ]
    congr 1
    ring

/-- The admitted averaged measure has exactly the centered cell normalization.
`N : ℕ` denotes radius `N+1`, as in DEF-NS-AVERAGE-MEASURES. -/
theorem averagedEnergyMeasure_apply_cellSums (p a b τ₀ τ₁ : ℝ)
    (u : EnergyIntegrablePath p a b) (N : ℕ) :
    (averagedEnergyMeasure p a b u N).1 (Set.Icc τ₀ τ₁) =
      (ENNReal.ofReal (2 * ((N : ℝ) + 1)))⁻¹ *
        ((∑ k ∈ Finset.range (N + 1),
          cellTimeEnergy p a b τ₀ τ₁ (pathShift 0 (k : ℝ) 0 u.1)) +
        ∑ k ∈ Finset.range (N + 1),
          cellTimeEnergy p a b τ₀ τ₁ (pathShift 0 (-((k : ℝ) + 1)) 0 u.1)) := by
  rw [averagedEnergyMeasure_apply p a b u N _ measurableSet_Icc]
  simpa only [Nat.cast_succ] using
    congrArg (fun z : ℝ≥0∞ => (ENNReal.ofReal (2 * ((N : ℝ) + 1)))⁻¹ * z)
      (centeredTimeEnergy_eq_cellSums p a b τ₀ τ₁ u.1 (N + 1))

end NlsGge.InfiniteVolume.Nls
