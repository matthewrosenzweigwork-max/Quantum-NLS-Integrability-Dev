import NlsGge.Signed.CovarianceConvolutionLattice
import NlsGge.Signed.CovarianceConvolutionMin
import NlsGge.Signed.CovarianceConvolutionAtoms

/-!
# FP-16 helper, step (F): convolution coefficient bound on the lattice

Helper file for `covariance_convolution_bound`. Generic real analysis plus the lattice-measure layer.

Profile constants of the source: `ρ = 2/p`, `α = (p-1)/p`, `δ = p(2-2^ρ)`, and
`g(t) = gStar ρ α δ t`, so `stretchG p b x = g(b x)`.

* `profile_facts`: `0 < ρ < 1`, `0 ≤ α ≤ 1`, `0 < δ`.
* `gStar_continuousOn`, `gStar_nonneg`: continuity on `[0,∞)` and positivity.
* `stretchI`, `stretchV`, `stretchM`: `I = ∫_{(0,∞)} g_*`, `V = ∫_{(0,∞)} |g_*'|`, `M = I/(2πb) + V`.
* `stretchG_lattice_summable`: the lattice sum `∑_m g(m h)` is summable and `≤ I/(b h) + V`.
* `coeff_real_bound`: under `a Φ_k/L ≤ ω_k ≤ A Φ_k/L` with `h = 2π/L`, `L ≥ 1`,
  `∑_{j+k=n} ω_j ω_k ≤ (2A²M/a) ω_n`.
* `lattice_conv_le`: the lattice measure of these weights satisfies `μ ∗ μ ≤ C₀ • μ`, `C₀ = 2A²M/a + 1`.
-/

open Set MeasureTheory
open scoped ENNReal

noncomputable section

namespace NlsGge.Signed.CovarianceAux

/-- Exponent facts for `ρ = 2/p`, `α = (p-1)/p`, `δ = p(2-2^ρ)`. -/
theorem profile_facts {p : ℝ} (hp : 2 < p) :
    0 < 2 / p ∧ 2 / p < 1 ∧ 0 ≤ (p - 1) / p ∧ (p - 1) / p ≤ 1 ∧ 0 < p * (2 - 2 ^ (2 / p)) := by
  have hp0 : 0 < p := by linarith
  have hρ0 : 0 < 2 / p := by positivity
  have hρ1 : 2 / p < 1 := by rw [div_lt_one hp0]; linarith
  have hα0 : 0 ≤ (p - 1) / p := div_nonneg (by linarith) hp0.le
  have hα1 : (p - 1) / p ≤ 1 := by rw [div_le_one hp0]; linarith
  have h2 : (2:ℝ) ^ (2 / p) < 2 := by
    have := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 2) hρ1
    simpa using this
  exact ⟨hρ0, hρ1, hα0, hα1, mul_pos hp0 (by linarith)⟩

theorem gStar_continuousOn {ρ α δ : ℝ} (hρ : 0 < ρ) : ContinuousOn (gStar ρ α δ) (Ici 0) := by
  unfold gStar
  refine ContinuousOn.mul ?_ ?_
  · refine ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id) (fun x hx => Or.inl ?_)
    have hx' : (0:ℝ) ≤ x := hx
    exact (by linarith : (0:ℝ) < 1 + x).ne'
  · refine Real.continuous_exp.comp_continuousOn ?_
    exact ((continuousOn_const.mul (continuousOn_id.rpow_const (fun x _ => Or.inr hρ.le))).neg)

theorem gStar_nonneg {ρ α δ t : ℝ} (ht : 0 ≤ t) : 0 ≤ gStar ρ α δ t :=
  mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.exp_pos _).le

/-- `I = ∫_{(0,∞)} g_*` for the source profile. -/
def stretchI (p : ℝ) : ℝ :=
  ∫ x in Ioi 0, gStar (2 / p) ((p - 1) / p) (p * (2 - 2 ^ (2 / p))) x

/-- `V = ∫_{(0,∞)} |g_*'|` for the source profile. -/
def stretchV (p : ℝ) : ℝ :=
  ∫ x in Ioi 0, |gStarD (2 / p) ((p - 1) / p) (p * (2 - 2 ^ (2 / p))) x|

/-- `M = I/(2πb) + V`. -/
def stretchM (p b : ℝ) : ℝ := stretchI p / (2 * Real.pi * b) + stretchV p

theorem stretchI_nonneg (p : ℝ) : 0 ≤ stretchI p :=
  setIntegral_nonneg measurableSet_Ioi (fun _ ht => gStar_nonneg (Set.mem_Ioi.1 ht).le)

theorem stretchV_nonneg (p : ℝ) : 0 ≤ stretchV p :=
  setIntegral_nonneg measurableSet_Ioi (fun _ _ => abs_nonneg _)

theorem stretchM_nonneg {p b : ℝ} (hb : 0 < b) : 0 ≤ stretchM p b :=
  add_nonneg (div_nonneg (stretchI_nonneg p) (by positivity)) (stretchV_nonneg p)

/-- The power-profile lattice comparison `g(t) = (1+bx)^α e^{-δ(bx)^ρ}` at `x = m h`. -/
theorem stretchG_nonneg {p b t : ℝ} (hb : 0 < b) (ht : 0 ≤ t) : 0 ≤ stretchG p b t :=
  gStar_nonneg (by nlinarith [mul_nonneg hb.le ht])

theorem stretchG_lattice_eq (p b h : ℝ) (m : ℕ) :
    stretchG p b ((m : ℝ) * h) =
      gStar (2 / p) ((p - 1) / p) (p * (2 - 2 ^ (2 / p))) ((m : ℝ) * (b * h)) := by
  unfold stretchG gStar
  rw [show b * ((m : ℝ) * h) = (m : ℝ) * (b * h) by ring]

/-- Summability and the bound `∑_m g(m h) ≤ I/(b h) + V` on the lattice of step `h`. -/
theorem stretchG_lattice_summable {p b h : ℝ} (hp : 2 < p) (hb : 0 < b) (hh : 0 < h) :
    Summable (fun m : ℕ => stretchG p b ((m : ℝ) * h)) ∧
      ∑' m : ℕ, stretchG p b ((m : ℝ) * h) ≤ stretchI p / (b * h) + stretchV p := by
  obtain ⟨hρ0, hρ1, hα0, hα1, hδ⟩ := profile_facts hp
  have hbh : 0 < b * h := mul_pos hb hh
  have hcont := gStar_continuousOn (α := (p - 1) / p) (δ := p * (2 - 2 ^ (2 / p))) hρ0
  have hderiv : ∀ t ∈ Ioi (0:ℝ), HasDerivAt (gStar (2 / p) ((p - 1) / p) (p * (2 - 2 ^ (2 / p))))
      (gStarD (2 / p) ((p - 1) / p) (p * (2 - 2 ^ (2 / p))) t) t :=
    fun t ht => gStar_hasDerivAt hρ0 ht
  have hf : IntegrableOn (gStar (2 / p) ((p - 1) / p) (p * (2 - 2 ^ (2 / p)))) (Ioi 0) :=
    integrableOn_gStar hρ0 hα0 hα1 hδ
  have habs : IntegrableOn (fun t => |gStarD (2 / p) ((p - 1) / p) (p * (2 - 2 ^ (2 / p))) t|)
      (Ioi 0) := integrableOn_abs_gStarD hρ0 hρ1 hα0 hα1 hδ
  have hf' : IntegrableOn (gStarD (2 / p) ((p - 1) / p) (p * (2 - 2 ^ (2 / p)))) (Ioi 0) := by
    have hmeas : Measurable (gStarD (2 / p) ((p - 1) / p) (p * (2 - 2 ^ (2 / p)))) := by
      unfold gStarD; fun_prop
    refine Integrable.mono' habs hmeas.aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun t => le_of_eq (Real.norm_eq_abs _)
  have hfnn : ∀ t, 0 ≤ t → 0 ≤ gStar (2 / p) ((p - 1) / p) (p * (2 - 2 ^ (2 / p))) t :=
    fun t ht => gStar_nonneg ht
  have hpart := fun N : ℕ => sum_le_integral hcont hderiv hf hf' habs hfnn hbh N
  have hsum : Summable (fun m : ℕ => gStar (2 / p) ((p - 1) / p) (p * (2 - 2 ^ (2 / p)))
      ((m : ℝ) * (b * h))) := by
    refine summable_of_sum_range_le (fun m => hfnn _ (mul_nonneg (Nat.cast_nonneg m) hbh.le))
      (c := (stretchI p + (b * h) * stretchV p) / (b * h)) (fun N => ?_)
    rw [le_div_iff₀ hbh]
    have := hpart N
    unfold stretchI stretchV
    linarith [mul_comm (∑ m ∈ Finset.range N, gStar (2 / p) ((p - 1) / p) (p * (2 - 2 ^ (2 / p)))
      ((m : ℝ) * (b * h))) (b * h)]
  have hbound := tsum_le_integral hcont hderiv hf hf' habs hfnn hbh
  constructor
  · simp only [stretchG_lattice_eq]
    exact hsum
  · rw [show (∑' m : ℕ, stretchG p b ((m : ℝ) * h)) =
        ∑' m : ℕ, gStar (2 / p) ((p - 1) / p) (p * (2 - 2 ^ (2 / p))) ((m : ℝ) * (b * h)) from
        tsum_congr fun m => stretchG_lattice_eq p b h m]
    unfold stretchI stretchV
    exact hbound

/-- The real coefficient bound: `∑_{j+k=n} ω_j ω_k ≤ (2A²M/a) ω_n` with `h = 2π/L`, `L ≥ 1`. -/
theorem coeff_real_bound {p b a A L : ℝ} (hp : 2 < p) (hb : 0 < b) (hL : 1 ≤ L)
    (ha : 0 < a) (hA : 0 < A) {ω : ℕ → ℝ}
    (hlo : ∀ k : ℕ, a * stretchQ p b ((k : ℝ) * (2 * Real.pi / L)) / L ≤ ω k)
    (hhi : ∀ k : ℕ, ω k ≤ A * stretchQ p b ((k : ℝ) * (2 * Real.pi / L)) / L) (n : ℕ) :
    ∑ q ∈ Finset.HasAntidiagonal.antidiagonal n, ω q.1 * ω q.2 ≤
      (2 * A ^ 2 * stretchM p b / a) * ω n := by
  have hL0 : 0 < L := by linarith
  set h := 2 * Real.pi / L with hhdef
  have hh : 0 < h := div_pos (by positivity) hL0
  have hΦnn : ∀ k : ℕ, 0 ≤ stretchQ p b ((k : ℝ) * h) :=
    fun k => (stretchQ_pos hb (mul_nonneg (Nat.cast_nonneg k) hh.le)).le
  have hωnn : ∀ k, 0 ≤ ω k := fun k =>
    le_trans (div_nonneg (mul_nonneg ha.le (hΦnn k)) hL0.le) (hlo k)
  obtain ⟨hsumG, hT⟩ := stretchG_lattice_summable hp hb hh
  set T := ∑' m : ℕ, stretchG p b ((m : ℝ) * h) with hTdef
  have hGnn : ∀ m : ℕ, 0 ≤ stretchG p b ((m : ℝ) * h) :=
    fun m => stretchG_nonneg hb (mul_nonneg (Nat.cast_nonneg m) hh.le)
  have hTM : T ≤ L * stretchM p b := by
    have hV := stretchV_nonneg p
    have e : stretchI p / (b * h) = L * (stretchI p / (2 * Real.pi * b)) := by
      rw [hhdef]; field_simp
    calc T ≤ stretchI p / (b * h) + stretchV p := hT
      _ = L * (stretchI p / (2 * Real.pi * b)) + stretchV p := by rw [e]
      _ ≤ L * (stretchI p / (2 * Real.pi * b)) + L * stretchV p := by
          linarith [le_mul_of_one_le_left hV hL]
      _ = L * stretchM p b := by unfold stretchM; ring
  -- pointwise product bound on the antidiagonal
  have hpair : ∀ q ∈ Finset.HasAntidiagonal.antidiagonal n,
      stretchQ p b ((q.1 : ℝ) * h) * stretchQ p b ((q.2 : ℝ) * h) ≤
        (stretchG p b ((q.1 : ℝ) * h) + stretchG p b ((q.2 : ℝ) * h)) * stretchQ p b ((n : ℝ) * h) := by
    intro q hq
    have hn : q.1 + q.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
    have hx : 0 ≤ (q.1 : ℝ) * h := mul_nonneg (Nat.cast_nonneg _) hh.le
    have hy : 0 ≤ (q.2 : ℝ) * h := mul_nonneg (Nat.cast_nonneg _) hh.le
    have key := stretchQ_mul_le_min hp hb hx hy
    have hsn : (q.1 : ℝ) * h + (q.2 : ℝ) * h = (n : ℝ) * h := by
      rw [← add_mul, ← hn]; push_cast; ring
    rw [hsn] at key
    have hmin : stretchG p b (min ((q.1 : ℝ) * h) ((q.2 : ℝ) * h)) ≤
        stretchG p b ((q.1 : ℝ) * h) + stretchG p b ((q.2 : ℝ) * h) := by
      rcases min_choice ((q.1 : ℝ) * h) ((q.2 : ℝ) * h) with h1 | h1 <;> rw [h1]
      · linarith [hGnn q.2]
      · linarith [hGnn q.1]
    calc stretchQ p b ((q.1 : ℝ) * h) * stretchQ p b ((q.2 : ℝ) * h)
        ≤ stretchG p b (min ((q.1 : ℝ) * h) ((q.2 : ℝ) * h)) * stretchQ p b ((n : ℝ) * h) := key
      _ ≤ (stretchG p b ((q.1 : ℝ) * h) + stretchG p b ((q.2 : ℝ) * h)) * stretchQ p b ((n : ℝ) * h) :=
          mul_le_mul_of_nonneg_right hmin (hΦnn n)
  -- the antidiagonal sum of the comparison profile is at most `2T`
  have hA1 : ∑ q ∈ Finset.HasAntidiagonal.antidiagonal n, stretchG p b ((q.1 : ℝ) * h) ≤ T := by
    have e1 := Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun (j : ℕ) (_ : ℕ) => stretchG p b ((j : ℝ) * h)) n
    rw [e1]
    exact Summable.sum_le_tsum _ (fun i _ => hGnn i) hsumG
  have hA2 : ∑ q ∈ Finset.HasAntidiagonal.antidiagonal n, stretchG p b ((q.2 : ℝ) * h) =
      ∑ q ∈ Finset.HasAntidiagonal.antidiagonal n, stretchG p b ((q.1 : ℝ) * h) :=
    Finset.Nat.sum_antidiagonal_swap (f := fun q : ℕ × ℕ => stretchG p b ((q.1 : ℝ) * h))
  have hsumpair : ∑ q ∈ Finset.HasAntidiagonal.antidiagonal n,
      stretchQ p b ((q.1 : ℝ) * h) * stretchQ p b ((q.2 : ℝ) * h) ≤ 2 * T * stretchQ p b ((n : ℝ) * h) := by
    calc ∑ q ∈ Finset.HasAntidiagonal.antidiagonal n,
          stretchQ p b ((q.1 : ℝ) * h) * stretchQ p b ((q.2 : ℝ) * h)
        ≤ ∑ q ∈ Finset.HasAntidiagonal.antidiagonal n,
            (stretchG p b ((q.1 : ℝ) * h) + stretchG p b ((q.2 : ℝ) * h)) *
              stretchQ p b ((n : ℝ) * h) := Finset.sum_le_sum hpair
      _ = (∑ q ∈ Finset.HasAntidiagonal.antidiagonal n, stretchG p b ((q.1 : ℝ) * h) +
            ∑ q ∈ Finset.HasAntidiagonal.antidiagonal n, stretchG p b ((q.2 : ℝ) * h)) *
              stretchQ p b ((n : ℝ) * h) := by
          rw [← Finset.sum_mul, Finset.sum_add_distrib]
      _ ≤ 2 * T * stretchQ p b ((n : ℝ) * h) := by
          rw [hA2]
          have := mul_le_mul_of_nonneg_right (add_le_add hA1 hA1) (hΦnn n)
          linarith
  -- termwise bound for the weights
  have hterm : ∀ q ∈ Finset.HasAntidiagonal.antidiagonal n,
      ω q.1 * ω q.2 ≤ (A ^ 2 / L ^ 2) * (stretchQ p b ((q.1 : ℝ) * h) * stretchQ p b ((q.2 : ℝ) * h)) := by
    intro q _
    have h1 := hhi q.1
    have h2 := hhi q.2
    have hn1 : 0 ≤ A * stretchQ p b ((q.1 : ℝ) * h) / L :=
      div_nonneg (mul_nonneg hA.le (hΦnn _)) hL0.le
    calc ω q.1 * ω q.2 ≤ (A * stretchQ p b ((q.1 : ℝ) * h) / L) * (A * stretchQ p b ((q.2 : ℝ) * h) / L) :=
          mul_le_mul h1 h2 (hωnn _) hn1
      _ = (A ^ 2 / L ^ 2) * (stretchQ p b ((q.1 : ℝ) * h) * stretchQ p b ((q.2 : ℝ) * h)) := by
          field_simp
  have hM := stretchM_nonneg (p := p) hb
  have hK : 0 ≤ 2 * A ^ 2 * stretchM p b / a := by positivity
  calc ∑ q ∈ Finset.HasAntidiagonal.antidiagonal n, ω q.1 * ω q.2
      ≤ ∑ q ∈ Finset.HasAntidiagonal.antidiagonal n,
          (A ^ 2 / L ^ 2) * (stretchQ p b ((q.1 : ℝ) * h) * stretchQ p b ((q.2 : ℝ) * h)) :=
        Finset.sum_le_sum hterm
    _ = (A ^ 2 / L ^ 2) * ∑ q ∈ Finset.HasAntidiagonal.antidiagonal n,
          stretchQ p b ((q.1 : ℝ) * h) * stretchQ p b ((q.2 : ℝ) * h) := by rw [Finset.mul_sum]
    _ ≤ (A ^ 2 / L ^ 2) * (2 * (L * stretchM p b) * stretchQ p b ((n : ℝ) * h)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have := mul_le_mul_of_nonneg_right hTM (hΦnn n)
        linarith [hsumpair]
    _ = (2 * A ^ 2 * stretchM p b / a) * (a * stretchQ p b ((n : ℝ) * h) / L) := by
        field_simp
    _ ≤ (2 * A ^ 2 * stretchM p b / a) * ω n := mul_le_mul_of_nonneg_left (hlo n) hK

/-- Measure-level bound for the weighted lattice measure built from real weights `ω`. -/
theorem lattice_conv_le {p b a A L : ℝ} (hp : 2 < p) (hb : 0 < b) (hL : 1 ≤ L)
    (ha : 0 < a) (hA : 0 < A) {ω : ℕ → ℝ}
    (hlo : ∀ k : ℕ, a * stretchQ p b ((k : ℝ) * (2 * Real.pi / L)) / L ≤ ω k)
    (hhi : ∀ k : ℕ, ω k ≤ A * stretchQ p b ((k : ℝ) * (2 * Real.pi / L)) / L) :
    latticeMeasure (2 * Real.pi / L) (fun k => ENNReal.ofReal (ω k)) ∗
        latticeMeasure (2 * Real.pi / L) (fun k => ENNReal.ofReal (ω k)) ≤
      ENNReal.ofReal (2 * A ^ 2 * stretchM p b / a + 1) •
        latticeMeasure (2 * Real.pi / L) (fun k => ENNReal.ofReal (ω k)) := by
  have hL0 : 0 < L := by linarith
  have hωnn : ∀ k, 0 ≤ ω k := fun k => by
    have hΦ : 0 ≤ stretchQ p b ((k : ℝ) * (2 * Real.pi / L)) :=
      (stretchQ_pos hb (mul_nonneg (Nat.cast_nonneg k) (div_pos (by positivity) hL0).le)).le
    exact le_trans (div_nonneg (mul_nonneg ha.le hΦ) hL0.le) (hlo k)
  have hM := stretchM_nonneg (p := p) hb
  have hK : 0 ≤ 2 * A ^ 2 * stretchM p b / a := by positivity
  apply conv_le_of_coeff_le
  intro n
  have hr := coeff_real_bound hp hb hL ha hA hlo hhi n
  have hsum : ∑ q ∈ Finset.HasAntidiagonal.antidiagonal n,
      ENNReal.ofReal (ω q.1) * ENNReal.ofReal (ω q.2) =
        ENNReal.ofReal (∑ q ∈ Finset.HasAntidiagonal.antidiagonal n, ω q.1 * ω q.2) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun q _ => mul_nonneg (hωnn _) (hωnn _))]
    exact Finset.sum_congr rfl fun q _ => (ENNReal.ofReal_mul (hωnn _)).symm
  rw [hsum, ← ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 2 * A ^ 2 * stretchM p b / a + 1)]
  apply ENNReal.ofReal_le_ofReal
  have h1 : 0 ≤ ω n := hωnn n
  nlinarith [hr, h1, hK]

end NlsGge.Signed.CovarianceAux

end
