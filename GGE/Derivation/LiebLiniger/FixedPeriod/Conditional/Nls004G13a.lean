import LiebLiniger.FixedPeriod.Conditional.Nls004G12
import LiebLiniger.FixedPeriod.Conditional.Nls004G03
import LiebLiniger.FixedPeriod.Conditional.Nls004G22Unify
import NlsGge.Weights.UniformSymbolBound38
import NlsGge.Birkhoff.H02Hierarchy38b
import NlsGge.Birkhoff.W05FiniteGap38
import NlsGge.GK38.F04AtOneSequenceTerms

 








set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional.Nls004
open NlsGge NlsGge.Pilot NlsGge.Sobolev38 NlsGge.Birkhoff NlsGge.Weights
open NlsGge.SpectralFoundations NlsGge.ThirdConsultation.PDE
open MeasureTheory Filter Topology
open scoped ENNReal
variable {lo up : ℝ}

/-- The physical inverse of the reflected Fourier transform on geometric E_s. -/
def geomPhys (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up) (s : ℝ)
    (x : GeomE b d s) : PhysicalL2 :=
  physInv38 (geomCoordinates b d s x) (geomCoordinates_mem_sobolev b hb d s 0 x)

theorem geomPhys_fourier (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up)
    (s : ℝ) (x : GeomE b d s) : fourierSeq38 (geomPhys b hb d s x) = geomCoordinates b d s x :=
  fourierSeq38_physInv38 _ _

/-- Literal image carrier F^{-1} E_s, expressed using the Fourier membership test. -/
def PhysicalGeomE (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ) : Type :=
  {u : PhysicalL2 // Memℓp (weightedCoordinates (geomModeWeight b d s) (fourierSeq38 u)) 2}

def physicalGeomToE (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ)
    (u : PhysicalGeomE b d s) : GeomE b d s := ⟨fourierSeq38 u.val, u.property⟩

/-- Weighted physical topology, transported by the actual reflected Fourier map. -/
@[instance_reducible] def physicalGeomTopology (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ) :
    TopologicalSpace (PhysicalGeomE b d s) :=
  TopologicalSpace.induced (physicalGeomToE b d s) inferInstance

theorem geomPhys_physicalGeomToE (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up)
    (s : ℝ) (u : PhysicalGeomE b d s) : geomPhys b hb d s (physicalGeomToE b d s u) = u.val :=
  physInv38_fourierSeq38 u.val

/-- The NLS label n uses G23's physical reflected label -n. -/
def geomGapDifference (b : ℝ) (d : ℕ → ℝ) (u : PhysicalL2) (n : ℤ) : ℝ :=
  reflectedGapDifference (V b d) u (-n)

theorem geomGapDifference_eq (b : ℝ) (d : ℕ → ℝ) (u : PhysicalL2) (n : ℤ) :
    geomGapDifference b d u n = gapRemainderTermE02_38 (V b d) u n := by
  simp only [geomGapDifference, reflectedGapDifference, neg_neg]

/-- Literal sum of gap differences; absolute convergence is proved below. -/
def geomRemainder (b : ℝ) (d : ℕ → ℝ) (u : PhysicalL2) : ℝ :=
  ∑' n : ℤ, geomGapDifference b d u n

theorem geomV_continuous (b : ℝ) (d : BoundedCoefficients lo up) : Continuous (V b d.val) :=
  continuous_iff_continuousAt.mpr (fun r => (astra_V_hasDerivAt b lo up d r).continuousAt)

/-- Uniform high-gap bound, with the source's H1-ball dependence explicit.
The constant is chosen before d and u; low and zero modes are included. -/
theorem geomGapDifference_bound (b : ℝ) (hb : 0 < b) (hlo : 0 < lo) (hlu : lo ≤ up)
    (B : ℝ) (hB : 1 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : BoundedCoefficients lo up) (u : PhysicalL2)
      (hu : SobolevSquareSummable 1 (physicalFourier u)),
      ‖physicalSobolevL2 1 u hu‖ ≤ B → ∀ n : ℤ,
      |geomGapDifference b d.val u n| ≤
        C * rate b d.val n * actualGapActionAllE02_38 u n * jn n ^ (-(3 / 2 : ℝ)) := by
  have hup : 0 < up := hlo.trans_le hlu
  obtain ⟨K, hK, hloc⟩ := actualGapLocalization_allU_E02_38 B hB
  obtain ⟨C, hC, hest⟩ := gapEstimate_abstract38
    (2 * (up / lo) ^ (1 / 4 : ℝ) * Real.sqrt b) lo K
    (by positivity) hlo hK (fun R => up * Real.exp (4 * Real.sqrt (b * R)))
  refine ⟨C, hC, fun d u hu huB n => ?_⟩
  have hlocal : ∀ R r : ℝ, |r| ≤ R → V b d.val r ≤ up * Real.exp (4 * Real.sqrt (b * R)) := by
    intro R r hr
    apply (weight_upper lo up d.val hlo (fun j => (d.property.2.2 j).1)
      (fun j => (d.property.2.2 j).2) (b * r)).trans
    apply mul_le_mul_of_nonneg_left _ (hlo.le.trans hlu)
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.sqrt_le_sqrt
    rw [abs_mul, abs_of_pos hb]
    exact mul_le_mul_of_nonneg_left hr hb.le
  have hgap := hest (V b d.val) (fun r => (V_even b d.val r).symm)
    (fun r => weight_lower lo up d.val hlo (fun j => (d.property.2.2 j).1)
      (fun j => (d.property.2.2 j).2) (b * r))
    (fun r => (astra_V_hasDerivAt b lo up d r).differentiableAt)
    (fun r hr => (astra_V_logDerivative b lo up hb d r hr).1)
    (fun r hr => (astra_V_logDerivative b lo up hb d r hr).2) hlocal
  rw [geomGapDifference_eq]
  have h := abs_gapRemainderTerm_le38 (V b d.val) (geomV_continuous b d) u n
    (C * rate b d.val n * jn n ^ (-(3 / 2 : ℝ)))
    (fun l hl => hgap n l (hloc u hu huB n l hl))
  exact h.trans_eq (by ring)

theorem geomGapDifference_continuous (b : ℝ) (d : BoundedCoefficients lo up) (n : ℤ) :
    Continuous (fun u : PhysicalL2 => geomGapDifference b d.val u n) := by
  simp_rw [geomGapDifference_eq]
  exact NlsGge.GK38.gapRemainderTerm_L2_continuous38 _ (geomV_continuous b d) n

theorem geomPhys_sobolev (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up)
    (s r : ℝ) (x : GeomE b d s) :
    SobolevSquareSummable r (physicalFourier (geomPhys b hb d s x)) := by
  apply (fourierSeq38_mem_iff r _).mp
  rw [geomPhys_fourier]
  exact geomCoordinates_mem_sobolev b hb d s r x

theorem geomPhys_action (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up)
    (s : ℝ) (x : GeomE b d s) (n : ℤ) :
    actualGapActionAllE02_38 (geomPhys b hb d s x) n =
      ‖geomCoordinates b d s (geomWeightedHomeo b hb d s x) n‖ ^ 2 := by
  rw [geomWeightedHomeo_coordinates]
  have h := actualT38_action (geomPhys b hb d s x) n
  rw [geomPhys_fourier] at h
  exact h.symm

/-- Summability at the endpoint s=3/4 also follows from the same majorant. -/
theorem geomGapDifference_summable (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up)
    (s : ℝ) (hs : s ≤ 3 / 4) (x : GeomE b d s) :
    Summable (fun n : ℤ => |geomGapDifference b d.val (geomPhys b hb d s x) n|) := by
  let hu := geomPhys_sobolev b hb d s 1 x
  obtain ⟨C, hC, hbound⟩ := geomGapDifference_bound b hb d.property.1 d.property.2.1
    (max 1 ‖physicalSobolevL2 1 (geomPhys b hb d s x) hu‖) (le_max_left _ _)
  let z := geomWeightedHomeo b hb d s x
  have hm := (geomE_hasSum b d s z).summable.mul_left C
  apply hm.of_nonneg_of_le (fun n => abs_nonneg _)
  intro n
  have h := hbound d _ hu (le_max_right _ _) n
  rw [geomPhys_action] at h
  apply h.trans
  have hp : jn n ^ (-(3 / 2 : ℝ)) ≤ jn n ^ (-2 * s) :=
    Real.rpow_le_rpow_of_exponent_le (japaneseBracket_one_le n) (by linarith)
  dsimp only [geomModeWeight]
  calc C * rate b d.val n * ‖geomCoordinates b d s z n‖ ^ 2 * jn n ^ (-(3 / 2 : ℝ))
      ≤ C * rate b d.val n * ‖geomCoordinates b d s z n‖ ^ 2 * jn n ^ (-2 * s) :=
        mul_le_mul_of_nonneg_left hp
          (mul_nonneg (mul_nonneg hC.le (geomRate_pos b d n).le) (sq_nonneg _))
    _ = C * (rate b d.val n * jn n ^ (-2 * s) * ‖geomCoordinates b d s z n‖ ^ 2) := by ring

/-- Inclusion in each actual Sobolev carrier, preserving the coefficients. -/
def geomIota (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up) (s r : ℝ)
    (x : GeomE b d s) : SobolevCarrier38 r :=
  carrierMk38 r (geomCoordinates b d s x) (geomCoordinates_mem_sobolev b hb d s r x)

theorem continuous_geomIota (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up) (s r : ℝ) :
    Continuous (geomIota b hb d s r) := by
  obtain ⟨C, hC, hdom⟩ := polynomial_rate_dominates hb d.property.1 d.property.2.1 (2 * r + 2 * s)
  have hcmp (n : ℤ) : sobolevModeWeight r n ≤ C * geomModeWeight b d s n := by
    have hj : 0 < jn n := japaneseBracket_pos n
    have h := mul_le_mul_of_nonneg_right (hdom d n)
      (Real.rpow_nonneg hj.le (-2 * s))
    have he : jn n ^ (2 * r + 2 * s) * jn n ^ (-2 * s) = jn n ^ (2 * r) := by
      rw [← Real.rpow_add (show 0 < jn n from japaneseBracket_pos n)]
      congr 1
      ring
    rw [he] at h
    exact h.trans_eq (by dsimp only [geomModeWeight]; ring)
  exact (continuous_toCarrier38 r).comp
    (weightedRealComparisonContinuous (geomModeWeight b d s) (sobolevModeWeight r) C hC.le hcmp).continuous

private theorem physical_sobolev_norm_of_coordinates (r : ℝ) (u : PhysicalL2)
    (hu : SobolevSquareSummable r (physicalFourier u)) (y : SobolevCarrier38 r)
    (hy : fourierSeq38 u = carrierCoe38 r y) : ‖physicalSobolevL2 r u hu‖ = ‖y‖ := by
  rw [norm_physicalSobolevL2_eq_carrier38]
  exact congrArg (fun z : SobolevCarrier38 r => ‖z‖) (carrierExt38 hy)

private theorem gapIntegral_of_coordinates (c : ℕ → ℝ) (u : PhysicalL2)
    (hu : SobolevSquareSummable 1 (physicalFourier u)) (y : SobolevCarrier38 ((1 : ℕ) : ℝ))
    (hy : fourierSeq38 u = carrierCoe38 ((1 : ℕ) : ℝ) y) (n : ℤ) :
    gapIntegral38 c u n = gapFn38 c n y := by
  rw [gapIntegral38_eq_gapFn38 c u hu n]
  exact congrArg (gapFn38 c n) (carrierExt38 hy)

theorem geomIota_coordinates (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up)
    (s r : ℝ) (x : GeomE b d s) :
    carrierCoe38 r (geomIota b hb d s r x) = geomCoordinates b d s x :=
  carrierCoe38_mk r (geomCoordinates b d s x) (geomCoordinates_mem_sobolev b hb d s r x)

theorem geomPhys_sobolev_norm (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up)
    (s r : ℝ) (x : GeomE b d s)
    (hu : SobolevSquareSummable r (physicalFourier (geomPhys b hb d s x))) :
    ‖physicalSobolevL2 r (geomPhys b hb d s x) hu‖ = ‖geomIota b hb d s r x‖ := by
  exact physical_sobolev_norm_of_coordinates r _ hu (geomIota b hb d s r x)
    ((geomPhys_fourier b hb d s x).trans (geomIota_coordinates b hb d s r x).symm)

theorem geomWeight_eq_V (b : ℝ) (c : ℕ → ℝ) : weight (geom b c) = V b c :=
  funext (weight_geom_eq_dilated b c)

theorem geomGapDifference_continuous_geomPhys (b : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (s : ℝ) (n : ℤ) :
    Continuous (fun x : GeomE b d s => geomGapDifference b d.val (geomPhys b hb d s x) n) := by
  have hW : Continuous (weight (geom b d.val)) := by
    rw [geomWeight_eq_V]; exact geomV_continuous b d
  have he (x : GeomE b d s) :
      gapIntegral38 (geom b d.val) (geomPhys b hb d s x) n =
        gapFn38 (geom b d.val) n (geomIota b hb d s ((1 : ℕ) : ℝ) x) := by
    exact gapIntegral_of_coordinates _ _ (geomPhys_sobolev b hb d s 1 x)
      (geomIota b hb d s ((1 : ℕ) : ℝ) x)
      ((geomPhys_fourier b hb d s x).trans
        (geomIota_coordinates b hb d s ((1 : ℕ) : ℝ) x).symm) n
  simp_rw [geomGapDifference_eq, gapRemainderTerm_eq_gapIntW38 _ (geomV_continuous b d),
    geomPhys_action]
  have hg : Continuous (fun x : GeomE b d s => gapIntW38 (V b d.val) (geomPhys b hb d s x) n) := by
    have hh : gapIntW38 (V b d.val) = gapIntegral38 (geom b d.val) := by
      funext u n
      simp only [gapIntegral38, gapIntW38, geomWeight_eq_V]
    simp_rw [hh, he]
    exact (continuous_gapFn38 _ hW n).comp (continuous_geomIota b hb d s ((1 : ℕ) : ℝ))
  exact hg.sub (continuous_const.mul
    (((geomCoordinate_continuous b d s n).comp (geomWeightedHomeo b hb d s).continuous).norm.pow 2))

private theorem geom_tailWeight_le (b : ℝ) (d : BoundedCoefficients lo up)
    (s : ℝ) (hs : s ≤ 3 / 4) (t : ℝ) (ht : 0 < t) (n : ℤ) (hn : t ≤ jn n) (w : ℂ) :
    rate b d.val n * ‖w‖ ^ 2 * jn n ^ (-(3 / 2 : ℝ)) ≤
      t ^ (2 * s - 3 / 2) * (geomModeWeight b d s n * ‖w‖ ^ 2) := by
  have h1 : jn n ^ (-(3 / 2 : ℝ)) = jn n ^ (-2 * s) * jn n ^ (2 * s - 3 / 2) := by
    rw [← Real.rpow_add (show 0 < jn n from japaneseBracket_pos n)]
    congr 1
    ring
  have h2 := Real.rpow_le_rpow_of_nonpos ht hn (by linarith : 2 * s - 3 / 2 ≤ 0)
  rw [h1]
  calc rate b d.val n * ‖w‖ ^ 2 * (jn n ^ (-2 * s) * jn n ^ (2 * s - 3 / 2))
      = jn n ^ (2 * s - 3 / 2) * (geomModeWeight b d s n * ‖w‖ ^ 2) := by
        dsimp only [geomModeWeight]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h2 (mul_nonneg (geomModeWeight_pos b d s n).le (sq_nonneg _))

/-- Uniform tails on physical H1 balls, using the same actual Birkhoff map. -/
theorem geomRemainder_tail (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up)
    (s : ℝ) (hs : s ≤ 3 / 4) (B : ℝ) (hB : 1 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : GeomE b d s, ‖geomIota b hb d s 1 x‖ ≤ B →
      ∀ N : ℕ, ‖∑' n : ℤ, (↑(Finset.Icc (-(N : ℤ)) N) : Set ℤ)ᶜ.indicator
        (fun n => geomGapDifference b d.val (geomPhys b hb d s x) n) n‖ ≤
        C * (jn (N : ℤ) ^ (2 * s - 3 / 2) * ‖geomWeightedHomeo b hb d s x‖ ^ 2) := by
  obtain ⟨C, hC, hbound⟩ := geomGapDifference_bound b hb d.property.1 d.property.2.1 B hB
  refine ⟨C, hC, fun x hx N => ?_⟩
  let z := geomWeightedHomeo b hb d s x
  have hsob := geomPhys_sobolev b hb d s 1 x
  have hn : ‖physicalSobolevL2 1 (geomPhys b hb d s x) hsob‖ ≤ B := by
    rw [geomPhys_sobolev_norm]; exact hx
  have hsum := geomE_hasSum b d s z
  refine tsum_of_norm_bounded
    (g := fun n => C * (jn (N : ℤ) ^ (2 * s - 3 / 2) *
      (geomModeWeight b d s n * ‖geomCoordinates b d s z n‖ ^ 2)))
    ((hsum.mul_left _).mul_left _) (fun n => ?_)
  by_cases hmem : n ∈ Finset.Icc (-(N : ℤ)) N
  · rw [Set.indicator_of_notMem (by simpa using hmem), norm_zero]
    exact mul_nonneg hC.le (mul_nonneg (Real.rpow_nonneg (japaneseBracket_pos _).le _)
      (mul_nonneg (geomModeWeight_pos b d s n).le (sq_nonneg _)))
  · rw [Set.indicator_of_mem (by simpa using hmem), Real.norm_eq_abs]
    have h := hbound d _ hsob hn n
    rw [geomPhys_action] at h
    apply h.trans
    calc C * rate b d.val n * ‖geomCoordinates b d s z n‖ ^ 2 * jn n ^ (-(3 / 2 : ℝ))
        = C * (rate b d.val n * ‖geomCoordinates b d s z n‖ ^ 2 * jn n ^ (-(3 / 2 : ℝ))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (geom_tailWeight_le b d s hs _ (japaneseBracket_pos _) n
          (japaneseBracket_ge_of_not_mem_Icc38 N n hmem) _) hC.le

theorem continuous_geomRemainder_geomPhys (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up)
    (s : ℝ) (hs : s < 3 / 4) :
    Continuous (fun x : GeomE b d s => geomRemainder b d.val (geomPhys b hb d s x)) := by
  refine continuous_iff_continuousAt.2 fun x0 => ?_
  set M : ℝ := ‖geomWeightedHomeo b hb d s x0‖ + 1 with hM
  set Bd : ℝ := max 1 (‖geomIota b hb d s 1 x0‖ + 1) with hBd
  obtain ⟨CB, hCB, hbound⟩ := geomRemainder_tail b hb d s hs.le Bd (le_max_left _ _)
  let V : Set (GeomE b d s) := {x | ‖geomWeightedHomeo b hb d s x‖ < M} ∩
    {x | ‖geomIota b hb d s 1 x‖ < ‖geomIota b hb d s 1 x0‖ + 1}
  have hVopen : IsOpen V :=
    (isOpen_lt (geomWeightedHomeo b hb d s).continuous.norm continuous_const).inter
      (isOpen_lt (continuous_geomIota b hb d s 1).norm continuous_const)
  have hx0V : x0 ∈ V := ⟨by simp [hM], by show ‖geomIota b hb d s 1 x0‖ < ‖geomIota b hb d s 1 x0‖ + 1; linarith⟩
  have hVn : V ∈ 𝓝 x0 := hVopen.mem_nhds hx0V
  let F : ℕ → GeomE b d s → ℝ := fun N x =>
    ∑ n ∈ Finset.Icc (-(N : ℤ)) N, geomGapDifference b d.val (geomPhys b hb d s x) n
  have hFc : ∀ N, Continuous (F N) := fun N =>
    continuous_finsetSum _ (fun n _ => geomGapDifference_continuous_geomPhys b hb d s n)
  have hunif : TendstoUniformlyOn F (fun x => geomRemainder b d.val (geomPhys b hb d s x)) atTop V := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hlim := tendsto_japaneseBracket_rpow38 (2 * s - 3 / 2) (by linarith)
    have h2 : Tendsto (fun N : ℕ => CB * (japaneseBracket (N : ℤ) ^ (2 * s - 3 / 2) * M ^ 2))
        atTop (𝓝 0) := by
      simpa using (hlim.mul_const (M ^ 2)).const_mul CB
    filter_upwards [h2.eventually (gt_mem_nhds hε)] with N hN x hx
    have hxB : ‖geomIota b hb d s 1 x‖ ≤ Bd := le_trans hx.2.le (le_max_right _ _)
    have hsum := (geomGapDifference_summable b hb d s hs.le x).of_abs
    have htail := hbound x hxB
    set f : ℤ → ℝ := fun n => geomGapDifference b d.val (geomPhys b hb d s x) n with hf
    set S : Set ℤ := ↑(Finset.Icc (-(N : ℤ)) N) with hS
    have hind : ∑' n, S.indicator f n = F N x := by
      rw [tsum_eq_sum (s := Finset.Icc (-(N : ℤ)) N)
        (fun n hn => Set.indicator_of_notMem (by simpa [hS] using hn) _)]
      exact Finset.sum_congr rfl (fun n hn => Set.indicator_of_mem (by simpa [hS] using hn) _)
    have hsplit : ∑' n, f n = ∑' n, S.indicator f n + ∑' n, Sᶜ.indicator f n := by
      rw [← (hsum.indicator S).tsum_add (hsum.indicator Sᶜ)]
      congr 1
      funext n
      exact (Set.indicator_self_add_compl_apply S f n).symm
    have hdist : dist (geomRemainder b d.val (geomPhys b hb d s x)) (F N x) =
        ‖∑' n, Sᶜ.indicator f n‖ := by
      rw [dist_eq_norm]
      unfold geomRemainder
      rw [hsplit, hind, add_sub_cancel_left]
    rw [hdist]
    refine lt_of_le_of_lt ((htail N).trans ?_) hN
    have hxM : ‖geomWeightedHomeo b hb d s x‖ ^ 2 ≤ M ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hx.1.le 2
    have hN0 : 0 ≤ japaneseBracket (N : ℤ) ^ (2 * s - 3 / 2) :=
      Real.rpow_nonneg (japaneseBracket_pos _).le _
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hxM hN0) hCB.le
  exact (hunif.continuousOn (Filter.Eventually.frequently
    (Filter.Eventually.of_forall fun N => (hFc N).continuousOn))).continuousAt hVn


/-- P1 on the literal physical carrier, with the source range unchanged. -/
theorem G13_P1 (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up)
    (s : ℝ) (_hs0 : 1 / 2 < s) (hs : s < 3 / 4) :
    (∀ u : PhysicalGeomE b d s, Summable (fun n : ℤ => |geomGapDifference b d.val u.val n|)) ∧
    @Continuous (PhysicalGeomE b d s) ℝ (physicalGeomTopology b d s) _
      (fun u => geomRemainder b d.val u.val) := by
  constructor
  · intro u
    have h := geomGapDifference_summable b hb d s hs.le (physicalGeomToE b d s u)
    rwa [geomPhys_physicalGeomToE] at h
  · let _ := physicalGeomTopology b d s
    have h1 : Continuous (physicalGeomToE b d s) := continuous_induced_dom
    have h2 := (continuous_geomRemainder_geomPhys b hb d s hs).comp h1
    simpa only [Function.comp_def, geomPhys_physicalGeomToE] using h2

end LiebLiniger.FixedPeriod.Conditional.Nls004
