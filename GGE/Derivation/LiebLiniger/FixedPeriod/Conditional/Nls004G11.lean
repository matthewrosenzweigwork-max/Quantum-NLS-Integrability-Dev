import LiebLiniger.FixedPeriod.Conditional.Nls004G02Astra
import LiebLiniger.FixedPeriod.Conditional.Nls004G04a
import NlsGge.Birkhoff.W04WeightedSmoothing38b

/-!
G11: geometric orbit admissibility and exact Banach-valued orbit norms.
Port of the W04 orbit proof to the literal rates and G04a carrier. Source:
TASKS.md G11 and NLS paper/v2.tex 1489–1494. Support-only, pending independent review.
`HC38 r` is the complex weighted Hilbert space; `Model (HC38 r)` uses its
unchanged norm and real scalar structure. `GeomE` is restriction of scalars of
WeightedHilbert, with exactly the same norm, not a different complexification.
No Gaussian realization or Banach-space analyticity conclusion is asserted here.
-/
set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional.Nls004
open NlsGge.Pilot NlsGge.Sobolev38 NlsGge.Composition NlsGge.Birkhoff AddCircle
open scoped Real
variable {lo up : ℝ}

/-- The literal geometric orbit weight. -/
def geomOrbitWeight (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ) (n : ℤ) : ℝ :=
  Real.sqrt (rate b d.val n) * jn n ^ (-s - 1)

theorem geomOrbitWeight_pos (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ) (n : ℤ) :
    0 < geomOrbitWeight b d s n :=
  mul_pos (Real.sqrt_pos.2 (geomRate_pos b d n))
    (Real.rpow_pos_of_pos (japaneseBracket_pos n) _)

theorem geomOrbitWeight_neg (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ) (n : ℤ) :
    geomOrbitWeight b d s (-n) = geomOrbitWeight b d s n := by
  unfold geomOrbitWeight rate V jn
  simp only [Int.cast_neg, neg_sq, mul_neg, NlsGge.Weights.weight_even]

theorem geomOrbitWeight_comparable (b lower upper : ℝ) (hb : 0 < b) (hl : 0 < lower) (hlu : lower ≤ upper)
    (s : ℝ) : ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ c : BoundedCoefficients lower upper, ∀ n : ℤ,
      A * srcWeight (2 * Real.sqrt (2 * π * b)) (-s - 1 - 3 / 8) n ≤ geomOrbitWeight b c s n ∧
      geomOrbitWeight b c s n ≤ B * srcWeight (2 * Real.sqrt (2 * π * b)) (-s - 1 - 3 / 8) n := by
  obtain ⟨A₀, B₀, hA₀, hB₀, hsz⟩ := astra_V_two_sided_size b lower upper hb hl hlu
  set κ : ℝ := (2 * π * Real.sqrt 2) ^ (-(3 / 8 : ℝ)) with hκ
  have hκpos : 0 < κ := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨Real.sqrt A₀ * κ, Real.sqrt B₀, by positivity, by positivity, fun c n => ?_⟩
  have hj := japaneseBracket_pos n
  have hjb : jbr (n : ℝ) = japaneseBracket n := rfl
  obtain ⟨hlo, hup⟩ := hsz c
    (2 * π * (n : ℝ))
  have habs : |2 * π * (n : ℝ)| = 2 * π * |(n : ℝ)| := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
  rw [habs] at hlo hup
  -- the exponential factor
  set t : ℝ := 2 * π * |(n : ℝ)| with ht
  have ht0 : 0 ≤ t := by positivity
  have hsqrt_t : Real.sqrt (b * t) = Real.sqrt (2 * π * b) * Real.sqrt |(n : ℝ)| := by
    rw [show b * t = (2 * π * b) * |(n : ℝ)| by rw [ht]; ring,
      Real.sqrt_mul (by positivity)]
  have hexp : Real.sqrt (Real.exp (4 * Real.sqrt (b * t))) =
      Real.exp (2 * Real.sqrt (2 * π * b) * Real.sqrt |(n : ℝ)|) := by
    rw [Real.sqrt_eq_iff_mul_self_eq (Real.exp_nonneg _) (Real.exp_nonneg _), ← Real.exp_add,
      hsqrt_t]
    congr 1; ring
  -- the power factor
  have hpow : ∀ q : ℝ, 0 ≤ q → Real.sqrt (q ^ (-3 / 4 : ℝ)) = q ^ (-(3 / 8 : ℝ)) := by
    intro q hq
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hq]; norm_num
  have hp1 : 0 < 1 + t := by linarith
  have hlow_bd : κ * japaneseBracket n ^ (-(3 / 8 : ℝ)) ≤ (1 + t) ^ (-(3 / 8 : ℝ)) := by
    have h := Real.rpow_le_rpow_of_nonpos hp1 (one_add_le_japaneseBracket n |>.trans_eq' (by rw [ht]))
      (by norm_num : (-(3 / 8 : ℝ)) ≤ 0)
    rw [Real.mul_rpow (by positivity) hj.le] at h
    exact h
  have hup_bd : (1 + t) ^ (-(3 / 8 : ℝ)) ≤ japaneseBracket n ^ (-(3 / 8 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hj (japaneseBracket_le_one_add n) (by norm_num)
  have hsr_pos := geomRate_pos b c n
  have hE : 0 < Real.exp (2 * Real.sqrt (2 * π * b) * Real.sqrt |(n : ℝ)|) := Real.exp_pos _
  have hbexp : Real.rpow (japaneseBracket n) (-s - 1) * japaneseBracket n ^ (-(3 / 8 : ℝ)) =
      jbr n ^ (-s - 1 - 3 / 8) := by
    rw [hjb]
    change japaneseBracket n ^ (-s - 1) * japaneseBracket n ^ (-(3 / 8 : ℝ)) = _
    rw [← Real.rpow_add hj]; congr 1
  have hsw : srcWeight (2 * Real.sqrt (2 * π * b)) (-s - 1 - 3 / 8) n =
      Real.exp (2 * Real.sqrt (2 * π * b) * Real.sqrt |(n : ℝ)|) * jbr n ^ (-s - 1 - 3 / 8) := rfl
  -- bounds on √ sourceRate
  have hsl : Real.sqrt A₀ * (1 + t) ^ (-(3 / 8 : ℝ)) *
      Real.exp (2 * Real.sqrt (2 * π * b) * Real.sqrt |(n : ℝ)|) ≤ Real.sqrt (rate b c.val n) := by
    have h := Real.sqrt_le_sqrt hlo
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hA₀.le, hpow _ hp1.le, hexp] at h
    exact h
  have hsu : Real.sqrt (rate b c.val n) ≤ Real.sqrt B₀ * (1 + t) ^ (-(3 / 8 : ℝ)) *
      Real.exp (2 * Real.sqrt (2 * π * b) * Real.sqrt |(n : ℝ)|) := by
    have h := Real.sqrt_le_sqrt hup
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hB₀.le, hpow _ hp1.le, hexp] at h
    exact h
  have hjr : 0 < Real.rpow (japaneseBracket n) (-s - 1) := Real.rpow_pos_of_pos hj _
  have hj38 : 0 < japaneseBracket n ^ (-(3 / 8 : ℝ)) := Real.rpow_pos_of_pos hj _
  constructor
  · rw [hsw, ← hbexp]
    unfold geomOrbitWeight
    calc Real.sqrt A₀ * κ * (Real.exp (2 * Real.sqrt (2 * π * b) * Real.sqrt |(n : ℝ)|) *
          (Real.rpow (japaneseBracket n) (-s - 1) * japaneseBracket n ^ (-(3 / 8 : ℝ))))
        = (Real.sqrt A₀ * (κ * japaneseBracket n ^ (-(3 / 8 : ℝ))) *
          Real.exp (2 * Real.sqrt (2 * π * b) * Real.sqrt |(n : ℝ)|)) *
            Real.rpow (japaneseBracket n) (-s - 1) := by ring
      _ ≤ Real.sqrt (rate b c.val n) * Real.rpow (japaneseBracket n) (-s - 1) := by
        refine mul_le_mul_of_nonneg_right (le_trans ?_ hsl) hjr.le
        gcongr
  · rw [hsw, ← hbexp]
    unfold geomOrbitWeight
    calc Real.sqrt (rate b c.val n) * Real.rpow (japaneseBracket n) (-s - 1)
        ≤ (Real.sqrt B₀ * (1 + t) ^ (-(3 / 8 : ℝ)) *
          Real.exp (2 * Real.sqrt (2 * π * b) * Real.sqrt |(n : ℝ)|)) *
            Real.rpow (japaneseBracket n) (-s - 1) := mul_le_mul_of_nonneg_right hsu hjr.le
      _ ≤ (Real.sqrt B₀ * japaneseBracket n ^ (-(3 / 8 : ℝ)) *
          Real.exp (2 * Real.sqrt (2 * π * b) * Real.sqrt |(n : ℝ)|)) *
            Real.rpow (japaneseBracket n) (-s - 1) := by
        gcongr
      _ = Real.sqrt B₀ * (Real.exp (2 * Real.sqrt (2 * π * b) * Real.sqrt |(n : ℝ)|) *
          (Real.rpow (japaneseBracket n) (-s - 1) * japaneseBracket n ^ (-(3 / 8 : ℝ)))) := by
        ring

theorem geomOrbitWeight_admissible (b : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (s : ℝ) :
    AdmissibleWeight (fun n => Real.sqrt (rate b d.val n) * jn n ^ (-s - 1)) := by
  obtain ⟨A, B, hA, hB, h⟩ :=
    geomOrbitWeight_comparable b lo up hb d.property.1 d.property.2.1 s
  have ha : 0 < 2 * Real.sqrt (2 * π * b) := by positivity
  exact AdmissibleWeight.of_comparable (srcWeight_admissible ha (-s - 1 - 3 / 8))
    (geomOrbitWeight_pos b d s) (geomOrbitWeight_neg b d s) hA hB
    (fun n => (h d n).1) (fun n => (h d n).2)

/-- The real carrier norm equals the original complex Hilbert norm, literally. -/
theorem geomE_norm_complex (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ)
    (x : GeomE b d s) :
    ‖x‖ = ‖(show WeightedHilbert (geomModeWeight b d s) from x)‖ := rfl

private theorem geomE_norm_sq (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ)
    (x : GeomE b d s) :
    ‖x‖ ^ 2 = ∑' n, geomModeWeight b d s n * ‖geomCoordinates b d s x n‖ ^ 2 :=
  (geomE_hasSum b d s x).tsum_eq.symm

/-- The square weight identity, including the Sobolev exponent shift. -/
theorem geomOrbitWeight_sq_mul (b : ℝ) (d : BoundedCoefficients lo up)
    (s r σ : ℝ) (hσ : s + 1 - r = σ) (n : ℤ) :
    geomOrbitWeight b d s n ^ 2 * sobolevModeWeight r n = geomModeWeight b d σ n := by
  rw [← hσ]
  have hj := japaneseBracket_pos n
  unfold geomOrbitWeight sobolevModeWeight geomModeWeight
  change (Real.sqrt (rate b d.val n) * japaneseBracket n ^ (-s - 1)) ^ 2 *
    japaneseBracket n ^ (2 * r) = rate b d.val n * japaneseBracket n ^ (-2 * (s + 1 - r))
  rw [mul_pow, Real.sq_sqrt (geomRate_pos b d n).le]
  have h1 : (japaneseBracket n ^ (-s - 1)) ^ 2 =
      japaneseBracket n ^ (2 * (-s - 1)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hj.le]
    norm_num
    ring_nf
  rw [h1, mul_assoc, ← Real.rpow_add hj]
  congr 2
  ring

private theorem norm_geomOrbitTerm (b : ℝ) (d : BoundedCoefficients lo up)
    (s r σ : ℝ) (hσ : s + 1 - r = σ) (n : ℤ) (u : ℂ) :
    ‖geomOrbitWeight b d s n • hSingle38 r n u‖ ^ 2 =
      geomModeWeight b d σ n * ‖u‖ ^ 2 := by
  rw [norm_smul, mul_pow, norm_sq_hSingle38, Real.norm_eq_abs, sq_abs, ← mul_assoc,
    geomOrbitWeight_sq_mul b d s r σ hσ]

/-- The weighted Fourier coefficient vector of the translation orbit, in the
actual complex Sobolev model equipped with its underlying real Banach structure. -/
def geomOrbitMk (b : ℝ) (d : BoundedCoefficients lo up)
    (s r σ : ℝ) (hσ : s + 1 - r = σ) (x : GeomE b d σ) : Model (HC38 r) :=
  Model.mk (fun n => geomOrbitWeight b d s n • hSingle38 r n (geomCoordinates b d σ x n))
    ((geomE_hasSum b d σ x).summable.congr fun n =>
      (norm_geomOrbitTerm b d s r σ hσ n _).symm)

/-- Exact first orbit norm identity; no factor from restriction of scalars. -/
theorem norm_geomOrbitMk (b : ℝ) (d : BoundedCoefficients lo up)
    (s r σ : ℝ) (hσ : s + 1 - r = σ) (x : GeomE b d σ) :
    ‖geomOrbitMk b d s r σ hσ x‖ = ‖x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [Model.norm_sq_eq, geomE_norm_sq]
  exact tsum_congr fun n => norm_geomOrbitTerm b d s r σ hσ n _

/-- The orbit inclusion is a continuous real-linear map, with the exact norm above. -/
def geomOrbitCLM (b : ℝ) (d : BoundedCoefficients lo up)
    (s r σ : ℝ) (hσ : s + 1 - r = σ) : GeomE b d σ →L[ℝ] Model (HC38 r) :=
  LinearMap.mkContinuous
    { toFun := geomOrbitMk b d s r σ hσ
      map_add' := fun x y => Model.ext fun n => hExt38 r fun m => by
        change ((geomOrbitWeight b d s n • hSingle38 r n
          (geomCoordinates b d σ (x + y) n) : HC38 r) : ℤ → ℂ) m = _
        rw [Model.add_apply, hAdd_apply38]
        change _ = ((geomOrbitWeight b d s n • hSingle38 r n
          (geomCoordinates b d σ x n) : HC38 r) : ℤ → ℂ) m +
          ((geomOrbitWeight b d s n • hSingle38 r n
          (geomCoordinates b d σ y n) : HC38 r) : ℤ → ℂ) m
        simp only [hSmul_apply38, hSingle38_apply]
        change (geomOrbitWeight b d s n : ℂ) *
          (if m = n then geomCoordinates b d σ x n + geomCoordinates b d σ y n else 0) = _
        split_ifs <;> ring
      map_smul' := fun a x => Model.ext fun n => hExt38 r fun m => by
        change ((geomOrbitWeight b d s n • hSingle38 r n
          (geomCoordinates b d σ (a • x) n) : HC38 r) : ℤ → ℂ) m = _
        rw [Model.smul_apply, hSmul_apply38]
        change _ = (a : ℂ) * ((geomOrbitWeight b d s n • hSingle38 r n
          (geomCoordinates b d σ x n) : HC38 r) : ℤ → ℂ) m
        simp only [hSmul_apply38, hSingle38_apply]
        change (geomOrbitWeight b d s n : ℂ) *
          (if m = n then (a : ℂ) * geomCoordinates b d σ x n else 0) = _
        split_ifs <;> ring }
    1 (fun x => by
      simp only [one_mul]
      exact (norm_geomOrbitMk b d s r σ hσ x).le)

/-- Unweighting the orbit vector recovers precisely its Fourier coefficients. -/
theorem coeff_geomOrbitMk (b : ℝ) (d : BoundedCoefficients lo up)
    (s r σ : ℝ) (hσ : s + 1 - r = σ) (x : GeomE b d σ) (n : ℤ) :
    coeff (geomOrbitWeight b d s) (geomOrbitMk b d s r σ hσ x) n =
      hSingle38 r n (geomCoordinates b d σ x n) := by
  unfold coeff
  change (geomOrbitWeight b d s n)⁻¹ •
    (geomOrbitWeight b d s n • hSingle38 r n (geomCoordinates b d σ x n)) = _
  exact inv_smul_smul₀ (geomOrbitWeight_pos b d s n).ne' _

/-- Synthesis is the actual translation orbit, coordinate by coordinate in HC38. -/
theorem synth_geomOrbitMk (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up)
    (s r σ : ℝ) (hσ : s + 1 - r = σ) (x : GeomE b d σ)
    (θ : AddCircle (1 : ℝ)) (m : ℤ) :
    (synth (geomOrbitWeight b d s) (geomOrbitMk b d s r σ hσ x) θ : HC38 r) m =
      fourier m θ * geomCoordinates b d σ x m := by
  have hw : AdmissibleWeight (geomOrbitWeight b d s) := geomOrbitWeight_admissible b hb d s
  let g := geomOrbitMk b d s r σ hσ x
  have hs := summable_expSum_terms (summable_norm_coeff hw g).1 θ
  have h1 : (hCoord38 r m) (synth (geomOrbitWeight b d s) g θ) =
      ∑' n, (hCoord38 r m) (fourier n θ • coeff (geomOrbitWeight b d s) g n) := by
    unfold synth expSum
    exact (hCoord38 r m).map_tsum hs
  have h2 : ∀ n : ℤ, (hCoord38 r m) (fourier n θ • coeff (geomOrbitWeight b d s) g n) =
      if n = m then fourier m θ * geomCoordinates b d σ x m else 0 := by
    intro n
    rw [map_smul, coeff_geomOrbitMk, hCoord38_apply, hSingle38_apply, smul_eq_mul]
    by_cases h : n = m
    · subst h; simp
    · simp [h, Ne.symm h]
  simp_rw [h2] at h1
  rw [tsum_ite_eq] at h1
  exact h1

/-- The norm as an actual Banach-valued Fourier function also agrees exactly. -/
theorem awNorm_geomOrbit (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up)
    (s r σ : ℝ) (hσ : s + 1 - r = σ) (x : GeomE b d σ) :
    awNorm (geomOrbitWeight b d s)
      (synth (geomOrbitWeight b d s) (geomOrbitMk b d s r σ hσ x)) = ‖x‖ := by
  have hw : AdmissibleWeight (geomOrbitWeight b d s) := geomOrbitWeight_admissible b hb d s
  rw [awNorm_synth hw, norm_geomOrbitMk]

/-- Diagonal coefficient extraction, prior to proving weighted membership. -/
def geomModeSeq (b : ℝ) (d : BoundedCoefficients lo up) (s r : ℝ)
    (G : Model (HC38 r)) : ℤ → ℂ :=
  fun n => ((geomOrbitWeight b d s n)⁻¹ : ℝ) * (G n : HC38 r) n

private theorem geomModeSeq_term (b : ℝ) (d : BoundedCoefficients lo up)
    (s r σ : ℝ) (hσ : s + 1 - r = σ) (G : Model (HC38 r)) (n : ℤ) :
    geomModeWeight b d σ n * ‖geomModeSeq b d s r G n‖ ^ 2 =
      sobolevModeWeight r n * ‖(G n : HC38 r) n‖ ^ 2 := by
  have hw := geomOrbitWeight_pos b d s n
  unfold geomModeSeq
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    ← geomOrbitWeight_sq_mul b d s r σ hσ]
  field_simp

private theorem geomModeSeq_summable (b : ℝ) (d : BoundedCoefficients lo up)
    (s r σ : ℝ) (hσ : s + 1 - r = σ) (G : Model (HC38 r)) :
    Summable (fun n => geomModeWeight b d σ n * ‖geomModeSeq b d s r G n‖ ^ 2) := by
  refine Summable.of_nonneg_of_le
    (fun n => mul_nonneg (geomModeWeight_pos b d σ n).le (sq_nonneg _))
    (fun n => ?_) G.summable_sq
  rw [geomModeSeq_term b d s r σ hσ]
  exact sobolevModeWeight_mul_norm_sq_le r (G n) n

/-- The extracted diagonal really lies in GeomE; no membership hypothesis is assumed. -/
def geomModeExtract (b : ℝ) (d : BoundedCoefficients lo up)
    (s r σ : ℝ) (hσ : s + 1 - r = σ) (G : Model (HC38 r)) : GeomE b d σ :=
  (⟨geomModeSeq b d s r G,
    (weightedCoordinates_mem_l2_iff (geomModeWeight b d σ)
      (fun n => (geomModeWeight_pos b d σ n).le) _).2
      (geomModeSeq_summable b d s r σ hσ G)⟩ : WeightedHilbert (geomModeWeight b d σ))

theorem norm_geomModeExtract_le (b : ℝ) (d : BoundedCoefficients lo up)
    (s r σ : ℝ) (hσ : s + 1 - r = σ) (G : Model (HC38 r)) :
    ‖geomModeExtract b d s r σ hσ G‖ ≤ ‖G‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [Model.norm_sq_eq, geomE_norm_sq]
  refine Summable.tsum_le_tsum (fun n => ?_)
    (geomModeSeq_summable b d s r σ hσ G) G.summable_sq
  change geomModeWeight b d σ n * ‖geomModeSeq b d s r G n‖ ^ 2 ≤ ‖G n‖ ^ 2
  rw [geomModeSeq_term b d s r σ hσ]
  exact sobolevModeWeight_mul_norm_sq_le r (G n) n

/-- If synthesis is a translation orbit, its coefficients are diagonal modes.
This is a Fourier uniqueness statement, not an analyticity assumption. -/
theorem coord_of_geomOrbitSynth (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up)
    (s r : ℝ) (G : Model (HC38 r)) (z : ℤ → ℂ)
    (hG : ∀ (θ : AddCircle (1 : ℝ)) (m : ℤ),
      (synth (geomOrbitWeight b d s) G θ : HC38 r) m = fourier m θ * z m)
    (n m : ℤ) :
    (G n : HC38 r) m = if m = n then (geomOrbitWeight b d s n : ℂ) * z n else 0 := by
  have hw : AdmissibleWeight (geomOrbitWeight b d s) := geomOrbitWeight_admissible b hb d s
  have h1 := coord_fourierCoeff38 (hCoord38 r m) (continuous_synth hw G) n
  rw [fourierCoeff_synth hw G n] at h1
  have h2 : (fun θ : AddCircle (1 : ℝ) => (hCoord38 r m) (synth (geomOrbitWeight b d s) G θ)) =
      fun θ => fourier m θ * z m := funext (fun θ => hG θ m)
  rw [h2, fourierCoeff_mode38] at h1
  have h3 : (hCoord38 r m) (coeff (geomOrbitWeight b d s) G n) =
      ((geomOrbitWeight b d s n)⁻¹ : ℝ) * (G n : HC38 r) m := by
    unfold coeff
    rw [hCoord38_apply, hSmul_apply38]
  rw [h3] at h1
  have hw0 : ((geomOrbitWeight b d s n : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (geomOrbitWeight_pos b d s n).ne'
  have h4 : (G n : HC38 r) m =
      (geomOrbitWeight b d s n : ℂ) * (((geomOrbitWeight b d s n)⁻¹ : ℝ) *
        (G n : HC38 r) m) := by
    push_cast
    field_simp
  rw [h4, h1]
  by_cases h : m = n
  · subst h; simp
  · simp [h]

/-- Extraction recovers the SAME sequence whose translation orbit is synthesized. -/
theorem geomModeExtract_of_orbitSynth (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up)
    (s r σ : ℝ) (hσ : s + 1 - r = σ) (G : Model (HC38 r)) (z : ℤ → ℂ)
    (hG : ∀ (θ : AddCircle (1 : ℝ)) (m : ℤ),
      (synth (geomOrbitWeight b d s) G θ : HC38 r) m = fourier m θ * z m) :
    geomCoordinates b d σ (geomModeExtract b d s r σ hσ G) = z := by
  funext n
  change ((geomOrbitWeight b d s n)⁻¹ : ℝ) * (G n : HC38 r) n = z n
  rw [coord_of_geomOrbitSynth b hb d s r G z hG n n]
  simp only [↓reduceIte]
  have hw0 : ((geomOrbitWeight b d s n : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (geomOrbitWeight_pos b d s n).ne'
  push_cast
  field_simp

/-- Exact second orbit norm identity, with proven weighted membership and the
same-sequence binding supplied by geomModeExtract_of_orbitSynth. -/
theorem norm_eq_of_geomOrbitSynth (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up)
    (s r σ : ℝ) (hσ : s + 1 - r = σ) (G : Model (HC38 r)) (z : ℤ → ℂ)
    (hG : ∀ (θ : AddCircle (1 : ℝ)) (m : ℤ),
      (synth (geomOrbitWeight b d s) G θ : HC38 r) m = fourier m θ * z m) :
    ‖G‖ = ‖geomModeExtract b d s r σ hσ G‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [Model.norm_sq_eq, geomE_norm_sq,
    geomModeExtract_of_orbitSynth b hb d s r σ hσ G z hG]
  refine tsum_congr fun n => ?_
  have hGn : G n = geomOrbitWeight b d s n • hSingle38 r n (z n) := by
    refine hExt38 r fun m => ?_
    rw [coord_of_geomOrbitSynth b hb d s r G z hG n m, hSmul_apply38, hSingle38_apply]
    split_ifs <;> simp
  rw [hGn, norm_geomOrbitTerm b d s r σ hσ]

end LiebLiniger.FixedPeriod.Conditional.Nls004
