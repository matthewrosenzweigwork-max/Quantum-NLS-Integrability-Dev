import NlsGge.InfiniteVolume.Hierarchy.TemporalHilbertFourier
import NlsGge.InfiniteVolume.Hierarchy.TemporalHilbertPlancherel

/-!
# Weighted Fourier integrability and coordinate monomials for HI-10

These lemmas discharge the weighted-L² premise for actual smooth compact
functions and keep every Fourier normalization in the derivative energies.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory LineDeriv
open scoped ContDiff FourierTransform SchwartzMap RealInnerProductSpace

namespace NlsGge.InfiniteVolume.Hierarchy.TimeBoxSupport
variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- Weighted Fourier square integrability follows from genuine Schwartz
decay, for every real Sobolev weight exponent. -/
theorem sobolev_fourier_memLp (f : 𝓢(V, H)) (a : ℝ) :
    MemLp (fun ξ => (1 + ‖ξ‖ ^ 2) ^ a * ‖𝓕 (fun x => f x) ξ‖) 2 := by
  let g : 𝓢(V, H) := SchwartzMap.smulLeftCLM H
    (fun ξ : V => (1 + ‖ξ‖ ^ 2) ^ a) (𝓕 f)
  have he (ξ : V) : ‖g ξ‖ = (1 + ‖ξ‖ ^ 2) ^ a * ‖𝓕 (fun x => f x) ξ‖ := by
    rw [SchwartzMap.smulLeftCLM_apply_apply
      (Function.hasTemperateGrowth_one_add_norm_sq_rpow V a), norm_smul,
      Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (by positivity) a)]
    rfl
  simpa only [he] using (g.memLp 2).norm

/-- The source weighted Fourier estimate now applies unconditionally to a
smooth compact function, once the dimension inequality is supplied. -/
theorem norm_sq_le_sobolev_fourier_of_compact {f : V → H}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (s : ℕ)
    (hs : (Module.finrank ℝ V : ℝ) < 2 * (s : ℝ)) (t : V) :
    ‖f t‖ ^ 2 ≤
      (∫ ξ : V, (1 + ‖ξ‖ ^ 2) ^ (-(s : ℝ))) *
        ∫ ξ : V, (1 + ‖ξ‖ ^ 2) ^ s * ‖𝓕 f ξ‖ ^ 2 := by
  exact norm_sq_le_sobolev_fourier f (hc.toSchwartzMap hf).integrable s hs
    (sobolev_fourier_memLp (hc.toSchwartzMap hf) ((s : ℝ) / 2)) t hf.continuous.continuousAt

/-- The Fourier phase contributes exactly 2π to the norm. -/
theorem norm_fourier_phase : ‖(2 * Real.pi * Complex.I : ℂ)‖ = 2 * Real.pi := by
  simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]

omit [CompleteSpace H] in
/-- Exact norm of a coordinate multiplier word, including the empty word. -/
theorem norm_fourier_coordinate_word_sq {ι : Type*} [Fintype ι]
    {r : ℕ} (v : Fin r → ι) (ξ : EuclideanSpace ℝ ι) (z : H) :
    ‖(∏ i : Fin r, ((2 * Real.pi * Complex.I) *
      (inner ℝ ξ (EuclideanSpace.basisFun ι ℝ (v i)) : ℂ))) • z‖ ^ 2 =
      (2 * Real.pi) ^ (2 * r) * (∏ i : Fin r, (ξ (v i)) ^ 2) * ‖z‖ ^ 2 := by
  have hfactor (i : Fin r) : ‖((2 * Real.pi * Complex.I) *
      (inner ℝ ξ (EuclideanSpace.basisFun ι ℝ (v i)) : ℂ))‖ =
        (2 * Real.pi) * |ξ (v i)| := by
    rw [norm_mul, norm_fourier_phase, EuclideanSpace.inner_basisFun_real,
      Complex.norm_real, Real.norm_eq_abs]
  rw [norm_smul, norm_prod]
  simp only [hfactor,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    mul_pow, ← Finset.prod_pow, sq_abs]
  simp only [← pow_mul, Nat.mul_comm r 2]

/-- Actual Plancherel for a coordinate monomial. Both sides are finite
because the functions are genuine Schwartz derivatives. -/
theorem integral_fourier_coordinate_word_sq {ι : Type*} [Fintype ι]
    (f : 𝓢(EuclideanSpace ℝ ι, H)) {r : ℕ} (v : Fin r → ι) :
    (∫ ξ : EuclideanSpace ℝ ι,
      (2 * Real.pi) ^ (2 * r) * (∏ i : Fin r, (ξ (v i)) ^ 2) * ‖𝓕 f ξ‖ ^ 2) =
      ∫ t : EuclideanSpace ℝ ι,
        ‖iteratedFDeriv ℝ r (fun x => f x) t
          (fun i => EuclideanSpace.basisFun ι ℝ (v i))‖ ^ 2 := by
  simpa only [norm_fourier_coordinate_word_sq] using
    integral_fourier_directions_sq f (fun i => EuclideanSpace.basisFun ι ℝ (v i))

omit [CompleteSpace H] in
/-- Every coordinate monomial is integrable against the squared Fourier
norm. This is established before rearranging its Bochner integrals. -/
theorem integrable_fourier_coordinate_monomial {ι : Type*} [Fintype ι]
    (f : 𝓢(EuclideanSpace ℝ ι, H)) {r : ℕ} (v : Fin r → ι) :
    Integrable (fun ξ : EuclideanSpace ℝ ι =>
      (∏ i : Fin r, (ξ (v i)) ^ 2) * ‖𝓕 f ξ‖ ^ 2) := by
  let g : 𝓢(EuclideanSpace ℝ ι, H) :=
    SchwartzMap.smulLeftCLM H (fun ξ => ∏ i : Fin r, ξ (v i)) (𝓕 f)
  have hg : (fun ξ : EuclideanSpace ℝ ι => ∏ i : Fin r, ξ (v i)).HasTemperateGrowth := by
    have hcoord (j : ι) : (fun ξ : EuclideanSpace ℝ ι => ξ j).HasTemperateGrowth :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι => ℝ) j).hasTemperateGrowth
    have hp (s : Finset (Fin r)) :
        (fun ξ : EuclideanSpace ℝ ι => ∏ i ∈ s, ξ (v i)).HasTemperateGrowth := by
      classical
      induction s using Finset.induction_on with
      | empty => simpa only [Finset.prod_empty] using
          (Function.HasTemperateGrowth.const (1 : ℝ) :
            (fun _ : EuclideanSpace ℝ ι => (1 : ℝ)).HasTemperateGrowth)
      | @insert i s hi ih =>
        simpa only [Finset.prod_insert hi] using! (hcoord (v i)).mul ih
    exact hp Finset.univ
  have he (ξ : EuclideanSpace ℝ ι) : ‖g ξ‖ ^ 2 =
      (∏ i : Fin r, (ξ (v i)) ^ 2) * ‖𝓕 f ξ‖ ^ 2 := by
    rw [SchwartzMap.smulLeftCLM_apply_apply hg, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs, Finset.prod_pow]
  exact ((g.memLp 2).integrable_norm_pow (by decide : 2 ≠ 0)).congr
    (Filter.Eventually.of_forall he)

/-- Plancherel with the precise reciprocal phase after isolating the
coordinate monomial moment. -/
theorem integral_fourier_coordinate_monomial {ι : Type*} [Fintype ι]
    (f : 𝓢(EuclideanSpace ℝ ι, H)) {r : ℕ} (v : Fin r → ι) :
    (∫ ξ : EuclideanSpace ℝ ι,
      (∏ i : Fin r, (ξ (v i)) ^ 2) * ‖𝓕 f ξ‖ ^ 2) =
      ((2 * Real.pi) ^ (2 * r))⁻¹ *
        ∫ t : EuclideanSpace ℝ ι,
          ‖iteratedFDeriv ℝ r (fun x => f x) t
            (fun i => EuclideanSpace.basisFun ι ℝ (v i))‖ ^ 2 := by
  have h := integral_fourier_coordinate_word_sq f v
  simp_rw [mul_assoc] at h
  rw [integral_const_mul] at h
  rw [← h, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (by positivity)), one_mul]

/-- A binomial expansion organized by derivative order and coordinate word. -/
theorem sobolev_weight_expansion_by_order {ι : Type*} [Fintype ι]
    (s : ℕ) (ξ : EuclideanSpace ℝ ι) :
    (1 + ‖ξ‖ ^ 2) ^ s =
      ∑ r ∈ Finset.range (s + 1), (s.choose r : ℝ) *
        ∑ v : Fin r → ι, ∏ i : Fin r, (ξ (v i)) ^ 2 := by
  rw [add_comm, add_pow]
  apply Finset.sum_congr rfl
  intro r hr
  rw [one_pow, mul_one, mul_comm]
  congr 1
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [Real.norm_eq_abs, sq_abs]
  exact Fintype.sum_pow (fun j => (ξ j) ^ 2) r

/-- The weighted Fourier energy is exactly a finite sum of genuine
Hilbert-valued derivative energies, with all normalization factors retained. -/
theorem weighted_fourier_integral_eq {ι : Type*} [Fintype ι]
    (f : 𝓢(EuclideanSpace ℝ ι, H)) (s : ℕ) :
    (∫ ξ : EuclideanSpace ℝ ι, (1 + ‖ξ‖ ^ 2) ^ s * ‖𝓕 f ξ‖ ^ 2) =
      ∑ r ∈ Finset.range (s + 1),
        (s.choose r : ℝ) * ((2 * Real.pi) ^ (2 * r))⁻¹ *
          ∑ v : Fin r → ι, ∫ t : EuclideanSpace ℝ ι,
            ‖iteratedFDeriv ℝ r (fun x => f x) t
              (fun i => EuclideanSpace.basisFun ι ℝ (v i))‖ ^ 2 := by
  have hexp (ξ : EuclideanSpace ℝ ι) :
      (1 + ‖ξ‖ ^ 2) ^ s * ‖𝓕 f ξ‖ ^ 2 =
        ∑ r ∈ Finset.range (s + 1), (s.choose r : ℝ) *
          ∑ v : Fin r → ι, (∏ i : Fin r, (ξ (v i)) ^ 2) * ‖𝓕 f ξ‖ ^ 2 := by
    rw [sobolev_weight_expansion_by_order, Finset.sum_mul]
    simp only [mul_assoc, Finset.sum_mul]
  simp_rw [hexp]
  rw [integral_finsetSum _ (fun r _ =>
    (integrable_finsetSum _ (fun v _ => integrable_fourier_coordinate_monomial f v)).const_mul _)]
  apply Finset.sum_congr rfl
  intro r hr
  rw [integral_const_mul, integral_finsetSum _ (fun v _ =>
    integrable_fourier_coordinate_monomial f v)]
  simp_rw [integral_fourier_coordinate_monomial]
  rw [← Finset.mul_sum, mul_assoc]

/-- The global Hilbert-valued Sobolev inequality for an actual smooth compact
function. Its weights involve only s and the time-variable space, uniformly
over all complete complex Hilbert targets. -/
theorem norm_sq_le_sobolev_derivatives_of_compact {ι : Type*} [Fintype ι]
    {f : EuclideanSpace ℝ ι → H} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (s : ℕ)
    (hs : (Module.finrank ℝ (EuclideanSpace ℝ ι) : ℝ) < 2 * (s : ℝ))
    (t : EuclideanSpace ℝ ι) :
    ‖f t‖ ^ 2 ≤
      (∫ ξ : EuclideanSpace ℝ ι, (1 + ‖ξ‖ ^ 2) ^ (-(s : ℝ))) *
        ∑ r ∈ Finset.range (s + 1),
          (s.choose r : ℝ) * ((2 * Real.pi) ^ (2 * r))⁻¹ *
            ∑ v : Fin r → ι, ∫ y : EuclideanSpace ℝ ι,
              ‖iteratedFDeriv ℝ r f y
                (fun i => EuclideanSpace.basisFun ι ℝ (v i))‖ ^ 2 := by
  have he := weighted_fourier_integral_eq (hc.toSchwartzMap hf) s
  exact (norm_sq_le_sobolev_fourier_of_compact hf hc s hs t).trans_eq
    (congrArg (fun z : ℝ =>
      (∫ ξ : EuclideanSpace ℝ ι, (1 + ‖ξ‖ ^ 2) ^ (-(s : ℝ))) * z) he)

end NlsGge.InfiniteVolume.Hierarchy.TimeBoxSupport
