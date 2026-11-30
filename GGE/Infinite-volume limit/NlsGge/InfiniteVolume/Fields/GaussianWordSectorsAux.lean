import NlsGge.Signed.PeriodicGaussian
import NlsGge.Hierarchy.Positive.Densities
import NlsGge.Hierarchy.ComplexGaussianWick38
import NlsGge.Measure.CountableGaussian

/-!
# Integrability and polynomiality of the expected scaled charge (DEF-GAUSSIAN-WORD-SECTORS)

For the finite Gaussian field `U_{L,N} = fourierPartial L N z` (coordinates `z` of the
countable proper-complex Gaussian law), the expected scaled charge
`ε ↦ L⁻¹ ∫ Q_{2n,L}(ε U_{L,N}) dμ(z)` is, for every real `ε`, integrable in `z` and equal to a
polynomial in `ε`.  The proof uses IN-POSITIVE-DENSITIES (1): `ρ_{2n}` is a real polynomial in the
real/imaginary parts of the derivatives `u^{(k)}`, `k ≤ n`.  Only the finitely many modes
`|m| ≤ N` enter, and the Gaussian moments of each coordinate are finite.

The definitions `expectedScaledCharge`, `wordSectorCoefficient` live in the DEF packet; the
statements here are written for the explicit expressions, so they apply verbatim to them.
-/

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal ContDiff

noncomputable section

namespace NlsGge.Signed.Periodic

/-- Moments of one coordinate of the countable proper-complex Gaussian law (all orders finite). -/
theorem integrable_countableGaussian_norm_pow (q : ℤ → ℝ) (m : ℤ) (e : ℕ) :
    Integrable (fun z : ℤ → ℂ => ‖z m‖ ^ e) (NlsGge.Measure.countableComplexGaussian q) := by
  have h := (measurePreserving_eval_infinitePi
    (fun k : ℤ => NlsGge.Measure.complexGaussian (q k)) m).integrable_comp_of_integrable
      (NlsGge.HierarchyRiccati.Core.integrable_complexGaussian_norm_pow (q m) e)
  simpa only [NlsGge.Measure.countableComplexGaussian, Function.comp_def, Function.eval] using h

/-- Explicit `k`-th derivative of the finite Fourier partial sum at `x`. -/
def wordJet (L : ℝ) (N k : ℕ) (z : ℤ → ℂ) (x : ℝ) : ℂ :=
  ∑ m ∈ NlsGge.Pilot.symmetricModes N,
    z m * ((Real.sqrt L : ℂ)⁻¹ *
      ((Complex.I * (NlsGge.InfiniteVolume.freq L m : ℂ)) ^ k *
        Complex.exp (Complex.I * (NlsGge.InfiniteVolume.freq L m : ℂ) * (x : ℂ))))

theorem fourierPartial_fun_sum (L : ℝ) (N : ℕ) (z : ℤ → ℂ) :
    fourierPartial L N z = fun y => ∑ m ∈ NlsGge.Pilot.symmetricModes N,
      NlsGge.InfiniteVolume.fourierTerm L (z m) m y :=
  funext fun y => congrFun (fourierPartial_eq_sum_fourierTerm N z) y

theorem contDiff_fourierPartial (L : ℝ) (N : ℕ) (z : ℤ → ℂ) :
    ContDiff ℝ ∞ (fourierPartial L N z) := by
  rw [fourierPartial_fun_sum]
  exact ContDiff.sum fun m _ => NlsGge.InfiniteVolume.fourierTerm_contDiff L (z m) m

theorem iteratedDeriv_fourierPartial_eq_jet (L : ℝ) (N k : ℕ) (z : ℤ → ℂ) (x : ℝ) :
    iteratedDeriv k (fourierPartial L N z) x = wordJet L N k z x := by
  rw [fourierPartial_fun_sum, iteratedDeriv_fun_sum]
  · unfold wordJet
    apply Finset.sum_congr rfl
    intro m _
    rw [derivative_fourierTerm_formula, mul_assoc]
  · intro m _
    exact ((NlsGge.InfiniteVolume.fourierTerm_contDiff L (z m) m).of_le
      (by exact_mod_cast le_top)).contDiffAt

theorem continuous_wordJet_zx (L : ℝ) (N k : ℕ) :
    Continuous (fun p : (ℤ → ℂ) × ℝ => wordJet L N k p.1 p.2) := by
  unfold wordJet
  fun_prop

theorem norm_wordJet_le (L : ℝ) (N k : ℕ) (z : ℤ → ℂ) (x : ℝ) :
    ‖wordJet L N k z x‖ ≤ (∑ m ∈ NlsGge.Pilot.symmetricModes N,
        ‖(Real.sqrt L : ℂ)⁻¹‖ * |NlsGge.InfiniteVolume.freq L m| ^ k) *
      ∑ m ∈ NlsGge.Pilot.symmetricModes N, ‖z m‖ := by
  unfold wordJet
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro m hm
  have hterm : ‖(Real.sqrt L : ℂ)⁻¹‖ * |NlsGge.InfiniteVolume.freq L m| ^ k ≤
      ∑ j ∈ NlsGge.Pilot.symmetricModes N,
        ‖(Real.sqrt L : ℂ)⁻¹‖ * |NlsGge.InfiniteVolume.freq L j| ^ k :=
    Finset.single_le_sum (f := fun j => ‖(Real.sqrt L : ℂ)⁻¹‖ *
      |NlsGge.InfiniteVolume.freq L j| ^ k) (fun _ _ => by positivity) hm
  have h1 : ‖(Complex.I * (NlsGge.InfiniteVolume.freq L m : ℂ)) ^ k‖ =
      |NlsGge.InfiniteVolume.freq L m| ^ k := by
    rw [norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have h2 : ‖Complex.exp (Complex.I * (NlsGge.InfiniteVolume.freq L m : ℂ) * (x : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  rw [norm_mul, norm_mul, norm_mul, h1, h2, mul_one]
  exact (mul_le_mul_of_nonneg_left hterm (norm_nonneg (z m))).trans_eq (mul_comm _ _)

/-- Real or imaginary part, selected by a Boolean label (`true` = imaginary). -/
def wordJetPart (b : Bool) (c : ℂ) : ℝ := if b then c.im else c.re

theorem continuous_wordJetPart (b : Bool) : Continuous (wordJetPart b) := by
  cases b
  · have h : wordJetPart false = Complex.re := by funext c; simp [wordJetPart]
    rw [h]; exact Complex.continuous_re
  · have h : wordJetPart true = Complex.im := by funext c; simp [wordJetPart]
    rw [h]; exact Complex.continuous_im

theorem abs_wordJetPart_le (b : Bool) (c : ℂ) : |wordJetPart b c| ≤ ‖c‖ := by
  cases b
  · simpa [wordJetPart] using Complex.abs_re_le_norm c
  · simpa [wordJetPart] using Complex.abs_im_le_norm c

/-- Component of the jet vector labelled by `v = (k, b)`, `k ≤ n`. -/
def wordComponent {n : ℕ} (L : ℝ) (N : ℕ) (v : Fin (n + 1) × Bool) (z : ℤ → ℂ) (x : ℝ) : ℝ :=
  wordJetPart v.2 (wordJet L N (v.1 : ℕ) z x)

/-- Monomial of the jet components with exponent `d`. -/
def wordMonomial {n : ℕ} (L : ℝ) (N : ℕ) (d : Fin (n + 1) × Bool →₀ ℕ) (z : ℤ → ℂ) (x : ℝ) : ℝ :=
  ∏ v ∈ d.support, wordComponent L N v z x ^ d v

/-- Uniform constant: `K = ∑_{k ≤ n} ∑_m ‖(√L)⁻¹‖ |ξ_m|^k`. -/
def wordJetBound (L : ℝ) (N n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), ∑ m ∈ NlsGge.Pilot.symmetricModes N,
    ‖(Real.sqrt L : ℂ)⁻¹‖ * |NlsGge.InfiniteVolume.freq L m| ^ k

theorem wordJetBound_nonneg (L : ℝ) (N n : ℕ) : 0 ≤ wordJetBound L N n :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity

theorem norm_wordComponent_le {n : ℕ} (L : ℝ) (N : ℕ) (v : Fin (n + 1) × Bool) (z : ℤ → ℂ)
    (x : ℝ) :
    |wordComponent L N v z x| ≤
      wordJetBound L N n * ∑ m ∈ NlsGge.Pilot.symmetricModes N, ‖z m‖ := by
  have hk : (v.1 : ℕ) ∈ Finset.range (n + 1) := by
    simp only [Finset.mem_range]
    exact Nat.lt_succ_of_le (Nat.le_of_lt_succ v.1.isLt)
  have hKc : (∑ m ∈ NlsGge.Pilot.symmetricModes N,
        ‖(Real.sqrt L : ℂ)⁻¹‖ * |NlsGge.InfiniteVolume.freq L m| ^ (v.1 : ℕ)) ≤
      wordJetBound L N n :=
    Finset.single_le_sum (f := fun k => ∑ m ∈ NlsGge.Pilot.symmetricModes N,
      ‖(Real.sqrt L : ℂ)⁻¹‖ * |NlsGge.InfiniteVolume.freq L m| ^ k)
      (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) hk
  have hW : 0 ≤ ∑ m ∈ NlsGge.Pilot.symmetricModes N, ‖z m‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  unfold wordComponent
  exact (abs_wordJetPart_le _ _).trans
    ((norm_wordJet_le L N _ z x).trans (mul_le_mul_of_nonneg_right hKc hW))

theorem continuous_wordMonomial_zx {n : ℕ} (L : ℝ) (N : ℕ) (d : Fin (n + 1) × Bool →₀ ℕ) :
    Continuous (fun p : (ℤ → ℂ) × ℝ => wordMonomial L N d p.1 p.2) := by
  unfold wordMonomial wordComponent
  refine continuous_finsetProd _ fun v _ => ?_
  exact ((continuous_wordJetPart v.2).comp (continuous_wordJet_zx L N (v.1 : ℕ))).pow _

theorem continuous_wordJet_x (L : ℝ) (N k : ℕ) (z : ℤ → ℂ) :
    Continuous (fun x : ℝ => wordJet L N k z x) := by
  unfold wordJet
  fun_prop

theorem continuous_wordMonomial_x {n : ℕ} (L : ℝ) (N : ℕ) (d : Fin (n + 1) × Bool →₀ ℕ)
    (z : ℤ → ℂ) : Continuous (fun x : ℝ => wordMonomial L N d z x) := by
  unfold wordMonomial wordComponent
  refine continuous_finsetProd _ fun v _ => ?_
  exact ((continuous_wordJetPart v.2).comp (continuous_wordJet_x L N (v.1 : ℕ) z)).pow _

theorem abs_wordMonomial_le {n : ℕ} (L : ℝ) (N : ℕ) (d : Fin (n + 1) × Bool →₀ ℕ)
    (z : ℤ → ℂ) (x : ℝ) :
    |wordMonomial L N d z x| ≤
      (wordJetBound L N n * ∑ m ∈ NlsGge.Pilot.symmetricModes N, ‖z m‖) ^ (∑ v ∈ d.support, d v) := by
  unfold wordMonomial
  rw [← Finset.prod_pow_eq_pow_sum, Finset.abs_prod]
  refine Finset.prod_le_prod₀ (fun v _ => abs_nonneg _) (fun v _ => ?_)
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (norm_wordComponent_le L N v z x) _

/-- Power of a finite sum of nonnegative terms (for `e ≥ 1`). -/
theorem sum_pow_le_card_pow_mul_sum_pow {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) (e : ℕ) (he : 0 < e) :
    (∑ i ∈ s, f i) ^ e ≤ (s.card : ℝ) ^ (e - 1) * ∑ i ∈ s, f i ^ e := by
  obtain ⟨j, rfl⟩ : ∃ j, e = j + 1 := ⟨e - 1, by omega⟩
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · have h := pow_sum_div_card_le_sum_pow (s := s) (f := f) (fun i _ => hf i) j
    have hc : (0 : ℝ) < (s.card : ℝ) ^ j := by
      apply pow_pos
      exact_mod_cast Finset.card_pos.2 hs
    rw [div_le_iff₀ hc] at h
    rw [Nat.add_sub_cancel, mul_comm]
    exact h

/-- Integrability of `z ↦ (∑_{m ∈ M} ‖z m‖)^e` under any countable Gaussian law. -/
theorem integrable_sum_norm_pow (q : ℤ → ℝ) (N e : ℕ) :
    Integrable (fun z : ℤ → ℂ => (∑ m ∈ NlsGge.Pilot.symmetricModes N, ‖z m‖) ^ e)
      (NlsGge.Measure.countableComplexGaussian q) := by
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simpa using (integrable_const (1 : ℝ) : Integrable (fun _ : ℤ → ℂ => (1 : ℝ))
      (NlsGge.Measure.countableComplexGaussian q))
  · have hint : Integrable (fun z : ℤ → ℂ =>
        ((NlsGge.Pilot.symmetricModes N).card : ℝ) ^ (e - 1) *
          ∑ m ∈ NlsGge.Pilot.symmetricModes N, ‖z m‖ ^ e)
        (NlsGge.Measure.countableComplexGaussian q) :=
      (integrable_finsetSum _ fun m _ => integrable_countableGaussian_norm_pow q m e).const_mul _
    refine hint.mono' ?_ (Filter.Eventually.of_forall fun z => ?_)
    · exact (by fun_prop : Continuous fun z : ℤ → ℂ =>
        (∑ m ∈ NlsGge.Pilot.symmetricModes N, ‖z m‖) ^ e).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (by positivity)]
      exact sum_pow_le_card_pow_mul_sum_pow _ _ (fun m => norm_nonneg _) e he

/-- Each monomial's `x`-integral over `[0, L]` is Gaussian integrable in `z`. -/
theorem integrable_wordMonomial_integral {n : ℕ} (q : ℤ → ℝ) (L : ℝ) (N : ℕ)
    (d : Fin (n + 1) × Bool →₀ ℕ) :
    Integrable (fun z : ℤ → ℂ => ∫ x in (0 : ℝ)..L, wordMonomial L N d z x)
      (NlsGge.Measure.countableComplexGaussian q) := by
  set K := wordJetBound L N n
  set W : (ℤ → ℂ) → ℝ := fun z => ∑ m ∈ NlsGge.Pilot.symmetricModes N, ‖z m‖ with hWdef
  have hcont : Continuous (fun z : ℤ → ℂ => ∫ x in (0 : ℝ)..L, wordMonomial L N d z x) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun z x => wordMonomial L N d z x) (continuous_wordMonomial_zx L N d) 0 L
  have hbound : ∀ z : ℤ → ℂ, ‖∫ x in (0 : ℝ)..L, wordMonomial L N d z x‖ ≤
      (K * W z) ^ (∑ v ∈ d.support, d v) * |L - 0| := by
    intro z
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x _ => ?_
    rw [Real.norm_eq_abs]
    exact abs_wordMonomial_le L N d z x
  have hWe : Integrable (fun z : ℤ → ℂ => (K * W z) ^ (∑ v ∈ d.support, d v) * |L - 0|)
      (NlsGge.Measure.countableComplexGaussian q) := by
    have : (fun z : ℤ → ℂ => (K * W z) ^ (∑ v ∈ d.support, d v) * |L - 0|) =
        fun z => (K ^ (∑ v ∈ d.support, d v) * |L - 0|) * W z ^ (∑ v ∈ d.support, d v) := by
      funext z
      rw [mul_pow]
      ring
    rw [this]
    exact (integrable_sum_norm_pow q N _).const_mul _
  exact hWe.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun z => hbound z)

set_option maxHeartbeats 1000000 in
/-- The expected-charge integrand, with the polynomial expansion of IN-POSITIVE-DENSITIES (1). -/
theorem periodCharge_fourierPartial_eq {n : ℕ} (L : ℝ) (N : ℕ)
    (R : MvPolynomial (Fin (n + 1) × Bool) ℝ)
    (hR : ∀ (u : ℝ → ℂ), ContDiff ℝ ∞ u → ∀ x : ℝ,
      NlsGge.Hierarchy.Positive.density n u x = MvPolynomial.eval
        (fun v : Fin (n + 1) × Bool =>
          if v.2 then (iteratedDeriv v.1 u x).im else (iteratedDeriv v.1 u x).re) R)
    (z : ℤ → ℂ) (ε : ℝ) :
    NlsGge.Hierarchy.Positive.periodCharge n L (fun x => (ε : ℂ) * fourierPartial L N z x)
      = ∑ d ∈ R.support, (R.coeff d * ε ^ (∑ v ∈ d.support, d v)) *
          ∫ x in (0 : ℝ)..L, wordMonomial L N d z x := by
  have hsmooth : ContDiff ℝ ∞ (fun x => (ε : ℂ) * fourierPartial L N z x) :=
    contDiff_const.mul (contDiff_fourierPartial L N z)
  have hdens : ∀ x : ℝ, NlsGge.Hierarchy.Positive.density n
      (fun y => (ε : ℂ) * fourierPartial L N z y) x =
        ∑ d ∈ R.support, (R.coeff d * ε ^ (∑ v ∈ d.support, d v)) * wordMonomial L N d z x := by
    intro x
    rw [hR _ hsmooth x, MvPolynomial.eval_eq]
    apply Finset.sum_congr rfl
    intro d _
    have hI : ∀ v : Fin (n + 1) × Bool,
        (if v.2 then (iteratedDeriv v.1 (fun y => (ε : ℂ) * fourierPartial L N z y) x).im
          else (iteratedDeriv v.1 (fun y => (ε : ℂ) * fourierPartial L N z y) x).re) =
          ε * wordComponent L N v z x := by
      intro v
      have hd : iteratedDeriv v.1 (fun y => (ε : ℂ) * fourierPartial L N z y) x =
          (ε : ℂ) * wordJet L N (v.1 : ℕ) z x := by
        rw [iteratedDeriv_const_mul _ ((contDiff_fourierPartial L N z).of_le
            (by exact_mod_cast le_top)).contDiffAt,
          iteratedDeriv_fourierPartial_eq_jet]
      rw [hd]
      unfold wordComponent wordJetPart
      cases v.2 <;> simp
    simp only [hI]
    have hprod : ∏ v ∈ d.support, (ε * wordComponent L N v z x) ^ d v =
        ε ^ (∑ v ∈ d.support, d v) * wordMonomial L N d z x := by
      unfold wordMonomial
      simp only [mul_pow, Finset.prod_mul_distrib]
      rw [Finset.prod_pow_eq_pow_sum]
    rw [hprod]
    ring
  unfold NlsGge.Hierarchy.Positive.periodCharge
  have hfun : (fun x => NlsGge.Hierarchy.Positive.density n
      (fun y => (ε : ℂ) * fourierPartial L N z y) x) =
      fun x => ∑ d ∈ R.support, (R.coeff d * ε ^ (∑ v ∈ d.support, d v)) * wordMonomial L N d z x :=
    funext hdens
  rw [hfun, intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro d _
    rw [intervalIntegral.integral_const_mul]
  · intro d _
    exact ((continuous_wordMonomial_x L N d z).const_mul _).intervalIntegrable _ _

/-- For every real `ε`, the charge `z ↦ Q_{2n,L}(ε U_{L,N}(z))` is integrable (countable Gaussian law). -/
theorem integrable_periodCharge_fourierPartial {n : ℕ} (q : ℤ → ℝ) (L : ℝ) (N : ℕ)
    (R : MvPolynomial (Fin (n + 1) × Bool) ℝ)
    (hR : ∀ (u : ℝ → ℂ), ContDiff ℝ ∞ u → ∀ x : ℝ,
      NlsGge.Hierarchy.Positive.density n u x = MvPolynomial.eval
        (fun v : Fin (n + 1) × Bool =>
          if v.2 then (iteratedDeriv v.1 u x).im else (iteratedDeriv v.1 u x).re) R)
    (ε : ℝ) :
    Integrable (fun z : ℤ → ℂ =>
      NlsGge.Hierarchy.Positive.periodCharge n L (fun x => (ε : ℂ) * fourierPartial L N z x))
      (NlsGge.Measure.countableComplexGaussian q) := by
  have hfun : (fun z : ℤ → ℂ => NlsGge.Hierarchy.Positive.periodCharge n L
      (fun x => (ε : ℂ) * fourierPartial L N z x)) =
      fun z => ∑ d ∈ R.support, (R.coeff d * ε ^ (∑ v ∈ d.support, d v)) *
        ∫ x in (0 : ℝ)..L, wordMonomial L N d z x :=
    funext fun z => periodCharge_fourierPartial_eq L N R hR z ε
  rw [hfun]
  exact integrable_finsetSum _ fun d _ =>
    (integrable_wordMonomial_integral q L N d).const_mul _

/-- Polynomiality: for each real `ε`, `L⁻¹ ∫ Q_{2n,L}(ε U_{L,N}) dμ` equals the value at `ε`
of an explicit real polynomial (independent of `ε`). -/
theorem expectedScaledCharge_eq_polynomial {n : ℕ} (q : ℤ → ℝ) (L : ℝ) (N : ℕ)
    (R : MvPolynomial (Fin (n + 1) × Bool) ℝ)
    (hR : ∀ (u : ℝ → ℂ), ContDiff ℝ ∞ u → ∀ x : ℝ,
      NlsGge.Hierarchy.Positive.density n u x = MvPolynomial.eval
        (fun v : Fin (n + 1) × Bool =>
          if v.2 then (iteratedDeriv v.1 u x).im else (iteratedDeriv v.1 u x).re) R) :
    ∃ P : Polynomial ℝ, ∀ ε : ℝ,
      L⁻¹ * ∫ z : ℤ → ℂ, NlsGge.Hierarchy.Positive.periodCharge n L
          (fun x => (ε : ℂ) * fourierPartial L N z x) ∂(NlsGge.Measure.countableComplexGaussian q)
        = P.eval ε := by
  refine ⟨∑ d ∈ R.support, Polynomial.C (L⁻¹ * (R.coeff d *
      ∫ z : ℤ → ℂ, (∫ x in (0 : ℝ)..L, wordMonomial L N d z x)
        ∂(NlsGge.Measure.countableComplexGaussian q))) *
      Polynomial.X ^ (∑ v ∈ d.support, d v), ?_⟩
  intro ε
  have hfun : (fun z : ℤ → ℂ => NlsGge.Hierarchy.Positive.periodCharge n L
      (fun x => (ε : ℂ) * fourierPartial L N z x)) =
      fun z => ∑ d ∈ R.support, (R.coeff d * ε ^ (∑ v ∈ d.support, d v)) *
        ∫ x in (0 : ℝ)..L, wordMonomial L N d z x :=
    funext fun z => periodCharge_fourierPartial_eq L N R hR z ε
  rw [hfun, MeasureTheory.integral_finsetSum]
  · simp only [MeasureTheory.integral_const_mul]
    rw [Polynomial.eval_finsetSum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    ring
  · intro d _
    exact (integrable_wordMonomial_integral q L N d).const_mul _

end NlsGge.Signed.Periodic
