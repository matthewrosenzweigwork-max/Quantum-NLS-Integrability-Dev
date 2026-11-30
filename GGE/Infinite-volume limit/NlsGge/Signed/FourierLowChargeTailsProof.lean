import NlsGge.Signed.FourierPartitionBoundPlane
import NlsGge.Signed.FourierLowChargeTailsAux
import NlsGge.Signed.FourierLowChargeTailsGauss

/-! FP-15: reserve the full charges Q₀+Q₄. The final assembly below is conditional
on the complete independently approved FP-13 statement, which remains open. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace NlsGge.Signed.Periodic
open NlsGge.Signed NlsGge.Hierarchy.Positive CP7PhysicalPeriodProbe

def modeFP (N : ℕ) (i : Fin (2 * N + 1)) : ℤ := (i.val : ℤ) - (N : ℤ)

def planeFieldFP (L : ℝ) (N : ℕ) (z : Fin (2 * N + 1) → ℂ) (x : ℝ) : ℂ :=
  (Real.sqrt L : ℂ)⁻¹ * ∑ i : Fin (2 * N + 1),
    z i * Complex.exp (((physicalFrequency L (modeFP N i) * x : ℝ) : ℂ) * Complex.I)

/-- Full charge energy of the Fourier synthesis of the modes `|n| ≤ N` of a coefficient sequence. -/
def planeEnergy (σ : ℕ → ℝ) (L : ℝ) (N : ℕ) (c : ℤ → ℂ) : ℝ :=
  ∑' j : ℕ, σ j * periodCharge j L (planeFieldFP L N (fun i => c (modeFP N i)))

/-- `f_{S;S,L,N}(u) = exp[-E(P_N u) + ∑_{|n|≤N} a_n |û_n|²]`, `a_n = S(2πn/L)`. -/
def liftedLikelihood (σ : ℕ → ℝ) (L : ℝ) (N : ℕ) (c : ℤ → ℂ) : ℝ :=
  Real.exp (-planeEnergy σ L N c +
    ∑ i : Fin (2 * N + 1), evenSeries σ (physicalFrequency L (modeFP N i)) * ‖c (modeFP N i)‖ ^ 2)

/-- `‖P_N u‖²_{H²}` in orthonormal physical Fourier coefficients: `∑_{|n|≤N} (1+ξ_n²)² |û_n|²`. -/
def sobolevTwoSq (L : ℝ) (N : ℕ) (c : ℤ → ℂ) : ℝ :=
  ∑ i : Fin (2 * N + 1), physicalSobolevWeight L 2 (modeFP N i) * ‖c (modeFP N i)‖ ^ 2


theorem planeFieldFP_eq (L : ℝ) (N : ℕ) (z : Plane N) :
    planeFieldFP L N z = planeField L N z := rfl

/-- Coefficients of the literal polynomial subtraction S - δ(1+r⁴). -/
def lowChargeReserve (σ : ℕ → ℝ) (δ : ℝ) (j : ℕ) : ℝ :=
  σ j - (if j = 0 then δ else 0) - (if j = 2 then δ else 0)

/-- The finite reserve is subtracted from the genuine convergent series. -/
theorem tsum_lowChargeReserve (σ q : ℕ → ℝ) (δ : ℝ)
    (hs : Summable (fun j => σ j * q j)) :
    Summable (fun j => lowChargeReserve σ δ j * q j) ∧
      (∑' j, lowChargeReserve σ δ j * q j) = (∑' j, σ j * q j) - δ * (q 0 + q 2) := by
  have hfin (k : ℕ) : Summable (fun j : ℕ => if j = k then δ * q k else 0) :=
    summable_of_ne_finset_zero (s := {k}) fun j hj => by
      have : j ≠ k := by simpa using hj
      simp [this]
  have he (j : ℕ) : lowChargeReserve σ δ j * q j =
      σ j * q j - (if j = 0 then δ * q 0 else 0) - (if j = 2 then δ * q 2 else 0) := by
    unfold lowChargeReserve
    split_ifs <;> simp_all <;> ring
  simp_rw [he]
  refine ⟨(hs.sub (hfin 0)).sub (hfin 2), ?_⟩
  rw [((hs.sub (hfin 0)).tsum_sub (hfin 2)), hs.tsum_sub (hfin 0)]
  simp only [tsum_ite_eq]
  ring

/-- Small positive δ preserves the SAME convex reference class and keeps the
relative polynomial loss below one quarter. -/
theorem exists_lowChargeReserve {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    {σ : ℕ → ℝ} (hσ : IsConvexReference p b σ) :
    ∃ δ : ℝ, 0 < δ ∧ IsConvexReference p b (lowChargeReserve σ δ) ∧
      (∀ r : ℝ, evenSeries (lowChargeReserve σ δ) r = evenSeries σ r - δ * (1 + r ^ 4)) ∧
      (∀ r : ℝ, δ * (1 + r ^ 4) ≤ evenSeries σ r / 4) := by
  obtain ⟨B, η, hW⟩ := hσ
  have hη : 0 < η := hW.2.1
  have hω : 0 < factorialWeight p b 2 := factorialWeight_pos hb 2
  let δ : ℝ := η / 8 * min 1 (factorialWeight p b 2)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hdη : δ ≤ η / 8 := by
    calc δ ≤ η / 8 * 1 := mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
         _ = η / 8 := mul_one _
  have hdω : δ ≤ η / 8 * factorialWeight p b 2 :=
    mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
  have he0 : 0 < δ / factorialWeight p b 2 := div_pos hδ hω
  have heη : δ / factorialWeight p b 2 ≤ η / 8 := (div_le_iff₀ hω).2 hdω
  have hW0 := ref_dec hp hb hW 0 δ hδ (by linarith)
  have hW2 := ref_dec hp hb hW0 2 (δ / factorialWeight p b 2) he0 (by linarith)
  have heq : decreaseCoeff p b (decreaseCoeff p b σ 0 δ) 2 (δ / factorialWeight p b 2) =
      lowChargeReserve σ δ := by
    funext j
    simp only [decreaseCoeff, lowChargeReserve]
    split_ifs <;> simp_all [factorialWeight_zero, hω.ne']
  refine ⟨δ, hδ, ⟨_, _, heq ▸ hW2⟩, ?_, ?_⟩
  · intro r
    have hsum := evenSeries_summable_of_bound (by linarith : 0 < p) hW.2.2.1 r
    have h := (tsum_lowChargeReserve σ (fun j => r ^ (2 * j)) δ hsum).2
    simpa only [evenSeries, mul_zero, pow_zero, mul_one, show 2 * 2 = 4 from rfl] using h
  · intro r
    have h0 := single_term_le_symbol (p := p) (b := b) (by linarith) 0 r
    have h2 := single_term_le_symbol (p := p) (b := b) (by linarith) 2 r
    simp only [factorialWeight_zero, mul_zero, pow_zero, mul_one] at h0
    have h1 : δ ≤ η / 8 * factorialSymbol p b r :=
      le_trans hdη (by nlinarith)
    have h4 : δ * r ^ 4 ≤ η / 8 * factorialSymbol p b r := by
      have h := mul_le_mul_of_nonneg_right hdω (by positivity : 0 ≤ r ^ 4)
      have h' := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ η / 8)
      norm_num at h'
      nlinarith only [h, h']
    have hS := hW.le_evenSeries (by linarith) r
    nlinarith only [h1, h4, hS]

/-- Markov's estimate for an unnormalized nonnegative density. -/
theorem sobolev_tail_of_moment {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f h : X → ℝ) (hf : ∀ x, 0 ≤ f x) (hh : ∀ x, 0 ≤ h x)
    (η C : ℝ) (hη : 0 < η)
    (hm : (∫⁻ x, ENNReal.ofReal (f x * Real.exp (η * h x)) ∂μ) ≤ ENNReal.ofReal C)
    (R : ℝ) (hR : 0 ≤ R) :
    (∫⁻ x, Set.indicator {x | R < Real.sqrt (h x)} (fun x => ENNReal.ofReal (f x)) x ∂μ) ≤
      ENNReal.ofReal (C * Real.exp (-(η * R ^ 2))) := by
  have hpt : ∀ x, Set.indicator {x | R < Real.sqrt (h x)} (fun x => ENNReal.ofReal (f x)) x ≤
      ENNReal.ofReal (Real.exp (-(η * R ^ 2))) * ENNReal.ofReal (f x * Real.exp (η * h x)) := by
    intro x
    by_cases hx : R < Real.sqrt (h x)
    · rw [Set.indicator_of_mem (show x ∈ {x | R < Real.sqrt (h x)} from hx), ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      apply ENNReal.ofReal_le_ofReal
      have hsq : R ^ 2 ≤ h x := by
        have := (Real.sq_sqrt (hh x))
        nlinarith [Real.sqrt_nonneg (h x)]
      have hex : 1 ≤ Real.exp (η * (h x - R ^ 2)) := Real.one_le_exp_iff.2 (by positivity)
      have he : Real.exp (-(η * R ^ 2)) * (f x * Real.exp (η * h x)) =
          f x * Real.exp (η * (h x - R ^ 2)) := by
        rw [mul_left_comm, ← Real.exp_add]
        congr 2; ring
      rw [he]
      exact le_mul_of_one_le_right (hf x) hex
    · rw [Set.indicator_of_notMem (show x ∉ {x | R < Real.sqrt (h x)} from hx)]; exact bot_le
  calc (∫⁻ x, Set.indicator {x | R < Real.sqrt (h x)} (fun x => ENNReal.ofReal (f x)) x ∂μ)
      ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (-(η * R ^ 2))) * ENNReal.ofReal (f x * Real.exp (η * h x)) ∂μ :=
        lintegral_mono hpt
    _ = ENNReal.ofReal (Real.exp (-(η * R ^ 2))) *
        ∫⁻ x, ENNReal.ofReal (f x * Real.exp (η * h x)) ∂μ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (Real.exp (-(η * R ^ 2))) * ENNReal.ofReal C := mul_le_mul le_rfl hm bot_le bot_le
    _ = ENNReal.ofReal (C * Real.exp (-(η * R ^ 2))) := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]

/-- The inverse of D_N is bounded uniformly in N, with no square root in the
proper complex Gaussian product. -/
theorem lowChargeReserve_product_ratio {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    {σ : ℕ → ℝ} (hσ : IsConvexReference p b σ) (L : ℝ) (hL : 0 < L)
    (δ : ℝ) (hδ : 0 < δ)
    (heq : ∀ r, evenSeries (lowChargeReserve σ δ) r = evenSeries σ r - δ * (1 + r ^ 4))
    (hsmall : ∀ r, δ * (1 + r ^ 4) ≤ evenSeries σ r / 4) :
    ∃ A : ℝ, 0 < A ∧ ∀ N : ℕ,
      (∏ i : Fin (2 * N + 1), evenSeries σ (physicalFrequency L (mode N i)) /
        evenSeries (lowChargeReserve σ δ) (physicalFrequency L (mode N i))) ≤ A := by
  have hp0 : 0 < p := by linarith
  have hS : ∀ r, 0 < evenSeries σ r := IsConvexReference.evenSeries_pos hp0 hσ
  obtain ⟨c, hc, hprod⟩ := NlsGge.Signed.FourierTailAux.product_ratio_lower_bound hp0 hb hσ L hL δ hδ
    (fun r => by have := hsmall r; have := hS r; linarith)
  refine ⟨c⁻¹, inv_pos.mpr hc, fun N => ?_⟩
  have hP := hprod (Finset.Icc (-(N : ℤ)) (N : ℤ))
  have he : (∏ i : Fin (2 * N + 1), evenSeries σ (physicalFrequency L (mode N i)) /
      evenSeries (lowChargeReserve σ δ) (physicalFrequency L (mode N i))) =
      (∏ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (1 - δ * (1 + (2 * Real.pi * n / L) ^ 4) / evenSeries σ (2 * Real.pi * n / L)))⁻¹ := by
    rw [prod_mode N (fun n => evenSeries σ (physicalFrequency L n) /
      evenSeries (lowChargeReserve σ δ) (physicalFrequency L n)), ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun n _ => ?_
    rw [heq]
    have hs := hS (physicalFrequency L n)
    change evenSeries σ (physicalFrequency L n) /
      (evenSeries σ (physicalFrequency L n) - δ * (1 + physicalFrequency L n ^ 4)) =
        (1 - δ * (1 + physicalFrequency L n ^ 4) / evenSeries σ (physicalFrequency L n))⁻¹
    rw [one_sub_div hs.ne', inv_div]
  rw [he]
  exact inv_anti₀ hc hP

/-- FP-15 conditional assembly. `hFP13` is the complete approved FP-13 statement,
including both one-coefficient decrease conclusions, and has no other premises.
This theorem is not an unconditional certification of FP-15. -/
theorem low_charge_uniform_tails_of_fp13 (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (σ : ℕ → ℝ)
    (hσ : IsConvexReference p b σ) (L : ℝ) (hL : 0 < L)
    (hFP13 : ∀ (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (σ : ℕ → ℝ)
    (hσ : IsConvexReference p b σ) (L : ℝ) (hL : 0 < L),
    -- (i) `sup_N Z^F_{S;S,L,N} < ∞` (with the finite-energy domain realized for every `N`)
    (∃ C : ℝ, ∀ N : ℕ, ∃ hE : EnergySummable σ L N, rawCanonical σ L N hE < ⊤ ∧
        relativeFourierPartition σ σ L N hE ≤ C) ∧
    -- (ii) the same after decreasing any one reference coefficient by `ε ω_k`, `0 < ε ≤ η/2`: bound for the
    --      decreased reference against its own Gaussian, and against the ORIGINAL reference's Gaussian
    (∀ (k : ℕ) (B η : ℝ), IsConvexReferenceWith p b σ B η → ∀ ε : ℝ, 0 < ε → ε ≤ η / 2 →
      (∃ C : ℝ, ∀ N : ℕ, ∃ hE : EnergySummable (decreaseCoeff p b σ k ε) L N,
        rawCanonical (decreaseCoeff p b σ k ε) L N hE < ⊤ ∧
        relativeFourierPartition (decreaseCoeff p b σ k ε) (decreaseCoeff p b σ k ε) L N hE ≤ C) ∧
      (∃ C : ℝ, ∀ N : ℕ, ∃ hE : EnergySummable (decreaseCoeff p b σ k ε) L N,
        rawCanonical (decreaseCoeff p b σ k ε) L N hE < ⊤ ∧
        relativeFourierPartition (decreaseCoeff p b σ k ε) σ L N hE ≤ C))) :
    -- the full charge series converges on every Fourier plane (so `planeEnergy` is the genuine energy)
    (∀ (N : ℕ) (c : Fin (2 * N + 1) → ℂ),
      Summable fun j : ℕ => σ j * periodCharge j L (planeFieldFP L N c)) ∧
    ∃ (η₀ C : ℝ), 0 < η₀ ∧ 0 ≤ C ∧ ∀ N : ℕ,
      -- uniform exponential Sobolev moment
      (∫⁻ c, ENNReal.ofReal (liftedLikelihood σ L N c * Real.exp (η₀ * sobolevTwoSq L N c))
          ∂(fourierCoordinateLaw (evenSeries σ) L) ≤ ENNReal.ofReal C) ∧
      -- consequently the unnormalized tail beyond `‖P_N u‖_{H²} > R`
      (∀ R : ℝ, 0 ≤ R →
        ∫⁻ c, Set.indicator {c : ℤ → ℂ | R < Real.sqrt (sobolevTwoSq L N c)}
            (fun c => ENNReal.ofReal (liftedLikelihood σ L N c)) c
          ∂(fourierCoordinateLaw (evenSeries σ) L) ≤ ENNReal.ofReal (C * Real.exp (-(η₀ * R ^ 2)))) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨B, η, hW⟩ := hσ
  have hsσ (N : ℕ) : EnergySummable σ L N := energySummable_plane hp hb L hL σ B hW.2.2.1 N
  refine ⟨fun N z => hsσ N z, ?_⟩
  obtain ⟨δ, hδ, hτ, heq, hsmall⟩ := exists_lowChargeReserve hp hb ⟨B, η, hW⟩
  let τ := lowChargeReserve σ δ
  obtain ⟨A, hA, hprod⟩ := lowChargeReserve_product_ratio hp hb ⟨B, η, hW⟩ L hL δ hδ heq hsmall
  obtain ⟨K, hK⟩ := (hFP13 p b hp hb τ hτ L hL).1
  have hS : ∀ r, 0 < evenSeries σ r := IsConvexReference.evenSeries_pos hp0 ⟨B, η, hW⟩
  have hT : ∀ r, 0 < evenSeries τ r := IsConvexReference.evenSeries_pos hp0 hτ
  obtain ⟨D, hD, hsob⟩ := NlsGge.Signed.FourierTailSobolev.sobolev_two_le_charges
  let η₀ := δ / (D + 1)
  have hη₀ : 0 < η₀ := div_pos hδ (by linarith)
  have hηD : η₀ * D ≤ δ := by
    have h1 : η₀ * (D + 1) = δ := div_mul_cancel₀ δ (by linarith : D + 1 ≠ 0)
    nlinarith only [h1, hη₀]
  have hmoment (N : ℕ) :
      (∫⁻ c, ENNReal.ofReal (liftedLikelihood σ L N c * Real.exp (η₀ * sobolevTwoSq L N c))
        ∂(fourierCoordinateLaw (evenSeries σ) L)) ≤ ENNReal.ofReal (A * max K 0) := by
    obtain ⟨hEt, hfin, hbound⟩ := hK N
    let E : Plane N → ℝ := fun z => ∑' j, σ j * periodCharge j L (planeField L N z)
    let Et : Plane N → ℝ := fun z => ∑' j, τ j * periodCharge j L (planeField L N z)
    let W : Plane N → ℝ := fun z => δ * (periodCharge 0 L (planeField L N z) +
      periodCharge 2 L (planeField L N z))
    have hsplit (z : Plane N) : E z = Et z + W z := by
      have ht := (tsum_lowChargeReserve σ (fun j => periodCharge j L (planeField L N z)) δ (hsσ N z)).2
      change Et z = E z - W z at ht
      linarith only [ht]
    have hWm : Measurable W := measurable_const.mul
      ((continuous_planeCharge L hL N 0).measurable.add (continuous_planeCharge L hL N 2).measurable)
    have hi := NlsGge.Signed.FourierTailGauss.lintegral_energy_identity_relative N
      (fun n => evenSeries σ (physicalFrequency L n)) (fun n => hS _)
      (fun i => evenSeries τ (physicalFrequency L (mode N i))) (fun i => hT _)
      E Et W (measurable_planeEnergy σ L hL N) (measurable_planeEnergy τ L hL N) hWm hsplit
    have hdom : (∫⁻ c, ENNReal.ofReal (liftedLikelihood σ L N c * Real.exp (η₀ * sobolevTwoSq L N c))
        ∂(fourierCoordinateLaw (evenSeries σ) L)) ≤
        ∫⁻ c, ENNReal.ofReal (Real.exp (-E (fun i => c (NlsGge.Pilot.modeIndex N i)) +
          ∑ i : Fin (2 * N + 1), evenSeries σ (physicalFrequency L (NlsGge.Pilot.modeIndex N i)) *
            ‖c (NlsGge.Pilot.modeIndex N i)‖ ^ 2) *
          Real.exp (W (fun i => c (NlsGge.Pilot.modeIndex N i))))
        ∂(NlsGge.Measure.countableComplexGaussian (fun n => evenSeries σ (physicalFrequency L n))) := by
      apply lintegral_mono
      intro c
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      apply Real.exp_le_exp.2
      have hc := hsob L hL N (fun i => c (mode N i))
      rw [← planeField_eq_synth] at hc
      have hQ : 0 ≤ periodCharge 0 L (planeField L N (fun i => c (mode N i))) +
          periodCharge 2 L (planeField L N (fun i => c (mode N i))) :=
        add_nonneg (NlsGge.Hierarchy.Positive.periodCharge_nonneg 0 L hL.le _)
          (NlsGge.Hierarchy.Positive.periodCharge_nonneg 2 L hL.le _)
      have hc' := mul_le_mul_of_nonneg_left hc hη₀.le
      have hd' := mul_le_mul_of_nonneg_right hηD hQ
      exact le_trans hc' (by simpa only [W, mul_assoc, CP7PhysicalPeriodProbe.mode, NlsGge.Pilot.modeIndex] using hd')
    let F : ℝ := ∏ i : Fin (2 * N + 1), Real.pi / evenSeries τ (physicalFrequency L (mode N i))
    have hF : 0 < F := Finset.prod_pos fun i _ => div_pos Real.pi_pos (hT _)
    have hrel : rawCanonical τ L N hEt / ENNReal.ofReal F =
        ENNReal.ofReal (relativeFourierPartition τ τ L N hEt) := by
      rw [relativeFourierPartition, ENNReal.ofReal_div_of_pos hF, ENNReal.ofReal_toReal hfin.ne]
    have hrbound : rawCanonical τ L N hEt / ENNReal.ofReal F ≤ ENNReal.ofReal (max K 0) := by
      rw [hrel]
      exact ENNReal.ofReal_le_ofReal (le_trans hbound (le_max_left _ _))
    calc (∫⁻ c, ENNReal.ofReal (liftedLikelihood σ L N c * Real.exp (η₀ * sobolevTwoSq L N c))
          ∂(fourierCoordinateLaw (evenSeries σ) L))
        ≤ _ := hdom
      _ = ENNReal.ofReal (∏ i : Fin (2 * N + 1), evenSeries σ (physicalFrequency L (mode N i)) /
          evenSeries τ (physicalFrequency L (mode N i))) *
          (rawCanonical τ L N hEt / ENNReal.ofReal F) := hi
      _ ≤ ENNReal.ofReal A * ENNReal.ofReal (max K 0) :=
        mul_le_mul (ENNReal.ofReal_le_ofReal (hprod N)) hrbound bot_le bot_le
      _ = ENNReal.ofReal (A * max K 0) := (ENNReal.ofReal_mul hA.le).symm
  refine ⟨η₀, A * max K 0, hη₀, mul_nonneg hA.le (le_max_right _ _), fun N => ⟨hmoment N, ?_⟩⟩
  intro R hR
  apply sobolev_tail_of_moment (fourierCoordinateLaw (evenSeries σ) L)
    (liftedLikelihood σ L N) (sobolevTwoSq L N) _ _ η₀ (A * max K 0) hη₀ (hmoment N) R hR
  · intro c; exact (Real.exp_pos _).le
  · intro c
    unfold sobolevTwoSq physicalSobolevWeight
    exact Finset.sum_nonneg fun i _ => by positivity

end NlsGge.Signed.Periodic
