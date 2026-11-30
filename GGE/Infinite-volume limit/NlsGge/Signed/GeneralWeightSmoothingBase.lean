import NlsGge.Birkhoff.W04WeightedSmoothing38b

/-! # General-weight orbit smoothing, part 1 (M2 of IN-WEIGHTED-BIRKHOFF)

Mechanical generalization of `W04WeightedSmoothing38` / `38b` from `c : BoundedCoefficients` to
`R : RateData` (positive even rate with superpolynomial growth and admissible orbit weights).

before the numeric suffix, e.g. `seqE38 ↦ seqEG38`, `ECarrier38 ↦ ECarrierG38`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

namespace NlsGge.Birkhoff

open NlsGge.Pilot NlsGge.Sobolev38 NlsGge.Composition MeasureTheory AddCircle
open scoped Real

/-- Rate data: a positive even rate `a_n` (for the convex reference `a_n = S(2πn)`) with
(i) superpolynomial growth (so `E_s ⊆ h^r` for all `r`) and (ii) admissibility of every orbit weight
`√a_n ⟨n⟩^{-s-1}` for the composition theorem. -/
structure RateData where
  a : ℤ → ℝ
  pos : ∀ n, 0 < a n
  even : ∀ n, a (-n) = a n
  growth : ∀ r s : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℤ,
    Real.rpow (japaneseBracket n) (2 * r) ≤ C * (a n * Real.rpow (japaneseBracket n) (-2 * s))
  adm : ∀ s : ℝ, AdmissibleWeight
    (fun n => Real.sqrt (a n) * Real.rpow (japaneseBracket n) (-s - 1))

/-- `a_n ⟨n⟩^{-2s}`, the weight of `E_s`. -/
def rateWeight (R : RateData) (s : ℝ) (n : ℤ) : ℝ := R.a n * Real.rpow (japaneseBracket n) (-2 * s)

theorem rateWeight_pos (R : RateData) (s : ℝ) (n : ℤ) : 0 < rateWeight R s n :=
  mul_pos (R.pos n) (Real.rpow_pos_of_pos (japaneseBracket_pos n) _)

instance rateWeightPositive (R : RateData) (s : ℝ) : Fact (∀ n : ℤ, 0 < rateWeight R s n) :=
  ⟨rateWeight_pos R s⟩

abbrev RateWeightedHilbert (R : RateData) (s : ℝ) : Type := WeightedRealHilbert (rateWeight R s)

/-! ## the spaces `E_s` -/

section Spaces

/-- `E_s` (v2 `D:eq:Es`) as a set of complex sequences: `∑ a_n ⟨n⟩^{-2s} |x_n|² < ∞`, written as
membership in the weighted submodule for the actual weight `rateWeight R s n = a_n ⟨n⟩^{-2s}`. -/
def seqEG38 (R : RateData) (s : ℝ) : Set (ℤ → ℂ) :=
  {x | x ∈ weightedSubmodule (rateWeight R s)}

/-- The coherent real Hilbert carrier of `E_s`: the same type as `RateWeightedHilbert R s`
(by `rfl`), with only the normed-group and the accepted real inner-product instances (the same
device as `SobolevCarrier38`). -/
def ECarrierG38 (R : RateData) (s : ℝ) : Type := RateWeightedHilbert R s

instance eCarrierNormedAddCommGroupG38 (R : RateData) (s : ℝ) :
    NormedAddCommGroup (ECarrierG38 R s) :=
  inferInstanceAs (NormedAddCommGroup (RateWeightedHilbert R s))

instance eCarrierInnerProductSpaceG38 (R : RateData) (s : ℝ) :
    InnerProductSpace ℝ (ECarrierG38 R s) :=
  weightedRealBasisInnerProductSpace (rateWeight R s)

instance eCarrierCompleteSpaceG38 (R : RateData) (s : ℝ) :
    CompleteSpace (ECarrierG38 R s) :=
  inferInstanceAs (CompleteSpace (RateWeightedHilbert R s))

/-- Underlying sequence of an element of `ECarrierG38`. -/
def eCoeG38 (R : RateData) (s : ℝ) (x : ECarrierG38 R s) : ℤ → ℂ :=
  ((show weightedSubmodule (rateWeight R s) from x) : ℤ → ℂ)

theorem eCoeG38_mem (R : RateData) (s : ℝ) (x : ECarrierG38 R s) :
    eCoeG38 R s x ∈ seqEG38 R s :=
  (show weightedSubmodule (rateWeight R s) from x).2

/-- A sequence of `E_s` as an element of the carrier. -/
def eMkG38 (R : RateData) (s : ℝ) (x : ℤ → ℂ) (hx : x ∈ seqEG38 R s) :
    ECarrierG38 R s :=
  (show ECarrierG38 R s from (⟨x, hx⟩ : weightedSubmodule (rateWeight R s)))

@[simp] theorem eCoeG38_mk (R : RateData) (s : ℝ) (x : ℤ → ℂ)
    (hx : x ∈ seqEG38 R s) : eCoeG38 R s (eMkG38 R s x hx) = x := rfl

theorem eExtG38 (R : RateData) (s : ℝ) {x y : ECarrierG38 R s}
    (h : eCoeG38 R s x = eCoeG38 R s y) : x = y := by
  have : (show weightedSubmodule (rateWeight R s) from x) =
      (show weightedSubmodule (rateWeight R s) from y) := Subtype.ext h
  exact this

/-- The map `E_s → E_{s'}` induced by a sequence map sending `E_s` into `E_{s'}`. -/
def eMapG38 (R : RateData) (s s' : ℝ) (f : (ℤ → ℂ) → (ℤ → ℂ))
    (hf : ∀ x ∈ seqEG38 R s, f x ∈ seqEG38 R s') : ECarrierG38 R s → ECarrierG38 R s' :=
  fun x => eMkG38 R s' (f (eCoeG38 R s x)) (hf _ (eCoeG38_mem R s x))

@[simp] theorem eCoe38_eMapG38 (R : RateData) (s s' : ℝ)
    (f : (ℤ → ℂ) → (ℤ → ℂ)) (hf : ∀ x ∈ seqEG38 R s, f x ∈ seqEG38 R s') (x : ECarrierG38 R s) :
    eCoeG38 R s' (eMapG38 R s s' f hf x) = f (eCoeG38 R s x) := rfl

/-- Squared norm of `E_s`: `‖x‖² = ∑ a_n ⟨n⟩^{-2s} |x_n|²`. -/
theorem norm_sq_eCarrierG38 (R : RateData) (s : ℝ) (x : ECarrierG38 R s) :
    ‖x‖ ^ 2 = ∑' n : ℤ, rateWeight R s n * ‖eCoeG38 R s x n‖ ^ 2 :=
  weightedHilbert_norm_sq (rateWeight R s) x

/-- Membership in `E_s` as the summability `∑ a_n ⟨n⟩^{-2s} |x_n|² < ∞`. -/
theorem mem_seqEG38_iff (R : RateData) (s : ℝ) (x : ℤ → ℂ) :
    x ∈ seqEG38 R s ↔ Summable fun n : ℤ => rateWeight R s n * ‖x n‖ ^ 2 := by
  change x ∈ weightedSubmodule (rateWeight R s) ↔ _
  change Memℓp (weightedCoordinates (rateWeight R s) x) 2 ↔ _
  rw [weightedCoordinates_mem_l2_iff (rateWeight R s) (fun n => (rateWeight_pos R s n).le)]

/-- **W04.01.** `E_s ⊆ h^r` for every real `r` (superpolynomial growth of the rate). -/
theorem seqE38_subset_seqSobolevG38 (R : RateData) (s r : ℝ) {x : ℤ → ℂ}
    (hx : x ∈ seqEG38 R s) : x ∈ seqSobolev38 r := by
  obtain ⟨C, hC, hcmp⟩ := R.growth r s
  have h1 := ((mem_seqEG38_iff R s x).1 hx).mul_left C
  refine (mem_seqSobolev38_iff r x).2 ?_
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (Real.rpow_nonneg (by
    unfold japaneseBracket; positivity) _) (sq_nonneg _)) (fun n => ?_) h1
  calc Real.rpow (japaneseBracket n) (2 * r) * ‖x n‖ ^ 2
      ≤ (C * rateWeight R s n) * ‖x n‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (hcmp n) (sq_nonneg _)
    _ = C * (rateWeight R s n * ‖x n‖ ^ 2) := by ring

end Spaces

section Weights

/-- v2's orbit weight `w_n = √a_n ⟨n⟩^{-s-1}`. -/
def orbitWeightG38 (R : RateData) (s : ℝ) (n : ℤ) : ℝ :=
  Real.sqrt (R.a n) * Real.rpow (japaneseBracket n) (-s - 1)

theorem orbitWeightG38_pos (R : RateData) (s : ℝ) (n : ℤ) : 0 < orbitWeightG38 R s n :=
  mul_pos (Real.sqrt_pos.2 (R.pos n)) (Real.rpow_pos_of_pos (japaneseBracket_pos n) _)

theorem orbitWeightG38_neg (R : RateData) (s : ℝ) (n : ℤ) :
    orbitWeightG38 R s (-n) = orbitWeightG38 R s n := by
  unfold orbitWeightG38; rw [R.even, japaneseBracket_neg]

theorem orbitWeightG38_admissible (R : RateData) (s : ℝ) : AdmissibleWeight (orbitWeightG38 R s) :=
  R.adm s

/-- `w_n² ⟨n⟩^{2r} = a_n ⟨n⟩^{-2(s+1-r)}`: the weighted `h^r` norm of the orbit is the `E_{s+1-r}`
norm of the sequence. -/
theorem orbitWeightG38_sq_mul (R : RateData) (s r : ℝ) (n : ℤ) :
    orbitWeightG38 R s n ^ 2 * sobolevModeWeight r n = rateWeight R (s + 1 - r) n := by
  have hj := japaneseBracket_pos n
  unfold orbitWeightG38 sobolevModeWeight rateWeight
  rw [mul_pow, Real.sq_sqrt (R.pos n).le]
  have h1 : Real.rpow (japaneseBracket n) (-s - 1) ^ 2 =
      Real.rpow (japaneseBracket n) (2 * (-s - 1)) := by
    change (japaneseBracket n ^ (-s - 1)) ^ 2 = japaneseBracket n ^ (2 * (-s - 1))
    rw [← Real.rpow_natCast, ← Real.rpow_mul hj.le]; norm_num; ring_nf
  rw [h1, mul_assoc]
  congr 1
  change japaneseBracket n ^ (2 * (-s - 1)) * japaneseBracket n ^ (2 * r) =
    japaneseBracket n ^ (-2 * (s + 1 - r))
  rw [← Real.rpow_add hj]; congr 1; ring

end Weights

section Orbit

variable (R : RateData)

theorem hSmul_applyG38 (r : ℝ) (a : ℝ) (v : HC38 r) (m : ℤ) :
    ((a • v : HC38 r) : ℤ → ℂ) m = (a : ℂ) * (v : ℤ → ℂ) m := rfl

theorem hAdd_applyG38 (r : ℝ) (v v' : HC38 r) (m : ℤ) :
    ((v + v' : HC38 r) : ℤ → ℂ) m = (v : ℤ → ℂ) m + (v' : ℤ → ℂ) m := rfl

theorem eSmul_applyG38 (σ : ℝ) (a : ℝ) (y : ECarrierG38 R σ) (m : ℤ) :
    eCoeG38 R σ (a • y) m = (a : ℂ) * eCoeG38 R σ y m := rfl

theorem eAdd_applyG38 (σ : ℝ) (y z : ECarrierG38 R σ) (m : ℤ) :
    eCoeG38 R σ (y + z) m = eCoeG38 R σ y m + eCoeG38 R σ z m := rfl

/-- `w_n² ⟨n⟩^{2r} = a_n ⟨n⟩^{-2σ}` whenever `s + 1 - r = σ`. -/
theorem orbitWeightG38_sq_mul' (s r σ : ℝ) (hσ : s + 1 - r = σ) (n : ℤ) :
    orbitWeightG38 R s n ^ 2 * sobolevModeWeight r n = rateWeight R σ n := by
  rw [← hσ]; exact orbitWeightG38_sq_mul R s r n

theorem norm_orbit_termG38 (s r σ : ℝ) (hσ : s + 1 - r = σ) (n : ℤ) (u : ℂ) :
    ‖orbitWeightG38 R s n • hSingle38 r n u‖ ^ 2 = rateWeight R σ n * ‖u‖ ^ 2 := by
  rw [norm_smul, mul_pow, norm_sq_hSingle38, Real.norm_eq_abs, sq_abs, ← mul_assoc,
    orbitWeightG38_sq_mul' R s r σ hσ]

/-- The weighted coefficient vector `(w_n · x_n e_n)_n` of the orbit `θ ↦ S_θ x`. -/
def orbitMkG38 (s ρ σ : ℝ) (hσ : s + 1 - ρ = σ) (x : ℤ → ℂ) (hx : x ∈ seqEG38 R σ) :
    Model (HC38 ρ) :=
  Model.mk (fun n => orbitWeightG38 R s n • hSingle38 ρ n (x n)) (by
    have := (mem_seqEG38_iff R σ x).1 hx
    exact this.congr fun n => (norm_orbit_termG38 R s ρ σ hσ n (x n)).symm)

@[simp] theorem orbitMkG38_apply (s ρ σ : ℝ) (hσ : s + 1 - ρ = σ) (x : ℤ → ℂ)
    (hx : x ∈ seqEG38 R σ) (n : ℤ) :
    (orbitMkG38 R s ρ σ hσ x hx) n = orbitWeightG38 R s n • hSingle38 ρ n (x n) := rfl

/-- **First norm identity of W04.05.** The weighted `h^ρ` norm of the orbit vector is exactly
the `E_σ` norm of `x`. -/
theorem norm_orbitMkG38 (s ρ σ : ℝ) (hσ : s + 1 - ρ = σ) (y : ECarrierG38 R σ) :
    ‖orbitMkG38 R s ρ σ hσ (eCoeG38 R σ y) (eCoeG38_mem R σ y)‖ = ‖y‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [Model.norm_sq_eq, norm_sq_eCarrierG38]
  refine tsum_congr fun n => ?_
  rw [orbitMkG38_apply, norm_orbit_termG38 R s ρ σ hσ]

/-- `ι`: `y ↦` the weighted orbit vector of `y`, a real-linear isometry `E_σ → ℓ²(ℤ; h^ρ)`. -/
def orbitCLMG38 (s ρ σ : ℝ) (hσ : s + 1 - ρ = σ) : ECarrierG38 R σ →L[ℝ] Model (HC38 ρ) :=
  LinearMap.mkContinuous
    { toFun := fun y => orbitMkG38 R s ρ σ hσ (eCoeG38 R σ y) (eCoeG38_mem R σ y)
      map_add' := fun y z => Model.ext fun n => hExt38 ρ fun m => by
        simp only [orbitMkG38_apply, Model.add_apply]
        rw [hAdd_applyG38, hSmul_applyG38, hSmul_applyG38, hSmul_applyG38, hSingle38_apply,
          hSingle38_apply, hSingle38_apply, eAdd_applyG38]
        split_ifs <;> ring
      map_smul' := fun a y => Model.ext fun n => hExt38 ρ fun m => by
        simp only [orbitMkG38_apply, Model.smul_apply, RingHom.id_apply]
        rw [hSmul_applyG38, hSmul_applyG38, hSmul_applyG38, hSingle38_apply, hSingle38_apply,
          eSmul_applyG38]
        split_ifs <;> ring }
    1 (fun y => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      exact (norm_orbitMkG38 R s ρ σ hσ y).le)

@[simp] theorem orbitCLMG38_apply (s ρ σ : ℝ) (hσ : s + 1 - ρ = σ) (y : ECarrierG38 R σ) :
    orbitCLMG38 R s ρ σ hσ y = orbitMkG38 R s ρ σ hσ (eCoeG38 R σ y) (eCoeG38_mem R σ y) := rfl

/-! ### The extraction `π` -/

/-- `(w_n)⁻¹ ·` (the `n`-th mode of the `n`-th coefficient). -/
def modeSeqG38 (s ρ' : ℝ) (g : Model (HC38 ρ')) : ℤ → ℂ :=
  fun n => ((orbitWeightG38 R s n)⁻¹ : ℝ) * ((g n : HC38 ρ') : ℤ → ℂ) n

theorem fullModeWeight_mul_norm_modeSeqG38 (s ρ' τ : ℝ) (hτ : s + 1 - ρ' = τ)
    (g : Model (HC38 ρ')) (n : ℤ) :
    rateWeight R τ n * ‖modeSeqG38 R s ρ' g n‖ ^ 2 =
      sobolevModeWeight ρ' n * ‖((g n : HC38 ρ') : ℤ → ℂ) n‖ ^ 2 := by
  have hw := orbitWeightG38_pos R s n
  unfold modeSeqG38
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, ← orbitWeightG38_sq_mul' R s ρ' τ hτ]
  field_simp

theorem mem_modeSeqG38 (s ρ' τ : ℝ) (hτ : s + 1 - ρ' = τ) (g : Model (HC38 ρ')) :
    modeSeqG38 R s ρ' g ∈ seqEG38 R τ := by
  rw [mem_seqEG38_iff]
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (rateWeight_pos R τ n).le
    (sq_nonneg _)) (fun n => ?_) g.summable_sq
  rw [fullModeWeight_mul_norm_modeSeqG38 R s ρ' τ hτ]
  exact sobolevModeWeight_mul_norm_sq_le ρ' (g n) n

theorem norm_modeSeqG38_le (s ρ' τ : ℝ) (hτ : s + 1 - ρ' = τ) (g : Model (HC38 ρ')) :
    ‖eMkG38 R τ (modeSeqG38 R s ρ' g) (mem_modeSeqG38 R s ρ' τ hτ g)‖ ≤ ‖g‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [Model.norm_sq_eq, norm_sq_eCarrierG38]
  refine Summable.tsum_le_tsum (fun n => ?_) ?_ g.summable_sq
  · rw [eCoeG38_mk, fullModeWeight_mul_norm_modeSeqG38 R s ρ' τ hτ]
    exact sobolevModeWeight_mul_norm_sq_le ρ' (g n) n
  · have := (mem_seqEG38_iff R τ _).1 (mem_modeSeqG38 R s ρ' τ hτ g)
    exact this

/-- `π`: extract the diagonal modes, `Model (h^ρ') →L[ℝ] E_τ`. -/
def modeCLMG38 (s ρ' τ : ℝ) (hτ : s + 1 - ρ' = τ) : Model (HC38 ρ') →L[ℝ] ECarrierG38 R τ :=
  LinearMap.mkContinuous
    { toFun := fun g => eMkG38 R τ (modeSeqG38 R s ρ' g) (mem_modeSeqG38 R s ρ' τ hτ g)
      map_add' := fun g h => eExtG38 R τ (funext fun n => by
        simp only [eCoeG38_mk, modeSeqG38, Model.add_apply]
        rw [eAdd_applyG38]
        simp only [eCoeG38_mk, modeSeqG38]
        rw [hAdd_applyG38]; ring)
      map_smul' := fun a g => eExtG38 R τ (funext fun n => by
        simp only [eCoeG38_mk, modeSeqG38, Model.smul_apply, RingHom.id_apply]
        rw [eSmul_applyG38]
        simp only [eCoeG38_mk, modeSeqG38]
        rw [hSmul_applyG38]; ring) }
    1 (fun g => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      exact norm_modeSeqG38_le R s ρ' τ hτ g)

theorem eCoe38_modeCLMG38 (s ρ' τ : ℝ) (hτ : s + 1 - ρ' = τ) (g : Model (HC38 ρ')) :
    eCoeG38 R τ (modeCLMG38 R s ρ' τ hτ g) = modeSeqG38 R s ρ' g := rfl

/-! ### Identification of the orbit (W04.02) and of the image orbit (W04.04, W04.05) -/

theorem coeff_orbitMkG38 (s ρ σ : ℝ) (hσ : s + 1 - ρ = σ) (x : ℤ → ℂ) (hx : x ∈ seqEG38 R σ)
    (n : ℤ) : coeff (orbitWeightG38 R s) (orbitMkG38 R s ρ σ hσ x hx) n = hSingle38 ρ n (x n) := by
  unfold coeff
  rw [orbitMkG38_apply]
  exact inv_smul_smul₀ (orbitWeightG38_pos R s n).ne' _

/-- **W04.02.** The synthesis of the weighted coefficient vector is the translation orbit:
`synth_w (ι x) (t mod 1) = S_{2πt} x` as an element of `h^ρ`, i.e.
`(synth_w (ι x) (t))_m = e^{2πi m t} x_m`. -/
theorem synth_orbitMkG38 (s ρ σ : ℝ) (hσ : s + 1 - ρ = σ) (x : ℤ → ℂ) (hx : x ∈ seqEG38 R σ)
    (t : ℝ) :
    synth (orbitWeightG38 R s) (orbitMkG38 R s ρ σ hσ x hx) ((t : ℝ) : AddCircle (1 : ℝ)) =
      hMk38 ρ (rotSeq38 (2 * π * t) x)
        (rotSeq38_mem ρ _ (seqE38_subset_seqSobolevG38 R σ ρ hx)) := by
  have hw := orbitWeightG38_admissible R s
  refine hExt38 ρ fun m => ?_
  set g := orbitMkG38 R s ρ σ hσ x hx with hg
  set θ : AddCircle (1 : ℝ) := ((t : ℝ) : AddCircle (1 : ℝ)) with hθ
  have hs := summable_expSum_terms (summable_norm_coeff hw g).1 θ
  have h1 : (hCoord38 ρ m) (synth (orbitWeightG38 R s) g θ) =
      ∑' n, (hCoord38 ρ m) (fourier n θ • coeff (orbitWeightG38 R s) g n) := by
    unfold synth expSum
    exact (hCoord38 ρ m).map_tsum hs
  have h2 : ∀ n : ℤ, (hCoord38 ρ m) (fourier n θ • coeff (orbitWeightG38 R s) g n) =
      if n = m then fourier m θ * x m else 0 := by
    intro n
    rw [map_smul, hg, coeff_orbitMkG38, hCoord38_apply, hSingle38_apply, smul_eq_mul]
    by_cases h : n = m
    · subst h; simp
    · simp [h, Ne.symm h]
  simp_rw [h2] at h1
  rw [tsum_ite_eq] at h1
  change (hCoord38 ρ m) _ = _
  rw [h1, hθ, fourier_coe_eq_rotPhase38]
  rfl

theorem continuous_synth_orbitG38 (s ρ : ℝ) (G : Model (HC38 ρ)) :
    Continuous (synth (orbitWeightG38 R s) G) :=
  continuous_synth (orbitWeightG38_admissible R s) G

/-- **W04.04 (image orbit).** If the synthesis of `G ∈ ℓ²(ℤ; h^ρ')` is the orbit `S_{2πt} z` of a
sequence `z ∈ h^ρ'`, then the `m`-th mode of the `n`-th coefficient of `G` is `w_n z_n δ_{mn}`. -/
theorem coord_of_orbit_synthG38 (s ρ' : ℝ) (G : Model (HC38 ρ')) (z : ℤ → ℂ)
    (hz : z ∈ seqSobolev38 ρ')
    (hG : ∀ t : ℝ, synth (orbitWeightG38 R s) G ((t : ℝ) : AddCircle (1 : ℝ)) =
      hMk38 ρ' (rotSeq38 (2 * π * t) z) (rotSeq38_mem ρ' _ hz)) (n m : ℤ) :
    ((G n : HC38 ρ') : ℤ → ℂ) m = if m = n then (orbitWeightG38 R s n : ℂ) * z n else 0 := by
  have hw := orbitWeightG38_admissible R s
  have h1 := coord_fourierCoeff38 (hCoord38 ρ' m) (continuous_synth hw G) n
  rw [fourierCoeff_synth hw G n] at h1
  have h2 : (fun θ : AddCircle (1 : ℝ) => (hCoord38 ρ' m) (synth (orbitWeightG38 R s) G θ)) =
      fun θ => fourier m θ * z m := by
    funext θ
    obtain ⟨t, rfl⟩ := exists_coe_eq θ
    rw [hG t, fourier_coe_eq_rotPhase38]
    rfl
  rw [h2, fourierCoeff_mode38] at h1
  have h3 : (hCoord38 ρ' m) (coeff (orbitWeightG38 R s) G n) =
      ((orbitWeightG38 R s n)⁻¹ : ℝ) * ((G n : HC38 ρ') : ℤ → ℂ) m := by
    unfold coeff
    rw [hCoord38_apply, hSmul_applyG38]
  rw [h3] at h1
  have hw0 : ((orbitWeightG38 R s n : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (orbitWeightG38_pos R s n).ne'
  have h4 : ((G n : HC38 ρ') : ℤ → ℂ) m =
      (orbitWeightG38 R s n : ℂ) * (((orbitWeightG38 R s n)⁻¹ : ℝ) *
        ((G n : HC38 ρ') : ℤ → ℂ) m) := by
    push_cast
    field_simp
  rw [h4, h1]
  by_cases h : m = n
  · subst h; simp
  · simp [h]

/-- The extraction recovers `z` from the image orbit. -/
theorem eCoe_modeCLM_of_orbit_synthG38 (s ρ' τ : ℝ) (hτ : s + 1 - ρ' = τ) (G : Model (HC38 ρ'))
    (z : ℤ → ℂ) (hz : z ∈ seqSobolev38 ρ')
    (hG : ∀ t : ℝ, synth (orbitWeightG38 R s) G ((t : ℝ) : AddCircle (1 : ℝ)) =
      hMk38 ρ' (rotSeq38 (2 * π * t) z) (rotSeq38_mem ρ' _ hz)) :
    eCoeG38 R τ (modeCLMG38 R s ρ' τ hτ G) = z := by
  rw [eCoe38_modeCLMG38]
  funext n
  unfold modeSeqG38
  rw [coord_of_orbit_synthG38 R s ρ' G z hz hG n n]
  simp only [↓reduceIte]
  have hw0 : ((orbitWeightG38 R s n : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (orbitWeightG38_pos R s n).ne'
  push_cast
  field_simp

/-- **Second norm identity of W04.05.** The weighted norm of the image orbit is the `E_τ` norm of
`z`. -/
theorem norm_eq_of_orbit_synthG38 (s ρ' τ : ℝ) (hτ : s + 1 - ρ' = τ) (G : Model (HC38 ρ'))
    (z : ℤ → ℂ) (hz : z ∈ seqSobolev38 ρ')
    (hG : ∀ t : ℝ, synth (orbitWeightG38 R s) G ((t : ℝ) : AddCircle (1 : ℝ)) =
      hMk38 ρ' (rotSeq38 (2 * π * t) z) (rotSeq38_mem ρ' _ hz)) :
    ‖G‖ = ‖modeCLMG38 R s ρ' τ hτ G‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [Model.norm_sq_eq, norm_sq_eCarrierG38]
  refine tsum_congr fun n => ?_
  have hz' := eCoe_modeCLM_of_orbit_synthG38 R s ρ' τ hτ G z hz hG
  have hG' : G n = orbitWeightG38 R s n • hSingle38 ρ' n (z n) := by
    refine hExt38 ρ' fun m => ?_
    rw [coord_of_orbit_synthG38 R s ρ' G z hz hG n m, hSmul_applyG38, hSingle38_apply]
    split_ifs <;> simp
  have e : ‖G n‖ ^ 2 = rateWeight R τ n * ‖z n‖ ^ 2 := by
    rw [hG', norm_orbit_termG38 R s ρ' τ hτ]
  rw [hz']
  exact e


end Orbit

end NlsGge.Birkhoff
