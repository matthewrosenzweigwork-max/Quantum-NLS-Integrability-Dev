import NlsGge.InfiniteVolume.Hierarchy.LocalizationFoutFinal
import NlsGge.InfiniteVolume.Hierarchy.LocalizationFinTerms

/-! CP7 HI-14 (static, r71): `Fin_Hj_bound : FinHjBound j`. -/
set_option autoImplicit false
noncomputable section
open scoped ContDiff
namespace NlsGge.InfiniteVolume.Hierarchy.LocalizationAssembly
open NlsGge.InfiniteVolume.Hierarchy NlsGge.InfiniteVolume.Hierarchy.CP7HI14Probe

/-- `FinC j B = FinG j · B²` -/
def FinG (j : ℕ) : ℝ :=
  4 * ((((j + 1) ^ 3 * 4 ^ j : ℕ) : ℝ) * ((j : ℝ) + 1) ^ 2) * ((((2 * j : ℕ) : ℝ)) ^ 2 + 4 * (((2 * j : ℕ) : ℝ)) ^ 4)

theorem FinC_eq (j : ℕ) (B : ℝ) : FinC j B = FinG j * B ^ 2 := by
  unfold FinC FinG Mj0
  ring

theorem fin_arith (j : ℕ) (E CK ρ S : ℝ) (hE : 0 ≤ E) (hCK : 0 ≤ CK) (hρ : 1 ≤ ρ) (hS : 1 ≤ S) :
    FinC j (2 ^ j * (4 ^ j * (E / S)) * (1 + CK * ρ)) ≤
      (FinG j * (2 ^ j * 4 ^ j) ^ 2 * E ^ 2 * (1 + CK) ^ 2) * ρ ^ 2 * (S⁻¹) ^ 2 := by
  have hS0 : 0 < S := by linarith
  rw [FinC_eq]
  have hG : 0 ≤ FinG j := by unfold FinG; positivity
  have h1 : 1 + CK * ρ ≤ (1 + CK) * ρ := by nlinarith
  have h2 : (1 + CK * ρ) ^ 2 ≤ ((1 + CK) * ρ) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  have e : (2 ^ j * (4 ^ j * (E / S)) * (1 + CK * ρ)) ^ 2 =
      (2 ^ j * 4 ^ j) ^ 2 * E ^ 2 * (S⁻¹) ^ 2 * (1 + CK * ρ) ^ 2 := by
    field_simp
  rw [e]
  calc FinG j * ((2 ^ j * 4 ^ j) ^ 2 * E ^ 2 * (S⁻¹) ^ 2 * (1 + CK * ρ) ^ 2)
      ≤ FinG j * ((2 ^ j * 4 ^ j) ^ 2 * E ^ 2 * (S⁻¹) ^ 2 * ((1 + CK) * ρ) ^ 2) := by
        gcongr
    _ = _ := by ring

theorem locF_smooth_cs {u v : ℝ → ℝ → ℂ} {t : ℝ} (hu : ContDiff ℝ ∞ (u t)) (hv : ContDiff ℝ ∞ (v t)) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχs : tsupport χ ⊆ Set.Icc (-2 : ℝ) 2) {L : ℝ} (hL : 0 < L) (S : ℝ) :
    ContDiff ℝ ∞ (locF u v χ L S t) ∧ HasCompactSupport (locF u v χ L S t) := by
  have hχL : ContDiff ℝ ∞ (fun y => χ (y / L)) := hχ.comp (contDiff_id.div_const L)
  have hm : ContDiff ℝ ∞ (fun y => weightA S y * χ (y / L)) := (weightA_smooth S).mul hχL
  have hw : ContDiff ℝ ∞ (fun y => u t y - v t y) := hu.sub hv
  refine ⟨(Complex.ofRealCLM.contDiff.comp hm).mul hw, ?_⟩
  have hχ0 : ∀ y, 2 * L < |y| → χ (y / L) = 0 := by
    intro y hy
    have : y / L ∉ tsupport χ := by
      intro hmem
      have h2 : |y / L| ≤ 2 := abs_le.mpr (Set.mem_Icc.mp (hχs hmem))
      rw [abs_div, abs_of_pos hL, div_le_iff₀ hL] at h2
      linarith
    exact image_eq_zero_of_notMem_tsupport this
  have hc : HasCompactSupport (fun y => (((weightA S y * χ (y / L) : ℝ)) : ℂ)) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := -(2 * L)) (b := 2 * L)) fun y hy => ?_
    have : 2 * L < |y| := by
      by_contra h
      push_neg at h
      exact hy (abs_le.mp h)
    simp [hχ0 y this]
  exact hc.mul_right

theorem Fin_family {j : ℕ} (hj : 1 ≤ j) {a b : ℝ} {u v : ℝ → ℝ → ℂ} (hH : HI14Hyp j a b u v) {χ ϑ : ℝ → ℝ}
    (hc : CutoffProps χ ϑ) (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∀ L : ℕ, 1 ≤ L → ∀ S : ℝ, 1 ≤ S → ∀ t ∈ Set.Icc a b,
      lineSobolevNormSq j (Fin j u v χ L S t) ≤
        Q * (L : ℝ) ^ ε * ((S⁻¹) ^ 2 * lineSobolevNormSq (3 * j - 1) (locF u v χ L S t)) := by
  have hsm := hyp_slice hH
  have hsub := hH.2
  have hε1 : 0 < ε / 2 := by positivity
  obtain ⟨hχ, hϑ, -, -, -, hχ1, hχs, hϑ1, hϑs⟩ := hc
  obtain ⟨CK, hCK0, hCK⟩ := KL_subpoly_j j hj ϑ hϑ hϑs a b u v hsm
    (fun m hm => hsub m (by omega)) (Ncanon j) (Ncanon_spec j).1 (ε / 2) hε1
  obtain ⟨E, hE0, hE⟩ := Thm_bound j
  refine ⟨FinG j * (2 ^ j * 4 ^ j) ^ 2 * E ^ 2 * (1 + CK) ^ 2, by unfold FinG; positivity, ?_⟩
  intro L hLn S hS t ht
  have hL : (1 : ℝ) ≤ L := by exact_mod_cast hLn
  have hL0 : (0 : ℝ) < L := by linarith
  obtain ⟨hu, hv⟩ := hsm t ht
  have hq := truncL_smooth hϑ (L : ℝ) hu
  have hr := truncL_smooth hϑ (L : ℝ) hv
  obtain ⟨hfs, hfc⟩ := locF_smooth_cs hu hv hχ hχs hL0 S
  set ρ : ℝ := (L : ℝ) ^ (ε / 2) with hρ
  have hρ1 : 1 ≤ ρ := Real.one_le_rpow hL hε1.le
  have hρ2 : ρ ^ 2 = (L : ℝ) ^ ε := by
    rw [hρ, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; congr 1; push_cast; ring
  have hCfK : ∀ ν, ν < 2 * j - 1 → ∀ i, i ≤ j → ∀ x,
      ‖iteratedDeriv i (Cbar (Ncanon j) (truncL ϑ L (u t)) (truncL ϑ L (v t)) ν) x‖ ≤ CK * ρ := by
    intro ν hν i hi x
    exact Cbar_deriv_bound (Ncanon j) hq hr ν i (CK * ρ) (fun θ hθ y => hCK (L : ℝ) hL t ht θ hθ ν (by omega) i hi y) x
  have hKnn : 0 ≤ CK * ρ := by positivity
  have hkey := Fin_abs j hE0 hE S hS hfs hfc (fun ν => Cbar_smooth (Ncanon j) hq hr ν) hKnn hCfK
  have hFin : Fin j u v χ L S t = fun x => Complex.I * (-((((-1 : ℝ) ^ j : ℝ) : ℂ) *
      Tm S (locF u v χ L S t) (2 * j) x) -
        ∑ ν ∈ Finset.range (2 * j - 1), Cbar (Ncanon j) (truncL ϑ L (u t)) (truncL ϑ L (v t)) ν x
          (Tm S (locF u v χ L S t) ν x)) := by
    funext x
    unfold Fin
    rw [Fin_expand j ϑ hϑ hϑ1 χ hχ hχs hL0 S hu hv x]
    rfl
  rw [hFin]
  refine hkey.2.2.trans ?_
  have hN := lineSobolev_nonneg (3 * j - 1) (locF u v χ L S t)
  have := fin_arith j E CK ρ S hE0 hCK0 hρ1 hS
  rw [hρ2] at this
  calc _ ≤ _ := mul_le_mul_of_nonneg_right this hN
    _ = _ := by ring

/-- `‖F_in‖²_{H^j} ≤ (C_L/S)² ‖f‖²_{H^{3j−1}}` with `C_L ≥ 1` subpolynomial (hard-chain's `FinHjBound`). -/
theorem Fin_Hj_bound (j : ℕ) : FinHjBound j := by
  intro a b hab u v hH χ ϑ hc
  by_cases hj : 1 ≤ j
  · obtain ⟨C', h1, h2, h3⟩ := subpoly_of_family
      (fun (L : ℕ) (p : ℝ × ℝ) => 1 ≤ p.1 ∧ p.1 ≤ L ∧ p.2 ∈ Set.Icc a b)
      (fun L p => lineSobolevNormSq j (Fin j u v χ L p.1 p.2))
      (fun L p => (p.1⁻¹) ^ 2 * lineSobolevNormSq (3 * j - 1) (locF u v χ L p.1 p.2))
      (fun L p => mul_nonneg (by positivity) (lineSobolev_nonneg _ _))
      (fun ε hε => by
        obtain ⟨Q, hQ0, hQ⟩ := Fin_family hj hH hc ε hε
        exact ⟨Q, hQ0, fun L hL p hp => hQ L hL p.1 hp.1 p.2 hp.2.2⟩)
    refine ⟨fun L => Real.sqrt (C' L), fun L => ?_, fun ε hε => ?_, fun L hL S hS1 hSL t ht => ?_⟩
    · rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (h1 L)
    · obtain ⟨K, hK⟩ := h2 (2 * ε) (by positivity)
      refine ⟨Real.sqrt K, fun L hL => ?_⟩
      have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
      calc Real.sqrt (C' L) ≤ Real.sqrt (K * (L : ℝ) ^ (2 * ε)) := Real.sqrt_le_sqrt (hK L hL)
        _ = Real.sqrt K * (L : ℝ) ^ ε := by
            have hLε : (L : ℝ) ^ (2 * ε) = ((L : ℝ) ^ ε) ^ 2 := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; congr 1; push_cast; ring
            rw [Real.sqrt_mul' _ (by positivity), hLε, Real.sqrt_sq (Real.rpow_nonneg (by linarith) _)]
    · have := h3 L hL (S, t) ⟨hS1, hSL, ht⟩
      have hC0 : 0 ≤ C' L := le_trans zero_le_one (h1 L)
      calc _ ≤ C' L * ((S⁻¹) ^ 2 * lineSobolevNormSq (3 * j - 1) (locF u v χ L S t)) := this
        _ = (Real.sqrt (C' L) / S) ^ 2 * lineSobolevNormSq (3 * j - 1) (locF u v χ L S t) := by
            rw [div_pow, Real.sq_sqrt hC0]; field_simp
  · have hj0 : j = 0 := by omega
    subst hj0
    refine ⟨fun _ => 1, fun _ => le_rfl, fun ε hε => ⟨1, fun L hL => ?_⟩, fun L hL S hS1 hSL t ht => ?_⟩
    · simpa using Real.one_le_rpow (by exact_mod_cast hL : (1 : ℝ) ≤ L) hε.le
    · obtain ⟨hu, hv⟩ := hyp_slice hH t ht
      have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
      have h0 : Fin 0 u v χ L S t = fun _ => 0 := by
        funext x
        unfold Fin
        rw [Fin_expand 0 ϑ hc.2.1 hc.2.2.2.2.2.2.2.1 χ hc.1 hc.2.2.2.2.2.2.1 hL0 S hu hv x]
        simp [Tm]
      rw [h0]
      have : lineSobolevNormSq 0 (fun _ => (0 : ℂ)) = 0 := by simp [lineSobolevNormSq]
      rw [this]
      exact mul_nonneg (by positivity) (lineSobolev_nonneg _ _)

#print axioms Fin_family
#print axioms Fin_Hj_bound

end NlsGge.InfiniteVolume.Hierarchy.LocalizationAssembly
end
