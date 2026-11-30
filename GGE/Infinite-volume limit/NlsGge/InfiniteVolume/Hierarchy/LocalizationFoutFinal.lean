import NlsGge.InfiniteVolume.Hierarchy.LocalizationFoutAbs
import NlsGge.InfiniteVolume.Hierarchy.LocalizationFamily
import NlsGge.InfiniteVolume.Hierarchy.LocalizationFoutParts
import NlsGge.InfiniteVolume.Hierarchy.LocalizationAssembly

/-! CP7 HI-14 (static, r70): `Fout_Hj_bound : FoutHjBound j`. -/
set_option autoImplicit false
noncomputable section
open scoped ContDiff
namespace NlsGge.InfiniteVolume.Hierarchy.LocalizationAssembly
open NlsGge.InfiniteVolume.Hierarchy NlsGge.InfiniteVolume.Hierarchy.CP7HI14Probe

theorem hyp_slice {j : ℕ} {a b : ℝ} {u v : ℝ → ℝ → ℂ} (h : HI14Hyp j a b u v) :
    ∀ t ∈ Set.Icc a b, ContDiff ℝ ∞ (u t) ∧ ContDiff ℝ ∞ (v t) := by
  obtain ⟨⟨δ, hδ, hu, hv, -⟩, -⟩ := h
  intro t ht
  have htI : t ∈ Set.Ioo (a - δ) (b + δ) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hopen : IsOpen (Set.Ioo (a - δ) (b + δ) ×ˢ (Set.univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
  have hmap : ContDiff ℝ ∞ (fun x : ℝ => (t, x)) := contDiff_const.prodMk contDiff_id
  constructor
  · rw [contDiff_iff_contDiffAt]
    intro x
    have hat : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => u p.1 p.2) (t, x) :=
      hu.contDiffAt (hopen.mem_nhds ⟨htI, Set.mem_univ x⟩)
    exact hat.comp x hmap.contDiffAt
  · rw [contDiff_iff_contDiffAt]
    intro x
    have hat : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => v p.1 p.2) (t, x) :=
      hv.contDiffAt (hopen.mem_nhds ⟨htI, Set.mem_univ x⟩)
    exact hat.comp x hmap.contDiffAt

theorem fout_arith (j : ℕ) (D Cχ Ct Cw CK ρ L e : ℝ) (hD : 0 ≤ D) (hCχ : 0 ≤ Cχ) (hCt : 0 ≤ Ct) (hCw : 0 ≤ Cw)
    (hCK : 0 ≤ CK) (hρ : 1 ≤ ρ) (hL : 1 ≤ L) (he : 0 ≤ e) :
    ((j + 1 : ℝ)) * ((2 ^ j * D * (4 ^ j * (2 ^ j * (Cχ * L⁻¹) * (Ct * (Cw * ρ))) *
        (1 + (2 * j : ℕ) * (2 * 2 ^ j * |CK * ρ|)))) ^ 2 * (2 * L) * e) ≤
      ((j + 1 : ℝ) * 2 * (2 ^ j * D * (4 ^ j * (2 ^ j * Cχ * (Ct * Cw)) * (1 + 4 * j * 2 ^ j * CK))) ^ 2) * ρ ^ 4 *
        (L⁻¹ * e) := by
  have hL0 : 0 < L := by linarith
  have hρ0 : 0 < ρ := by linarith
  rw [abs_of_nonneg (mul_nonneg hCK hρ0.le)]
  set P : ℝ := 2 ^ j * D * (4 ^ j * (2 ^ j * Cχ * (Ct * Cw)) * (1 + 4 * j * 2 ^ j * CK)) with hP
  have hP0 : 0 ≤ P := by positivity
  have hT : (1 : ℝ) + (2 * j : ℕ) * (2 * 2 ^ j * (CK * ρ)) ≤ (1 + 4 * j * 2 ^ j * CK) * ρ := by
    push_cast
    nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg j) (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) j)) hCK]
  set T : ℝ := 1 + (2 * j : ℕ) * (2 * 2 ^ j * (CK * ρ)) with hTdef
  have hT0 : 0 ≤ T := by positivity
  have hB : 2 ^ j * D * (4 ^ j * (2 ^ j * (Cχ * L⁻¹) * (Ct * (Cw * ρ))) * T) ≤ P * L⁻¹ * ρ ^ 2 := by
    have : 2 ^ j * D * (4 ^ j * (2 ^ j * (Cχ * L⁻¹) * (Ct * (Cw * ρ))) * T) =
        (2 ^ j * D * (4 ^ j * (2 ^ j * Cχ * (Ct * Cw)))) * L⁻¹ * ρ * T := by ring
    rw [this]
    have h0 : 0 ≤ (2 ^ j * D * (4 ^ j * (2 ^ j * Cχ * (Ct * Cw)))) * L⁻¹ * ρ := by positivity
    calc _ ≤ (2 ^ j * D * (4 ^ j * (2 ^ j * Cχ * (Ct * Cw)))) * L⁻¹ * ρ * ((1 + 4 * j * 2 ^ j * CK) * ρ) :=
          mul_le_mul_of_nonneg_left hT h0
      _ = _ := by rw [hP]; ring
  have hB0 : 0 ≤ 2 ^ j * D * (4 ^ j * (2 ^ j * (Cχ * L⁻¹) * (Ct * (Cw * ρ))) * T) := by positivity
  have hsq := pow_le_pow_left₀ hB0 hB 2
  have hj : (0 : ℝ) ≤ j + 1 := by positivity
  calc _ ≤ ((j + 1 : ℝ)) * ((P * L⁻¹ * ρ ^ 2) ^ 2 * (2 * L) * e) := by
        refine mul_le_mul_of_nonneg_left ?_ hj
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsq (by positivity)) he
    _ = _ := by field_simp

theorem Fout_eq_YT (j : ℕ) {u v : ℝ → ℝ → ℂ} {t : ℝ} (hu : ContDiff ℝ ∞ (u t)) (hv : ContDiff ℝ ∞ (v t))
    {χ ϑ : ℝ → ℝ} (hc : CutoffProps χ ϑ) {L : ℝ} (hL : 0 < L) (S : ℝ) :
    Fout j u v χ L S t = fun x => Complex.I * (((weightA S x : ℝ) : ℂ) *
      YT j (Cbar (Ncanon j) (truncL ϑ L (u t)) (truncL ϑ L (v t))) (fun y => χ (y / L))
        (truncL ϑ L (fun y => u t y - v t y)) x) := by
  obtain ⟨hχ, hϑ, -, -, -, -, hχs, hϑ1, -⟩ := hc
  funext x
  unfold Fout
  congr 3
  have hχL : ContDiff ℝ ∞ (fun y => χ (y / L)) := hχ.comp (contDiff_id.div_const L)
  rw [← commAvg_trunc_eq j ϑ hϑ hϑ1 χ hχ hχs hL hu hv x,
    commAvg_eq_YT j (truncL_smooth hϑ L hu) (truncL_smooth hϑ L hv) hχL (hu.sub hv) x]
  unfold YT
  simp only [leibTail_trunc_eq ϑ hϑ1 χ hχs hL (fun y => u t y - v t y)]


theorem Fout_family {j : ℕ} (hj : 1 ≤ j) {a b : ℝ} {u v : ℝ → ℝ → ℂ} (hH : HI14Hyp j a b u v) {χ ϑ : ℝ → ℝ}
    (hc : CutoffProps χ ϑ) (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∀ L : ℕ, 1 ≤ L → ∀ S : ℝ, 1 ≤ S → ∀ t ∈ Set.Icc a b,
      lineSobolevNormSq j (Fout j u v χ L S t) ≤ Q * (L : ℝ) ^ ε * ((L : ℝ)⁻¹ * Real.exp (-((L : ℝ) / S))) := by
  have hsm := hyp_slice hH
  have hsub := hH.2
  have hε1 : 0 < ε / 4 := by positivity
  have hc' : CutoffProps χ ϑ := hc
  obtain ⟨hχ, hϑ, -, -, -, hχ1, hχs, hϑ1, hϑs⟩ := hc
  obtain ⟨Cw, hCw0, hCw⟩ := WL_subpoly j a b u v hsm
    (fun m hm => hsub m (by omega)) (ε / 4) hε1
  obtain ⟨CK, hCK0, hCK⟩ := KL_subpoly_j j hj ϑ hϑ hϑs a b u v hsm
    (fun m hm => hsub m (by omega)) (Ncanon j) (Ncanon_spec j).1 (ε / 4) hε1
  obtain ⟨Cχ, hCχ0, hCχ⟩ := hX_of_cutoff j χ hχ hχs
  obtain ⟨Ct, hCt0, hCt⟩ := hY_of_trunc j ϑ hϑ hϑs
  choose Dw hDw0 hDw using weight_iter_bound
  set D : ℝ := ∑ k ∈ Finset.range (j + 1), Dw k with hDdef
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun k _ => hDw0 k
  set P : ℝ := 2 ^ j * D * (4 ^ j * (2 ^ j * Cχ * (Ct * (Cw * (2 : ℝ) ^ (ε / 4)))) * (1 + 4 * j * 2 ^ j * CK)) with hP
  refine ⟨(j + 1 : ℝ) * 2 * P ^ 2, by positivity, ?_⟩
  intro L hLn S hS t ht
  have hL : (1 : ℝ) ≤ L := by exact_mod_cast hLn
  have hL0 : (0 : ℝ) < L := by linarith
  obtain ⟨hu, hv⟩ := hsm t ht
  have hq := truncL_smooth hϑ (L : ℝ) hu
  have hr := truncL_smooth hϑ (L : ℝ) hv
  have hw : ContDiff ℝ ∞ (fun y => u t y - v t y) := hu.sub hv
  have hwL := truncL_smooth hϑ (L : ℝ) hw
  have hχL : ContDiff ℝ ∞ (fun y => χ (y / (L : ℝ))) := hχ.comp (contDiff_id.div_const _)
  rw [Fout_eq_YT j hu hv hc' hL0 S]
  set ρ : ℝ := (L : ℝ) ^ (ε / 4) with hρ
  have hρ1 : 1 ≤ ρ := Real.one_le_rpow hL hε1.le
  have h2L : (2 * (L : ℝ)) ^ (ε / 4) = (2 : ℝ) ^ (ε / 4) * ρ := Real.mul_rpow (by norm_num) hL0.le
  have hBw : 0 ≤ Cw * (2 * (L : ℝ)) ^ (ε / 4) := mul_nonneg hCw0 (Real.rpow_nonneg (by positivity) _)
  have hY := hCt (L : ℝ) hL (fun y => u t y - v t y) hw _ hBw (fun i hi x hx =>
    hCw (2 * (L : ℝ)) (by linarith) t ht x (by rw [abs_le] at hx ⊢; constructor <;> linarith [hx.1, hx.2]) i (by omega))
  have hCfK : ∀ ν, ν < 2 * j - 1 → ∀ i, i ≤ j → ∀ x,
      ‖iteratedDeriv i (Cbar (Ncanon j) (truncL ϑ L (u t)) (truncL ϑ L (v t)) ν) x‖ ≤ CK * ρ := by
    intro ν hν i hi x
    exact Cbar_deriv_bound (Ncanon j) hq hr ν i (CK * ρ) (fun θ hθ y => hCK (L : ℝ) hL t ht θ hθ ν (by omega) i hi y) x
  have hDa : ∀ i, i ≤ j → ∀ x, |iteratedDeriv i (weightA S) x| ≤ D * weightA S x := by
    intro i hi x
    have h1 := (hDw i S hS x).1
    have h2 : Dw i ≤ D := Finset.single_le_sum (f := Dw) (fun k _ => hDw0 k) (Finset.mem_range.mpr (by omega))
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le)
  have hmain := Fout_abs j (Cf := Cbar (Ncanon j) (truncL ϑ L (u t)) (truncL ϑ L (v t)))
    (fun ν => Cbar_smooth (Ncanon j) hq hr ν) hCfK hχL hwL (Cχ * (L : ℝ)⁻¹) _ (by positivity)
    (mul_nonneg hCt0 hBw) (fun s h1 h2 => hCχ (L : ℝ) hL s h1 h2) hY (L : ℝ) S D hL (by linarith) hDa
    (fun x hx s hs => cutoff_deriv_zero_of_inner χ hχ1 s hs (L : ℝ) hL0 x hx)
    (fun x hx s _ => cutoff_deriv_zero_of_outer χ hχs s (L : ℝ) hL0 x hx)
  have hρ4 : ρ ^ 4 = (L : ℝ) ^ ε := by
    rw [hρ, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; congr 1; push_cast; ring
  rw [← hρ4]
  have harith := fout_arith j D Cχ Ct (Cw * (2 : ℝ) ^ (ε / 4)) CK ρ (L : ℝ) (Real.exp (-((L : ℝ) / S))) hD0 hCχ0 hCt0
    (mul_nonneg hCw0 (Real.rpow_nonneg (by norm_num) _)) hCK0 hρ1 hL (Real.exp_pos _).le
  have e : Cw * (2 * (L : ℝ)) ^ (ε / 4) = Cw * (2 : ℝ) ^ (ε / 4) * ρ := by rw [h2L]; ring
  rw [e] at hmain
  exact hmain.trans harith

#print axioms Fout_family

/-- `‖F_out‖²_{H^j} ≤ C_L L⁻¹ e^{-L/S}` with `C_L ≥ 1` subpolynomial (hard-chain's `FoutHjBound`). -/
theorem Fout_Hj_bound (j : ℕ) : FoutHjBound j := by
  intro a b hab u v hH χ ϑ hc
  by_cases hj : 1 ≤ j
  · obtain ⟨CL, h1, h2, h3⟩ := subpoly_of_family
      (fun (L : ℕ) (p : ℝ × ℝ) => 1 ≤ p.1 ∧ p.1 ≤ L ∧ p.2 ∈ Set.Icc a b)
      (fun L p => lineSobolevNormSq j (Fout j u v χ L p.1 p.2))
      (fun L p => (L : ℝ)⁻¹ * Real.exp (-((L : ℝ) / p.1)))
      (fun L p => by positivity)
      (fun ε hε => by
        obtain ⟨Q, hQ0, hQ⟩ := Fout_family hj hH hc ε hε
        exact ⟨Q, hQ0, fun L hL p hp => hQ L hL p.1 hp.1 p.2 hp.2.2⟩)
    refine ⟨CL, h1, h2, fun L hL S hS1 hSL t ht => ?_⟩
    have := h3 L hL (S, t) ⟨hS1, hSL, ht⟩
    simpa [mul_assoc] using this
  · have hj0 : j = 0 := by omega
    subst hj0
    refine ⟨fun _ => 1, fun _ => le_rfl, fun ε hε => ⟨1, fun L hL => ?_⟩, fun L hL S hS1 hSL t ht => ?_⟩
    · simpa using Real.one_le_rpow (by exact_mod_cast hL : (1 : ℝ) ≤ L) hε.le
    · obtain ⟨hu, hv⟩ := hyp_slice hH t ht
      have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
      have h0 : Fout 0 u v χ L S t = fun _ => 0 := by
        rw [Fout_eq_YT 0 hu hv hc hL0 S]
        funext x
        simp [YT, leibTail]
      rw [h0]
      have : lineSobolevNormSq 0 (fun _ => (0 : ℂ)) = 0 := by simp [lineSobolevNormSq]
      rw [this]; positivity

#print axioms Fout_Hj_bound


end NlsGge.InfiniteVolume.Hierarchy.LocalizationAssembly
end
