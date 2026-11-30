import NlsGge.InfiniteVolume.Hierarchy.LocalizationFinalNum
import NlsGge.InfiniteVolume.Hierarchy.LocalizationFinFinal

/-!
# HI-14 `lemma:HI-14` — `localized_hamiltonian_comparison` (hard-chain, round 68)


`CP7HI14Probe.localizedDifference` restated verbatim (`lineSobolevNormSq`, `weightA` are the existing literal helpers).

Proof: `c_j` from `deriv_time_bound` (only `j`); cutoffs from `exists_hi14_cutoffs`; `K_L`, `Kt_L` as suprema of the
uniform coefficient bounds (`Cbar_KL_bound`, `CbarDot_Kt_bound`, `exists_sup_subpoly`); `Q₁, Q₂` from static's
`Fout_Hj_bound`, `Fin_Hj_bound`; for each `L, S` the modified energy `y = ⟪A f, f⟫ + M ‖f‖²` from `local_energy_C1`
(`C¹`, derivative `dE` near `J`, all objects equal to the original ones on `J`); per time `deriv_time_bound` and
`final_numeric`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ContDiff RealInnerProductSpace

namespace NlsGge.InfiniteVolume.Hierarchy.CP7HI14Probe

/-- `f = a_S χ(x/L)(u − v)` at time `t` -/
def localizedDifference (χ : ℝ → ℝ) (L S : ℝ) (u v : ℝ → ℝ → ℂ) (t : ℝ) : ℝ → ℂ :=
  fun x => (weightA S x : ℂ) * (χ (x / L) : ℂ) * (u t x - v t x)

end NlsGge.InfiniteVolume.Hierarchy.CP7HI14Probe

namespace NlsGge.InfiniteVolume.Hierarchy

open CP7HI14Probe NlsGge.InfiniteVolume.Analysis LocalizationModel LocalizationAssembly

theorem locF_eq_localizedDifference (u v : ℝ → ℝ → ℂ) (χ : ℝ → ℝ) (L S t : ℝ) :
    locF u v χ L S t = localizedDifference χ L S u v t := by
  funext x
  simp only [locF, mulR, localizedDifference, Complex.ofReal_mul]

theorem localized_hamiltonian_comparison :
    ∀ j : ℕ, 1 ≤ j → ∃ cj : ℝ, 0 < cj ∧
    ∀ (a b : ℝ), a ≤ b → ∀ (u v : ℝ → ℝ → ℂ),
      (∃ δ : ℝ, 0 < δ ∧
        ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => u p.1 p.2) (Set.Ioo (a - δ) (b + δ) ×ˢ Set.univ) ∧
        ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => v p.1 p.2) (Set.Ioo (a - δ) (b + δ) ×ˢ Set.univ) ∧
        ∀ t ∈ Set.Ioo (a - δ) (b + δ), ∀ x : ℝ,
          HasDerivAt (fun s => u s x) (hiGenerator j (u t) x) t ∧
          HasDerivAt (fun s => v s x) (hiGenerator j (v t) x) t) →
      (∀ m : ℕ, m ≤ 5 * j - 3 → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ t ∈ Set.Icc a b, ∀ x : ℝ,
        ‖iteratedDeriv m (u t) x‖ ≤ C * (1 + x ^ 2) ^ (ε / 2) ∧
        ‖iteratedDeriv m (v t) x‖ ≤ C * (1 + x ^ 2) ^ (ε / 2)) →
      ∃ χ ϑ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ ContDiff ℝ ∞ ϑ ∧ IsGevrey (3 / 2) χ ∧
        (∀ x, χ x ∈ Set.Icc 0 1) ∧ (∀ x, ϑ x ∈ Set.Icc 0 1) ∧
        (∀ x ∈ Set.Icc (-1) 1, χ x = 1) ∧ tsupport χ ⊆ Set.Icc (-2) 2 ∧
        (∀ x ∈ Set.Icc (-3) 3, ϑ x = 1) ∧ tsupport ϑ ⊆ Set.Icc (-4) 4 ∧
        ∃ CL : ℕ → ℝ, (∀ L, 1 ≤ CL L) ∧
          (∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ L : ℕ, 1 ≤ L → CL L ≤ K * (L : ℝ) ^ ε) ∧
          ∀ L : ℕ, 1 ≤ L → ∀ S : ℝ, 1 ≤ S → S ≤ L →
            ∃ y : ℝ → ℝ, ContDiffOn ℝ 1 y (Set.Icc a b) ∧ ∀ t ∈ Set.Icc a b,
              let f := localizedDifference χ L S u v t
              0 ≤ y t ∧
              cj * lineSobolevNormSq j f ≤ y t ∧ y t ≤ CL L * lineSobolevNormSq j f ∧
              |derivWithin y (Set.Icc a b) t| ≤
                CL L * y t + CL L / S * Real.sqrt (y t) * Real.sqrt (lineSobolevNormSq (3 * j - 1) f) +
                  CL L * (L : ℝ)⁻¹ * Real.exp (-((L : ℝ) / S)) := by
  intro j hj
  obtain ⟨cj, C', Cr, Cr', Cc, Cp, hcj, hC', hCr, hCr', hCc, hCp, hDB⟩ := deriv_time_bound j hj
  refine ⟨cj, hcj, fun a b hab u v h1 h2 => ?_⟩
  have hH : HI14Hyp j a b u v := ⟨h1, h2⟩
  obtain ⟨χ, ϑ, hχ, hϑ, hG, hχ01, hϑ01, hχ1, hχs, hϑ1, hϑs⟩ := exists_hi14_cutoffs
  have hcut : CutoffProps χ ϑ := ⟨hχ, hϑ, hG, hχ01, hϑ01, hχ1, hχs, hϑ1, hϑs⟩
  have hsm := hyp_slice hH
  obtain ⟨KL, hKLsp, hKL1, hKLb⟩ := exists_sup_subpoly
    (fun L r => ∃ t ∈ Icc a b, ∃ ν, ν + 2 ≤ 2 * j ∧ ∃ b', b' ≤ j - 1 ∧ ∃ x : ℝ,
      r = ‖iteratedDeriv b' (Cbar (Ncanon j) (truncL ϑ (L : ℝ) (u t)) (truncL ϑ (L : ℝ) (v t)) ν) x‖)
    (fun ε hε => by
      obtain ⟨C, hC0, hC⟩ := Cbar_KL_bound j hj hH hϑ hϑs ε hε
      refine ⟨C, hC0, fun L hL r hr => ?_⟩
      obtain ⟨t, ht, ν, hν, b', hb', x, rfl⟩ := hr
      exact hC L (by exact_mod_cast hL) t ht ν hν b' hb' x)
  obtain ⟨Kt, hKtsp, hKt1, hKtb⟩ := exists_sup_subpoly
    (fun L r => ∃ t ∈ Icc a b, ∃ ν, ν + 2 ≤ 2 * j ∧ ∃ b', b' ≤ j - 1 ∧ ∃ x : ℝ,
      r = ‖iteratedDeriv b' (CbarDot (Ncanon j) ϑ (L : ℝ) u v (fun s => hiGenerator j (u s))
        (fun s => hiGenerator j (v s)) t ν) x‖)
    (fun ε hε => by
      obtain ⟨C, hC0, hC⟩ := CbarDot_Kt_bound j hH hϑ hϑs ε hε
      refine ⟨C, hC0, fun L hL r hr => ?_⟩
      obtain ⟨t, ht, ν, hν, b', hb', x, rfl⟩ := hr
      exact hC L (by exact_mod_cast hL) t ht ν hν b' hb' x)
  obtain ⟨Q1, hQ11, hQ1s, hQ1⟩ := Fout_Hj_bound j a b hab u v hH χ ϑ hcut
  obtain ⟨Q2, hQ21, hQ2s, hQ2⟩ := Fin_Hj_bound j a b hab u v hH χ ϑ hcut
  have hc0 : 0 ≤ (Cp + 2 + C' * (Cr + 1) ^ j) / Real.sqrt cj := by
    have : 0 ≤ C' * (Cr + 1) ^ j := mul_nonneg (by linarith) (pow_nonneg (by linarith) _)
    positivity
  set c0 := (Cp + 2 + C' * (Cr + 1) ^ j) / Real.sqrt cj with hc0def
  have hSP := CLfun_SP j hcj (by linarith : (0 : ℝ) ≤ C') hCr.le hCr'.le hCc.le hc0 hKLsp hKtsp
    (SP.of_subpoly hQ11 hQ1s) (SP.of_subpoly hQ21 hQ2s)
  set CL := CLfun j cj C' Cr Cr' Cc c0 KL Kt Q1 Q2 with hCLdef
  -- nonnegativity of the pieces and the comparison of `CL` with each piece
  have hpieces : ∀ L : ℕ, 1 ≤ CL L ∧
      2 + (Cr + 1) * KL L + C' * ((Cr + 1) * KL L) ^ j ≤ CL L ∧
      (Cr' * Kt L + Cc * (2 * KL L) * (1 + C' * ((Cr + 1) * KL L) ^ j)) / cj + c0 * KL L ^ j ≤ CL L ∧
      2 * (c0 * KL L ^ j) * Q1 L ≤ CL L ∧ 2 * Real.sqrt 2 * (c0 * KL L ^ j) * Q2 L ≤ CL L := by
    intro L
    have hK0 : 0 ≤ KL L := le_trans zero_le_one (hKL1 L)
    have hKt0 : 0 ≤ Kt L := le_trans zero_le_one (hKt1 L)
    have hq1 : 0 ≤ Q1 L := le_trans zero_le_one (hQ11 L)
    have hq2 : 0 ≤ Q2 L := le_trans zero_le_one (hQ21 L)
    have hK1 : 0 ≤ (Cr + 1) * KL L := mul_nonneg (by linarith) hK0
    have hK1j : 0 ≤ C' * ((Cr + 1) * KL L) ^ j := mul_nonneg (by linarith) (pow_nonneg hK1 _)
    have hA : 0 ≤ cj⁻¹ * (Cr' * Kt L + Cc * (2 * KL L) * (1 + C' * ((Cr + 1) * KL L) ^ j)) := by
      have : 0 ≤ Cc * (2 * KL L) * (1 + C' * ((Cr + 1) * KL L) ^ j) :=
        mul_nonneg (mul_nonneg hCc.le (by linarith)) (by linarith)
      have : 0 ≤ Cr' * Kt L := mul_nonneg hCr'.le hKt0
      positivity
    have hB : 0 ≤ c0 * KL L ^ j := mul_nonneg hc0 (pow_nonneg hK0 _)
    have hBQ1 : 0 ≤ 2 * (c0 * KL L ^ j) * Q1 L := by positivity
    have hBQ2 : 0 ≤ 2 * Real.sqrt 2 * (c0 * KL L ^ j) * Q2 L := by positivity
    have hdiv : (Cr' * Kt L + Cc * (2 * KL L) * (1 + C' * ((Cr + 1) * KL L) ^ j)) / cj =
        cj⁻¹ * (Cr' * Kt L + Cc * (2 * KL L) * (1 + C' * ((Cr + 1) * KL L) ^ j)) := by
      rw [div_eq_inv_mul]
    have hCLe : CL L = 1 + (2 + (Cr + 1) * KL L + C' * ((Cr + 1) * KL L) ^ j) +
        (cj⁻¹ * (Cr' * Kt L + Cc * (2 * KL L) * (1 + C' * ((Cr + 1) * KL L) ^ j)) + c0 * KL L ^ j) +
        2 * (c0 * KL L ^ j) * Q1 L + 2 * Real.sqrt 2 * (c0 * KL L ^ j) * Q2 L := rfl
    rw [hdiv, hCLe]
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  refine ⟨χ, ϑ, hχ, hϑ, hG, hχ01, hϑ01, hχ1, hχs, hϑ1, hϑs, CL, fun L => (hpieces L).1, hSP.2, ?_⟩
  intro L hL S hS1 hSL
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have hS0 : 0 < S := by linarith
  set M := 1 + C' * ((Cr + 1) * KL L) ^ j with hMdef
  obtain ⟨δ', hδ', f, F, A, A', -, -, hC1, hloc⟩ :=
    local_energy_C1 j hab hH hϑ hϑ1 hχ hχs hL0 S M
  refine ⟨yE A f M, hC1.contDiffOn, fun t ht => ?_⟩
  have ht' : t ∈ Ioo (a - δ') (b + δ') := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨hfeq, hFeq, hAeq, hA'eq, hder⟩ := hloc t ht'
  obtain ⟨hut, hvt⟩ := hsm t ht
  have hq := truncL_smooth hϑ (L : ℝ) hut
  have hr := truncL_smooth hϑ (L : ℝ) hvt
  have hAop : ∀ g, A t g = opSC j (Cbar (Ncanon j) (truncL ϑ L (u t)) (truncL ϑ L (v t)))
      (Cbar_smooth (Ncanon j) hq hr) g := fun g => fn_injective (by rw [hAeq g, fn_opSC])
  have hA'op : ∀ g, A' t g = remSC j (CbarDot (Ncanon j) ϑ L u v (fun s => hiGenerator j (u s))
      (fun s => hiGenerator j (v s)) t) (CbarDot_orig_smooth j hϑ L hut hvt) g :=
    fun g => fn_injective (by rw [hA'eq g, fn_remSC])
  have hKb : ∀ ν, ν + 2 ≤ 2 * j → ∀ b', b' ≤ j - 1 → ∀ x,
      ‖iteratedDeriv b' (Cbar (Ncanon j) (truncL ϑ L (u t)) (truncL ϑ L (v t)) ν) x‖ ≤ KL L :=
    fun ν hν b' hb' x => hKLb L hL _ ⟨t, ht, ν, hν, b', hb', x, rfl⟩
  have hKtb : ∀ ν, ν + 2 ≤ 2 * j → ∀ b', b' ≤ j - 1 → ∀ x,
      ‖iteratedDeriv b' (CbarDot (Ncanon j) ϑ L u v (fun s => hiGenerator j (u s))
        (fun s => hiGenerator j (v s)) t ν) x‖ ≤ Kt L :=
    fun ν hν b' hb' x => hKtb L hL _ ⟨t, ht, ν, hν, b', hb', x, rfl⟩
  obtain ⟨hlo, hhi, hd⟩ := hDB (KL L) (hKL1 L) (Kt L) (le_trans zero_le_one (hKt1 L)) _ _
    (Cbar_smooth (Ncanon j) hq hr) (CbarDot_orig_smooth j hϑ L hut hvt) hKb hKtb (f t) (F t)
  have hyE : yE A f M t = ⟪opSC j (Cbar (Ncanon j) (truncL ϑ L (u t)) (truncL ϑ L (v t)))
      (Cbar_smooth (Ncanon j) hq hr) (f t), f t⟫ + M * ⟪f t, f t⟫ := by
    simp only [yE, hAop]
  have hdE : dE A A' f F M t = ⟪remSC j (CbarDot (Ncanon j) ϑ L u v (fun s => hiGenerator j (u s))
      (fun s => hiGenerator j (v s)) t) (CbarDot_orig_smooth j hϑ L hut hvt) (f t), f t⟫ +
      M * ⟪f t, J0SC (opSC j (Cbar (Ncanon j) (truncL ϑ L (u t)) (truncL ϑ L (v t)))
        (Cbar_smooth (Ncanon j) hq hr) (f t)) - opSC j (Cbar (Ncanon j) (truncL ϑ L (u t)) (truncL ϑ L (v t)))
        (Cbar_smooth (Ncanon j) hq hr) (J0SC (f t))⟫ +
      2 * ⟪opSC j (Cbar (Ncanon j) (truncL ϑ L (u t)) (truncL ϑ L (v t)))
        (Cbar_smooth (Ncanon j) hq hr) (f t) + M • f t, F t⟫ := by
    simp only [dE, hAop, hA'op]
  rw [← hyE] at hlo hhi hd
  rw [← hdE] at hd
  -- the approved localized difference
  have hfn : fn (f t) = localizedDifference χ L S u v t := hfeq.trans (locF_eq_localizedDifference u v χ L S t)
  dsimp only
  rw [← hfn]
  have hHn : 0 ≤ lineSobolevNormSq j (fn (f t)) :=
    Finset.sum_nonneg fun m _ => integral_nonneg fun x => by positivity
  have hH3n : 0 ≤ lineSobolevNormSq (3 * j - 1) (fn (f t)) :=
    Finset.sum_nonneg fun m _ => integral_nonneg fun x => by positivity
  obtain ⟨hp1, hp2, hp3, hp4, hp5⟩ := hpieces L
  have hy0 : 0 ≤ yE A f M t := le_trans (mul_nonneg hcj.le hHn) hlo
  -- the derivative within `J`
  have hdw : |derivWithin (yE A f M) (Icc a b) t| ≤ |dE A A' f F M t| := by
    by_cases hU : UniqueDiffWithinAt ℝ (Icc a b) t
    · rw [hder.hasDerivWithinAt.derivWithin hU]
    · rw [derivWithin_zero_of_not_uniqueDiffWithinAt hU, abs_zero]; exact abs_nonneg _
  -- the forcing
  obtain ⟨hFo, hFov⟩ := Fout_smooth_vanish j hut hvt hcut hL0 S
  have hFoc : HasCompactSupport (Fout j u v χ L S t) := hasCompactSupport_of_vanish hFov
  have hFin_eq : LocalizationAssembly.Fin j u v χ L S t = fun x => fn (F t) x - Fout j u v χ L S t x := by
    funext x; rw [hFeq x]; ring
  have hFi : ContDiff ℝ ∞ (LocalizationAssembly.Fin j u v χ L S t) := by
    rw [hFin_eq]; exact (fn_smooth (F t)).sub hFo
  have hFic : HasCompactSupport (LocalizationAssembly.Fin j u v χ L S t) := by
    rw [hFin_eq]; exact (fn_cpt (F t)).sub hFoc
  have hFsum : fn (F t) = fun x => Fout j u v χ L S t x + LocalizationAssembly.Fin j u v χ L S t x :=
    funext hFeq
  have hHF : lineSobolevNormSq j (fn (F t)) ≤
      2 * (Q1 L * ((L : ℝ)⁻¹ * Real.exp (-((L : ℝ) / S)))) +
        2 * ((Q2 L / S) ^ 2 * lineSobolevNormSq (3 * j - 1) (fn (f t))) := by
    rw [hFsum]
    have h1 := lineSobolev_add_le j hFo hFoc hFi hFic
    have h2 := hQ1 L hL S hS1 hSL t ht
    have h3 := hQ2 L hL S hS1 hSL t ht
    rw [← hfeq] at h3
    rw [← mul_assoc]
    linarith
  have hHF0 : 0 ≤ lineSobolevNormSq j (fn (F t)) :=
    Finset.sum_nonneg fun m _ => integral_nonneg fun x => by positivity
  have hfinal := final_numeric (D := dE A A' f F M t) hy0 hH3n (by positivity) hS0
    (le_trans zero_le_one (hQ11 L)) (le_trans zero_le_one (hQ21 L)) (mul_nonneg hc0 (pow_nonneg
      (le_trans zero_le_one (hKL1 L)) _)) hHF0 hHF hd hp3 hp4 hp5
  refine ⟨hy0, hlo, le_trans hhi (mul_le_mul_of_nonneg_right hp2 hHn), ?_⟩
  rw [mul_assoc (CL L) ((L : ℝ)⁻¹)]
  exact hdw.trans hfinal

end NlsGge.InfiniteVolume.Hierarchy
