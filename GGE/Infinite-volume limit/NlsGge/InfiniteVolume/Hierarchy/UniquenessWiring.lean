import NlsGge.InfiniteVolume.Hierarchy.UniquenessCutoff
import NlsGge.InfiniteVolume.Hierarchy.UniquenessTransfer
import NlsGge.InfiniteVolume.Hierarchy.UniquenessComparison
import NlsGge.InfiniteVolume.Hierarchy.UniquenessExponent

/-!
# HI-01 wiring (hard-chain, round 54)

1. `localized_norm_transfer`: for `f = a_S χ(·/L)(u − v)` (literal HI-14 form),
   `Σ_k w_k ∫_ℝ |∂^k f|² ≤ C · Σ_k w_k ∫_{[−2L,2L]} |∂^k(u−v)|²`, uniformly in `S, L ≥ 1`, `0 ≤ h ≤ 1`

2. `HI14Statement`: the exact approved statement of HI-14 (`localized_hamiltonian_comparison`,

   restated verbatim (`hi14LineSobolevNormSq`, `hi14WeightA`, `hi14LocalizedDifference`).
3. `sup_tendsto_zero_of_gronwall`: the Grönwall-to-limit step (:448-482): for `z_L = y_L + e^{−κH_L}`,
   `y_L(t_*) = 0`, `|∂_t y_L| ≤ λ_L z_L` a.e. on `J` with `λ_L` integrable and `(1/H_L)∫_J λ_L → 0`,
   `H_L → ∞`: `y_L(t) → 0` for every `t ∈ J`.  The integrability of `λ_L` is an explicit hypothesis here
   (Terra r50 item: measurability/integrability of the Grönwall coefficient, to be discharged from the
   measurability of `E_L` when the skeleton is assembled).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace NlsGge.InfiniteVolume.Hierarchy.UniquenessGeneric

open NlsGge.InfiniteVolume.Hierarchy

/-! ## 1. the localized norm transfer -/

theorem tsupport_cutoff_subset {χ : ℝ → ℝ} (hχs : tsupport χ ⊆ Icc (-2) 2) {S L : ℝ} (hL : 0 < L) :
    tsupport (fun x => ((weightS S x : ℝ) : ℂ) * ((χ (x / L) : ℝ) : ℂ)) ⊆ Icc (-2 * L) (2 * L) := by
  refine closure_minimal (fun x hx => ?_) isClosed_Icc
  have hχx : χ (x / L) ≠ 0 := by
    intro h0; apply hx; simp [h0]
  have hmem := hχs (subset_tsupport χ (Function.mem_support.mpr hχx))
  rw [mem_Icc] at hmem ⊢
  constructor
  · have := (le_div_iff₀ hL).mp hmem.1; linarith
  · have := (div_le_iff₀ hL).mp hmem.2; linarith

theorem localized_norm_transfer {χ : ℝ → ℝ} (hχ : NlsGge.InfiniteVolume.Analysis.IsGevrey (3 / 2) χ)
    (hχs : tsupport χ ⊆ Icc (-2) 2) {aH : ℝ} (haH : 0 ≤ aH) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u v : ℝ → ℂ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u →
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) v → ∀ S L h : ℝ, 1 ≤ S → 1 ≤ L → 0 ≤ h → h ≤ 1 →
      ∑' k, NlsGge.InfiniteVolume.PositiveEnergy.weight 4 aH h k *
          ∫⁻ x, ENNReal.ofReal (‖iteratedDeriv k
            (fun x => ((weightS S x : ℝ) : ℂ) * ((χ (x / L) : ℝ) : ℂ) * (u x - v x)) x‖ ^ 2) ≤
        ENNReal.ofReal C * ∑' k, NlsGge.InfiniteVolume.PositiveEnergy.weight 4 aH h k *
          ∫⁻ x in Icc (-2 * L) (2 * L), ENNReal.ofReal (‖iteratedDeriv k (fun x => u x - v x) x‖ ^ 2) := by
  obtain ⟨G, hG0, hGs, hGb⟩ := cutoff_constant hχ
  refine ⟨(∑' k, G k / (k.factorial : ℝ) ^ 2) ^ 2, sq_nonneg _,
    fun u v hu hv S L h hS hL hh0 hh1 => ?_⟩
  have hL0 : 0 < L := by linarith
  obtain ⟨hcs, hcle⟩ := cutoff_constant_sum hG0 hGs hh0 hh1
  have hsmχ := hχ.1
  have hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x => ((weightS S x : ℝ) : ℂ) * ((χ (x / L) : ℝ) : ℂ)) := by
    have hw : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => ((weightS S x : ℝ) : ℂ)) := by
      have : (fun x => ((weightS S x : ℝ) : ℂ)) = fun x => Psi (S⁻¹ * x) := funext (weightS_eq_Psi S)
      rw [this]; exact contDiff_Psi.comp (contDiff_const.mul contDiff_id)
    exact hw.mul (Complex.ofRealCLM.contDiff.comp (hsmχ.comp (contDiff_id.div_const L)))
  have hz : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => u x - v x) := hu.sub hv
  have hgI : ∀ a x, x ∉ Icc (-2 * L) (2 * L) →
      iteratedDeriv a (fun x => ((weightS S x : ℝ) : ℂ) * ((χ (x / L) : ℝ) : ℂ)) x = 0 :=
    fun a x hx => iteratedDeriv_eq_zero_of_notMem _ a x fun h => hx (tsupport_cutoff_subset hχs hL0 h)
  have hT := cutoff_transfer haH hh0 hg hz measurableSet_Icc hgI G (fun a x => hGb S L hS hL a x) hcs
  refine hT.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le)
  have h0 : 0 ≤ ∑' a, h ^ a * G a / (a.factorial : ℝ) ^ 2 :=
    tsum_nonneg fun a => by have := hG0 a; positivity
  exact pow_le_pow_left₀ h0 hcle 2

/-! ## 2. HI-14's exact approved statement as a `Prop` -/

/-- HI-14 probe-local literal helper `lineSobolevNormSq` (verbatim) -/
def hi14LineSobolevNormSq (k : ℕ) (f : ℝ → ℂ) : ℝ :=
  ∑ m ∈ Finset.range (k + 1), ∫ x, ‖iteratedDeriv m f x‖ ^ 2

/-- HI-14 probe-local literal helper `weightA` (verbatim) -/
def hi14WeightA (S x : ℝ) : ℝ := Real.exp (-(Real.sqrt (1 + (x / S) ^ 2)) / 2)

/-- HI-14 probe-local literal helper `localizedDifference` (verbatim) -/
def hi14LocalizedDifference (χ : ℝ → ℝ) (L S : ℝ) (u v : ℝ → ℝ → ℂ) (t : ℝ) : ℝ → ℂ :=
  fun x => (hi14WeightA S x : ℂ) * (χ (x / L) : ℂ) * (u t x - v t x)

/-- Formal statement. -/
def HI14Statement : Prop :=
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
      ∃ χ ϑ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ ContDiff ℝ ∞ ϑ ∧
        NlsGge.InfiniteVolume.Analysis.IsGevrey (3 / 2) χ ∧
        (∀ x, χ x ∈ Set.Icc 0 1) ∧ (∀ x, ϑ x ∈ Set.Icc 0 1) ∧
        (∀ x ∈ Set.Icc (-1) 1, χ x = 1) ∧ tsupport χ ⊆ Set.Icc (-2) 2 ∧
        (∀ x ∈ Set.Icc (-3) 3, ϑ x = 1) ∧ tsupport ϑ ⊆ Set.Icc (-4) 4 ∧
        ∃ CL : ℕ → ℝ, (∀ L, 1 ≤ CL L) ∧
          (∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ L : ℕ, 1 ≤ L → CL L ≤ K * (L : ℝ) ^ ε) ∧
          ∀ L : ℕ, 1 ≤ L → ∀ S : ℝ, 1 ≤ S → S ≤ L →
            ∃ y : ℝ → ℝ, ContDiffOn ℝ 1 y (Set.Icc a b) ∧ ∀ t ∈ Set.Icc a b,
              let f := hi14LocalizedDifference χ L S u v t
              0 ≤ y t ∧
              cj * hi14LineSobolevNormSq j f ≤ y t ∧ y t ≤ CL L * hi14LineSobolevNormSq j f ∧
              |derivWithin y (Set.Icc a b) t| ≤
                CL L * y t + CL L / S * Real.sqrt (y t) * Real.sqrt (hi14LineSobolevNormSq (3 * j - 1) f) +
                  CL L * (L : ℝ)⁻¹ * Real.exp (-((L : ℝ) / S))

theorem hi14LocalizedDifference_eq (χ : ℝ → ℝ) (L S : ℝ) (u v : ℝ → ℝ → ℂ) (t : ℝ) :
    hi14LocalizedDifference χ L S u v t =
      fun x => ((weightS S x : ℝ) : ℂ) * ((χ (x / L) : ℝ) : ℂ) * (u t x - v t x) := rfl

/-! ## 3. Grönwall to the limit -/

theorem sup_tendsto_zero_of_gronwall {a b tstar κ : ℝ} (hab : a < b) (hκ : 0 < κ)
    (hts : tstar ∈ Icc a b) (y lam : ℕ → ℝ → ℝ) (H : ℕ → ℝ)
    (hH : Tendsto H atTop atTop)
    (hy : ∀ L, ContDiffOn ℝ 1 (y L) (Icc a b)) (hy0 : ∀ L, ∀ t ∈ Icc a b, 0 ≤ y L t)
    (hys : ∀ L, y L tstar = 0)
    (hlam : ∀ L, IntegrableOn (lam L) (Icc a b))
    (hd : ∀ L, ∀ᵐ t ∂volume, t ∈ Icc a b →
      |derivWithin (y L) (Icc a b) t| ≤ lam L t * (y L t + Real.exp (-κ * H L)))
    (hint : Tendsto (fun L => (∫ t in Icc a b, lam L t) / H L) atTop (𝓝 0)) :
    ∀ t ∈ Icc a b, Tendsto (fun L => y L t) atTop (𝓝 0) := by
  intro t ht
  -- `z_L = y_L + ε_L`
  have hz : ∀ L, y L t ≤ Real.exp (-κ * H L) * Real.exp (∫ s in Icc a b, lam L s) := by
    intro L
    set ε := Real.exp (-κ * H L) with hε
    have hε0 : 0 < ε := Real.exp_pos _
    have hzd : ContDiffOn ℝ 1 (fun s => y L s + ε) (Icc a b) := (hy L).add contDiffOn_const
    have hzpos : ∀ s ∈ Icc a b, 0 < y L s + ε := fun s hs => by linarith [hy0 L s hs]
    have hder : ∀ s ∈ Icc a b, derivWithin (fun s => y L s + ε) (Icc a b) s =
        derivWithin (y L) (Icc a b) s := fun s hs => by
      rw [derivWithin_add_const]
    have hle : ∀ᵐ s ∂volume, s ∈ Icc a b →
        |derivWithin (fun s => y L s + ε) (Icc a b) s| ≤ lam L s * (y L s + ε) := by
      filter_upwards [hd L] with s hs hsJ
      rw [hder s hsJ]; exact hs hsJ
    have hg := le_mul_exp_integral_of_abs_derivWithin_le hab hzd hzpos (hlam L) hle tstar hts t ht
    simp only [hys L, zero_add] at hg
    linarith [hy0 L t ht]
  -- `−κH + ∫λ ≤ −κH/2` eventually, and `H → ∞`
  have hev : ∀ᶠ L in atTop, y L t ≤ Real.exp (-(κ / 2) * H L) := by
    have h1 : ∀ᶠ L in atTop, (∫ s in Icc a b, lam L s) / H L < κ / 2 :=
      hint.eventually (gt_mem_nhds (by linarith))
    have h2 : ∀ᶠ L in atTop, 0 < H L := hH.eventually (eventually_gt_atTop 0)
    filter_upwards [h1, h2] with L h1 h2
    have h3 : ∫ s in Icc a b, lam L s ≤ κ / 2 * H L := by
      rw [div_lt_iff₀ h2] at h1; linarith
    calc y L t ≤ Real.exp (-κ * H L) * Real.exp (∫ s in Icc a b, lam L s) := hz L
      _ = Real.exp (-κ * H L + ∫ s in Icc a b, lam L s) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-(κ / 2) * H L) := Real.exp_le_exp.mpr (by linarith)
  have hlim : Tendsto (fun L => Real.exp (-(κ / 2) * H L)) atTop (𝓝 0) := by
    have : Tendsto (fun L => -(κ / 2) * H L) atTop atBot :=
      hH.const_mul_atTop_of_neg (by linarith)
    exact Real.tendsto_exp_atBot.comp this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ hev
  exact Eventually.of_forall fun L => hy0 L t ht

end NlsGge.InfiniteVolume.Hierarchy.UniquenessGeneric
