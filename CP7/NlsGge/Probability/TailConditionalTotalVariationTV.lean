import NlsGge.Probability.TailConditionalTotalVariationCentral
import NlsGge.Probability.TailConditionalTotalVariationConv
import NlsGge.Probability.TailConditionalTotalVariationAux

/-! PB-20 step R5 (owned by the PB-20 worker; generic helpers, not the main theorem).
* `integrable_toReal_one`: an ℝ≥0∞ density with lintegral one has integrable real part with integral one.
* `tv_formula`: for a normalized averaged density, `d_TV(K_n(y), p) = 1 - ∫ min(g_y, 1) dp` (every fibre).
* `per_x_limit`: for a point x with `∫ k0(Y0 ·, x) dP = 1`, `(knDens (Y_n ω) x).toReal → 1` for P-a.e. ω
  (PB-07 completed reverse-martingale limit, transported to P by `condExp_completed_ae` and `ae_of_ae_completed`,
  and identified with the averaged density by the disintegration identity and good fibres).
* `tv_convergence`: `d_TV → 0` P-a.e. (Fubini swap + dominated convergence) and in L¹(P). -/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace NlsGge.Probability

theorem integrable_toReal_one {α : Type*} [MeasurableSpace α] (μ : Measure α) {F : α → ℝ≥0∞}
    (hF : Measurable F) (h1 : ∫⁻ a, F a ∂μ = 1) :
    Integrable (fun a => (F a).toReal) μ ∧ ∫ a, (F a).toReal ∂μ = 1 := by
  have hfin : ∀ᵐ a ∂μ, F a < ∞ := ae_lt_top hF (by rw [h1]; exact ENNReal.one_ne_top)
  refine ⟨integrable_toReal_of_lintegral_ne_top hF.aemeasurable (by rw [h1]; exact ENNReal.one_ne_top), ?_⟩
  rw [integral_toReal hF.aemeasurable hfin, h1, ENNReal.toReal_one]

theorem tv_formula {Y E : Type*} [MeasurableSpace Y] [MeasurableSpace E] (p : Measure E) [IsProbabilityMeasure p]
    (kn : Y → E → ℝ≥0∞) (hkn : Measurable (Function.uncurry kn)) (y : Y)
    [IsMarkovKernel (knKernel p kn)] :
    probabilityTV (knKernel p kn y) p = 1 - ∫ x, min ((knDens p kn y x).toReal) 1 ∂p := by
  have hm : Measurable (fun x => knDens p kn y x) :=
    (knDens_measurable hkn).comp (measurable_const.prodMk measurable_id)
  have hfin : ∀ᵐ x ∂p, knDens p kn y x < ∞ :=
    ae_lt_top hm (by rw [knDens_lintegral_one kn y]; exact ENNReal.one_ne_top)
  have hI := integrable_toReal_one p hm (knDens_lintegral_one kn y)
  refine probabilityTV_eq_one_sub_integral_min p (knKernel p kn y) (fun x => (knDens p kn y x).toReal)
    hm.ennreal_toReal (fun x => ENNReal.toReal_nonneg) hI.1 hI.2 ?_
  intro D hD
  show (knKernel p kn y D).toReal = _
  rw [knKernel_apply hkn y hD]
  exact (integral_toReal hm.aemeasurable (ae_restrict_of_ae hfin)).symm

theorem per_x_limit {Ω E : Type*} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [MeasurableSpace E] {E' : ℕ → Type*} [∀ n, MeasurableSpace (E' n)] [∀ n, StandardBorelSpace (E' n)]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : (n : ℕ) → Ω → E' n) (hY : ∀ n, Measurable (Y n))
    (hdec : ∀ n, completedSigmaIn mΩ P (MeasurableSpace.comap (Y (n + 1)) inferInstance)
      ≤ completedSigmaIn mΩ P (MeasurableSpace.comap (Y n) inferInstance))
    (htriv : ∀ A : Set (Ωc mΩ P),
      @MeasurableSet (Ωc mΩ P) (⨅ n, completedSigmaIn mΩ P (MeasurableSpace.comap (Y n) inferInstance)) A →
        Pc mΩ P A = 0 ∨ Pc mΩ P A = 1)
    (k0 : E' 0 → E → ℝ≥0∞) (hk0 : Measurable (Function.uncurry k0))
    (p : Measure E) [IsProbabilityMeasure p]
    (hnorm : ∀ᵐ ω ∂P, ∫⁻ x, k0 (Y 0 ω) x ∂p = 1)
    (x : E) (hm1 : ∫⁻ ω, k0 (Y 0 ω) x ∂P = 1) :
    ∀ᵐ ω ∂P, Tendsto (fun n => (knDens p (knAvg (condDistrib (fun ω : Ω => ω) (Y n) P) (Y 0) k0)
      (Y n ω) x).toReal) atTop (𝓝 1) := by
  have hh : Measurable (fun ω => k0 (Y 0 ω) x) := hk0.comp ((hY 0).prodMk measurable_const)
  set z : Ω → ℝ := fun ω => (k0 (Y 0 ω) x).toReal with hz
  obtain ⟨hZint, hmean⟩ := integrable_toReal_one P hh hm1
  have hlim := tail_condExp_limit_completed P (fun n => MeasurableSpace.comap (Y n) inferInstance)
    (fun n => (hY n).comap_le) hdec htriv z hZint hmean
  have hcond : ∀ᵐ u ∂(Pc mΩ P), ∀ n, P[z | MeasurableSpace.comap (Y n) inferInstance] (id u)
      = condExp (completedSigmaIn mΩ P (MeasurableSpace.comap (Y n) inferInstance)) (Pc mΩ P)
          (fun v : Ωc mΩ P => z (id v)) u := by
    refine ae_all_iff.2 fun n => ?_
    exact condExp_completed_ae (MeasurableSpace.comap (Y n) inferInstance) P (hY n).comap_le z hZint
  have hS : ∀ᵐ ω ∂P, Tendsto (fun n => P[z | MeasurableSpace.comap (Y n) inferInstance] ω) atTop (𝓝 1) := by
    refine ae_of_ae_completed P {ω | Tendsto (fun n => P[z | MeasurableSpace.comap (Y n) inferInstance] ω) atTop (𝓝 1)} ?_
    filter_upwards [hlim, hcond] with u hu1 hu2
    exact Tendsto.congr (fun n => (hu2 n).symm) hu1
  have hid : ∀ n, ∀ᵐ ω ∂P, P[z | MeasurableSpace.comap (Y n) inferInstance] ω
      = (knDens p (knAvg (condDistrib (fun ω : Ω => ω) (Y n) P) (Y 0) k0) (Y n ω) x).toReal := by
    intro n
    have hΦm : Measurable (fun ω => ∫⁻ ω', k0 (Y 0 ω') x ∂(condDistrib (fun ω : Ω => ω) (Y n) P (Y n ω))) :=
      (hh.lintegral_kernel).comp (hY n)
    have hcI : ∫⁻ ω, (∫⁻ ω', k0 (Y 0 ω') x ∂(condDistrib (fun ω : Ω => ω) (Y n) P (Y n ω))) ∂P = 1 := by
      have h := lintegral_condDistrib_setLIntegral P (Y n) (hY n) (fun ω' => k0 (Y 0 ω') x) hh
        MeasurableSet.univ
      simp only [Set.preimage_univ, Measure.restrict_univ] at h
      rw [h, hm1]
    have hfinA : ∀ᵐ ω ∂P, ∫⁻ ω', k0 (Y 0 ω') x ∂(condDistrib (fun ω : Ω => ω) (Y n) P (Y n ω)) < ∞ :=
      ae_lt_top hΦm (by rw [hcI]; exact ENNReal.one_ne_top)
    have hcE := condExp_ae_eq_integral_condDistrib_id (hY n) hZint
    have hgood := good_fibre_ae P (Y n) (hY n) (Y 0) (hY 0) k0 hk0 p hnorm
    filter_upwards [hcE, hfinA, hgood] with ω hE hF hG
    rw [hE]
    have hk : knDens p (knAvg (condDistrib (fun ω : Ω => ω) (Y n) P) (Y 0) k0) (Y n ω) x
        = ∫⁻ ω', k0 (Y 0 ω') x ∂(condDistrib (fun ω : Ω => ω) (Y n) P (Y n ω)) := if_pos hG
    rw [hk]
    exact integral_toReal hh.aemeasurable (ae_lt_top hh hF.ne)
  have hall := ae_all_iff.2 hid
  filter_upwards [hS, hall] with ω hω1 hω2
  exact Tendsto.congr (fun n => hω2 n) hω1

theorem tv_convergence {Ω E : Type*} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [MeasurableSpace E] {E' : ℕ → Type*} [∀ n, MeasurableSpace (E' n)] [∀ n, StandardBorelSpace (E' n)]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : (n : ℕ) → Ω → E' n) (hY : ∀ n, Measurable (Y n))
    (hdec : ∀ n, completedSigmaIn mΩ P (MeasurableSpace.comap (Y (n + 1)) inferInstance)
      ≤ completedSigmaIn mΩ P (MeasurableSpace.comap (Y n) inferInstance))
    (htriv : ∀ A : Set (Ωc mΩ P),
      @MeasurableSet (Ωc mΩ P) (⨅ n, completedSigmaIn mΩ P (MeasurableSpace.comap (Y n) inferInstance)) A →
        Pc mΩ P A = 0 ∨ Pc mΩ P A = 1)
    (k0 : E' 0 → E → ℝ≥0∞) (hk0 : Measurable (Function.uncurry k0))
    (p : Measure E) [IsProbabilityMeasure p]
    (hnorm : ∀ᵐ ω ∂P, ∫⁻ x, k0 (Y 0 ω) x ∂p = 1)
    (hxae : ∀ᵐ x ∂p, ∫⁻ ω, k0 (Y 0 ω) x ∂P = 1)
    [hM : ∀ n, IsMarkovKernel (knKernel p (knAvg (condDistrib (fun ω : Ω => ω) (Y n) P) (Y 0) k0))] :
    (∀ᵐ ω ∂P, Tendsto (fun n => probabilityTV
        (knKernel p (knAvg (condDistrib (fun ω : Ω => ω) (Y n) P) (Y 0) k0) (Y n ω)) p) atTop (𝓝 0)) ∧
    Tendsto (fun n => ∫ ω, probabilityTV
        (knKernel p (knAvg (condDistrib (fun ω : Ω => ω) (Y n) P) (Y 0) k0) (Y n ω)) p ∂P) atTop (𝓝 0) := by
  have hkn : ∀ n, Measurable (Function.uncurry (knAvg (condDistrib (fun ω : Ω => ω) (Y n) P) (Y 0) k0)) :=
    fun n => knAvg_uncurry_measurable (R := condDistrib (fun ω : Ω => ω) (Y n) P) (hY 0) hk0
  have hpx : ∀ᵐ x ∂p, ∀ᵐ ω ∂P, Tendsto (fun n => (knDens p (knAvg (condDistrib (fun ω : Ω => ω) (Y n) P)
      (Y 0) k0) (Y n ω) x).toReal) atTop (𝓝 1) := by
    filter_upwards [hxae] with x hx
    exact per_x_limit P Y hY hdec htriv k0 hk0 p hnorm x hx
  have hf : ∀ n, Measurable (fun q : Ω × E => (knDens p (knAvg (condDistrib (fun ω : Ω => ω) (Y n) P)
      (Y 0) k0) (Y n q.1) q.2).toReal) := fun n =>
    ((knDens_measurable (hkn n)).comp (((hY n).comp measurable_fst).prodMk measurable_snd)).ennreal_toReal
  have hswap := ae_convergence_swap P p (fun n ω x => (knDens p (knAvg (condDistrib (fun ω : Ω => ω) (Y n) P)
      (Y 0) k0) (Y n ω) x).toReal) hf hpx
  have hA : ∀ᵐ ω ∂P, Tendsto (fun n => probabilityTV
      (knKernel p (knAvg (condDistrib (fun ω : Ω => ω) (Y n) P) (Y 0) k0) (Y n ω)) p) atTop (𝓝 0) := by
    filter_upwards [hswap] with ω hω
    have hlim := tendsto_one_sub_integral_min_of_ae p (fun n x => (knDens p (knAvg
      (condDistrib (fun ω : Ω => ω) (Y n) P) (Y 0) k0) (Y n ω) x).toReal)
      (fun n => (((hf n).comp (measurable_const.prodMk measurable_id)))) (fun n x => ENNReal.toReal_nonneg) hω
    refine Tendsto.congr (fun n => ?_) hlim
    exact (tv_formula p (knAvg (condDistrib (fun ω : Ω => ω) (Y n) P) (Y 0) k0) (hkn n) (Y n ω)).symm
  have hmeasTV : ∀ n, Measurable (fun ω => probabilityTV
      (knKernel p (knAvg (condDistrib (fun ω : Ω => ω) (Y n) P) (Y 0) k0) (Y n ω)) p) := by
    intro n
    have hF : Measurable (fun q : E' n × E => min ((knDens p (knAvg (condDistrib (fun ω : Ω => ω) (Y n) P)
        (Y 0) k0) q.1 q.2).toReal) 1) :=
      ((knDens_measurable (hkn n)).ennreal_toReal).min measurable_const
    have hI : Measurable (fun y : E' n => ∫ x, min ((knDens p (knAvg (condDistrib (fun ω : Ω => ω) (Y n) P)
        (Y 0) k0) y x).toReal) 1 ∂p) :=
      (hF.stronglyMeasurable.integral_prod_right' (ν := p)).measurable
    have heq : (fun ω => probabilityTV
        (knKernel p (knAvg (condDistrib (fun ω : Ω => ω) (Y n) P) (Y 0) k0) (Y n ω)) p)
        = fun ω => 1 - ∫ x, min ((knDens p (knAvg (condDistrib (fun ω : Ω => ω) (Y n) P)
          (Y 0) k0) (Y n ω) x).toReal) 1 ∂p :=
      funext fun ω => tv_formula p (knAvg (condDistrib (fun ω : Ω => ω) (Y n) P) (Y 0) k0) (hkn n) (Y n ω)
    rw [heq]
    exact measurable_const.sub (hI.comp (hY n))
  exact ⟨hA, tendsto_integral_zero_of_ae P (fun n ω => probabilityTV
      (knKernel p (knAvg (condDistrib (fun ω : Ω => ω) (Y n) P) (Y 0) k0) (Y n ω)) p) hmeasTV
      (fun n ω => probabilityTV_nonneg _ _) (fun n ω => probabilityTV_le_one _ _) hA⟩

end NlsGge.Probability
