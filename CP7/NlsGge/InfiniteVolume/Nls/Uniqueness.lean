import NlsGge.InfiniteVolume.Nls.Classes
import NlsGge.InfiniteVolume.Nls.Uniqueness.ShortInterval
import NlsGge.InfiniteVolume.Nls.Uniqueness.DilationClass
import NlsGge.InfiniteVolume.Nls.LocalNorms

/-!
# NS-15: the upper-exponent deterministic comparison


step (`Uniqueness.agree_on_short_interval`) gives a `δ > 0` such that agreement at one time of a
compact interval `J` with `|J| + ∫_J (g_u + g_v) < δ` propagates to all of `J`, in both time
directions.  The set of agreement times is closed (continuity) and open (around each agreement
time the integral of `1 + g_u + g_v` over a small interval is small); since it contains `t₀` and
`ℝ` is connected, it is all of `ℝ`.  This connectedness formulation replaces the source's explicit


# NS-01: cubic deterministic uniqueness

Source: `thm:NS-01` / `proof:NS-01`.  For `2 < p < 4`, certified NS-11 places both paths in the
`(4, 5/2, 1)` class (time densities `C g_u`, `C g_v`) and NS-15 applies there.  For `p ≥ 4` and
`b > 0`, the dilation `ũ(t,y) = b u(b²t,by)` (`Uniqueness.class_dilate`) moves both paths into the
`(p, a, 1)` class; they agree at `t₀/b²`, NS-15 identifies them, and the dilation is inverted.
-/

noncomputable section
open scoped ContDiff ENNReal NNReal Topology
open MeasureTheory Filter NlsGge.InfiniteVolume

namespace NlsGge.InfiniteVolume.Nls

theorem eq_of_same_field_upper_exponent
    (p a : ℝ) (hp : 4 ≤ p) (ha₀ : p / 2 < a) (ha₁ : a < p - 1)
    (u v : SmoothNlsPath) (hu : InAveragedEnergyClass p a 1 u)
    (hv : InAveragedEnergyClass p a 1 v) (t₀ : ℝ)
    (h₀ : evaluate t₀ u = evaluate t₀ v) : u = v := by
  obtain ⟨δ, hδ, hshort⟩ := Uniqueness.agree_on_short_interval p a hp (by linarith)
  obtain ⟨hsu, hEu, gu, hgu⟩ := hu
  obtain ⟨hsv, hEv, gv, hgv⟩ := hv
  set A : Set ℝ := {t | evaluate t u = evaluate t v} with hAdef
  have hAeq : A = ⋂ x : ℝ, {t | u.toFun (t, x) = v.toFun (t, x)} := by
    ext t
    simp only [hAdef, Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro h x
      exact congrArg (fun f : SmoothLocal => f.toFun x) h
    · intro h
      exact SmoothField.ext (funext h)
  have hcont : ∀ (w : SmoothNlsPath) (x : ℝ), Continuous fun t : ℝ => w.toFun (t, x) :=
    fun w x => w.contDiff.continuous.comp (continuous_id.prodMk continuous_const)
  have hclosed : IsClosed A := by
    rw [hAeq]
    exact isClosed_iInter fun x => isClosed_eq (hcont u x) (hcont v x)
  have hii : ∀ (g : ℝ → ℝ), LocallyIntegrable g volume → ∀ a b : ℝ,
      IntervalIntegrable g volume a b := fun g hg a b =>
    intervalIntegrable_iff.mpr ((hg.integrableOn_isCompact isCompact_uIcc).mono_set
      Set.uIoc_subset_uIcc)
  have hopen : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    intro s hs
    have hFu := intervalIntegral.continuous_primitive (hii gu hgu.2.1) s
    have hFv := intervalIntegral.continuous_primitive (hii gv hgv.2.1) s
    set H : ℝ → ℝ := fun ε => 2 * ε +
      ((∫ x in s..(s + ε), gu x) - ∫ x in s..(s - ε), gu x) +
      ((∫ x in s..(s + ε), gv x) - ∫ x in s..(s - ε), gv x) with hHdef
    have hHc : Continuous H := by
      have c1 : Continuous fun ε : ℝ => s + ε := continuous_const.add continuous_id
      have c2 : Continuous fun ε : ℝ => s - ε := continuous_const.sub continuous_id
      exact ((continuous_const.mul continuous_id).add
        ((hFu.comp c1).sub (hFu.comp c2))).add ((hFv.comp c1).sub (hFv.comp c2))
    have hH0 : H 0 = 0 := by simp [hHdef]
    have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), H ε < δ := by
      have := hHc.tendsto 0
      rw [hH0] at this
      exact this.eventually (gt_mem_nhds hδ)
    obtain ⟨ε, hεH, hε⟩ :=
      ((hev.filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))).exists
    have hε0 : (0 : ℝ) < ε := hε
    have hint : ∀ (g : ℝ → ℝ), LocallyIntegrable g volume →
        ∫ t in Set.Icc (s - ε) (s + ε), g t =
          (∫ x in s..(s + ε), g x) - ∫ x in s..(s - ε), g x := fun g hg => by
      rw [intervalIntegral.integral_interval_sub_left (hii g hg _ _) (hii g hg _ _),
        intervalIntegral.integral_of_le (by linarith), integral_Icc_eq_integral_Ioc]
    have hsmall : ((s + ε) - (s - ε)) + (∫ t in Set.Icc (s - ε) (s + ε), gu t) +
        (∫ t in Set.Icc (s - ε) (s + ε), gv t) < δ := by
      rw [hint gu hgu.2.1, hint gv hgv.2.1]
      have : H ε = 2 * ε + ((∫ x in s..(s + ε), gu x) - ∫ x in s..(s - ε), gu x) +
          ((∫ x in s..(s + ε), gv x) - ∫ x in s..(s - ε), gv x) := rfl
      linarith
    have hsub : Set.Icc (s - ε) (s + ε) ⊆ A := fun t ht =>
      hshort u v hsu hsv hEu hEv gu gv hgu hgv (s - ε) (s + ε) s (by linarith)
        ⟨by linarith, by linarith⟩ hs hsmall t ht
    exact Filter.mem_of_superset (Icc_mem_nhds (by linarith) (by linarith)) hsub
  have huniv : A = Set.univ := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨t₀, h₀⟩
  apply SmoothNlsPath.ext
  funext z
  have hz : z.1 ∈ A := huniv ▸ Set.mem_univ z.1
  exact congrArg (fun f : SmoothLocal => f.toFun z.2) hz

theorem eq_of_same_field_averagedEnergy
    (p a b : ℝ) (hp : 2 < p) (hb : 0 < b) (ha₀ : p / 2 < a) (ha₁ : a < p - 1)
    (u v : SmoothNlsPath) (hu : InAveragedEnergyClass p a b u)
    (hv : InAveragedEnergyClass p a b v) (t₀ : ℝ)
    (h₀ : evaluate t₀ u = evaluate t₀ v) : u = v := by
  rcases lt_or_ge p 4 with hp4 | hp4
  · obtain ⟨C, -, -, h11⟩ :=
      factorialFour_energy_le_lower_exponent_energy p a b hp hp4 (by linarith) hb
    have hcls : ∀ w : SmoothNlsPath, InAveragedEnergyClass p a b w →
        InAveragedEnergyClass 4 (5 / 2) 1 w := by
      intro w hw
      obtain ⟨hs, hE, g, hg⟩ := hw
      exact ⟨hs, (h11 w).1 hE, fun t => C * g t, (h11 w).2 g hg⟩
    exact eq_of_same_field_upper_exponent 4 (5 / 2) le_rfl (by norm_num) (by norm_num) u v
      (hcls u hu) (hcls v hv) t₀ h₀
  · have hb2 : b ^ 2 ≠ 0 := by positivity
    have hd := eq_of_same_field_upper_exponent p a hp4 ha₀ ha₁ (Uniqueness.dilate b u)
      (Uniqueness.dilate b v) (Uniqueness.class_dilate hb hu) (Uniqueness.class_dilate hb hv)
      (t₀ / b ^ 2) (by
        apply SmoothField.ext
        funext y
        show (b : ℂ) * u.toFun (b ^ 2 * (t₀ / b ^ 2), b * y) =
          (b : ℂ) * v.toFun (b ^ 2 * (t₀ / b ^ 2), b * y)
        have e : b ^ 2 * (t₀ / b ^ 2) = t₀ := by field_simp
        rw [e]
        congr 1
        exact congrArg (fun f : SmoothLocal => f.toFun (b * y)) h₀)
    apply SmoothNlsPath.ext
    funext z
    obtain ⟨s, x⟩ := z
    have h := congrArg (fun w : SmoothNlsPath => w.toFun (s / b ^ 2, x / b)) hd
    simp only [Uniqueness.dilate_apply] at h
    have e1 : b ^ 2 * (s / b ^ 2) = s := by field_simp
    have e2 : b * (x / b) = x := by field_simp
    rw [e1, e2] at h
    exact mul_left_cancel₀ (by exact_mod_cast hb.ne') h

end NlsGge.InfiniteVolume.Nls
