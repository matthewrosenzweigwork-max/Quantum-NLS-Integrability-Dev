import NlsGge.InfiniteVolume.Fields.SmoothTopology


/-!
# DEF-SMOOTH obligation O1: the metric `smoothMetric` is a complete metric for the declared topology

Companion of the admitted `Fields/Smooth.lean` (not edited) and of `Fields/SmoothTopology.lean`.

the `sSup` in `derivSupDist` is over a nonempty compact image; the series converges; metric axioms;
the metric topology equals the declared jet topology (`isOpen_iff_metric`, via first countability
and `tendsto_of_uniform`); completeness (`smoothMetric_complete`, termwise limits and
`hasDerivAt_of_tendstoLocallyUniformlyOn`); separability (`instSecondCountableSmoothLocal`).
-/

set_option autoImplicit false
open scoped ContDiff
open Filter Topology Set

namespace NlsGge.InfiniteVolume

namespace SmoothField

theorem contDiff_toFun (u : SmoothLocal) : ContDiff ℝ ∞ u.toFun :=
  contDiffOn_univ.mp (by simpa using u.contDiffOn)

theorem continuous_iteratedDeriv_toFun (u : SmoothLocal) (k : ℕ) :
    Continuous (iteratedDeriv k u.toFun) :=
  (contDiff_toFun u).continuous_iteratedDeriv k (by exact_mod_cast le_top)

/-- the integrand of `derivSupDist` -/
noncomputable def normDiff (u v : SmoothLocal) (p : ℕ × ℝ) : ℝ :=
  ‖iteratedDeriv p.1 u.toFun p.2 - iteratedDeriv p.1 v.toFun p.2‖

/-- the index set `{(k,x) | k ≤ n, |x| ≤ n}` -/
def idxSet (n : ℕ) : Set (ℕ × ℝ) := {p : ℕ × ℝ | p.1 ≤ n ∧ |p.2| ≤ n}

theorem idxSet_eq (n : ℕ) :
    idxSet n = (↑(Finset.range (n + 1)) : Set ℕ) ×ˢ Icc (-(n : ℝ)) n := by
  ext ⟨k, x⟩
  simp only [idxSet, mem_setOf_eq, mem_prod, Finset.coe_range, mem_Iio, mem_Icc, abs_le]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, h2, h3⟩

theorem isCompact_idxSet (n : ℕ) : IsCompact (idxSet n) := by
  rw [idxSet_eq]
  exact (Finset.range (n + 1)).finite_toSet.isCompact.prod isCompact_Icc

theorem continuous_normDiff (u v : SmoothLocal) : Continuous (normDiff u v) := by
  rw [continuous_prod_of_discrete_left]
  intro k
  unfold normDiff
  exact ((continuous_iteratedDeriv_toFun u k).sub (continuous_iteratedDeriv_toFun v k)).norm

theorem derivSupDist_eq (n : ℕ) (u v : SmoothLocal) :
    derivSupDist n u v = sSup (normDiff u v '' idxSet n) := rfl

theorem bddAbove_normDiff (n : ℕ) (u v : SmoothLocal) :
    BddAbove (normDiff u v '' idxSet n) :=
  ((isCompact_idxSet n).image (continuous_normDiff u v)).bddAbove

theorem nonempty_normDiff (n : ℕ) (u v : SmoothLocal) :
    (normDiff u v '' idxSet n).Nonempty :=
  ⟨_, ⟨(0, 0), by simp [idxSet], rfl⟩⟩

theorem le_derivSupDist {n : ℕ} (u v : SmoothLocal) {p : ℕ × ℝ} (hp : p ∈ idxSet n) :
    normDiff u v p ≤ derivSupDist n u v :=
  le_csSup (bddAbove_normDiff n u v) ⟨p, hp, rfl⟩

theorem derivSupDist_nonneg (n : ℕ) (u v : SmoothLocal) : 0 ≤ derivSupDist n u v :=
  Real.sSup_nonneg (by rintro _ ⟨p, _, rfl⟩; exact norm_nonneg _)

theorem derivSupDist_self (n : ℕ) (u : SmoothLocal) : derivSupDist n u u = 0 := by
  unfold derivSupDist
  have : (fun p : ℕ × ℝ => ‖iteratedDeriv p.1 u.toFun p.2 - iteratedDeriv p.1 u.toFun p.2‖) '' {p : ℕ × ℝ | p.1 ≤ n ∧ |p.2| ≤ n} = {0} := by
    ext r
    simp only [mem_image, mem_setOf_eq, sub_self, norm_zero, mem_singleton_iff]
    constructor
    · rintro ⟨p, _, rfl⟩; rfl
    · rintro rfl; exact ⟨(0, 0), by simp, rfl⟩
  rw [this, csSup_singleton]

theorem derivSupDist_comm (n : ℕ) (u v : SmoothLocal) : derivSupDist n u v = derivSupDist n v u := by
  unfold derivSupDist
  congr 1
  ext r; simp only [mem_image, norm_sub_rev]

theorem derivSupDist_triangle (n : ℕ) (u v w : SmoothLocal) :
    derivSupDist n u w ≤ derivSupDist n u v + derivSupDist n v w := by
  refine csSup_le (nonempty_normDiff n u w) ?_
  rintro _ ⟨p, hp, rfl⟩
  have h1 := le_derivSupDist u v hp
  have h2 := le_derivSupDist v w hp
  have : normDiff u w p ≤ normDiff u v p + normDiff v w p := by
    unfold normDiff
    calc ‖iteratedDeriv p.1 u.toFun p.2 - iteratedDeriv p.1 w.toFun p.2‖
        = ‖(iteratedDeriv p.1 u.toFun p.2 - iteratedDeriv p.1 v.toFun p.2) +
          (iteratedDeriv p.1 v.toFun p.2 - iteratedDeriv p.1 w.toFun p.2)‖ := by congr 1; ring
      _ ≤ _ := norm_add_le _ _
  show normDiff u w p ≤ derivSupDist n u v + derivSupDist n v w
  linarith

/-- the `n`-th term of the metric series -/
noncomputable def metricTerm (n : ℕ) (u v : SmoothLocal) : ℝ :=
  (1 / 2 : ℝ) ^ (n + 1) * min 1 (derivSupDist (n + 1) u v)

theorem metricTerm_nonneg (n : ℕ) (u v : SmoothLocal) : 0 ≤ metricTerm n u v :=
  mul_nonneg (by positivity) (le_min zero_le_one (derivSupDist_nonneg _ _ _))

theorem metricTerm_le (n : ℕ) (u v : SmoothLocal) : metricTerm n u v ≤ (1 / 2 : ℝ) ^ (n + 1) :=
  calc metricTerm n u v ≤ (1 / 2 : ℝ) ^ (n + 1) * 1 :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
    _ = _ := mul_one _

theorem summable_metricTerm (u v : SmoothLocal) : Summable (fun n => metricTerm n u v) :=
  Summable.of_nonneg_of_le (fun n => metricTerm_nonneg n u v) (fun n => metricTerm_le n u v)
    ((summable_geometric_two).mul_left (1 / 2) |>.congr fun n => by ring)

theorem smoothMetric_eq (u v : SmoothLocal) : smoothMetric u v = ∑' n, metricTerm n u v := rfl

theorem smoothMetric_nonneg (u v : SmoothLocal) : 0 ≤ smoothMetric u v :=
  tsum_nonneg fun n => metricTerm_nonneg n u v

theorem smoothMetric_self (u : SmoothLocal) : smoothMetric u u = 0 := by
  rw [smoothMetric_eq]
  have : ∀ n, metricTerm n u u = 0 := fun n => by
    simp [metricTerm, derivSupDist_self]
  simp [this]

theorem smoothMetric_comm (u v : SmoothLocal) : smoothMetric u v = smoothMetric v u := by
  simp only [smoothMetric_eq, metricTerm, derivSupDist_comm _ u v]

theorem metricTerm_triangle (n : ℕ) (u v w : SmoothLocal) :
    metricTerm n u w ≤ metricTerm n u v + metricTerm n v w := by
  unfold metricTerm
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h := derivSupDist_triangle (n + 1) u v w
  have a0 := derivSupDist_nonneg (n + 1) u v
  have b0 := derivSupDist_nonneg (n + 1) v w
  rcases le_total (derivSupDist (n + 1) u v) 1 with ha | ha <;>
  rcases le_total (derivSupDist (n + 1) v w) 1 with hb | hb
  · rw [min_eq_right ha, min_eq_right hb]
    exact (min_le_right _ _).trans h
  · rw [min_eq_right ha, min_eq_left hb]; exact (min_le_left _ _).trans (by linarith)
  · rw [min_eq_left ha, min_eq_right hb]; exact (min_le_left _ _).trans (by linarith)
  · rw [min_eq_left ha, min_eq_left hb]; exact (min_le_left _ _).trans (by linarith)

theorem smoothMetric_triangle (u v w : SmoothLocal) :
    smoothMetric u w ≤ smoothMetric u v + smoothMetric v w := by
  simp only [smoothMetric_eq]
  rw [← (summable_metricTerm u v).tsum_add (summable_metricTerm v w)]
  exact (summable_metricTerm u w).tsum_le_tsum (fun n => metricTerm_triangle n u v w)
    ((summable_metricTerm u v).add (summable_metricTerm v w))

theorem eq_of_smoothMetric_eq_zero {u v : SmoothLocal} (h : smoothMetric u v = 0) : u = v := by
  have hterm : ∀ n, metricTerm n u v = 0 := by
    intro n
    refine le_antisymm (((summable_metricTerm u v).le_tsum n
      (fun j _ => metricTerm_nonneg j u v)).trans (by rw [← smoothMetric_eq]; exact h.le))
      (metricTerm_nonneg n u v)
  have hD : ∀ n, derivSupDist n u v = 0 := by
    intro n
    cases n with
    | zero =>
      -- idxSet 0 ⊆ idxSet 1
      have h1 := hterm 0
      unfold metricTerm at h1
      have hm : min 1 (derivSupDist 1 u v) = 0 := by
        rcases mul_eq_zero.mp h1 with h2 | h2
        · exact absurd h2 (by positivity)
        · exact h2
      have h1d : derivSupDist 1 u v = 0 := by
        have := derivSupDist_nonneg 1 u v
        rcases min_choice 1 (derivSupDist 1 u v) with h3 | h3 <;> rw [h3] at hm
        · norm_num at hm
        · exact hm
      refine le_antisymm ?_ (derivSupDist_nonneg 0 u v)
      refine csSup_le (nonempty_normDiff 0 u v) ?_
      rintro _ ⟨p, hp, rfl⟩
      have hp1 : p ∈ idxSet 1 := by
        obtain ⟨a, b⟩ := hp
        exact ⟨by omega, by simpa using b.trans (by norm_num)⟩
      exact (le_derivSupDist u v hp1).trans h1d.le
    | succ m =>
      have h1 := hterm m
      unfold metricTerm at h1
      have hm : min 1 (derivSupDist (m + 1) u v) = 0 := by
        rcases mul_eq_zero.mp h1 with h2 | h2
        · exact absurd h2 (by positivity)
        · exact h2
      have := derivSupDist_nonneg (m + 1) u v
      rcases min_choice 1 (derivSupDist (m + 1) u v) with h3 | h3 <;> rw [h3] at hm
      · norm_num at hm
      · exact hm
  apply SmoothField.ext
  funext x
  have hx := le_derivSupDist u v (n := ⌈|x|⌉₊) (p := (0, x))
    ⟨by simp, by simpa using Nat.le_ceil |x|⟩
  rw [hD] at hx
  have : normDiff u v (0, x) = 0 := le_antisymm hx (norm_nonneg _)
  simpa [normDiff, sub_eq_zero] using this


theorem continuous_normDiff_joint (v : SmoothLocal) :
    Continuous (fun q : SmoothLocal × (ℕ × ℝ) => normDiff q.1 v q.2) := by
  let G : ℕ × (SmoothLocal × ℝ) → ℝ := fun q =>
    ‖(q.2.1.jet q.1) ⟨q.2.2, Set.mem_univ _⟩ - iteratedDeriv q.1 v.toFun q.2.2‖
  have hG : Continuous G := by
    rw [continuous_prod_of_discrete_left]
    intro k
    have h1 : Continuous (fun q : SmoothLocal × ℝ => (q.1.jet k) ⟨q.2, Set.mem_univ _⟩) :=
      continuous_eval.comp
        (((continuous_jet k).comp continuous_fst).prodMk
          (Continuous.subtype_mk continuous_snd _))
    exact (h1.sub (continuous_iteratedDeriv_toFun v k |>.comp continuous_snd)).norm
  have hψ : Continuous (fun q : SmoothLocal × (ℕ × ℝ) => (q.2.1, (q.1, q.2.2))) := by fun_prop
  exact hG.comp hψ

theorem continuous_derivSupDist (n : ℕ) (v : SmoothLocal) :
    Continuous (fun u : SmoothLocal => derivSupDist n u v) := by
  simp only [derivSupDist_eq]
  exact IsCompact.continuous_sSup (f := fun (u : SmoothLocal) (p : ℕ × ℝ) => normDiff u v p)
    (isCompact_idxSet n) (continuous_normDiff_joint v)

theorem continuous_smoothMetric_left (v : SmoothLocal) :
    Continuous (fun u : SmoothLocal => smoothMetric u v) := by
  simp only [smoothMetric_eq]
  refine continuous_tsum (u := fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1)) (fun n => ?_)
    ((summable_geometric_two).mul_left (1 / 2) |>.congr fun n => by ring) (fun n u => ?_)
  · unfold metricTerm
    exact continuous_const.mul (continuous_const.min (continuous_derivSupDist (n + 1) v))
  · rw [Real.norm_eq_abs, abs_of_nonneg (metricTerm_nonneg n u v)]
    exact metricTerm_le n u v

theorem metricTerm_le_smoothMetric (n : ℕ) (u v : SmoothLocal) :
    metricTerm n u v ≤ smoothMetric u v :=
  (summable_metricTerm u v).le_tsum n (fun j _ => metricTerm_nonneg j u v)

theorem normDiff_lt_of_smoothMetric_lt {N : ℕ} (hN : 1 ≤ N) {ε : ℝ} (hε1 : ε ≤ 1) {u v : SmoothLocal}
    (h : smoothMetric u v < ε / 2 ^ N) {p : ℕ × ℝ} (hp : p ∈ idxSet N) : normDiff u v p < ε := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have h1 := metricTerm_le_smoothMetric M u v
  unfold metricTerm at h1
  have h2 : (1 / 2 : ℝ) ^ (M + 1) * min 1 (derivSupDist (M + 1) u v) < (1 / 2 : ℝ) ^ (M + 1) * ε := by
    refine lt_of_le_of_lt h1 (h.trans_eq ?_)
    rw [one_div, inv_pow]; field_simp
  have h3 : min 1 (derivSupDist (M + 1) u v) < ε := lt_of_mul_lt_mul_left h2 (by positivity)
  have h4 : derivSupDist (M + 1) u v < ε := by
    by_contra hge
    rw [not_lt] at hge
    rcases le_total 1 (derivSupDist (M + 1) u v) with h5 | h5
    · rw [min_eq_left h5] at h3; linarith
    · rw [min_eq_right h5] at h3; linarith
  exact (le_derivSupDist u v hp).trans_lt h4

theorem compactSubset_idx {K : Set ((⊤ : TopologicalSpace.Opens ℝ) : Set ℝ)} (hK : IsCompact K) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ x ∈ K, |(x : ℝ)| ≤ N := by
  obtain ⟨R, hR⟩ := (hK.image continuous_subtype_val).isBounded.exists_norm_le
  refine ⟨⌈R⌉₊ + 1, by omega, fun x hx => ?_⟩
  have := hR x.1 ⟨x, hx, rfl⟩
  rw [Real.norm_eq_abs] at this
  have h2 : R ≤ (⌈R⌉₊ : ℝ) := Nat.le_ceil R
  push_cast
  linarith


/-! ### Metric convergence, and the metric topology -/

theorem tendsto_of_uniform {u : ℕ → SmoothLocal} {w : SmoothLocal}
    (h : ∀ k N : ℕ, TendstoUniformlyOn (fun n x => iteratedDeriv k (u n).toFun x)
      (iteratedDeriv k w.toFun) atTop (Icc (-(N : ℝ)) N)) :
    Tendsto u atTop (𝓝 w) := by
  have hind : Topology.IsInducing (fun (v : SmoothLocal) (k : ℕ) => v.jet k) := ⟨rfl⟩
  rw [hind.tendsto_nhds_iff, tendsto_pi_nhds]
  intro k
  rw [ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
  intro K hK
  obtain ⟨N, -, hN⟩ := compactSubset_idx hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have h1 := Metric.tendstoUniformlyOn_iff.1 (h k N) ε hε
  filter_upwards [h1] with n hn x hx
  have hxN := abs_le.1 (hN x hx)
  exact hn (x : ℝ) (mem_Icc.2 hxN)

theorem uniform_of_smoothMetric_tendsto {u : ℕ → SmoothLocal} {w : SmoothLocal}
    (h : Tendsto (fun n => smoothMetric (u n) w) atTop (𝓝 0)) (k N : ℕ) :
    TendstoUniformlyOn (fun n x => iteratedDeriv k (u n).toFun x) (iteratedDeriv k w.toFun)
      atTop (Icc (-(N : ℝ)) N) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  set N' : ℕ := max (max N k) 1 with hN'
  set ε' : ℝ := min ε 1 with hε'
  have hε'0 : 0 < ε' := lt_min hε one_pos
  have hev : ∀ᶠ n in atTop, smoothMetric (u n) w < ε' / 2 ^ N' :=
    (tendsto_order.1 h).2 _ (by positivity)
  filter_upwards [hev] with n hn x hx
  have hxN := abs_le.2 (mem_Icc.1 hx)
  have hp : (k, x) ∈ idxSet N' :=
    ⟨(le_max_right N k).trans (le_max_left _ 1),
      hxN.trans (by exact_mod_cast (le_max_left N k).trans (le_max_left _ 1))⟩
  have := normDiff_lt_of_smoothMetric_lt (N := N') (by simp [hN']) (min_le_right ε 1) hn hp
  have h2 : normDiff (u n) w (k, x) < ε := this.trans_le (min_le_left _ _)
  unfold normDiff at h2
  have h3 : ‖iteratedDeriv k (u n).toFun x - iteratedDeriv k w.toFun x‖ < ε := h2
  rw [dist_comm, dist_eq_norm]
  exact h3

theorem isOpen_iff_metric (s : Set SmoothLocal) :
    IsOpen s ↔ ∀ u ∈ s, ∃ ε > 0, ∀ v, smoothMetric u v < ε → v ∈ s := by
  constructor
  · intro hs u hu
    by_contra hcon
    push_neg at hcon
    -- ε = 1/(n+1)
    have hex : ∀ n : ℕ, ∃ v' : SmoothLocal, smoothMetric u v' < 1 / ((n : ℝ) + 1) ∧ v' ∉ s :=
      fun n => hcon (1 / ((n : ℝ) + 1)) (by positivity)
    choose vv hvv using hex
    have hmet : Tendsto (fun n => smoothMetric (vv n) u) atTop (𝓝 0) := by
      refine squeeze_zero (fun n => smoothMetric_nonneg _ _) (fun n => ?_)
        tendsto_one_div_add_atTop_nhds_zero_nat
      rw [smoothMetric_comm]; exact (hvv n).1.le
    have hT : Tendsto vv atTop (𝓝 u) :=
      tendsto_of_uniform (fun k N => uniform_of_smoothMetric_tendsto hmet k N)
    have := hT.eventually (hs.mem_nhds hu)
    obtain ⟨n, hn⟩ := this.exists
    exact (hvv n).2 hn
  · intro h
    rw [isOpen_iff_forall_mem_open]
    intro u hu
    obtain ⟨ε, hε, hball⟩ := h u hu
    refine ⟨{v | smoothMetric u v < ε}, fun v hv => hball v hv, ?_, ?_⟩
    swap
    · show smoothMetric u u < ε
      rw [smoothMetric_self]; exact hε
    have hc : Continuous (fun v : SmoothLocal => smoothMetric u v) := by
      simp_rw [smoothMetric_comm u]
      exact continuous_smoothMetric_left u
    exact isOpen_lt hc continuous_const


/-! ### Completeness -/

theorem hasDerivAt_iteratedDeriv_toFun (u : SmoothLocal) (k : ℕ) (x : ℝ) :
    HasDerivAt (iteratedDeriv k u.toFun) (iteratedDeriv (k + 1) u.toFun x) x := by
  have hd : Differentiable ℝ (iteratedDeriv k u.toFun) :=
    (contDiff_toFun u).differentiable_iteratedDeriv k (by exact_mod_cast WithTop.coe_lt_top _)
  rw [iteratedDeriv_succ]
  exact (hd x).hasDerivAt

theorem uniformCauchy_of_cauchy {u : ℕ → SmoothLocal}
    (hu : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, smoothMetric (u m) (u n) < ε) (k N : ℕ) :
    ∀ ε > 0, ∃ M : ℕ, ∀ m ≥ M, ∀ n ≥ M, ∀ x ∈ Icc (-(N : ℝ)) N,
      ‖iteratedDeriv k (u m).toFun x - iteratedDeriv k (u n).toFun x‖ < ε := by
  intro ε hε
  set N' : ℕ := max (max N k) 1 with hN'
  set ε' : ℝ := min ε 1 with hε'
  have hε'0 : 0 < ε' := lt_min hε one_pos
  obtain ⟨M, hM⟩ := hu (ε' / 2 ^ N') (by positivity)
  refine ⟨M, fun m hm n hn x hx => ?_⟩
  have hxN := abs_le.2 (mem_Icc.1 hx)
  have hp : (k, x) ∈ idxSet N' :=
    ⟨(le_max_right N k).trans (le_max_left _ 1),
      hxN.trans (by exact_mod_cast (le_max_left N k).trans (le_max_left _ 1))⟩
  have := normDiff_lt_of_smoothMetric_lt (N := N') (by simp [hN']) (min_le_right ε 1)
    (hM m hm n hn) hp
  exact (this.trans_le (min_le_left _ _) : normDiff (u m) (u n) (k, x) < ε)

theorem smoothMetric_complete {u : ℕ → SmoothLocal}
    (hu : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, smoothMetric (u m) (u n) < ε) :
    ∃ w : SmoothLocal, Tendsto u atTop (𝓝 w) := by
  have hUC := uniformCauchy_of_cauchy hu
  -- pointwise Cauchy
  have hcau : ∀ (k : ℕ) (x : ℝ), CauchySeq (fun n => iteratedDeriv k (u n).toFun x) := by
    intro k x
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨M, hM⟩ := hUC k ⌈|x|⌉₊ ε hε
    refine ⟨M, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    exact hM m hm n hn x (mem_Icc.2 (abs_le.1 (Nat.le_ceil |x|)))
  choose g hg using fun k x => cauchySeq_tendsto_of_complete (hcau k x)
  -- uniform convergence on `[-N, N]`
  have hunif : ∀ k N : ℕ, TendstoUniformlyOn (fun n x => iteratedDeriv k (u n).toFun x) (g k)
      atTop (Icc (-(N : ℝ)) N) := by
    intro k N
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨M, hM⟩ := hUC k N (ε / 2) (by positivity)
    filter_upwards [eventually_ge_atTop M] with n hn x hx
    have hlim : Tendsto (fun m => ‖iteratedDeriv k (u n).toFun x - iteratedDeriv k (u m).toFun x‖)
        atTop (𝓝 ‖iteratedDeriv k (u n).toFun x - g k x‖) :=
      (tendsto_const_nhds.sub (hg k x)).norm
    have hle : ‖iteratedDeriv k (u n).toFun x - g k x‖ ≤ ε / 2 :=
      le_of_tendsto hlim ((eventually_ge_atTop M).mono fun m hm => (hM n hn m hm x hx).le)
    rw [dist_comm, dist_eq_norm]
    linarith
  have hloc : ∀ k : ℕ, TendstoLocallyUniformlyOn (fun n x => iteratedDeriv k (u n).toFun x) (g k)
      atTop (univ : Set ℝ) := by
    intro k
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
    intro K _ hK
    obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
    refine (hunif k ⌈R⌉₊).mono (fun x hx => ?_)
    have h1 := hR x hx
    rw [Real.norm_eq_abs] at h1
    have h2 : R ≤ (⌈R⌉₊ : ℝ) := Nat.le_ceil R
    exact mem_Icc.2 (abs_le.1 (h1.trans h2))
  have hderiv : ∀ (k : ℕ) (x : ℝ), HasDerivAt (g k) (g (k + 1) x) x := by
    intro k x
    exact hasDerivAt_of_tendstoLocallyUniformlyOn (f := fun n => iteratedDeriv k (u n).toFun)
      (f' := fun n => iteratedDeriv (k + 1) (u n).toFun) (g := g k) (g' := g (k + 1))
      isOpen_univ (hloc (k + 1))
      (Filter.Eventually.of_forall fun n y _ => hasDerivAt_iteratedDeriv_toFun (u n) k y)
      (fun y _ => hg k y) (mem_univ x)
  have hiter : ∀ k : ℕ, iteratedDeriv k (g 0) = g k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [iteratedDeriv_succ, ih]
      funext x
      exact (hderiv k x).deriv
  have hsmooth : ContDiff ℝ ∞ (g 0) := by
    refine contDiff_of_differentiable_iteratedDeriv (n := ⊤) fun m _ => ?_
    rw [hiter m]
    exact fun x => (hderiv m x).differentiableAt
  refine ⟨ofContDiff (g 0) hsmooth, tendsto_of_uniform fun k N => ?_⟩
  have : iteratedDeriv k (ofContDiff (g 0) hsmooth).toFun = g k := hiter k
  rw [this]
  exact hunif k N

end SmoothField

open SmoothField in
theorem smoothMetric_complete_metric :
    -- the sSup in `derivSupDist` is over a nonempty bounded set (so it is the true sup)
    (∀ (n : ℕ) (u v : SmoothLocal),
      BddAbove ((fun p : ℕ × ℝ => ‖iteratedDeriv p.1 u.toFun p.2 - iteratedDeriv p.1 v.toFun p.2‖) ''
        {p : ℕ × ℝ | p.1 ≤ n ∧ |p.2| ≤ n}) ∧
      ((fun p : ℕ × ℝ => ‖iteratedDeriv p.1 u.toFun p.2 - iteratedDeriv p.1 v.toFun p.2‖) ''
        {p : ℕ × ℝ | p.1 ≤ n ∧ |p.2| ≤ n}).Nonempty) ∧
    -- the series defining d converges (so the tsum is the genuine sum)
    (∀ u v : SmoothLocal,
      Summable (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1) * min 1 (derivSupDist (n + 1) u v))) ∧
    -- metric axioms
    (∀ u v : SmoothLocal, 0 ≤ smoothMetric u v) ∧ (∀ u : SmoothLocal, smoothMetric u u = 0) ∧
    (∀ u v : SmoothLocal, smoothMetric u v = smoothMetric v u) ∧
    (∀ u v w : SmoothLocal, smoothMetric u w ≤ smoothMetric u v + smoothMetric v w) ∧
    (∀ u v : SmoothLocal, smoothMetric u v = 0 → u = v) ∧
    -- the metric topology is the declared topology
    (∀ s : Set SmoothLocal, IsOpen s ↔ ∀ u ∈ s, ∃ ε > 0, ∀ v, smoothMetric u v < ε → v ∈ s) ∧
    -- completeness: every d-Cauchy sequence converges in the declared topology
    (∀ u : ℕ → SmoothLocal, (∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, smoothMetric (u m) (u n) < ε) →
      ∃ w : SmoothLocal, Tendsto u atTop (𝓝 w)) ∧
    -- separability (needed for Borel product measurability downstream; Polishness itself is ST-06)
    SecondCountableTopology SmoothLocal := by
  refine ⟨fun n u v => ⟨bddAbove_normDiff n u v, nonempty_normDiff n u v⟩,
    fun u v => summable_metricTerm u v, smoothMetric_nonneg, smoothMetric_self,
    smoothMetric_comm, smoothMetric_triangle, fun u v h => eq_of_smoothMetric_eq_zero h,
    isOpen_iff_metric, fun u hu => smoothMetric_complete hu, inferInstance⟩

end NlsGge.InfiniteVolume
