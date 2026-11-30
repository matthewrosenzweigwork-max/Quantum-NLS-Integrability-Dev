import NlsGge.InfiniteVolume.Hierarchy.LocalizationLocalTime

/-!
# HI-14: the modified energy is `C¹` (hard-chain, round 68)

* `continuous_family`: a family in `SCSpace` with uniform support `|x| ≤ R` and jointly continuous pointwise values is
  continuous; `continuous_J0SC` (`J₀` is an isometry).
* `energy_C1_gen`: for globally jointly smooth `u, v` with arbitrary time-derivative fields, the modified energy
  `yE = ⟪A f, f⟫ + M ‖f‖²` has derivative `dE` at every time and `dE` is continuous; hence `yE` is `C¹` (`ContDiff ℝ 1`).
* `local_energy_C1`: under HI-14's approved hypotheses (`HI14Hyp`), the data of `local_energy_deriv` (expressed through the
  original `u, v` on `Ioo (a−δ/2) (b+δ/2)`) together with `ContDiff ℝ 1 (yE A f M)`; in particular `y` is `C¹` on `J`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff ComplexConjugate RealInnerProductSpace

namespace NlsGge.InfiniteVolume.Hierarchy

open LocalizationModel LocalizationAssembly CP7HI14Probe

/-- a uniformly supported family with jointly continuous values is continuous in `SCSpace` -/
theorem continuous_family (G : ℝ → SCSpace) (R : ℝ) (hGK : ∀ s x, R < |x| → fn (G s) x = 0)
    (hGc : Continuous (fun p : ℝ × ℝ => fn (G p.1) p.2)) : Continuous G := by
  rw [Metric.continuous_iff]
  intro t ε hε
  have hK : IsCompact (Icc (-R) R) := isCompact_Icc
  set V := (volume (Icc (-R) R)).toReal with hV
  have hsV : 0 ≤ Real.sqrt V := Real.sqrt_nonneg _
  set η := ε / (2 * (Real.sqrt V + 1)) with hη
  have hη0 : 0 < η := by positivity
  have hcpt : IsCompact (Icc (t - 1) (t + 1) ×ˢ Icc (-R) R) := isCompact_Icc.prod hK
  have huc := hcpt.uniformContinuousOn_of_continuous hGc.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδc⟩ := huc η hη0
  refine ⟨min δ 1, lt_min hδ one_pos, fun s hs => ?_⟩
  rw [Real.dist_eq] at hs
  have hout : ∀ x ∉ Icc (-R) R, fn (G s - G t) x = 0 := by
    intro x hx
    have hRx : R < |x| := lt_of_not_ge fun h => hx (abs_le.mp h)
    simp [hGK s x hRx, hGK t x hRx]
  have hin : ∀ x ∈ Icc (-R) R, ‖fn (G s - G t) x‖ ≤ η := by
    intro x hx
    have hs1 : s ∈ Icc (t - 1) (t + 1) := by
      constructor <;> linarith [abs_lt.mp (lt_of_lt_of_le hs (min_le_right δ 1))]
    have := hδc (s, x) ⟨hs1, hx⟩ (t, x) ⟨⟨by linarith, by linarith⟩, hx⟩ (by
      rw [Prod.dist_eq, Real.dist_eq, dist_self, max_eq_left (abs_nonneg _)]
      exact lt_of_lt_of_le hs (min_le_left δ 1))
    rw [dist_eq_norm] at this
    simpa using this.le
  have hv := norm_le_of_pointwise hK hη0.le hout hin
  rw [dist_eq_norm]
  calc ‖G s - G t‖ ≤ Real.sqrt V * η := hv
    _ < ε := by
      rw [hη, mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith

theorem J0SC_sub (g h : SCSpace) : J0SC (g - h) = J0SC g - J0SC h :=
  fn_injective (by funext x; simp [J0fun]; ring)

theorem norm_J0SC (g : SCSpace) : ‖J0SC g‖ = ‖g‖ := by
  have h : ‖J0SC g‖ ^ 2 = ‖g‖ ^ 2 := by
    rw [norm_sq_eq, norm_sq_eq]
    congr 1
    funext x
    simp [J0fun]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

theorem continuous_J0SC : Continuous J0SC :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun g h => by
    rw [dist_eq_norm, dist_eq_norm, ← J0SC_sub, norm_J0SC, NNReal.coe_one, one_mul]).continuous

theorem continuous_hiOperator_joint (j : ℕ) (C : ℝ → ℕ → ℝ → ℂ →L[ℝ] ℂ)
    (hCc : ∀ ν, Continuous (fun p : ℝ × ℝ => C p.1 ν p.2)) {U : ℝ → ℝ → ℂ}
    (hU : ContDiff ℝ ∞ (fun p : ℝ × ℝ => U p.1 p.2)) :
    Continuous (fun p : ℝ × ℝ => hiOperator j (C p.1) (U p.1) p.2) := by
  have hjc : ∀ k, Continuous (fun p : ℝ × ℝ => iteratedDeriv k (U p.1) p.2) := fun k =>
    UniquenessGeneric.continuous_slice_jet (F := fun p : ℝ × ℝ => U p.1 p.2) hU k
  simp only [hiOperator, principalOp, remainderOp]
  exact (continuous_const.mul (hjc _)).add (continuous_finsetSum _ fun ν _ => (hCc ν).clm_apply (hjc ν))

theorem continuous_remainderOp_joint (j : ℕ) (C : ℝ → ℕ → ℝ → ℂ →L[ℝ] ℂ)
    (hCc : ∀ ν, Continuous (fun p : ℝ × ℝ => C p.1 ν p.2)) {U : ℝ → ℝ → ℂ}
    (hU : ContDiff ℝ ∞ (fun p : ℝ × ℝ => U p.1 p.2)) :
    Continuous (fun p : ℝ × ℝ => remainderOp j (C p.1) (U p.1) p.2) := by
  have hjc : ∀ k, Continuous (fun p : ℝ × ℝ => iteratedDeriv k (U p.1) p.2) := fun k =>
    UniquenessGeneric.continuous_slice_jet (F := fun p : ℝ × ℝ => U p.1 p.2) hU k
  simp only [remainderOp]
  exact continuous_finsetSum _ fun ν _ => (hCc ν).clm_apply (hjc ν)

theorem remainderOp_vanish (j : ℕ) (C : ℕ → ℝ → ℂ →L[ℝ] ℂ) {g : ℝ → ℂ} {R : ℝ}
    (h : ∀ x, R < |x| → g x = 0) (x : ℝ) (hx : R < |x|) : remainderOp j C g x = 0 := by
  simp only [remainderOp]
  have hx' : x ∉ Icc (-R) R := fun hm => (not_le.mpr hx) (abs_le.mpr hm)
  exact Finset.sum_eq_zero fun ν _ => by rw [iteratedDeriv_vanish h _ x hx', map_zero]

theorem hiOperator_vanish (j : ℕ) (C : ℕ → ℝ → ℂ →L[ℝ] ℂ) {g : ℝ → ℂ} {R : ℝ}
    (h : ∀ x, R < |x| → g x = 0) (x : ℝ) (hx : R < |x|) : hiOperator j C g x = 0 := by
  have hx' : x ∉ Icc (-R) R := fun hm => (not_le.mpr hx) (abs_le.mpr hm)
  simp only [hiOperator, principalOp]
  rw [iteratedDeriv_vanish h _ x hx', mul_zero, zero_add]
  exact remainderOp_vanish j C h x hx

/-- the modified energy `⟪A f, f⟫ + M ‖f‖²` -/
def yE (A : ℝ → SCSpace → SCSpace) (f : ℝ → SCSpace) (M s : ℝ) : ℝ := ⟪A s (f s), f s⟫ + M * ⟪f s, f s⟫

/-- its derivative (`modified_energy_deriv`) -/
def dE (A A' : ℝ → SCSpace → SCSpace) (f F : ℝ → SCSpace) (M t : ℝ) : ℝ :=
  ⟪A' t (f t), f t⟫ + M * ⟪f t, J0SC (A t (f t)) - A t (J0SC (f t))⟫ + 2 * ⟪A t (f t) + M • f t, F t⟫

theorem continuous_Adot_fam (j : ℕ) {ϑ χ : ℝ → ℝ} (hϑ : ContDiff ℝ ∞ ϑ)
    (hχ : ContDiff ℝ ∞ χ) (hχs : tsupport χ ⊆ Icc (-2) 2) {L : ℝ} (hL : 0 < L) (S : ℝ)
    {u v Pu Pv : ℝ → ℝ → ℂ} (hu : ContDiff ℝ ∞ (fun p : ℝ × ℝ => u p.1 p.2))
    (hv : ContDiff ℝ ∞ (fun p : ℝ × ℝ => v p.1 p.2))
    (hsu : ∀ s x, HasDerivAt (fun τ => u τ x) (Pu s x) s)
    (hsv : ∀ s x, HasDerivAt (fun τ => v τ x) (Pv s x) s) :
    Continuous (fun s => Adot j hϑ L hu hv hsu hsv s (locFam hu hv hχ hχs hL S s)) := by
  have hUs := locU_smooth hu hv hχ L S
  have hR := locU_vanish (u := u) (v := v) hχs hL S
  have hCtc : ∀ ν, Continuous (fun p : ℝ × ℝ => CbarDot (Ncanon j) ϑ L u v Pu Pv p.1 ν p.2) :=
    fun ν => (CbarDot_joint_smooth (Ncanon j) hϑ L hu hv hsu hsv ν).continuous
  refine continuous_family _ (2 * L) (fun s x hx => ?_) ?_
  · show remainderOp j (CbarDot (Ncanon j) ϑ L u v Pu Pv s) (locU u v χ L S s) x = 0
    exact remainderOp_vanish j _ (hR s) x hx
  · exact continuous_remainderOp_joint j (fun s => CbarDot (Ncanon j) ϑ L u v Pu Pv s) hCtc hUs

theorem continuous_Aop_J0_fam (j : ℕ) {ϑ χ : ℝ → ℝ} (hϑ : ContDiff ℝ ∞ ϑ)
    (hχ : ContDiff ℝ ∞ χ) (hχs : tsupport χ ⊆ Icc (-2) 2) {L : ℝ} (hL : 0 < L) (S : ℝ)
    {u v : ℝ → ℝ → ℂ} (hu : ContDiff ℝ ∞ (fun p : ℝ × ℝ => u p.1 p.2))
    (hv : ContDiff ℝ ∞ (fun p : ℝ × ℝ => v p.1 p.2)) :
    Continuous (fun s => Aop j hϑ L hu hv s (J0SC (locFam hu hv hχ hχs hL S s))) := by
  have hUs := locU_smooth hu hv hχ L S
  have hR := locU_vanish (u := u) (v := v) hχs hL S
  have hCc : ∀ ν, Continuous (fun p : ℝ × ℝ => Cbar (Ncanon j) (truncL ϑ L (u p.1)) (truncL ϑ L (v p.1)) ν p.2) :=
    fun ν => (Cbar_joint_smooth (Ncanon j) hϑ L hu hv ν).continuous
  have hJU : ContDiff ℝ ∞ (fun p : ℝ × ℝ => -Complex.I * locU u v χ L S p.1 p.2) := contDiff_const.mul hUs
  have hJR : ∀ s y, 2 * L < |y| → -Complex.I * locU u v χ L S s y = 0 := fun s y hy => by
    rw [hR s y hy, mul_zero]
  refine continuous_family _ (2 * L) (fun s x hx => ?_) ?_
  · show hiOperator j (Cbar (Ncanon j) (truncL ϑ L (u s)) (truncL ϑ L (v s)))
      (fun y => -Complex.I * locU u v χ L S s y) x = 0
    exact hiOperator_vanish j _ (hJR s) x hx
  · exact continuous_hiOperator_joint j (fun s => Cbar (Ncanon j) (truncL ϑ L (u s)) (truncL ϑ L (v s))) hCc
      (U := fun s x => -Complex.I * locU u v χ L S s x) hJU

/-- **the modified energy is differentiable with continuous derivative** (arbitrary time-derivative fields) -/
theorem energy_C1_gen (j : ℕ) {ϑ χ : ℝ → ℝ} (hϑ : ContDiff ℝ ∞ ϑ) (hϑ1 : ∀ x ∈ Icc (-3 : ℝ) 3, ϑ x = 1)
    (hχ : ContDiff ℝ ∞ χ) (hχs : tsupport χ ⊆ Icc (-2) 2) {L : ℝ} (hL : 0 < L) (S M : ℝ)
    {u v Pu Pv : ℝ → ℝ → ℂ} (hu : ContDiff ℝ ∞ (fun p : ℝ × ℝ => u p.1 p.2))
    (hv : ContDiff ℝ ∞ (fun p : ℝ × ℝ => v p.1 p.2))
    (hsu : ∀ s x, HasDerivAt (fun τ => u τ x) (Pu s x) s)
    (hsv : ∀ s x, HasDerivAt (fun τ => v τ x) (Pv s x) s) :
    ∃ F : ℝ → SCSpace,
      (∀ t, (∀ x, Pu t x = hiGenerator j (u t) x) → (∀ x, Pv t x = hiGenerator j (v t) x) →
        ∀ x, fn (F t) x = LocalizationAssembly.Fout j u v χ L S t x + LocalizationAssembly.Fin j u v χ L S t x) ∧
      (∀ t, HasDerivAt (yE (Aop j hϑ L hu hv) (locFam hu hv hχ hχs hL S) M)
        (dE (Aop j hϑ L hu hv) (Adot j hϑ L hu hv hsu hsv) (locFam hu hv hχ hχs hL S) F M t) t) ∧
      Continuous (dE (Aop j hϑ L hu hv) (Adot j hϑ L hu hv hsu hsv) (locFam hu hv hχ hχs hL S) F M) := by
  obtain ⟨F, hf, hFid, hAf⟩ := locFam_forcing_gen j hϑ hϑ1 hχ hχs hL S hu hv hsu hsv
  set f := locFam hu hv hχ hχs hL S with hfdef
  set A := Aop j hϑ L hu hv with hAdef
  set A' := Adot j hϑ L hu hv hsu hsv with hA'def
  refine ⟨F, hFid, fun t => modified_energy_deriv A A' J0SC f F M t (Aop_symm j hϑ L hu hv t) J0SC_skew
    (hf t) (hAf t), ?_⟩
  have hUs := locU_smooth hu hv hχ L S
  have hUd := locU_deriv_gen hsu hsv χ L S
  have hVs : ContDiff ℝ ∞ (fun p : ℝ × ℝ => locVg Pu Pv χ L S p.1 p.2) := contDiff_time_deriv hUs hUd
  have hR := locU_vanish (u := u) (v := v) hχs hL S
  have hVR := vanish_deriv hUd hR
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun t => (hf t).continuousAt
  have hAfc : Continuous (fun s => A s (f s)) := continuous_iff_continuousAt.2 fun t => (hAf t).continuousAt
  have hJAf : Continuous (fun s => J0SC (A s (f s))) := continuous_J0SC.comp hAfc
  have hVc : Continuous (fam (locVg Pu Pv χ L S) hVs (2 * L) hVR) :=
    continuous_family _ (2 * L) (fun s x hx => hVR s x hx) hVs.continuous
  have hFeq : F = fun t => fam (locVg Pu Pv χ L S) hVs (2 * L) hVR t - J0SC (A t (f t)) := by
    funext t
    have h := (hf t).unique (hasDerivAt_fam hUs hVs hUd hR t)
    rw [← h, add_sub_cancel_left]
  have hFc : Continuous F := by rw [hFeq]; exact hVc.sub hJAf
  have hA'fc : Continuous (fun s => A' s (f s)) := continuous_Adot_fam j hϑ hχ hχs hL S hu hv hsu hsv
  have hAJfc : Continuous (fun s => A s (J0SC (f s))) := continuous_Aop_J0_fam j hϑ hχ hχs hL S hu hv
  have h1 : Continuous (fun t => ⟪A' t (f t), f t⟫) := hA'fc.inner hfc
  have h2a : Continuous (fun t => J0SC (A t (f t)) - A t (J0SC (f t))) := hJAf.sub hAJfc
  have h2 : Continuous (fun t => M * ⟪f t, J0SC (A t (f t)) - A t (J0SC (f t))⟫) :=
    continuous_const.mul (hfc.inner h2a)
  have hMf : Continuous (fun t => M • f t) := Continuous.smul (f := fun _ => M) continuous_const hfc
  have h3a : Continuous (fun t => A t (f t) + M • f t) := hAfc.add hMf
  have h3 : Continuous (fun t => 2 * ⟪A t (f t) + M • f t, F t⟫) := continuous_const.mul (h3a.inner hFc)
  exact (h1.add h2).add h3

theorem yE_contDiff_of {A A' : ℝ → SCSpace → SCSpace} {f F : ℝ → SCSpace} {M : ℝ}
    (hd : ∀ t, HasDerivAt (yE A f M) (dE A A' f F M t) t) (hc : Continuous (dE A A' f F M)) :
    ContDiff ℝ 1 (yE A f M) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t => (hd t).differentiableAt, ?_⟩
  rw [show deriv (yE A f M) = dE A A' f F M from funext fun t => (hd t).deriv]
  exact hc

/-- **HI-14 local reduction with `C¹` energy** -/
theorem local_energy_C1 (j : ℕ) {a b : ℝ} (hab : a ≤ b) {u v : ℝ → ℝ → ℂ} (hH : HI14Hyp j a b u v)
    {ϑ χ : ℝ → ℝ} (hϑ : ContDiff ℝ ∞ ϑ) (hϑ1 : ∀ x ∈ Icc (-3 : ℝ) 3, ϑ x = 1)
    (hχ : ContDiff ℝ ∞ χ) (hχs : tsupport χ ⊆ Icc (-2) 2) {L : ℝ} (hL : 0 < L) (S M : ℝ) :
    ∃ δ' : ℝ, 0 < δ' ∧ ∃ (f F : ℝ → SCSpace) (A A' : ℝ → SCSpace → SCSpace),
      (∀ s g h, ⟪A s g, h⟫ = ⟪g, A s h⟫) ∧
      (∀ s x, 2 * L < |x| → fn (f s) x = 0) ∧
      ContDiff ℝ 1 (yE A f M) ∧
      ∀ t ∈ Ioo (a - δ') (b + δ'),
        fn (f t) = locF u v χ L S t ∧
        (∀ x, fn (F t) x = LocalizationAssembly.Fout j u v χ L S t x + LocalizationAssembly.Fin j u v χ L S t x) ∧
        (∀ g, fn (A t g) = hiOperator j (Cbar (Ncanon j) (truncL ϑ L (u t)) (truncL ϑ L (v t))) (fn g)) ∧
        (∀ g, fn (A' t g) = remainderOp j (CbarDot (Ncanon j) ϑ L u v (fun s => hiGenerator j (u s))
          (fun s => hiGenerator j (v s)) t) (fn g)) ∧
        HasDerivAt (yE A f M) (dE A A' f F M t) t := by
  obtain ⟨⟨δ, hδ, hus, hvs, heq⟩, -⟩ := hH
  obtain ⟨σ, hσ, hσr, hσid⟩ := exists_time_cutoff hab hδ
  set U : ℝ → ℝ → ℂ := fun s x => u (σ s) x with hUdef
  set V : ℝ → ℝ → ℂ := fun s x => v (σ s) x with hVdef
  set PU : ℝ → ℝ → ℂ := fun s x => deriv σ s • hiGenerator j (u (σ s)) x with hPUdef
  set PV : ℝ → ℝ → ℂ := fun s x => deriv σ s • hiGenerator j (v (σ s)) x with hPVdef
  have hlift : ContDiff ℝ ∞ (fun p : ℝ × ℝ => ((σ p.1, p.2) : ℝ × ℝ)) :=
    (hσ.comp contDiff_fst).prodMk contDiff_snd
  have hmem : ∀ p : ℝ × ℝ, ((σ p.1, p.2) : ℝ × ℝ) ∈ Ioo (a - δ) (b + δ) ×ˢ (univ : Set ℝ) :=
    fun p => ⟨hσr p.1, mem_univ _⟩
  have hU : ContDiff ℝ ∞ (fun p : ℝ × ℝ => U p.1 p.2) := hus.comp_contDiff hlift hmem
  have hV : ContDiff ℝ ∞ (fun p : ℝ × ℝ => V p.1 p.2) := hvs.comp_contDiff hlift hmem
  have hσd : ∀ s, HasDerivAt σ (deriv σ s) s := fun s =>
    ((hσ.differentiable (by exact_mod_cast WithTop.coe_ne_zero.mpr (by simp))) s).hasDerivAt
  have hsU : ∀ s x, HasDerivAt (fun τ => U τ x) (PU s x) s := fun s x =>
    (heq (σ s) (hσr s) x).1.scomp s (hσd s)
  have hsV : ∀ s x, HasDerivAt (fun τ => V τ x) (PV s x) s := fun s x =>
    (heq (σ s) (hσr s) x).2.scomp s (hσd s)
  obtain ⟨F, hFid, hderiv, hcont⟩ := energy_C1_gen j hϑ hϑ1 hχ hχs hL S M hU hV hsU hsV
  refine ⟨δ / 2, by linarith, locFam hU hV hχ hχs hL S, F, Aop j hϑ L hU hV, Adot j hϑ L hU hV hsU hsV,
    Aop_symm j hϑ L hU hV, fun s x hx => locU_vanish hχs hL S s x hx, yE_contDiff_of hderiv hcont,
    fun t ht => ?_⟩
  obtain ⟨hσt, hσ1⟩ := hσid t ht
  have hd1 : deriv σ t = 1 := hσ1.deriv
  have hUt : U t = u t := by simp only [hUdef]; rw [hσt]
  have hVt : V t = v t := by simp only [hVdef]; rw [hσt]
  have hPUt : PU t = hiGenerator j (u t) := by
    funext x; simp only [hPUdef, hd1, one_smul]; rw [hσt]
  have hPVt : PV t = hiGenerator j (v t) := by
    funext x; simp only [hPVdef, hd1, one_smul]; rw [hσt]
  refine ⟨?_, fun x => ?_, fun g => ?_, fun g => ?_, hderiv t⟩
  · show locU U V χ L S t = _
    funext x
    simp only [locU, locF, mulR]
    rw [show U t x = u t x from congrFun hUt x, show V t x = v t x from congrFun hVt x]
  · have h := hFid t (fun x => by rw [hPUt, hUt]) (fun x => by rw [hPVt, hVt]) x
    rw [h, Fout_congr j χ L S t hUt hVt, Fin_congr j χ L S t hUt hVt]
  · simp only [Aop, fn_opSC]
    rw [hUt, hVt]
  · have hCD : CbarDot (Ncanon j) ϑ L U V PU PV t =
        CbarDot (Ncanon j) ϑ L u v (fun s => hiGenerator j (u s)) (fun s => hiGenerator j (v s)) t := by
      unfold CbarDot
      rw [hUt, hVt, hPUt, hPVt]
    simp only [Adot, fn_remSC]
    rw [hCD]

end NlsGge.InfiniteVolume.Hierarchy
