/-
Batch004b P1 statement skeleton, Part 09 of 09 (support-only, not rooted, no node credit).
Pieces: 89, 90, 91, 92, 93, 94, 95, 96, 97, 106, 107, 108, 113, 109, 110, 98, 99, 100
-/
import Mathlib
import LiebLiniger.FixedPeriod.Quantum.OrderedCoordinateATerm
import LiebLiniger.FixedPeriod.Quantum.OrderedCoordinateDTerm
import LiebLiniger.FixedPeriod.Quantum.VlaarWholeIdentification
import LiebLiniger.FixedPeriod.Quantum.BetheOccupationConfigurations
import LiebLiniger.FixedPeriod.Quantum.Q1017OneBethePhysicalEigen
import LiebLiniger.FixedPeriod.Spectral.LocalizationTheorem
import LiebLiniger.FixedPeriod.Consultations.Batch004b.P1Part01
import LiebLiniger.FixedPeriod.Consultations.Batch004b.P1Part02
import LiebLiniger.FixedPeriod.Consultations.Batch004b.P1Part03
import LiebLiniger.FixedPeriod.Consultations.Batch004b.P1Part08

noncomputable section
open scoped BigOperators ENNReal
open MeasureTheory
namespace LiebLiniger.FixedPeriod.Quantum

/- B4-0014-89: Boundedness and square integrability on the finite interval cube -/
-- NEW (name proposed).
theorem LLFPB4_wave_memLp {N : ℕ} (L : ℝ) (h : ℂ) (K : Fin N → ℂ) :
    MeasureTheory.MemLp (LLFPB4_wave h K) 2
      (LiebLiniger.FixedPeriod.Quantum.transferCoordinateMeasure L N) := by
  have hcont := (LLFPB4_wave_continuous_symmetric h K).1
  have hK : IsCompact (Set.pi Set.univ (fun _ : Fin N => Set.Icc (-L / 2) (L / 2))) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
  refine MeasureTheory.MemLp.of_bound hcont.aestronglyMeasurable C ?_
  have hae : ∀ᵐ x ∂(LiebLiniger.FixedPeriod.Quantum.transferCoordinateMeasure L N),
      x ∈ Set.pi Set.univ (fun _ : Fin N => Set.Icc (-L / 2) (L / 2)) := by
    rw [LiebLiniger.FixedPeriod.Quantum.transferCoordinateMeasure_eq_restrict_closedCube]
    exact MeasureTheory.ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Icc)
  filter_upwards [hae] with x hx using hC x hx



/- B4-0014-90: The explicit wavefunction defines one symmetric interval L2 vector -/
-- NEW (names proposed); h=iε is supplied by consumers.
-- CORRECTION (reviewer 81-119, other correction 2, piece 90): the classical dependent `if hm : MemLp .. then .. else 0`
-- is replaced by the direct `toLp` of the unconditional piece 89 (`LLFPB4_wave_memLp`); then `LLFPB4_intervalChi_coeFn`
-- reduces to `MemLp.coeFn_toLp`. Direct DAG edge 90 -> 03 is added (transitive via 88 before).
noncomputable def LLFPB4_intervalRaw {N : ℕ} (L : ℝ) (h : ℂ) (K : Fin N → ℂ) :
    LiebLiniger.FixedPeriod.Quantum.ProductL2
      (LiebLiniger.FixedPeriod.Quantum.transferIntervalMeasure L) (Fin N) :=
  (LLFPB4_wave_memLp L h K).toLp (LLFPB4_wave h K)

noncomputable def LLFPB4_intervalChi {N : ℕ} (L : ℝ) (h : ℂ) (K : Fin N → ℂ) :
    LiebLiniger.FixedPeriod.Quantum.SymmetricSector
      (LiebLiniger.FixedPeriod.Quantum.transferIntervalMeasure L) N :=
  LiebLiniger.FixedPeriod.Quantum.symmetricSectorProjection
    (LiebLiniger.FixedPeriod.Quantum.transferIntervalMeasure L) N
      (LLFPB4_intervalRaw L h K)

theorem LLFPB4_intervalChi_coeFn {N : ℕ} (L : ℝ) (h : ℂ) (K : Fin N → ℂ) :
    (LLFPB4_intervalChi L h K :
      LiebLiniger.FixedPeriod.Quantum.ProductL2
        (LiebLiniger.FixedPeriod.Quantum.transferIntervalMeasure L) (Fin N))
      =ᵐ[LiebLiniger.FixedPeriod.Quantum.transferCoordinateMeasure L N]
        LLFPB4_wave h K := by
  have hraw : (LLFPB4_intervalRaw L h K :
      LiebLiniger.FixedPeriod.Quantum.ProductL2
        (LiebLiniger.FixedPeriod.Quantum.transferIntervalMeasure L) (Fin N))
      =ᵐ[LiebLiniger.FixedPeriod.Quantum.transferCoordinateMeasure L N]
        LLFPB4_wave h K := MeasureTheory.MemLp.coeFn_toLp _
  have hfix : ∀ σ : Equiv.Perm (Fin N),
      LiebLiniger.FixedPeriod.Quantum.permutationL2
        (LiebLiniger.FixedPeriod.Quantum.transferIntervalMeasure L) σ
        (LLFPB4_intervalRaw L h K) = LLFPB4_intervalRaw L h K := by
    intro σ
    apply MeasureTheory.Lp.ext
    have h1 := MeasureTheory.Lp.coeFn_compMeasurePreserving (LLFPB4_intervalRaw L h K)
      (LiebLiniger.FixedPeriod.Quantum.coordinatePermutation_measurePreserving
        (LiebLiniger.FixedPeriod.Quantum.transferIntervalMeasure L) σ)
    have h2 := (LiebLiniger.FixedPeriod.Quantum.coordinatePermutation_measurePreserving
      (LiebLiniger.FixedPeriod.Quantum.transferIntervalMeasure L) σ).quasiMeasurePreserving.ae_eq_comp hraw
    have h3 : (LLFPB4_wave h K ∘
        LiebLiniger.FixedPeriod.Quantum.coordinatePermutation (X := ℝ) σ) = LLFPB4_wave h K := by
      funext x
      have hx : LiebLiniger.FixedPeriod.Quantum.coordinatePermutation (X := ℝ) σ x = x ∘ σ :=
        funext fun i => LiebLiniger.FixedPeriod.Quantum.coordinatePermutation_apply σ x i
      simp only [Function.comp_apply, hx]
      exact (LLFPB4_wave_continuous_symmetric h K).2 σ x
    rw [h3] at h2
    exact h1.trans (h2.trans hraw.symm)
  have hsym := LiebLiniger.FixedPeriod.Quantum.symmetrizeL2_of_fixed
    (LiebLiniger.FixedPeriod.Quantum.transferIntervalMeasure L) _ hfix
  have : (LLFPB4_intervalChi L h K :
      LiebLiniger.FixedPeriod.Quantum.ProductL2
        (LiebLiniger.FixedPeriod.Quantum.transferIntervalMeasure L) (Fin N)) =
      LLFPB4_intervalRaw L h K := hsym
  rw [this]
  exact hraw



/- B4-0014-91: Coincidence hyperplanes have zero product measure -/
-- NEW (name proposed).
theorem LLFPB4_ae_distinct_coordinates (L : ℝ) (N : ℕ) :
    ∀ᵐ x ∂LiebLiniger.FixedPeriod.Quantum.transferCoordinateMeasure L N,
      Function.Injective x := by
  rw [LiebLiniger.FixedPeriod.Quantum.transferCoordinateMeasure_eq_restrict_closedCube]
  refine MeasureTheory.ae_restrict_of_ae ?_
  have hne : ∀ i j : Fin N, i ≠ j → ∀ᵐ x ∂(volume : Measure (Fin N → ℝ)), x i ≠ x j := by
    intro i j hij
    let f : (Fin N → ℝ) →ₗ[ℝ] ℝ :=
      LinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) i -
        LinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) j
    have hker : (volume : Measure (Fin N → ℝ)) (LinearMap.ker f : Set (Fin N → ℝ)) = 0 := by
      apply MeasureTheory.Measure.addHaar_submodule
      intro htop
      have hmem : (Pi.single i (1 : ℝ) : Fin N → ℝ) ∈ LinearMap.ker f := by
        rw [htop]; trivial
      simp [f, hij.symm] at hmem
    rw [MeasureTheory.ae_iff]
    refine MeasureTheory.measure_mono_null ?_ hker
    intro x hx
    have : x i = x j := not_not.mp hx
    simpa [f, sub_eq_zero] using this
  filter_upwards [MeasureTheory.ae_all_iff.2 fun i => MeasureTheory.ae_all_iff.2 fun j =>
    show ∀ᵐ x ∂(volume : Measure (Fin N → ℝ)), i ≠ j → x i ≠ x j from
      (if h : i = j then Filter.Eventually.of_forall fun x hh => absurd h hh
       else (hne i j h).mono fun x hx _ => hx)] with x hx i j hij
  by_contra hne'
  exact hx i j hne' hij



/- B4-0014-92: A real direction separates all permutation frequencies -/
-- NEW (name proposed).
theorem LLFPB4_separating_direction {N : ℕ} (k : Fin N → ℝ)
    (hk : Function.Injective k) :
    ∃ v : Fin N → ℝ,
      Function.Injective (fun σ : Equiv.Perm (Fin N) => ∑ a, k (σ a) * v a) := by
  classical
  -- polynomial P σ τ = ∑ a, C (k (σ a) - k (τ a)) * X ^ a
  let P : Equiv.Perm (Fin N) → Equiv.Perm (Fin N) → Polynomial ℝ := fun σ τ =>
    ∑ a : Fin N, Polynomial.C (k (σ a) - k (τ a)) * Polynomial.X ^ (a : ℕ)
  have hP : ∀ σ τ, σ ≠ τ → P σ τ ≠ 0 := by
    intro σ τ hστ h0
    apply hστ
    refine Equiv.ext fun a => ?_
    have hc := congrArg (fun p => Polynomial.coeff p (a : ℕ)) h0
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_zero] at hc
    have : ∑ b : Fin N, (if (a : ℕ) = (b : ℕ) then k (σ b) - k (τ b) else 0) =
        k (σ a) - k (τ a) := by
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hb
        have : (a : ℕ) ≠ b := fun h => hb (Fin.ext h.symm)
        simp [this]
      · simp
    rw [this] at hc
    exact hk (sub_eq_zero.mp hc)
  let Q : Polynomial ℝ := ∏ p ∈ (Finset.univ : Finset (Equiv.Perm (Fin N) × Equiv.Perm (Fin N))).filter
    (fun p => p.1 ≠ p.2), P p.1 p.2
  have hQ : Q ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    exact hP _ _ (Finset.mem_filter.mp hp).2
  obtain ⟨t, ht⟩ : ∃ t : ℝ, Q.eval t ≠ 0 := by
    by_contra hcon
    exact hQ (Polynomial.funext fun t => by simpa using (not_exists.mp hcon t))
  refine ⟨fun a => t ^ (a : ℕ), ?_⟩
  intro σ τ hστ
  by_contra hne
  have hev : (P σ τ).eval t ≠ 0 := by
    intro h0
    apply ht
    simp only [Q, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (i := (σ, τ)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩) h0
  apply hev
  simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  simp only [sub_mul, Finset.sum_sub_distrib]
  rw [sub_eq_zero]
  exact hστ



/- B4-0014-93: Vandermonde matrix of derivatives for distinct frequencies -/
-- NEW (name proposed).
theorem LLFPB4_vandermonde_det_ne_zero {m : ℕ} (lam : Fin m → ℝ)
    (hlam : Function.Injective lam) :
    Matrix.det (fun i j : Fin m => (Complex.I * (lam j : ℂ)) ^ i.val) ≠ 0 := by
  have hinj : Function.Injective (fun j : Fin m => Complex.I * (lam j : ℂ)) := by
    intro a b h
    have := mul_left_cancel₀ Complex.I_ne_zero h
    exact hlam (Complex.ofReal_injective this)
  have := (Matrix.det_vandermonde_ne_zero_iff (v := fun j : Fin m => Complex.I * (lam j : ℂ))).2 hinj
  rw [← Matrix.det_transpose] at this
  exact this



/-- i-th "derivative function" of `∑ c_j exp(I lam_j t)`. -/
def LLFPB4_aux_P_expDeriv {m : ℕ} (lam : Fin m → ℝ) (c : Fin m → ℂ) (i : ℕ) (t : ℝ) : ℂ :=
  ∑ j, c j * (Complex.I * (lam j : ℂ)) ^ i * Complex.exp (Complex.I * (lam j : ℂ) * (t : ℂ))

theorem LLFPB4_aux_P_expDeriv_hasDerivAt {m : ℕ} (lam : Fin m → ℝ) (c : Fin m → ℂ) (i : ℕ)
    (t : ℝ) : HasDerivAt (LLFPB4_aux_P_expDeriv lam c i)
      (LLFPB4_aux_P_expDeriv lam c (i+1) t) t := by
  unfold LLFPB4_aux_P_expDeriv
  have : ∀ j ∈ (Finset.univ : Finset (Fin m)), HasDerivAt
      (fun t : ℝ => c j * (Complex.I * (lam j : ℂ)) ^ i *
        Complex.exp (Complex.I * (lam j : ℂ) * (t : ℂ)))
      (c j * (Complex.I * (lam j : ℂ)) ^ (i+1) *
        Complex.exp (Complex.I * (lam j : ℂ) * (t : ℂ))) t := by
    intro j _
    have h1 : HasDerivAt (fun t : ℝ => Complex.I * (lam j : ℂ) * (t : ℂ))
        (Complex.I * (lam j : ℂ)) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (Complex.I * (lam j : ℂ))
    have h2 := (h1.cexp).const_mul (c j * (Complex.I * (lam j : ℂ)) ^ i)
    convert h2 using 1
    ring
  have := HasDerivAt.fun_sum this
  convert this using 1

/- B4-0014-94: Distinct exponentials are independent on a chamber line segment -/
-- NEW (name proposed).
theorem LLFPB4_exponential_independence {m : ℕ} (lam : Fin m → ℝ)
    (hlam : Function.Injective lam) (c : Fin m → ℂ) (a b : ℝ) (hab : a < b)
    (hz : ∀ t ∈ Set.Ioo a b,
      (∑ j, c j * Complex.exp (Complex.I * (lam j : ℂ) * (t : ℂ))) = 0) :
    ∀ j, c j = 0 := by
  have hzero : ∀ i : ℕ, ∀ t ∈ Set.Ioo a b, LLFPB4_aux_P_expDeriv lam c i t = 0 := by
    intro i
    induction i with
    | zero =>
      intro t ht
      simpa [LLFPB4_aux_P_expDeriv] using hz t ht
    | succ i ih =>
      intro t ht
      have hev : LLFPB4_aux_P_expDeriv lam c i =ᶠ[nhds t] fun _ => 0 :=
        Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) ih
      have h1 := (LLFPB4_aux_P_expDeriv_hasDerivAt lam c i t).congr_of_eventuallyEq hev.symm
      have h2 : HasDerivAt (fun _ : ℝ => (0 : ℂ)) 0 t := hasDerivAt_const _ _
      exact h1.unique h2
  set t0 : ℝ := (a + b) / 2
  have ht0 : t0 ∈ Set.Ioo a b := ⟨by simp only [t0]; linarith, by simp only [t0]; linarith⟩
  set w : Fin m → ℂ := fun j => c j * Complex.exp (Complex.I * (lam j : ℂ) * (t0 : ℂ))
  have hmat : (Matrix.of fun (i j : Fin m) => (Complex.I * (lam j : ℂ)) ^ i.val).mulVec w = 0 := by
    ext i
    have := hzero i.val t0 ht0
    simp only [LLFPB4_aux_P_expDeriv] at this
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply, w]
    rw [← this]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hdet := LLFPB4_vandermonde_det_ne_zero lam hlam
  have hw : w = 0 := by
    have := Matrix.eq_zero_of_mulVec_eq_zero (M := Matrix.of fun (i j : Fin m) => (Complex.I * (lam j : ℂ)) ^ i.val) hdet hmat
    exact this
  intro j
  have := congrFun hw j
  simp only [w, Pi.zero_apply, mul_eq_zero, Complex.exp_ne_zero, or_false] at this
  exact this



theorem LLFPB4_aux_P_amp_ne_zero {N : ℕ} (ε : ℝ) (hε : 0 < ε) (k : Fin N → ℝ)
    (σ : Equiv.Perm (Fin N)) :
    LLFPB4_amp (Complex.I * (ε : ℂ)) (fun a => (k a : ℂ)) σ ≠ 0 := by
  unfold LLFPB4_amp
  refine mul_ne_zero ?_ ?_
  · exact_mod_cast Units.ne_zero (Equiv.Perm.sign σ)
  · rw [Finset.prod_ne_zero_iff]
    intro a _
    rw [Finset.prod_ne_zero_iff]
    intro b _ hzero
    have := congrArg Complex.im hzero
    simp at this
    exact hε.ne' this

theorem LLFPB4_aux_P_chamber_pts (N : ℕ) (L : ℝ) (hL : 0 < L) (v : Fin N → ℝ) :
    ∃ η : ℝ, 0 < η ∧ ∃ x0 : Fin N → ℝ, ∀ t : ℝ, |t| < η →
      StrictMono (fun a => x0 a + t * v a) ∧
        ∀ a, -L/2 < x0 a + t * v a ∧ x0 a + t * v a < L/2 := by
  set g : ℝ := L / ((N : ℝ) + 1) with hgdef
  have hg : 0 < g := div_pos hL (by positivity)
  have hgL : ((N : ℝ) + 1) * g = L := by
    rw [hgdef]; field_simp
  set M : ℝ := ∑ a, |v a| + 1 with hMdef
  have hM : 0 < M := by
    have := Finset.sum_nonneg (fun a (_ : a ∈ Finset.univ) => abs_nonneg (v a))
    linarith
  have hva : ∀ a, |v a| ≤ M := by
    intro a
    have : |v a| ≤ ∑ a, |v a| := Finset.single_le_sum (f := fun a => |v a|)
      (fun a _ => abs_nonneg (v a)) (Finset.mem_univ a)
    linarith
  refine ⟨g / (2 * M), by positivity, fun a => -L / 2 + (((a : ℕ) : ℝ) + 1) * g, fun t ht => ?_⟩
  have hb : ∀ a, |t * v a| < g / 2 := by
    intro a
    rw [abs_mul]
    calc |t| * |v a| ≤ |t| * M := mul_le_mul_of_nonneg_left (hva a) (abs_nonneg t)
      _ < g / (2 * M) * M := mul_lt_mul_of_pos_right ht hM
      _ = g / 2 := by field_simp
  constructor
  · intro a b hab
    have h1 : (a : ℕ) + 1 ≤ (b : ℕ) := hab
    have h2 : ((a : ℕ) : ℝ) + 1 ≤ ((b : ℕ) : ℝ) := by exact_mod_cast h1
    have h3 := abs_lt.mp (hb a)
    have h4 := abs_lt.mp (hb b)
    have h5 := mul_le_mul_of_nonneg_right h2 hg.le
    simp only
    nlinarith
  · intro a
    have h3 := abs_lt.mp (hb a)
    have h1 : (a : ℕ) + 1 ≤ N := a.isLt
    have h2 : ((a : ℕ) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast h1
    have h0 : (0 : ℝ) ≤ ((a : ℕ) : ℝ) := Nat.cast_nonneg _
    have h5 := mul_le_mul_of_nonneg_right h2 hg.le
    constructor <;> nlinarith

/- B4-0014-95: The real-root chamber wavefunction is not identically zero -/
-- NEW (name proposed).
theorem LLFPB4_chi_not_identically_zero {N : ℕ} (L ε : ℝ)
    (hL : 0 < L) (hε : 0 < ε) (k : Fin N → ℝ)
    (hk : Function.Injective k) :
    ∃ x : Fin N → ℝ, StrictMono x ∧
      (∀ a, -L/2 < x a ∧ x a < L/2) ∧
      LLFPB4_chi (Complex.I * (ε : ℂ)) (fun a => (k a : ℂ)) x ≠ 0 := by
  by_contra hcon
  have hzero : ∀ x : Fin N → ℝ, StrictMono x → (∀ a, -L/2 < x a ∧ x a < L/2) →
      LLFPB4_chi (Complex.I * (ε : ℂ)) (fun a => (k a : ℂ)) x = 0 := by
    intro x hx hb
    by_contra hne
    exact hcon ⟨x, hx, hb, hne⟩
  obtain ⟨v, hv⟩ := LLFPB4_separating_direction k hk
  obtain ⟨η, hη, x0, hx0⟩ := LLFPB4_aux_P_chamber_pts N L hL v
  let e := Fintype.equivFin (Equiv.Perm (Fin N))
  let lam : Fin (Fintype.card (Equiv.Perm (Fin N))) → ℝ :=
    fun j => ∑ a, k (e.symm j a) * v a
  let c : Fin (Fintype.card (Equiv.Perm (Fin N))) → ℂ := fun j =>
    LLFPB4_amp (Complex.I * (ε : ℂ)) (fun a => (k a : ℂ)) (e.symm j) *
      Complex.exp (Complex.I * ∑ a, (k (e.symm j a) : ℂ) * (x0 a : ℂ))
  have hlam : Function.Injective lam := hv.comp e.symm.injective
  have hind := LLFPB4_exponential_independence lam hlam c (-η) η (by linarith) (by
    intro t ht
    have hat : |t| < η := abs_lt.mpr ⟨ht.1, ht.2⟩
    obtain ⟨hmono, hbox⟩ := hx0 t hat
    have h0 := hzero _ hmono hbox
    unfold LLFPB4_chi at h0
    rw [← Equiv.sum_comp e.symm] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [c, lam]
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    have hsum : ∑ a, (k (e.symm j a) : ℂ) * (((x0 a + t * v a : ℝ)) : ℂ) =
        ∑ a, (k (e.symm j a) : ℂ) * (x0 a : ℂ) +
          (∑ a, ((k (e.symm j a) * v a : ℝ) : ℂ)) * (t : ℂ) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      push_cast
      ring
    rw [hsum]
    push_cast
    ring)
  have h1 := hind (e 1)
  simp only [c, Equiv.symm_apply_apply] at h1
  rcases mul_eq_zero.mp h1 with h | h
  · exact LLFPB4_aux_P_amp_ne_zero ε hε k 1 h
  · exact Complex.exp_ne_zero _ h



/- B4-0014-96: The interval L2 norm of the real-root wavefunction is positive -/
-- NEW (name proposed).
theorem LLFPB4_intervalChi_norm_pos {N : ℕ} (L ε : ℝ)
    (hL : 0 < L) (hε : 0 < ε) (k : Fin N → ℝ)
    (hk : Function.Injective k) :
    0 < ‖LLFPB4_intervalChi L (Complex.I * (ε : ℂ)) (fun a => (k a : ℂ))‖ := by
  rw [norm_pos_iff]
  intro h0
  have hcoe : (LLFPB4_intervalChi L (Complex.I * (ε : ℂ)) (fun a => (k a : ℂ)) :
      LiebLiniger.FixedPeriod.Quantum.ProductL2
        (LiebLiniger.FixedPeriod.Quantum.transferIntervalMeasure L) (Fin N)) = 0 := by
    rw [h0]; rfl
  have hae := LLFPB4_intervalChi_coeFn L (Complex.I * (ε : ℂ)) (fun a => (k a : ℂ))
  rw [hcoe] at hae
  have hw0 : LLFPB4_wave (Complex.I * (ε : ℂ)) (fun a => (k a : ℂ)) =ᵐ[
      LiebLiniger.FixedPeriod.Quantum.transferCoordinateMeasure L N] 0 :=
    hae.symm.trans (MeasureTheory.Lp.coeFn_zero ℂ 2 _)
  obtain ⟨x, hmono, hbox, hne⟩ := LLFPB4_chi_not_identically_zero L ε hL hε k hk
  have hwx : LLFPB4_wave (Complex.I * (ε : ℂ)) (fun a => (k a : ℂ)) x ≠ 0 := by
    rw [LLFPB4_wave_on_increasing_chamber _ _ x hmono]
    exact hne
  have hcont := (LLFPB4_wave_continuous_symmetric (Complex.I * (ε : ℂ))
    (fun a => (k a : ℂ))).1
  set S : Set (Fin N → ℝ) := {y | LLFPB4_wave (Complex.I * (ε : ℂ)) (fun a => (k a : ℂ)) y ≠ 0} ∩
    Set.pi Set.univ (fun _ : Fin N => Set.Ioo (-L / 2) (L / 2)) with hS
  have hSopen : IsOpen S :=
    (isOpen_ne_fun hcont continuous_const).inter (isOpen_set_pi Set.finite_univ
      fun _ _ => isOpen_Ioo)
  have hSne : S.Nonempty := ⟨x, hwx, fun a _ => hbox a⟩
  have hvol : 0 < (volume : MeasureTheory.Measure (Fin N → ℝ)) S :=
    hSopen.measure_pos _ hSne
  have hSsub : S ⊆ Set.pi Set.univ (fun _ : Fin N => Set.Icc (-L / 2) (L / 2)) := by
    intro y hy a _
    exact ⟨(hy.2 a trivial).1.le, (hy.2 a trivial).2.le⟩
  have hmeas : MeasurableSet S := hSopen.measurableSet
  have hμ : LiebLiniger.FixedPeriod.Quantum.transferCoordinateMeasure L N S =
      (volume : MeasureTheory.Measure (Fin N → ℝ)) S := by
    rw [LiebLiniger.FixedPeriod.Quantum.transferCoordinateMeasure_eq_restrict_closedCube,
      MeasureTheory.Measure.restrict_apply hmeas, Set.inter_eq_left.mpr hSsub]
  have hnull : LiebLiniger.FixedPeriod.Quantum.transferCoordinateMeasure L N S = 0 := by
    refine MeasureTheory.measure_mono_null ?_ (MeasureTheory.ae_iff.mp hw0)
    intro y hy
    exact hy.1
  rw [hμ] at hnull
  exact hvol.ne' hnull



/- B4-0014-97: The single normalized circle vector betheVec -/
-- NEW (names proposed); one vector for all P1 and later0012/0015 consumers.
noncomputable def LLFPB4_circleChi {N : ℕ} (L : ℝ) [Fact (0 < L)]
    (ε : ℝ) (K : Fin N → ℂ) :
    LiebLiniger.FixedPeriod.Quantum.SymmetricSector
      (volume : MeasureTheory.Measure (AddCircle L)) N :=
  (LiebLiniger.FixedPeriod.Quantum.circleIntervalSymmetricSectorEquiv L N).symm
    (LLFPB4_intervalChi L (Complex.I * (ε : ℂ)) K)

noncomputable def LLFPB4_betheVec {N : ℕ} (L : ℝ) [Fact (0 < L)]
    (ε : ℝ) (K : Fin N → ℂ) :
    LiebLiniger.FixedPeriod.Quantum.SymmetricSector
      (volume : MeasureTheory.Measure (AddCircle L)) N :=
  ((‖LLFPB4_circleChi L ε K‖ : ℝ) : ℂ)⁻¹ • LLFPB4_circleChi L ε K

theorem LLFPB4_betheVec_norm {N : ℕ} (L : ℝ) [Fact (0 < L)]
    (ε : ℝ) (hε : 0 < ε) (k : Fin N → ℝ) (hk : Function.Injective k) :
    ‖LLFPB4_betheVec L ε (fun a => (k a : ℂ))‖ = 1 := by
  have hpos := LLFPB4_intervalChi_norm_pos L ε (Fact.out : 0 < L) hε k hk
  have hn : ‖LLFPB4_circleChi L ε (fun a => (k a : ℂ))‖ =
      ‖LLFPB4_intervalChi L (Complex.I * (ε : ℂ)) (fun a => (k a : ℂ))‖ := by
    unfold LLFPB4_circleChi
    exact LinearIsometryEquiv.norm_map _ _
  unfold LLFPB4_betheVec
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), hn]
  exact inv_mul_cancel₀ (ne_of_gt hpos)



/- B4-0014-106: A.e. representative replacement under a selected-coordinate fibre -/
-- NEW (name proposed); joint null-set transport, before restricting to input intervals.
theorem LLFPB4_replacement_ae {r n : ℕ} (L : ℝ) (e : Fin r ↪ Fin n)
    (φ ψ : (Fin n → ℝ) → ℂ)
    (heq : φ =ᵐ[LiebLiniger.FixedPeriod.Quantum.transferCoordinateMeasure L n] ψ) :
    ∀ᵐ x ∂LiebLiniger.FixedPeriod.Quantum.transferCoordinateMeasure L n,
      ∀ᵐ y ∂LiebLiniger.FixedPeriod.Quantum.transferCoordinateMeasure L r,
        φ (LiebLiniger.FixedPeriod.Quantum.selectedCoordinateReplacement e x y) =
          ψ (LiebLiniger.FixedPeriod.Quantum.selectedCoordinateReplacement e x y) := by
  have hrn : r ≤ n := by simpa using Fintype.card_le_of_embedding e
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hrn
  exact MeasureTheory.Measure.ae_ae_of_ae_prod
    (LiebLiniger.FixedPeriod.Quantum.selectedCoordinateReplacement_ae_eq
      (LiebLiniger.FixedPeriod.Quantum.transferIntervalMeasure L) r k e heq)



theorem LLFPB4_aux_P_repl_continuous {r n : ℕ} (e : Fin r ↪ Fin n) (x : Fin n → ℝ) :
    Continuous (fun y : Fin r → ℝ =>
      LiebLiniger.FixedPeriod.Quantum.selectedCoordinateReplacement e x y) := by
  refine continuous_pi fun i => ?_
  by_cases h : ∃ j, e j = i
  · obtain ⟨j, rfl⟩ := h
    have : (fun y : Fin r → ℝ =>
        LiebLiniger.FixedPeriod.Quantum.selectedCoordinateReplacement e x y (e j)) =
        fun y => y j :=
      funext fun y => LiebLiniger.FixedPeriod.Quantum.selectedCoordinateReplacement_selected e x y j
    rw [this]
    exact continuous_apply j
  · have : (fun y : Fin r → ℝ =>
        LiebLiniger.FixedPeriod.Quantum.selectedCoordinateReplacement e x y i) = fun _ => x i :=
      funext fun y =>
        LiebLiniger.FixedPeriod.Quantum.selectedCoordinateReplacement_unselected e x y i h
    rw [this]
    exact continuous_const

theorem LLFPB4_aux_P_phase_continuous (z : ℂ) {r n : ℕ} (φ : (Fin n → ℝ) → ℂ)
    (hc : Continuous φ) (e : Fin r ↪ Fin n) (x : Fin n → ℝ) :
    Continuous (fun y : Fin r → ℝ =>
      Complex.exp (Complex.I * z * ((∑ j, (x (e j) - y j) : ℝ) : ℂ)) *
        φ (LiebLiniger.FixedPeriod.Quantum.selectedCoordinateReplacement e x y)) := by
  refine Continuous.mul ?_ (hc.comp (LLFPB4_aux_P_repl_continuous e x))
  exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
    (continuous_finset_sum _ fun j _ => continuous_const.sub (continuous_apply j))))

theorem LLFPB4_aux_P_integrable_Ioo {r : ℕ} (q : (Fin r → ℝ) → ℂ) (hq : Continuous q)
    (a b : Fin r → ℝ) :
    Integrable q (Measure.pi fun i => (volume : Measure ℝ).restrict (Set.Ioo (a i) (b i))) := by
  rw [← Measure.restrict_pi_pi]
  refine IntegrableOn.mono_set (t := Set.pi Set.univ fun i => Set.Icc (a i) (b i)) ?_
    (Set.pi_mono fun i _ => Set.Ioo_subset_Icc_self)
  exact hq.continuousOn.integrableOn_compact (isCompact_univ_pi fun i => isCompact_Icc)

theorem LLFPB4_aux_P_pi_Ioo_subset {r : ℕ} (L : ℝ) (a b : Fin r → ℝ)
    (ha : ∀ i, -L / 2 ≤ a i) (hb : ∀ i, b i ≤ L / 2) :
    Set.pi Set.univ (fun i => Set.Ioo (a i) (b i)) ⊆
      Set.pi Set.univ (fun _ : Fin r => Set.Icc (-L / 2) (L / 2)) := by
  intro y hy i _
  have := hy i (Set.mem_univ i)
  exact ⟨(ha i).trans this.1.le, this.2.le.trans (hb i)⟩

theorem LLFPB4_aux_P_box_integral_ae {r n : ℕ} (L : ℝ) (z : ℂ) (e : Fin r ↪ Fin n)
    (φ ψ : (Fin n → ℝ) → ℂ) (x : Fin n → ℝ) (B : Set (Fin r → ℝ))
    (hB : B ⊆ Set.pi Set.univ (fun _ : Fin r => Set.Icc (-L / 2) (L / 2)))
    (hx : ∀ᵐ y ∂LiebLiniger.FixedPeriod.Quantum.transferCoordinateMeasure L r,
      φ (LiebLiniger.FixedPeriod.Quantum.selectedCoordinateReplacement e x y) =
        ψ (LiebLiniger.FixedPeriod.Quantum.selectedCoordinateReplacement e x y)) :
    (∫ y in B, Complex.exp (Complex.I * z * ((∑ j, (x (e j) - y j) : ℝ) : ℂ)) *
        φ (LiebLiniger.FixedPeriod.Quantum.selectedCoordinateReplacement e x y)
      ∂(Measure.pi fun _ : Fin r => (volume : Measure ℝ))) =
    ∫ y in B, Complex.exp (Complex.I * z * ((∑ j, (x (e j) - y j) : ℝ) : ℂ)) *
        ψ (LiebLiniger.FixedPeriod.Quantum.selectedCoordinateReplacement e x y)
      ∂(Measure.pi fun _ : Fin r => (volume : Measure ℝ)) := by
  rw [LiebLiniger.FixedPeriod.Quantum.transferCoordinateMeasure_eq_restrict_closedCube] at hx
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [MeasureTheory.ae_restrict_of_ae_restrict_of_subset hB hx] with y hy
  simp only [hy]

theorem LLFPB4_aux_P_A_lower_ge (L : ℝ) {s : ℕ} (x : Fin (s + 1) → ℝ)
    (hxb : ∀ i, -L / 2 < x i ∧ x i < L / 2) (i : Fin (s + 1)) :
    -L / 2 ≤ LiebLiniger.FixedPeriod.Quantum.transferAInputLower L x i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact le_rfl
  · exact (hxb j.castSucc).1.le

theorem LLFPB4_aux_P_A_lower_le (L : ℝ) {s : ℕ} (x : Fin (s + 1) → ℝ)
    (hx : StrictMono x) (hxb : ∀ i, -L / 2 < x i ∧ x i < L / 2) (i : Fin (s + 1)) :
    LiebLiniger.FixedPeriod.Quantum.transferAInputLower L x i ≤ x i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact (hxb 0).1.le
  · exact (hx (show j.castSucc < j.succ by change j.val < j.val + 1; omega)).le

theorem LLFPB4_aux_P_A_inputInterval_eq_lower (L : ℝ) {s : ℕ} (x : Fin (s + 1) → ℝ) :
    LiebLiniger.FixedPeriod.Quantum.transferAInputInterval L x =
      fun i => Set.Ioo (LiebLiniger.FixedPeriod.Quantum.transferAInputLower L x i) (x i) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

theorem LLFPB4_aux_P_A_interval_eq_ordinary (L : ℝ) (z : ℂ) (s k : ℕ)
    (φ : (Fin ((s + 1) + k) → ℝ) → ℂ) (hc : Continuous φ)
    (x : Fin ((s + 1) + k) → ℝ) (hx : StrictMono x)
    (hxb : ∀ i, -L / 2 < x i ∧ x i < L / 2) :
    LiebLiniger.FixedPeriod.Quantum.transferAIntervalFormula L z s k φ x =
      LiebLiniger.FixedPeriod.Quantum.transferAOrdinaryFormula L z s k φ x := by
  unfold LiebLiniger.FixedPeriod.Quantum.transferAIntervalFormula
    LiebLiniger.FixedPeriod.Quantum.transferAOrdinaryFormula
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  have hmono : StrictMono (x ∘ (t.val.orderEmbOfFin t.property).toEmbedding) :=
    hx.comp (t.val.orderEmbOfFin t.property).strictMono
  have hxb' : ∀ i, -L / 2 < (x ∘ (t.val.orderEmbOfFin t.property).toEmbedding) i ∧
      (x ∘ (t.val.orderEmbOfFin t.property).toEmbedding) i < L / 2 :=
    fun i => hxb _
  have hq := LLFPB4_aux_P_phase_continuous z φ hc (t.val.orderEmbOfFin t.property).toEmbedding x
  have hF := LiebLiniger.FixedPeriod.Quantum.successiveOrdinaryIntervalIntegral_fubini (s + 1)
    (LiebLiniger.FixedPeriod.Quantum.transferAInputLower L
      (x ∘ (t.val.orderEmbOfFin t.property).toEmbedding))
    (x ∘ (t.val.orderEmbOfFin t.property).toEmbedding)
    (LiebLiniger.FixedPeriod.Quantum.transferASelectedPhaseIntegrand L z φ
      (t.val.orderEmbOfFin t.property).toEmbedding x)
    (LLFPB4_aux_P_A_lower_le L _ hmono hxb')
    (LLFPB4_aux_P_integrable_Ioo _ hq _ _)
  change (∫ y, LiebLiniger.FixedPeriod.Quantum.transferASelectedPhaseIntegrand L z φ
      (t.val.orderEmbOfFin t.property).toEmbedding x y
      ∂((Measure.pi fun _ : Fin (s + 1) => (volume : Measure ℝ)).restrict
        (Set.pi Set.univ (LiebLiniger.FixedPeriod.Quantum.transferAInputInterval L
          (x ∘ (t.val.orderEmbOfFin t.property).toEmbedding))))) = _
  rw [LLFPB4_aux_P_A_inputInterval_eq_lower, Measure.restrict_pi_pi]
  exact hF.2.symm

theorem LLFPB4_aux_P_A_interval_ae (L : ℝ) (z : ℂ) (s k : ℕ)
    (φ ψ : (Fin ((s + 1) + k) → ℝ) → ℂ)
    (heq : φ =ᵐ[LiebLiniger.FixedPeriod.Quantum.transferCoordinateMeasure L ((s + 1) + k)] ψ) :
    ∀ᵐ x ∂LiebLiniger.FixedPeriod.Quantum.transferCoordinateMeasure L ((s + 1) + k),
      (∀ i, -L / 2 < x i ∧ x i < L / 2) → StrictMono x →
        LiebLiniger.FixedPeriod.Quantum.transferAIntervalFormula L z s k φ x =
          LiebLiniger.FixedPeriod.Quantum.transferAIntervalFormula L z s k ψ x := by
  have hall := MeasureTheory.ae_all_iff.2 fun t : Set.powersetCard (Fin ((s + 1) + k)) (s + 1) =>
    LLFPB4_replacement_ae L (t.val.orderEmbOfFin t.property).toEmbedding φ ψ heq
  filter_upwards [hall] with x hx hxb hmono
  unfold LiebLiniger.FixedPeriod.Quantum.transferAIntervalFormula
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  have hxb' : ∀ i, -L / 2 < (x ∘ (t.val.orderEmbOfFin t.property).toEmbedding) i ∧
      (x ∘ (t.val.orderEmbOfFin t.property).toEmbedding) i < L / 2 :=
    fun i => hxb _
  refine LLFPB4_aux_P_box_integral_ae L z (t.val.orderEmbOfFin t.property).toEmbedding φ ψ x _ ?_
    (hx t)
  rw [LLFPB4_aux_P_A_inputInterval_eq_lower]
  exact LLFPB4_aux_P_pi_Ioo_subset L _ _ (LLFPB4_aux_P_A_lower_ge L _ hxb')
    (fun i => (hxb' i).2.le)

/- B4-0014-107: The literal positive A formula for an explicit continuous representative -/
-- NEW (name proposed); a.e. literal action with an explicitly selected representative.
theorem LLFPB4_A_positive_representative (L : ℝ) [Fact (0 < L)]
    (ε : ℝ) (z : ℂ) (s k : ℕ)
    (f : LiebLiniger.FixedPeriod.Quantum.SymmetricSector
      (volume : MeasureTheory.Measure (AddCircle L)) ((s+1)+k))
    (φ : (Fin ((s+1)+k) → ℝ) → ℂ) (hc : Continuous φ)
    (hs : ∀ (σ : Equiv.Perm (Fin ((s+1)+k))) x, φ (x ∘ σ) = φ x)
    (hrep : φ =ᵐ[LiebLiniger.FixedPeriod.Quantum.transferCoordinateMeasure L ((s+1)+k)]
      LiebLiniger.FixedPeriod.Quantum.physicalTransferWavefunction L ((s+1)+k) f) :
    ∀ᵐ x ∂LiebLiniger.FixedPeriod.Quantum.transferCoordinateMeasure L ((s+1)+k),
      StrictMono x →
        LiebLiniger.FixedPeriod.Quantum.physicalTransferWavefunction L ((s+1)+k)
          (LiebLiniger.FixedPeriod.Quantum.wickNumberMap
            (volume : MeasureTheory.Measure (AddCircle L)) ε
            (LiebLiniger.FixedPeriod.Quantum.transferCoefficientAOperator L z (s+1))
            ((s+1)+k) f) x =
          (ε : ℂ)^(s+1) *
            LiebLiniger.FixedPeriod.Quantum.transferAOrdinaryFormula L z s k φ x := by
  filter_upwards [LiebLiniger.FixedPeriod.Quantum.wickA_coordinate_formula L ε z s k f,
    LLFPB4_aux_P_A_interval_ae L z s k φ _ hrep,
    LiebLiniger.FixedPeriod.Quantum.ae_transferCoordinates_mem_Ioo L ((s+1)+k)] with x hx hag hxb
  intro hmono
  have hxb' : ∀ i, -L / 2 < x i ∧ x i < L / 2 := fun i => hxb i
  rw [hx hmono, ← hag hxb' hmono,
    LLFPB4_aux_P_A_interval_eq_ordinary L z s k φ hc x hmono hxb']



theorem LLFPB4_aux_P_D_upper_le (L : ℝ) {s : ℕ} (x : Fin (s + 1) → ℝ)
    (hxb : ∀ i, -L / 2 < x i ∧ x i < L / 2) (i : Fin (s + 1)) :
    LiebLiniger.FixedPeriod.Quantum.transferDInputUpper L x i ≤ L / 2 := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [LiebLiniger.FixedPeriod.Quantum.transferDInputUpper, Fin.lastCases_last, le_refl]
  · simp only [LiebLiniger.FixedPeriod.Quantum.transferDInputUpper, Fin.lastCases_castSucc]
    exact (hxb j.succ).2.le

theorem LLFPB4_aux_P_D_upper_ge (L : ℝ) {s : ℕ} (x : Fin (s + 1) → ℝ)
    (hx : StrictMono x) (hxb : ∀ i, -L / 2 < x i ∧ x i < L / 2) (i : Fin (s + 1)) :
    x i ≤ LiebLiniger.FixedPeriod.Quantum.transferDInputUpper L x i := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [LiebLiniger.FixedPeriod.Quantum.transferDInputUpper, Fin.lastCases_last] using
      (hxb (Fin.last s)).2.le
  · simpa only [LiebLiniger.FixedPeriod.Quantum.transferDInputUpper, Fin.lastCases_castSucc] using
      (hx (show j.castSucc < j.succ by change j.val < j.val + 1; omega)).le

theorem LLFPB4_aux_P_D_inputInterval_eq_upper (L : ℝ) {s : ℕ} (x : Fin (s + 1) → ℝ) :
    LiebLiniger.FixedPeriod.Quantum.transferDInputInterval L x =
      fun i => Set.Ioo (x i) (LiebLiniger.FixedPeriod.Quantum.transferDInputUpper L x i) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [LiebLiniger.FixedPeriod.Quantum.transferDInputInterval_last,
      LiebLiniger.FixedPeriod.Quantum.transferDInputUpper, Fin.lastCases_last]
  · simp only [LiebLiniger.FixedPeriod.Quantum.transferDInputInterval_castSucc,
      LiebLiniger.FixedPeriod.Quantum.transferDInputUpper, Fin.lastCases_castSucc]

theorem LLFPB4_aux_P_D_interval_eq_ordinary (L : ℝ) (z : ℂ) (s k : ℕ)
    (φ : (Fin ((s + 1) + k) → ℝ) → ℂ) (hc : Continuous φ)
    (x : Fin ((s + 1) + k) → ℝ) (hx : StrictMono x)
    (hxb : ∀ i, -L / 2 < x i ∧ x i < L / 2) :
    LiebLiniger.FixedPeriod.Quantum.transferDIntervalFormula L z s k φ x =
      LiebLiniger.FixedPeriod.Quantum.transferDOrdinaryFormula L z s k φ x := by
  unfold LiebLiniger.FixedPeriod.Quantum.transferDIntervalFormula
    LiebLiniger.FixedPeriod.Quantum.transferDOrdinaryFormula
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  have hmono : StrictMono (x ∘ (t.val.orderEmbOfFin t.property).toEmbedding) :=
    hx.comp (t.val.orderEmbOfFin t.property).strictMono
  have hxb' : ∀ i, -L / 2 < (x ∘ (t.val.orderEmbOfFin t.property).toEmbedding) i ∧
      (x ∘ (t.val.orderEmbOfFin t.property).toEmbedding) i < L / 2 :=
    fun i => hxb _
  have hq := LLFPB4_aux_P_phase_continuous z φ hc (t.val.orderEmbOfFin t.property).toEmbedding x
  have hF := LiebLiniger.FixedPeriod.Quantum.successiveOrdinaryIntervalIntegral_fubini (s + 1)
    (x ∘ (t.val.orderEmbOfFin t.property).toEmbedding)
    (LiebLiniger.FixedPeriod.Quantum.transferDInputUpper L
      (x ∘ (t.val.orderEmbOfFin t.property).toEmbedding))
    (LiebLiniger.FixedPeriod.Quantum.transferDSelectedPhaseIntegrand L z φ
      (t.val.orderEmbOfFin t.property).toEmbedding x)
    (LLFPB4_aux_P_D_upper_ge L _ hmono hxb')
    (LLFPB4_aux_P_integrable_Ioo _ hq _ _)
  change (∫ y, LiebLiniger.FixedPeriod.Quantum.transferDSelectedPhaseIntegrand L z φ
      (t.val.orderEmbOfFin t.property).toEmbedding x y
      ∂((Measure.pi fun _ : Fin (s + 1) => (volume : Measure ℝ)).restrict
        (Set.pi Set.univ (LiebLiniger.FixedPeriod.Quantum.transferDInputInterval L
          (x ∘ (t.val.orderEmbOfFin t.property).toEmbedding))))) = _
  rw [LLFPB4_aux_P_D_inputInterval_eq_upper, Measure.restrict_pi_pi]
  exact hF.2.symm

theorem LLFPB4_aux_P_D_interval_ae (L : ℝ) (z : ℂ) (s k : ℕ)
    (φ ψ : (Fin ((s + 1) + k) → ℝ) → ℂ)
    (heq : φ =ᵐ[LiebLiniger.FixedPeriod.Quantum.transferCoordinateMeasure L ((s + 1) + k)] ψ) :
    ∀ᵐ x ∂LiebLiniger.FixedPeriod.Quantum.transferCoordinateMeasure L ((s + 1) + k),
      (∀ i, -L / 2 < x i ∧ x i < L / 2) → StrictMono x →
        LiebLiniger.FixedPeriod.Quantum.transferDIntervalFormula L z s k φ x =
          LiebLiniger.FixedPeriod.Quantum.transferDIntervalFormula L z s k ψ x := by
  have hall := MeasureTheory.ae_all_iff.2 fun t : Set.powersetCard (Fin ((s + 1) + k)) (s + 1) =>
    LLFPB4_replacement_ae L (t.val.orderEmbOfFin t.property).toEmbedding φ ψ heq
  filter_upwards [hall] with x hx hxb hmono
  unfold LiebLiniger.FixedPeriod.Quantum.transferDIntervalFormula
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  have hxb' : ∀ i, -L / 2 < (x ∘ (t.val.orderEmbOfFin t.property).toEmbedding) i ∧
      (x ∘ (t.val.orderEmbOfFin t.property).toEmbedding) i < L / 2 :=
    fun i => hxb _
  refine LLFPB4_aux_P_box_integral_ae L z (t.val.orderEmbOfFin t.property).toEmbedding φ ψ x _ ?_
    (hx t)
  rw [LLFPB4_aux_P_D_inputInterval_eq_upper]
  exact LLFPB4_aux_P_pi_Ioo_subset L _ _ (fun i => (hxb' i).1.le)
    (LLFPB4_aux_P_D_upper_le L _ hxb')

/- B4-0014-108: The literal positive D formula for an explicit continuous representative -/
-- NEW (name proposed); a.e. literal action with an explicitly selected representative.
theorem LLFPB4_D_positive_representative (L : ℝ) [Fact (0 < L)]
    (ε : ℝ) (z : ℂ) (s k : ℕ)
    (f : LiebLiniger.FixedPeriod.Quantum.SymmetricSector
      (volume : MeasureTheory.Measure (AddCircle L)) ((s+1)+k))
    (φ : (Fin ((s+1)+k) → ℝ) → ℂ) (hc : Continuous φ)
    (hs : ∀ (σ : Equiv.Perm (Fin ((s+1)+k))) x, φ (x ∘ σ) = φ x)
    (hrep : φ =ᵐ[LiebLiniger.FixedPeriod.Quantum.transferCoordinateMeasure L ((s+1)+k)]
      LiebLiniger.FixedPeriod.Quantum.physicalTransferWavefunction L ((s+1)+k) f) :
    ∀ᵐ x ∂LiebLiniger.FixedPeriod.Quantum.transferCoordinateMeasure L ((s+1)+k),
      StrictMono x →
        LiebLiniger.FixedPeriod.Quantum.physicalTransferWavefunction L ((s+1)+k)
          (LiebLiniger.FixedPeriod.Quantum.wickNumberMap
            (volume : MeasureTheory.Measure (AddCircle L)) ε
            (LiebLiniger.FixedPeriod.Quantum.transferCoefficientDOperator L z (s+1))
            ((s+1)+k) f) x =
          (ε : ℂ)^(s+1) *
            LiebLiniger.FixedPeriod.Quantum.transferDOrdinaryFormula L z s k φ x := by
  filter_upwards [LiebLiniger.FixedPeriod.Quantum.wickD_coordinate_formula L ε z s k f,
    LLFPB4_aux_P_D_interval_ae L z s k φ _ hrep,
    LiebLiniger.FixedPeriod.Quantum.ae_transferCoordinates_mem_Ioo L ((s+1)+k)] with x hx hag hxb
  intro hmono
  have hxb' : ∀ i, -L / 2 < x i ∧ x i < L / 2 := fun i => hxb i
  rw [hx hmono, ← hag hxb' hmono,
    LLFPB4_aux_P_D_interval_eq_ordinary L z s k φ hc x hmono hxb']



/- B4-0014-113: Explicit equivalence between selected ranks and selected-coordinate subtypes -/
-- NEW (names proposed); hmem is only the constructor's range-membership witness.
def LLFPB4_selectedForward {r n : ℕ} (t : Set.powersetCard (Fin n) r)
    (hmem : ∀ j : Fin r, (t.val.orderEmbOfFin t.property) j ∈ t.val)
    (j : Fin r) : {i : Fin n // i ∈ t.val} :=
  ⟨(t.val.orderEmbOfFin t.property) j, hmem j⟩

def LLFPB4_selectedRank {r n : ℕ} (t : Set.powersetCard (Fin n) r)
    (i : {i : Fin n // i ∈ t.val}) : Fin r :=
  ⟨(t.val.filter (fun j => j < i.val)).card, by
    have hs : t.val.filter (fun j => j < i.val) ⊂ t.val := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩
      intro heq
      have hi : i.val ∈ t.val.filter (fun j => j < i.val) := heq.symm ▸ i.property
      exact (lt_irrefl i.val) (Finset.mem_filter.mp hi).2
    have hc := Finset.card_lt_card hs
    have hr : t.val.card = r := t.property
    exact lt_of_lt_of_eq hc hr⟩

theorem LLFPB4_aux_P_range {r n : ℕ} (t : Set.powersetCard (Fin n) r) :
    Set.range (t.val.orderEmbOfFin t.property) = ↑t.val :=
  Finset.range_orderEmbOfFin t.val t.property

theorem LLFPB4_selectedForward_mem {r n : ℕ} (t : Set.powersetCard (Fin n) r) :
    ∀ j : Fin r, (t.val.orderEmbOfFin t.property) j ∈ t.val := fun j =>
  Finset.orderEmbOfFin_mem _ _ j


theorem LLFPB4_selected_rank_left {r n : ℕ} (t : Set.powersetCard (Fin n) r)
    (hmem : ∀ j : Fin r, (t.val.orderEmbOfFin t.property) j ∈ t.val) :
    Function.LeftInverse (LLFPB4_selectedRank t) (LLFPB4_selectedForward t hmem) := by
  intro j
  apply Fin.ext
  show (t.val.filter (fun x => x < (t.val.orderEmbOfFin t.property) j)).card = j.val
  have h : t.val.filter (fun x => x < (t.val.orderEmbOfFin t.property) j) =
      (Finset.Iio j).map
        (t.val.orderEmbOfFin t.property).toEmbedding := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_Iio,
      RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨hx, hxj⟩
      have : x ∈ Set.range (t.val.orderEmbOfFin t.property) := by
        rw [LLFPB4_aux_P_range]; exact hx
      obtain ⟨i, rfl⟩ := this
      exact ⟨i, (OrderEmbedding.lt_iff_lt _).1 hxj, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem _ _ i, (OrderEmbedding.lt_iff_lt _).2 hi⟩
  rw [h, Finset.card_map, Fin.card_Iio]


theorem LLFPB4_selected_rank_right {r n : ℕ} (t : Set.powersetCard (Fin n) r)
    (hmem : ∀ j : Fin r, (t.val.orderEmbOfFin t.property) j ∈ t.val) :
    Function.RightInverse (LLFPB4_selectedRank t) (LLFPB4_selectedForward t hmem) := by
  intro i
  have : i.val ∈ Set.range (t.val.orderEmbOfFin t.property) := by
    rw [LLFPB4_aux_P_range]; exact i.property
  obtain ⟨j, hj⟩ := this
  have hi : i = LLFPB4_selectedForward t hmem j := Subtype.ext hj.symm
  rw [hi, LLFPB4_selected_rank_left t hmem j]



def LLFPB4_aux_P_selEquiv {r n : ℕ} (t : Set.powersetCard (Fin n) r) :
    Fin r ≃ {i : Fin n // i ∈ t.val} where
  toFun := LLFPB4_selectedForward t (LLFPB4_selectedForward_mem t)
  invFun := LLFPB4_selectedRank t
  left_inv := LLFPB4_selected_rank_left t (LLFPB4_selectedForward_mem t)
  right_inv := LLFPB4_selected_rank_right t (LLFPB4_selectedForward_mem t)

theorem LLFPB4_aux_P_selEquiv_val {r n : ℕ} (t : Set.powersetCard (Fin n) r) (j : Fin r) :
    ((LLFPB4_aux_P_selEquiv t j : {i : Fin n // i ∈ t.val}) : Fin n) =
      t.val.orderEmbOfFin t.property j := rfl

theorem LLFPB4_aux_P_mem_iff {r n : ℕ} (t : Set.powersetCard (Fin n) r) (i : Fin n) :
    i ∈ t.val ↔ ∃ m, t.val.orderEmbOfFin t.property m = i := by
  have := LLFPB4_aux_P_range t
  constructor
  · intro h
    have h' : i ∈ Set.range (t.val.orderEmbOfFin t.property) := by rw [this]; exact h
    exact h'
  · rintro ⟨m, rfl⟩
    exact Finset.orderEmbOfFin_mem _ _ m

/-- reindexing a selected-subtype integral to the rank-indexed ordinary integral. -/
theorem LLFPB4_aux_P_sel_integral {r n : ℕ} (t : Set.powersetCard (Fin n) r) (z : ℂ)
    (φ : (Fin n → ℝ) → ℂ) (x : Fin n → ℝ)
    (A B : {i : Fin n // i ∈ t.val} → ℝ) (lo hi : Fin r → ℝ)
    (hA : ∀ j, A (LLFPB4_aux_P_selEquiv t j) = lo j)
    (hB : ∀ j, B (LLFPB4_aux_P_selEquiv t j) = hi j) :
    (∫ y : {i : Fin n // i ∈ t.val} → ℝ,
      Complex.exp (Complex.I * z * ∑ i : {i : Fin n // i ∈ t.val},
        ((x i.val - y i : ℝ) : ℂ)) * φ (LLFPB4_replaceSelected t.val x y)
      ∂(MeasureTheory.Measure.pi fun i : {i : Fin n // i ∈ t.val} =>
        (MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict (Set.Icc (A i) (B i)))) =
    ∫ y : Fin r → ℝ,
      Complex.exp (Complex.I * z *
        ((∑ j, (x ((t.val.orderEmbOfFin t.property) j) - y j) : ℝ) : ℂ)) *
        φ (LiebLiniger.FixedPeriod.Quantum.selectedCoordinateReplacement
          (t.val.orderEmbOfFin t.property).toEmbedding x y)
      ∂(MeasureTheory.Measure.pi fun j : Fin r =>
        (MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict (Set.Ioo (lo j) (hi j))) := by
  set ρ := LLFPB4_aux_P_selEquiv t with hρ
  have hmp := MeasureTheory.measurePreserving_piCongrLeft
    (fun i : {i : Fin n // i ∈ t.val} =>
      (MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict (Set.Icc (A i) (B i))) ρ
  have hμ : (fun j : Fin r => (MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict
      (Set.Icc (A (ρ j)) (B (ρ j)))) =
      fun j => (MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict (Set.Ioo (lo j) (hi j)) := by
    funext j
    rw [hA j, hB j]
    exact (MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Icc).symm
  rw [hμ] at hmp
  rw [← hmp.integral_comp']
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only
  have hy : ∀ j, (MeasurableEquiv.piCongrLeft (fun _ : {i : Fin n // i ∈ t.val} => ℝ) ρ) y (ρ j) =
      y j := fun j => MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ) ρ y j
  congr 1
  · congr 2
    push_cast
    rw [← Equiv.sum_comp ρ]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hy j]
    rfl
  · congr 1
    funext i
    unfold LLFPB4_replaceSelected
    by_cases hi : i ∈ t.val
    · obtain ⟨m, hm⟩ := (LLFPB4_aux_P_mem_iff t i).mp hi
      subst hm
      rw [dif_pos hi]
      have : (⟨t.val.orderEmbOfFin t.property m, hi⟩ : {i : Fin n // i ∈ t.val}) = ρ m := rfl
      rw [this, hy m]
      exact (LiebLiniger.FixedPeriod.Quantum.selectedCoordinateReplacement_selected
        (t.val.orderEmbOfFin t.property).toEmbedding x y m).symm
    · rw [dif_neg hi]
      exact (LiebLiniger.FixedPeriod.Quantum.selectedCoordinateReplacement_unselected
        (t.val.orderEmbOfFin t.property).toEmbedding x y i
        (fun ⟨m, hm⟩ => hi ((LLFPB4_aux_P_mem_iff t i).mpr ⟨m, hm⟩))).symm

theorem LLFPB4_aux_P_A_pred (L : ℝ) {s n : ℕ} (t : Set.powersetCard (Fin n) (s + 1))
    (x : Fin n → ℝ) (j : Fin (s + 1)) :
    LLFPB4_coordinate L x (LLFPB4_predNode t.val (t.val.orderEmbOfFin t.property j)) =
      LiebLiniger.FixedPeriod.Quantum.transferAInputLower L
        (x ∘ (t.val.orderEmbOfFin t.property).toEmbedding) j := by
  refine Fin.cases ?_ (fun j' => ?_) j
  · have hf : t.val.filter (fun i => i < t.val.orderEmbOfFin t.property 0) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro i hi hlt
      obtain ⟨m, rfl⟩ := (LLFPB4_aux_P_mem_iff t i).mp hi
      exact absurd ((OrderEmbedding.lt_iff_lt _).mp hlt) (Fin.not_lt_zero m)
    have hp : LLFPB4_predNode t.val (t.val.orderEmbOfFin t.property 0) = 0 := by
      unfold LLFPB4_predNode
      rw [hf]
      rfl
    rw [hp]
    simp [LLFPB4_coordinate, LLFPB4_nodeX, LiebLiniger.FixedPeriod.Quantum.transferAInputLower]
  · have hp : LLFPB4_predNode t.val (t.val.orderEmbOfFin t.property j'.succ) =
        (t.val.orderEmbOfFin t.property j'.castSucc).val + 1 := by
      unfold LLFPB4_predNode
      refine le_antisymm (Finset.sup_le fun i hi => ?_) ?_
      · obtain ⟨hiI, hlt⟩ := Finset.mem_filter.mp hi
        obtain ⟨m, rfl⟩ := (LLFPB4_aux_P_mem_iff t i).mp hiI
        have hm : m < j'.succ := (OrderEmbedding.lt_iff_lt _).mp hlt
        have hm' : m ≤ j'.castSucc := by
          rw [Fin.le_def]
          have := Fin.lt_def.mp hm
          simp only [Fin.val_succ, Fin.val_castSucc] at this ⊢
          omega
        have := (t.val.orderEmbOfFin t.property).monotone hm'
        exact Nat.succ_le_succ (Fin.le_def.mp this)
      · refine Finset.le_sup (f := fun j : Fin n => j.val + 1) ?_
        refine Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem _ _ _, ?_⟩
        exact (OrderEmbedding.lt_iff_lt _).mpr (Fin.castSucc_lt_succ)
    rw [hp]
    have hne : (t.val.orderEmbOfFin t.property j'.castSucc).val + 1 ≠ n + 1 := by
      have := (t.val.orderEmbOfFin t.property j'.castSucc).isLt
      omega
    simp only [LLFPB4_coordinate, hne, if_false]
    rw [LLFPB4_aux_nodeX_succ]
    rfl

theorem LLFPB4_aux_P_D_next (L : ℝ) {s n : ℕ} (t : Set.powersetCard (Fin n) (s + 1))
    (x : Fin n → ℝ) (j : Fin (s + 1)) :
    LLFPB4_coordinate L x (LLFPB4_nextNode t.val (t.val.orderEmbOfFin t.property j)) =
      LiebLiniger.FixedPeriod.Quantum.transferDInputUpper L
        (x ∘ (t.val.orderEmbOfFin t.property).toEmbedding) j := by
  refine Fin.lastCases ?_ (fun j' => ?_) j
  · have hf : ¬ (t.val.filter (fun i => t.val.orderEmbOfFin t.property (Fin.last s) < i)).Nonempty := by
      rintro ⟨i, hi⟩
      obtain ⟨hiI, hlt⟩ := Finset.mem_filter.mp hi
      obtain ⟨m, rfl⟩ := (LLFPB4_aux_P_mem_iff t i).mp hiI
      exact absurd ((OrderEmbedding.lt_iff_lt _).mp hlt) (not_lt_of_ge (Fin.le_last m))
    have hp : LLFPB4_nextNode t.val (t.val.orderEmbOfFin t.property (Fin.last s)) = n + 1 := by
      unfold LLFPB4_nextNode
      rw [dif_neg hf]
    rw [hp]
    simp [LLFPB4_coordinate, LiebLiniger.FixedPeriod.Quantum.transferDInputUpper]
  · have hmem : t.val.orderEmbOfFin t.property j'.succ ∈
        t.val.filter (fun i => t.val.orderEmbOfFin t.property j'.castSucc < i) :=
      Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem _ _ _,
        (OrderEmbedding.lt_iff_lt _).mpr Fin.castSucc_lt_succ⟩
    have hne : (t.val.filter (fun i => t.val.orderEmbOfFin t.property j'.castSucc < i)).Nonempty :=
      ⟨_, hmem⟩
    have hmin : (t.val.filter (fun i => t.val.orderEmbOfFin t.property j'.castSucc < i)).min' hne =
        t.val.orderEmbOfFin t.property j'.succ := by
      refine le_antisymm (Finset.min'_le _ _ hmem) (Finset.le_min' _ _ _ fun i hi => ?_)
      obtain ⟨hiI, hlt⟩ := Finset.mem_filter.mp hi
      obtain ⟨m, rfl⟩ := (LLFPB4_aux_P_mem_iff t i).mp hiI
      have hm : j'.castSucc < m := (OrderEmbedding.lt_iff_lt _).mp hlt
      have hm' : j'.succ ≤ m := Fin.castSucc_lt_iff_succ_le.mp hm
      exact (t.val.orderEmbOfFin t.property).monotone hm'
    have hp : LLFPB4_nextNode t.val (t.val.orderEmbOfFin t.property j'.castSucc) =
        (t.val.orderEmbOfFin t.property j'.succ).val + 1 := by
      unfold LLFPB4_nextNode
      rw [dif_pos hne, hmin]
    rw [hp]
    have hne' : (t.val.orderEmbOfFin t.property j'.succ).val + 1 ≠ n + 1 := by
      have := (t.val.orderEmbOfFin t.property j'.succ).isLt
      omega
    simp only [LLFPB4_coordinate, hne', if_false]
    rw [LLFPB4_aux_nodeX_succ]
    simp [LiebLiniger.FixedPeriod.Quantum.transferDInputUpper]

theorem LLFPB4_aux_P_A_term_eq (L ε : ℝ) (z : ℂ) (s k : ℕ)
    (φ : (Fin ((s + 1) + k) → ℝ) → ℂ) (hc : Continuous φ)
    (x : Fin ((s + 1) + k) → ℝ) (hx : StrictMono x)
    (hxb : ∀ i, -L / 2 < x i ∧ x i < L / 2)
    (t : Set.powersetCard (Fin ((s + 1) + k)) (s + 1)) :
    LLFPB4_ASelectionTerm L ε z φ x t.val =
      (ε : ℂ) ^ (s + 1) * (Complex.exp (-Complex.I * z * (L : ℂ) / 2) *
        LiebLiniger.FixedPeriod.Quantum.successiveOrdinaryIntervalIntegral (s + 1)
          (LiebLiniger.FixedPeriod.Quantum.transferAInputLower L
            (x ∘ (t.val.orderEmbOfFin t.property).toEmbedding))
          (x ∘ (t.val.orderEmbOfFin t.property).toEmbedding)
          (LiebLiniger.FixedPeriod.Quantum.transferASelectedPhaseIntegrand L z φ
            (t.val.orderEmbOfFin t.property).toEmbedding x)) := by
  have hmono : StrictMono (x ∘ (t.val.orderEmbOfFin t.property).toEmbedding) :=
    hx.comp (t.val.orderEmbOfFin t.property).strictMono
  have hxb' : ∀ i, -L / 2 < (x ∘ (t.val.orderEmbOfFin t.property).toEmbedding) i ∧
      (x ∘ (t.val.orderEmbOfFin t.property).toEmbedding) i < L / 2 :=
    fun i => hxb _
  have hq := LLFPB4_aux_P_phase_continuous z φ hc (t.val.orderEmbOfFin t.property).toEmbedding x
  have hF := LiebLiniger.FixedPeriod.Quantum.successiveOrdinaryIntervalIntegral_fubini (s + 1)
    (LiebLiniger.FixedPeriod.Quantum.transferAInputLower L
      (x ∘ (t.val.orderEmbOfFin t.property).toEmbedding))
    (x ∘ (t.val.orderEmbOfFin t.property).toEmbedding)
    (LiebLiniger.FixedPeriod.Quantum.transferASelectedPhaseIntegrand L z φ
      (t.val.orderEmbOfFin t.property).toEmbedding x)
    (LLFPB4_aux_P_A_lower_le L _ hmono hxb')
    (LLFPB4_aux_P_integrable_Ioo _ hq _ _)
  rw [hF.2]
  have hcard : t.val.card = s + 1 := t.property
  have hint := LLFPB4_aux_P_sel_integral t z φ x
    (fun i => LLFPB4_coordinate L x (LLFPB4_predNode t.val i.val)) (fun i => x i.val)
    (LiebLiniger.FixedPeriod.Quantum.transferAInputLower L
      (x ∘ (t.val.orderEmbOfFin t.property).toEmbedding))
    (x ∘ (t.val.orderEmbOfFin t.property).toEmbedding)
    (fun j => LLFPB4_aux_P_A_pred L t x j) (fun j => rfl)
  unfold LLFPB4_ASelectionTerm
  rw [hcard, hint, mul_assoc]
  rfl

theorem LLFPB4_aux_P_D_term_eq (L ε : ℝ) (z : ℂ) (s k : ℕ)
    (φ : (Fin ((s + 1) + k) → ℝ) → ℂ) (hc : Continuous φ)
    (x : Fin ((s + 1) + k) → ℝ) (hx : StrictMono x)
    (hxb : ∀ i, -L / 2 < x i ∧ x i < L / 2)
    (t : Set.powersetCard (Fin ((s + 1) + k)) (s + 1)) :
    LLFPB4_DSelectionTerm L ε z φ x t.val =
      (ε : ℂ) ^ (s + 1) * (Complex.exp (Complex.I * z * (L : ℂ) / 2) *
        LiebLiniger.FixedPeriod.Quantum.successiveOrdinaryIntervalIntegral (s + 1)
          (x ∘ (t.val.orderEmbOfFin t.property).toEmbedding)
          (LiebLiniger.FixedPeriod.Quantum.transferDInputUpper L
            (x ∘ (t.val.orderEmbOfFin t.property).toEmbedding))
          (LiebLiniger.FixedPeriod.Quantum.transferDSelectedPhaseIntegrand L z φ
            (t.val.orderEmbOfFin t.property).toEmbedding x)) := by
  have hmono : StrictMono (x ∘ (t.val.orderEmbOfFin t.property).toEmbedding) :=
    hx.comp (t.val.orderEmbOfFin t.property).strictMono
  have hxb' : ∀ i, -L / 2 < (x ∘ (t.val.orderEmbOfFin t.property).toEmbedding) i ∧
      (x ∘ (t.val.orderEmbOfFin t.property).toEmbedding) i < L / 2 :=
    fun i => hxb _
  have hq := LLFPB4_aux_P_phase_continuous z φ hc (t.val.orderEmbOfFin t.property).toEmbedding x
  have hF := LiebLiniger.FixedPeriod.Quantum.successiveOrdinaryIntervalIntegral_fubini (s + 1)
    (x ∘ (t.val.orderEmbOfFin t.property).toEmbedding)
    (LiebLiniger.FixedPeriod.Quantum.transferDInputUpper L
      (x ∘ (t.val.orderEmbOfFin t.property).toEmbedding))
    (LiebLiniger.FixedPeriod.Quantum.transferDSelectedPhaseIntegrand L z φ
      (t.val.orderEmbOfFin t.property).toEmbedding x)
    (LLFPB4_aux_P_D_upper_ge L _ hmono hxb')
    (LLFPB4_aux_P_integrable_Ioo _ hq _ _)
  rw [hF.2]
  have hcard : t.val.card = s + 1 := t.property
  have hint := LLFPB4_aux_P_sel_integral t z φ x
    (fun i => x i.val) (fun i => LLFPB4_coordinate L x (LLFPB4_nextNode t.val i.val))
    (x ∘ (t.val.orderEmbOfFin t.property).toEmbedding)
    (LiebLiniger.FixedPeriod.Quantum.transferDInputUpper L
      (x ∘ (t.val.orderEmbOfFin t.property).toEmbedding))
    (fun j => rfl) (fun j => LLFPB4_aux_P_D_next L t x j)
  unfold LLFPB4_DSelectionTerm
  rw [hcard, hint, mul_assoc]
  rfl

/- B4-0014-109: Literal selection integrals equal the accepted fixed-order ordinary formulas -/
-- NEW (name proposed); this comparison contains no operator application.
theorem LLFPB4_selection_integrals_eq_ordinary (L ε : ℝ) (z : ℂ) (s k : ℕ)
    (φ : (Fin ((s+1)+k) → ℝ) → ℂ) (hc : Continuous φ)
    (x : Fin ((s+1)+k) → ℝ) (hx : StrictMono x)
    (hxb : ∀ i, -L/2 < x i ∧ x i < L/2) :
    (∑ t : Set.powersetCard (Fin ((s+1)+k)) (s+1),
      LLFPB4_ASelectionTerm L ε z φ x t.val) =
      (ε : ℂ)^(s+1) *
        LiebLiniger.FixedPeriod.Quantum.transferAOrdinaryFormula L z s k φ x ∧
    (∑ t : Set.powersetCard (Fin ((s+1)+k)) (s+1),
      LLFPB4_DSelectionTerm L ε z φ x t.val) =
      (ε : ℂ)^(s+1) *
        LiebLiniger.FixedPeriod.Quantum.transferDOrdinaryFormula L z s k φ x := by
  constructor
  · calc _ = ∑ t : Set.powersetCard (Fin ((s+1)+k)) (s+1), (ε : ℂ) ^ (s + 1) *
          (Complex.exp (-Complex.I * z * (L : ℂ) / 2) *
            LiebLiniger.FixedPeriod.Quantum.successiveOrdinaryIntervalIntegral (s + 1)
              (LiebLiniger.FixedPeriod.Quantum.transferAInputLower L
                (x ∘ (t.val.orderEmbOfFin t.property).toEmbedding))
              (x ∘ (t.val.orderEmbOfFin t.property).toEmbedding)
              (LiebLiniger.FixedPeriod.Quantum.transferASelectedPhaseIntegrand L z φ
                (t.val.orderEmbOfFin t.property).toEmbedding x)) :=
          Finset.sum_congr rfl fun t _ => LLFPB4_aux_P_A_term_eq L ε z s k φ hc x hx hxb t
      _ = _ := by
        unfold LiebLiniger.FixedPeriod.Quantum.transferAOrdinaryFormula
        rw [← Finset.mul_sum, ← Finset.mul_sum]
  · calc _ = ∑ t : Set.powersetCard (Fin ((s+1)+k)) (s+1), (ε : ℂ) ^ (s + 1) *
          (Complex.exp (Complex.I * z * (L : ℂ) / 2) *
            LiebLiniger.FixedPeriod.Quantum.successiveOrdinaryIntervalIntegral (s + 1)
              (x ∘ (t.val.orderEmbOfFin t.property).toEmbedding)
              (LiebLiniger.FixedPeriod.Quantum.transferDInputUpper L
                (x ∘ (t.val.orderEmbOfFin t.property).toEmbedding))
              (LiebLiniger.FixedPeriod.Quantum.transferDSelectedPhaseIntegrand L z φ
                (t.val.orderEmbOfFin t.property).toEmbedding x)) :=
          Finset.sum_congr rfl fun t _ => LLFPB4_aux_P_D_term_eq L ε z s k φ hc x hx hxb t
      _ = _ := by
        unfold LiebLiniger.FixedPeriod.Quantum.transferDOrdinaryFormula
        rw [← Finset.mul_sum, ← Finset.mul_sum]



/- B4-0014-110: Explicit finite partition of selections by cardinality -/
-- NEW (names proposed); powersetCard is the accepted subset subtype.
def LLFPB4_selectionToCard {n : ℕ} (I : Finset (Fin n)) :
    Σ r : Fin (n+1), Set.powersetCard (Fin n) r.val :=
  ⟨⟨I.card, by
      have h : I.card ≤ n := by
        simpa using Finset.card_le_card (Finset.subset_univ I)
      omega⟩, ⟨I, rfl⟩⟩

def LLFPB4_cardToSelection {n : ℕ}
    (p : Σ r : Fin (n+1), Set.powersetCard (Fin n) r.val) : Finset (Fin n) :=
  p.2.val

theorem LLFPB4_selection_card_left_inverse {n : ℕ} :
    Function.LeftInverse LLFPB4_cardToSelection (LLFPB4_selectionToCard (n := n)) :=
  fun _ => rfl


theorem LLFPB4_selection_card_right_inverse {n : ℕ} :
    Function.RightInverse LLFPB4_cardToSelection (LLFPB4_selectionToCard (n := n)) := by
  rintro ⟨⟨r, hr⟩, ⟨I, hI⟩⟩
  have hI' : I.card = r := hI
  subst hI'
  rfl


theorem LLFPB4_sum_by_card {n : ℕ} (w : Finset (Fin n) → ℂ) :
    (∑ I : Finset (Fin n), w I) =
      ∑ r : Fin (n+1), ∑ I : Set.powersetCard (Fin n) r.val, w I.val := by
  rw [← Fintype.sum_sigma (fun p : Σ r : Fin (n+1), Set.powersetCard (Fin n) r.val => w p.2.val)]
  exact Fintype.sum_equiv
    ⟨LLFPB4_selectionToCard, LLFPB4_cardToSelection, LLFPB4_selection_card_left_inverse,
      LLFPB4_selection_card_right_inverse⟩ _ _ (fun I => rfl)



theorem LLFPB4_aux_P_phys_add (L : ℝ) [Fact (0 < L)] (n : ℕ)
    (f g : LiebLiniger.FixedPeriod.Quantum.SymmetricSector
      (volume : MeasureTheory.Measure (AddCircle L)) n) :
    LiebLiniger.FixedPeriod.Quantum.physicalTransferWavefunction L n (f + g)
      =ᵐ[LiebLiniger.FixedPeriod.Quantum.transferCoordinateMeasure L n]
    fun x => LiebLiniger.FixedPeriod.Quantum.physicalTransferWavefunction L n f x +
      LiebLiniger.FixedPeriod.Quantum.physicalTransferWavefunction L n g x := by
  set U := LiebLiniger.FixedPeriod.Quantum.circleIntervalSymmetricSectorEquiv L n
  have h1 := LiebLiniger.FixedPeriod.Quantum.physicalTransferWavefunction_ae L n (f + g)
  have h2 := LiebLiniger.FixedPeriod.Quantum.physicalTransferWavefunction_ae L n f
  have h3 := LiebLiniger.FixedPeriod.Quantum.physicalTransferWavefunction_ae L n g
  have h4 := MeasureTheory.Lp.coeFn_add
    (U f : LiebLiniger.FixedPeriod.Quantum.ProductL2
      (LiebLiniger.FixedPeriod.Quantum.transferIntervalMeasure L) (Fin n))
    (U g : LiebLiniger.FixedPeriod.Quantum.ProductL2
      (LiebLiniger.FixedPeriod.Quantum.transferIntervalMeasure L) (Fin n))
  have h5 : ((U (f + g) : LiebLiniger.FixedPeriod.Quantum.SymmetricSector
      (LiebLiniger.FixedPeriod.Quantum.transferIntervalMeasure L) n) :
      LiebLiniger.FixedPeriod.Quantum.ProductL2
        (LiebLiniger.FixedPeriod.Quantum.transferIntervalMeasure L) (Fin n)) =
      (U f : LiebLiniger.FixedPeriod.Quantum.ProductL2
        (LiebLiniger.FixedPeriod.Quantum.transferIntervalMeasure L) (Fin n)) +
      (U g : LiebLiniger.FixedPeriod.Quantum.ProductL2
        (LiebLiniger.FixedPeriod.Quantum.transferIntervalMeasure L) (Fin n)) := by
    rw [map_add]; rfl
  filter_upwards [h1, h2, h3, h4] with x h1 h2 h3 h4
  rw [h1, h5, h4, Pi.add_apply, ← h2, ← h3]

theorem LLFPB4_aux_P_phys_smul (L : ℝ) [Fact (0 < L)] (n : ℕ) (c : ℂ)
    (f : LiebLiniger.FixedPeriod.Quantum.SymmetricSector
      (volume : MeasureTheory.Measure (AddCircle L)) n) :
    LiebLiniger.FixedPeriod.Quantum.physicalTransferWavefunction L n (c • f)
      =ᵐ[LiebLiniger.FixedPeriod.Quantum.transferCoordinateMeasure L n]
    fun x => c * LiebLiniger.FixedPeriod.Quantum.physicalTransferWavefunction L n f x := by
  set U := LiebLiniger.FixedPeriod.Quantum.circleIntervalSymmetricSectorEquiv L n
  have h1 := LiebLiniger.FixedPeriod.Quantum.physicalTransferWavefunction_ae L n (c • f)
  have h2 := LiebLiniger.FixedPeriod.Quantum.physicalTransferWavefunction_ae L n f
  have h4 := MeasureTheory.Lp.coeFn_smul c
    (U f : LiebLiniger.FixedPeriod.Quantum.ProductL2
      (LiebLiniger.FixedPeriod.Quantum.transferIntervalMeasure L) (Fin n))
  have h5 : ((U (c • f) : LiebLiniger.FixedPeriod.Quantum.SymmetricSector
      (LiebLiniger.FixedPeriod.Quantum.transferIntervalMeasure L) n) :
      LiebLiniger.FixedPeriod.Quantum.ProductL2
        (LiebLiniger.FixedPeriod.Quantum.transferIntervalMeasure L) (Fin n)) =
      c • (U f : LiebLiniger.FixedPeriod.Quantum.ProductL2
        (LiebLiniger.FixedPeriod.Quantum.transferIntervalMeasure L) (Fin n)) := by
    rw [map_smul]; rfl
  filter_upwards [h1, h2, h4] with x h1 h2 h4
  rw [h1, h5, h4, Pi.smul_apply, smul_eq_mul, ← h2]

theorem LLFPB4_aux_P_phys_zero (L : ℝ) [Fact (0 < L)] (n : ℕ) :
    LiebLiniger.FixedPeriod.Quantum.physicalTransferWavefunction L n
      (0 : LiebLiniger.FixedPeriod.Quantum.SymmetricSector
        (volume : MeasureTheory.Measure (AddCircle L)) n)
      =ᵐ[LiebLiniger.FixedPeriod.Quantum.transferCoordinateMeasure L n] fun _ => 0 := by
  have h := LLFPB4_aux_P_phys_smul L n 0 0
  rw [zero_smul] at h
  filter_upwards [h] with x hx
  rw [hx, zero_mul]

theorem LLFPB4_aux_P_phys_sum (L : ℝ) [Fact (0 < L)] (n : ℕ) {ι : Type*} (s : Finset ι)
    (g : ι → LiebLiniger.FixedPeriod.Quantum.SymmetricSector
      (volume : MeasureTheory.Measure (AddCircle L)) n) :
    LiebLiniger.FixedPeriod.Quantum.physicalTransferWavefunction L n (∑ i ∈ s, g i)
      =ᵐ[LiebLiniger.FixedPeriod.Quantum.transferCoordinateMeasure L n]
    fun x => ∑ i ∈ s, LiebLiniger.FixedPeriod.Quantum.physicalTransferWavefunction L n (g i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using LLFPB4_aux_P_phys_zero L n
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [LLFPB4_aux_P_phys_add L n (g a) (∑ i ∈ s, g i), ih] with x h1 h2
    rw [h1, h2, Finset.sum_insert ha]

theorem LLFPB4_aux_P_ext_of_phys (L : ℝ) [Fact (0 < L)] (n : ℕ)
    (f g : LiebLiniger.FixedPeriod.Quantum.SymmetricSector
      (volume : MeasureTheory.Measure (AddCircle L)) n)
    (h : LiebLiniger.FixedPeriod.Quantum.physicalTransferWavefunction L n f
      =ᵐ[LiebLiniger.FixedPeriod.Quantum.transferCoordinateMeasure L n]
      LiebLiniger.FixedPeriod.Quantum.physicalTransferWavefunction L n g) : f = g := by
  apply (LiebLiniger.FixedPeriod.Quantum.circleIntervalSymmetricSectorEquiv L n).injective
  apply Subtype.ext
  apply MeasureTheory.Lp.ext
  exact (LiebLiniger.FixedPeriod.Quantum.physicalTransferWavefunction_ae L n f).symm.trans
    (h.trans (LiebLiniger.FixedPeriod.Quantum.physicalTransferWavefunction_ae L n g))

theorem LLFPB4_aux_P_sum_card_zero {n : ℕ} (w : Finset (Fin n) → ℂ) :
    (∑ I : Set.powersetCard (Fin n) 0, w I.val) = w ∅ := by
  haveI : Subsingleton (Set.powersetCard (Fin n) 0) :=
    ⟨fun a b => Subtype.ext (by
      have ha : a.val.card = 0 := a.property
      have hb : b.val.card = 0 := b.property
      rw [Finset.card_eq_zero.mp ha, Finset.card_eq_zero.mp hb])⟩
  rw [Fintype.sum_subsingleton _ ⟨∅, (rfl : (∅ : Finset (Fin n)).card = 0)⟩]

theorem LLFPB4_aux_P_ext_of_chamber (L : ℝ) [Fact (0 < L)] (n : ℕ)
    (f g : LiebLiniger.FixedPeriod.Quantum.SymmetricSector
      (volume : MeasureTheory.Measure (AddCircle L)) n)
    (h : ∀ᵐ x ∂LiebLiniger.FixedPeriod.Quantum.transferCoordinateMeasure L n, StrictMono x →
      LiebLiniger.FixedPeriod.Quantum.physicalTransferWavefunction L n f x =
        LiebLiniger.FixedPeriod.Quantum.physicalTransferWavefunction L n g x) : f = g :=
  (LiebLiniger.FixedPeriod.Quantum.circleIntervalSymmetricSectorEquiv L n).injective
    (LiebLiniger.FixedPeriod.Quantum.symmetricIntervalSector_eq_of_ordered_chamber L n _ _ h)

theorem LLFPB4_aux_P_vacuum_scalar (L : ℝ) (z : ℂ) :
    LiebLiniger.FixedPeriod.Quantum.transferVacuumScalar L z =
      Complex.exp (-Complex.I * z * (L : ℂ) / 2) + Complex.exp (Complex.I * z * (L : ℂ) / 2) := by
  unfold LiebLiniger.FixedPeriod.Quantum.transferVacuumScalar
  rw [Complex.two_cos]
  have e1 : z * (L : ℂ) / 2 * Complex.I = Complex.I * z * (L : ℂ) / 2 := by ring
  have e2 : -(z * (L : ℂ) / 2) * Complex.I = -Complex.I * z * (L : ℂ) / 2 := by ring
  rw [e1, e2, add_comm]

theorem LLFPB4_aux_P_coef_formula (L : ℝ) [Fact (0 < L)] (ε : ℝ) (z : ℂ) (N r : ℕ)
    (hrN : r ≤ N)
    (f : LiebLiniger.FixedPeriod.Quantum.SymmetricSector
      (volume : MeasureTheory.Measure (AddCircle L)) N)
    (φ : (Fin N → ℝ) → ℂ) (hc : Continuous φ)
    (hs : ∀ (σ : Equiv.Perm (Fin N)) x, φ (x ∘ σ) = φ x)
    (hrep : φ =ᵐ[LiebLiniger.FixedPeriod.Quantum.transferCoordinateMeasure L N]
      LiebLiniger.FixedPeriod.Quantum.physicalTransferWavefunction L N f) :
    ∀ᵐ x ∂LiebLiniger.FixedPeriod.Quantum.transferCoordinateMeasure L N, StrictMono x →
      LiebLiniger.FixedPeriod.Quantum.physicalTransferWavefunction L N
        (LiebLiniger.FixedPeriod.Quantum.transferSectorCoefficient L ε z N r f) x =
      ∑ t : Set.powersetCard (Fin N) r,
        (LLFPB4_ASelectionTerm L ε z φ x t.val + LLFPB4_DSelectionTerm L ε z φ x t.val) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have h := LLFPB4_aux_P_phys_smul L N (LiebLiniger.FixedPeriod.Quantum.transferVacuumScalar L z) f
    simp only [LiebLiniger.FixedPeriod.Quantum.transferSectorCoefficient_zero,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply]
    filter_upwards [h, hrep] with x h1 h2
    intro _
    rw [h1, LLFPB4_aux_P_sum_card_zero (fun I => LLFPB4_ASelectionTerm L ε z φ x I +
      LLFPB4_DSelectionTerm L ε z φ x I), LLFPB4_A_selection_zero, LLFPB4_D_selection_zero, ← h2,
      LLFPB4_aux_P_vacuum_scalar]
    ring
  · obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    obtain ⟨k, rfl⟩ : ∃ k, N = (s + 1) + k := ⟨N - (s + 1), by omega⟩
    rw [LiebLiniger.FixedPeriod.Quantum.transferSectorCoefficient_pos_eq_A_add_D L ε z _
      (Nat.succ_ne_zero s), ContinuousLinearMap.add_apply]
    filter_upwards [LLFPB4_aux_P_phys_add L _
      (LiebLiniger.FixedPeriod.Quantum.wickNumberMap (volume : MeasureTheory.Measure (AddCircle L)) ε
        (LiebLiniger.FixedPeriod.Quantum.transferCoefficientAOperator L z (s + 1)) ((s + 1) + k) f)
      (LiebLiniger.FixedPeriod.Quantum.wickNumberMap (volume : MeasureTheory.Measure (AddCircle L)) ε
        (LiebLiniger.FixedPeriod.Quantum.transferCoefficientDOperator L z (s + 1)) ((s + 1) + k) f),
      LLFPB4_A_positive_representative L ε z s k f φ hc hs hrep,
      LLFPB4_D_positive_representative L ε z s k f φ hc hs hrep,
      LiebLiniger.FixedPeriod.Quantum.ae_transferCoordinates_mem_Ioo L ((s + 1) + k)]
      with x hadd hA hD hxb
    intro hmono
    have hxb' : ∀ i, -L / 2 < x i ∧ x i < L / 2 := fun i => hxb i
    have h109 := LLFPB4_selection_integrals_eq_ordinary L ε z s k φ hc x hmono hxb'
    rw [hadd, hA hmono, hD hmono, Finset.sum_add_distrib, h109.1, h109.2]

/-- Cayley form of the arctangent phase (same finite algebra as the reviewed support module
`Consultations/Batch003/BetheBridge.exp_two_arctan_mul_I`, reproved here without importing it). -/
theorem LLFPB4_aux_P_exp_two_arctan {d ε : ℝ} (hd : d ≠ 0) :
    Complex.exp (((2 * Real.arctan (ε / d) : ℝ) : ℂ) * Complex.I) =
      ((d : ℂ) + Complex.I * (ε : ℂ)) / ((d : ℂ) - Complex.I * (ε : ℂ)) := by
  set x : ℝ := ε / d with hx
  set t : ℝ := Real.arctan x with ht
  have hs : 0 < 1 + x ^ 2 := by positivity
  have hsq : (Real.sqrt (1 + x ^ 2)) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt hs.le
  have hspos : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr hs
  have hexp : Complex.exp ((t : ℂ) * Complex.I) =
      (1 + (x : ℂ) * Complex.I) / (Real.sqrt (1 + x ^ 2) : ℂ) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ht,
      Real.cos_arctan, Real.sin_arctan]
    have hne : (Real.sqrt (1 + x ^ 2) : ℂ) ≠ 0 := by exact_mod_cast hspos.ne'
    push_cast
    field_simp
  have hdc : (d : ℂ) ≠ 0 := by exact_mod_cast hd
  have hden : (d : ℂ) - Complex.I * (ε : ℂ) ≠ 0 := by
    intro h
    exact hd (by simpa using congrArg Complex.re h)
  have hnum : (d : ℂ) + Complex.I * (ε : ℂ) ≠ 0 := by
    intro h
    exact hd (by simpa using congrArg Complex.re h)
  have hsqc : ((Real.sqrt (1 + x ^ 2) : ℝ) : ℂ) ^ 2 = 1 + (x : ℂ) ^ 2 := by
    exact_mod_cast hsq
  have hsne : ((Real.sqrt (1 + x ^ 2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hspos.ne'
  have hxc : (x : ℂ) = (ε : ℂ) / (d : ℂ) := by rw [hx]; push_cast; rfl
  rw [show ((2 * t : ℝ) : ℂ) * Complex.I =
      (t : ℂ) * Complex.I + (t : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_add, hexp]
  have hsq2 : (1 + (x : ℂ) * Complex.I) / ((Real.sqrt (1 + x ^ 2) : ℝ) : ℂ) *
      ((1 + (x : ℂ) * Complex.I) / ((Real.sqrt (1 + x ^ 2) : ℝ) : ℂ)) =
      (1 + (x : ℂ) * Complex.I) ^ 2 / ((Real.sqrt (1 + x ^ 2) : ℝ) : ℂ) ^ 2 := by ring
  have h1 : (1 : ℂ) + ((ε : ℂ) / (d : ℂ)) ^ 2 ≠ 0 := by
    rw [← hxc, ← hsqc]; exact pow_ne_zero 2 hsne
  rw [hsq2, hsqc, hxc, div_eq_div_iff h1 hden]
  field_simp
  ring_nf
  have hI3 : Complex.I ^ 3 = -Complex.I := by
    rw [pow_succ, Complex.I_sq]; ring
  simp only [hI3, Complex.I_sq]
  ring

theorem LLFPB4_aux_P_mult_bethe {N : ℕ} (L ε : ℝ) (hL : 0 < L) (k : Fin N → ℝ)
    (hk : Function.Injective k) (m : Fin N → ℤ)
    (hres : ∀ a, LiebLiniger.FixedPeriod.Spectral.betheResidual L ε
      (fun a => 2 * Real.pi * (m a : ℝ) / L) k a = 0) :
    ∀ j : Fin N, Complex.exp (Complex.I * (k j : ℂ) * (L : ℂ)) =
        ∏ a ∈ Finset.univ.erase j,
          (((k j : ℂ) - (k a : ℂ) + Complex.I * (ε : ℂ)) /
            ((k j : ℂ) - (k a : ℂ) - Complex.I * (ε : ℂ))) := by
  intro a
  have h1 := hres a
  unfold LiebLiniger.FixedPeriod.Spectral.betheResidual at h1
  have hLk : L * k a = 2 * Real.pi * (m a : ℝ) +
      2 * ∑ b ∈ Finset.univ.erase a, Real.arctan (ε / (k a - k b)) := by
    have : L * (2 * Real.pi * (m a : ℝ) / L) = 2 * Real.pi * (m a : ℝ) := by
      field_simp
    linarith only [h1, this]
  have hexp : Complex.exp (Complex.I * (k a : ℂ) * (L : ℂ)) =
      Complex.exp ((m a : ℂ) * (2 * Real.pi * Complex.I)) *
        Complex.exp (((2 * ∑ b ∈ Finset.univ.erase a, Real.arctan (ε / (k a - k b)) : ℝ) : ℂ) *
          Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    have : ((L * k a : ℝ) : ℂ) = ((2 * Real.pi * (m a : ℝ) +
        2 * ∑ b ∈ Finset.univ.erase a, Real.arctan (ε / (k a - k b)) : ℝ) : ℂ) := by
      rw [hLk]
    push_cast at this ⊢
    linear_combination Complex.I * this
  rw [hexp, Complex.exp_int_mul_two_pi_mul_I, one_mul]
  rw [show ((2 * ∑ b ∈ Finset.univ.erase a, Real.arctan (ε / (k a - k b)) : ℝ) : ℂ) *
        Complex.I =
      ∑ b ∈ Finset.univ.erase a,
        ((2 * Real.arctan (ε / (k a - k b)) : ℝ) : ℂ) * Complex.I by
    rw [Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul]]
  rw [Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro b hb
  have hba : b ≠ a := (Finset.mem_erase.mp hb).1
  have hd : k a - k b ≠ 0 := fun h => hba (hk (sub_eq_zero.mp h).symm)
  have := LLFPB4_aux_P_exp_two_arctan (ε := ε) hd
  push_cast at this ⊢
  exact this

/- B4-0014-98: Passing the chamber identity to the concrete symmetric sector operator -/
-- CORRECTION NOTE (reviewer 81-119, other correction 3, piece 98): proof-structure advice, no statement change: split
-- into (a) an interval-level a.e. identity (A + D kernels on `φ` equal eigenvalue * `φ` on a.e. chamber points, via
-- 86 and 107-110) and (b) a cast/sum bridge (the `N = (s+1)+k` arithmetic and
-- `transferSectorCoefficient_pos_eq_A_add_D`). Size M/L. Uses the same unidentified explicit vector as 99/100:
-- see the UNRESOLVED carrier note after piece 99.
-- NEW (name proposed); unnormalized same-vector operator identity.
theorem LLFPB4_circleChi_transfer {N : ℕ} (L : ℝ) [Fact (0 < L)]
    (ε : ℝ) (hε : 0 < ε) (k : Fin N → ℝ) (hk : Function.Injective k)
    (z : ℂ) (hz : ∀ a, z ≠ (k a : ℂ))
    (hBethe : ∀ j, Complex.exp (Complex.I * (k j : ℂ) * (L : ℂ)) =
      ∏ a ∈ Finset.univ.erase j,
        (((k j : ℂ) - (k a : ℂ) + Complex.I * (ε : ℂ)) /
          ((k j : ℂ) - (k a : ℂ) - Complex.I * (ε : ℂ)))) :
    LiebLiniger.FixedPeriod.Quantum.quantumTransferSector L ε z N
      (LLFPB4_circleChi L ε (fun a => (k a : ℂ))) =
        LLFPB4_eigenvalue L ε (fun a => (k a : ℂ)) z •
          LLFPB4_circleChi L ε (fun a => (k a : ℂ)) := by
  classical
  have hL : 0 < L := Fact.out
  obtain ⟨hcont, hsymm⟩ := LLFPB4_wave_continuous_symmetric (Complex.I * (ε : ℂ))
    (fun a => (k a : ℂ))
  have hz' : z ∉ Set.range (fun a : Fin N => (k a : ℂ)) := by
    rintro ⟨a, ha⟩
    exact hz a ha.symm
  have hrep : LLFPB4_wave (Complex.I * (ε : ℂ)) (fun a => (k a : ℂ))
      =ᵐ[LiebLiniger.FixedPeriod.Quantum.transferCoordinateMeasure L N]
      LiebLiniger.FixedPeriod.Quantum.physicalTransferWavefunction L N
        (LLFPB4_circleChi L ε (fun a => (k a : ℂ))) := by
    have h1 := LLFPB4_intervalChi_coeFn L (Complex.I * (ε : ℂ)) (fun a => (k a : ℂ))
    have h2 := LiebLiniger.FixedPeriod.Quantum.physicalTransferWavefunction_ae L N
      (LLFPB4_circleChi L ε (fun a => (k a : ℂ)))
    have hU : LiebLiniger.FixedPeriod.Quantum.circleIntervalSymmetricSectorEquiv L N
        (LLFPB4_circleChi L ε (fun a => (k a : ℂ))) =
        LLFPB4_intervalChi L (Complex.I * (ε : ℂ)) (fun a => (k a : ℂ)) :=
      LinearIsometryEquiv.apply_symm_apply _ _
    rw [hU] at h2
    exact h1.symm.trans h2.symm
  apply LLFPB4_aux_P_ext_of_chamber L N
  have hQ : LiebLiniger.FixedPeriod.Quantum.quantumTransferSector L ε z N
      (LLFPB4_circleChi L ε (fun a => (k a : ℂ))) =
      ∑ r ∈ Finset.range (N + 1), LiebLiniger.FixedPeriod.Quantum.transferSectorCoefficient L ε z N r
        (LLFPB4_circleChi L ε (fun a => (k a : ℂ))) := by
    simp only [LiebLiniger.FixedPeriod.Quantum.quantumTransferSector,
      ContinuousLinearMap.sum_apply]
  rw [hQ]
  have hall := MeasureTheory.ae_all_iff.2 (fun r : Fin (N + 1) =>
    LLFPB4_aux_P_coef_formula L ε z N r.val (Nat.lt_succ_iff.mp r.isLt)
      (LLFPB4_circleChi L ε (fun a => (k a : ℂ)))
      (LLFPB4_wave (Complex.I * (ε : ℂ)) (fun a => (k a : ℂ))) hcont hsymm hrep)
  filter_upwards [LLFPB4_aux_P_phys_sum L N (Finset.range (N + 1))
      (fun r => LiebLiniger.FixedPeriod.Quantum.transferSectorCoefficient L ε z N r
        (LLFPB4_circleChi L ε (fun a => (k a : ℂ)))),
    LLFPB4_aux_P_phys_smul L N (LLFPB4_eigenvalue L ε (fun a => (k a : ℂ)) z)
      (LLFPB4_circleChi L ε (fun a => (k a : ℂ))),
    hrep, hall, LiebLiniger.FixedPeriod.Quantum.ae_transferCoordinates_mem_Ioo L N]
    with x hsum hsmul hrx hallx hxb
  intro hmono
  have hbox : ∀ i, -L / 2 < x i ∧ x i < L / 2 := fun i => hxb i
  rw [hsum, hsmul, ← hrx]
  have e1 : ∑ r ∈ Finset.range (N + 1),
      LiebLiniger.FixedPeriod.Quantum.physicalTransferWavefunction L N
        (LiebLiniger.FixedPeriod.Quantum.transferSectorCoefficient L ε z N r
          (LLFPB4_circleChi L ε (fun a => (k a : ℂ)))) x =
      ∑ I : Finset (Fin N),
        (LLFPB4_ASelectionTerm L ε z (LLFPB4_wave (Complex.I * (ε : ℂ)) (fun a => (k a : ℂ))) x I +
          LLFPB4_DSelectionTerm L ε z (LLFPB4_wave (Complex.I * (ε : ℂ)) (fun a => (k a : ℂ))) x I) := by
    rw [LLFPB4_sum_by_card, ← Fin.sum_univ_eq_sum_range
      (fun r => LiebLiniger.FixedPeriod.Quantum.physicalTransferWavefunction L N
        (LiebLiniger.FixedPeriod.Quantum.transferSectorCoefficient L ε z N r
          (LLFPB4_circleChi L ε (fun a => (k a : ℂ)))) x) (N + 1)]
    exact Finset.sum_congr rfl fun r _ => hallx r hmono
  rw [e1, Finset.sum_add_distrib]
  have h86 : LLFPB4_AKernel L ε z (LLFPB4_wave (Complex.I * (ε : ℂ)) (fun a => (k a : ℂ))) x +
      LLFPB4_DKernel L ε z (LLFPB4_wave (Complex.I * (ε : ℂ)) (fun a => (k a : ℂ))) x =
      LLFPB4_eigenvalue L ε (fun a => (k a : ℂ)) z *
        LLFPB4_chi (Complex.I * (ε : ℂ)) (fun a => (k a : ℂ)) x :=
    LLFPB4_transfer_chamber_eigenvalue L ε hL hε k hk z hz' hBethe x hmono hbox
  have hchi : LLFPB4_chi (Complex.I * (ε : ℂ)) (fun a => (k a : ℂ)) x =
      LLFPB4_wave (Complex.I * (ε : ℂ)) (fun a => (k a : ℂ)) x := by
    rw [LLFPB4_wave_on_increasing_chamber _ _ x hmono]
    rfl
  rw [hchi] at h86
  exact h86



/- B4-0014-99: The normalized explicit chamber vector χ_K/‖χ_K‖ is a transfer eigenvector (explicit-vector form) -/
-- CORRECTION (reviewer 81-119, piece 99): (i) RETITLED. Pro's title "The normalized explicit Bethe vector has the
-- source transfer eigenvalue" could be misread as an identification with EXT-BETHE's Bethe vector; this piece is a
-- statement about the explicit vector `LLFPB4_betheVec = χ_K/‖χ_K‖` only. (ii) The multiplicative-equation clause
-- (the piece-82 conclusion for the lattice frequencies `p_a = 2π m_a / L`, arbitrary integers `m`) is packaged into
-- the conclusion. (iii) The vacuous DAG edge 99 -> 83 is dropped; 99 -> 86 is added.
-- NEW (name proposed); no claim of EXT-BETHE Hamiltonian/basis identification.
theorem LLFPB4_betheVec_transfer {N : ℕ} (L : ℝ) [Fact (0 < L)]
    (ε : ℝ) (hε : 0 < ε) (k : Fin N → ℝ) (hk : StrictMono k)
    (m : Fin N → ℤ)
    (hres : ∀ a, LiebLiniger.FixedPeriod.Spectral.betheResidual L ε
      (fun a => 2 * Real.pi * (m a : ℝ) / L) k a = 0)
    (z : ℂ) (hz : z.im ≠ 0) :
    (∀ j : Fin N, Complex.exp (Complex.I * (k j : ℂ) * (L : ℂ)) =
        ∏ a ∈ Finset.univ.erase j,
          (((k j : ℂ) - (k a : ℂ) + Complex.I * (ε : ℂ)) /
            ((k j : ℂ) - (k a : ℂ) - Complex.I * (ε : ℂ)))) ∧
    ‖LLFPB4_betheVec L ε (fun a => (k a : ℂ))‖ = 1 ∧
      LiebLiniger.FixedPeriod.Quantum.quantumTransferSector L ε z N
        (LLFPB4_betheVec L ε (fun a => (k a : ℂ))) =
          LLFPB4_eigenvalue L ε (fun a => (k a : ℂ)) z •
            LLFPB4_betheVec L ε (fun a => (k a : ℂ)) := by
  have hL : 0 < L := Fact.out
  have hmult := LLFPB4_aux_P_mult_bethe L ε hL k hk.injective m hres
  have hz' : ∀ a, z ≠ (k a : ℂ) := by
    intro a h
    apply hz
    rw [h]
    simp
  refine ⟨hmult, LLFPB4_betheVec_norm L ε hε k hk.injective, ?_⟩
  have h98 := LLFPB4_circleChi_transfer L ε hε k hk.injective z hz' hmult
  unfold LLFPB4_betheVec
  rw [map_smul, h98, smul_comm]

-- UNRESOLVED (not a theorem, not a P1 piece): B4-0014-OPEN-carrier, owned by EXT-BETHE.
--   ∃ c : ℂ, ‖c‖ = 1 ∧ LLFPB4_betheVec L ε (fun a => (k a : ℂ)) = c • (EXT-BETHE's exact periodic Bethe vector for (I, E))
-- Nothing in pieces 81-119 identifies the explicit vector χ_K/‖χ_K‖ with the Hamiltonian Bethe vector of EXT-BETHE
-- (delta condition + periodicity => H-eigenvector, multiplicity one for "the" Bethe vector, basis identification).
-- Consequently pieces 97, 98, 99 and 100 (everything that uses `LLFPB4_betheVec` / `LLFPB4_circleChi`) are
-- statements about the EXPLICIT vector and DO NOT discharge EXT-TRANSFER-EIGENVALUE or EXT-BETHE.
-- (The README UNRESOLVED list of Pro's response names only 97 and 99; 98 and 100 are added here.)
-- NOTE: the integer labels `m` here are arbitrary, which is more general than the source's parity lattice with
-- strictly increasing quantum numbers `I`; the dictionary `I <-> m` is piece 79.



/- B4-0014-100: Vacuum vector and vacuum transfer eigenvalue -/
-- NEW (name proposed); K is the unique empty tuple.
-- CORRECTION (reviewer 81-119, other correction 4, piece 100): added the scalar clause
-- `eigenvalue = 2 cos(zL/2)` for the empty tuple and stated the operator clause against `LLFPB4_eigenvalue`
-- (so that it is literally piece 99's `N = 0` case); the previous operator clause with `2 * cos(..)` is the
-- composite of the last two conjuncts. UNRESOLVED carrier bridge (see after piece 99) applies here too.
theorem LLFPB4_vacuum (L : ℝ) [Fact (0 < L)] (ε : ℝ) (z : ℂ)
    (K : Fin 0 → ℂ) :
    LLFPB4_betheVec L ε K =
      (LiebLiniger.FixedPeriod.Quantum.zeroSymmetricSectorEquiv
        (volume : MeasureTheory.Measure (AddCircle L))).symm 1 ∧
    LLFPB4_eigenvalue L ε K z = 2 * Complex.cos (z * (L : ℂ) / 2) ∧
    LiebLiniger.FixedPeriod.Quantum.quantumTransferSector L ε z 0
      (LLFPB4_betheVec L ε K) =
        LLFPB4_eigenvalue L ε K z • LLFPB4_betheVec L ε K := by
  have hev : LLFPB4_eigenvalue L ε K z = 2 * Complex.cos (z * (L : ℂ) / 2) := by
    have := LLFPB4_aux_P_vacuum_scalar L z
    unfold LiebLiniger.FixedPeriod.Quantum.transferVacuumScalar at this
    rw [this]
    unfold LLFPB4_eigenvalue
    simp
  have hQ : ∀ v, LiebLiniger.FixedPeriod.Quantum.quantumTransferSector L ε z 0 v =
      LLFPB4_eigenvalue L ε K z • v := by
    intro v
    simp only [LiebLiniger.FixedPeriod.Quantum.quantumTransferSector, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add,
      LiebLiniger.FixedPeriod.Quantum.transferSectorCoefficient_zero,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply]
    rw [hev]
    rfl
  refine ⟨?_, hev, hQ _⟩
  have hK : ∀ x : Fin 0 → ℝ, LLFPB4_wave (Complex.I * (ε : ℂ)) K x = 1 := by
    intro x
    unfold LLFPB4_wave LLFPB4_chi LLFPB4_amp
    simp
  have hint : (LLFPB4_intervalChi L (Complex.I * (ε : ℂ)) K :
      LiebLiniger.FixedPeriod.Quantum.ProductL2
        (LiebLiniger.FixedPeriod.Quantum.transferIntervalMeasure L) (Fin 0)) =
      LiebLiniger.FixedPeriod.Quantum.zeroSectorConst
        (LiebLiniger.FixedPeriod.Quantum.transferIntervalMeasure L) 1 := by
    apply MeasureTheory.Lp.ext
    filter_upwards [LLFPB4_intervalChi_coeFn L (Complex.I * (ε : ℂ)) K,
      MeasureTheory.Lp.coeFn_const 2
        (MeasureTheory.Measure.pi fun _ : Fin 0 =>
          LiebLiniger.FixedPeriod.Quantum.transferIntervalMeasure L) (1 : ℂ)] with x h1 h2
    rw [h1, hK x]
    exact h2.symm
  have h1 : LiebLiniger.FixedPeriod.Quantum.circleIntervalProductL2Equiv L 0
      (LiebLiniger.FixedPeriod.Quantum.zeroSectorConst
        (volume : MeasureTheory.Measure (AddCircle L)) 1) =
      LiebLiniger.FixedPeriod.Quantum.zeroSectorConst
        (LiebLiniger.FixedPeriod.Quantum.transferIntervalMeasure L) 1 := by
    apply MeasureTheory.Lp.ext
    have h3 := (LiebLiniger.FixedPeriod.Quantum.intervalToCircleCoordinates_measurePreserving
      L 0).quasiMeasurePreserving.ae
      (MeasureTheory.Lp.coeFn_const 2
        (MeasureTheory.Measure.pi fun _ : Fin 0 =>
          (volume : MeasureTheory.Measure (AddCircle L))) (1 : ℂ))
    filter_upwards [LiebLiniger.FixedPeriod.Quantum.circleToIntervalProductL2_coeFn L 0
        (LiebLiniger.FixedPeriod.Quantum.zeroSectorConst
          (volume : MeasureTheory.Measure (AddCircle L)) 1),
      MeasureTheory.Lp.coeFn_const 2
        (MeasureTheory.Measure.pi fun _ : Fin 0 =>
          LiebLiniger.FixedPeriod.Quantum.transferIntervalMeasure L) (1 : ℂ), h3]
      with x hx hx2 hx3
    exact hx.trans (hx3.trans hx2.symm)
  have hcirc : ((LLFPB4_circleChi L ε K : LiebLiniger.FixedPeriod.Quantum.SymmetricSector
      (volume : MeasureTheory.Measure (AddCircle L)) 0) :
      LiebLiniger.FixedPeriod.Quantum.ProductL2
        (volume : MeasureTheory.Measure (AddCircle L)) (Fin 0)) =
      LiebLiniger.FixedPeriod.Quantum.zeroSectorConst
        (volume : MeasureTheory.Measure (AddCircle L)) 1 := by
    have h4 : (LiebLiniger.FixedPeriod.Quantum.circleIntervalProductL2Equiv L 0).symm
        (LiebLiniger.FixedPeriod.Quantum.zeroSectorConst
          (LiebLiniger.FixedPeriod.Quantum.transferIntervalMeasure L) 1) =
        LiebLiniger.FixedPeriod.Quantum.zeroSectorConst
          (volume : MeasureTheory.Measure (AddCircle L)) 1 := by
      rw [LinearIsometryEquiv.symm_apply_eq]
      exact h1.symm
    calc _ = (LiebLiniger.FixedPeriod.Quantum.circleIntervalProductL2Equiv L 0).symm
          (LLFPB4_intervalChi L (Complex.I * (ε : ℂ)) K :
            LiebLiniger.FixedPeriod.Quantum.ProductL2
              (LiebLiniger.FixedPeriod.Quantum.transferIntervalMeasure L) (Fin 0)) := rfl
      _ = _ := by rw [hint]; exact h4
  have hnorm : ‖LLFPB4_circleChi L ε K‖ = 1 := by
    calc ‖LLFPB4_circleChi L ε K‖ = ‖((LLFPB4_circleChi L ε K :
          LiebLiniger.FixedPeriod.Quantum.SymmetricSector
            (volume : MeasureTheory.Measure (AddCircle L)) 0) :
          LiebLiniger.FixedPeriod.Quantum.ProductL2
            (volume : MeasureTheory.Measure (AddCircle L)) (Fin 0))‖ := rfl
      _ = ‖LiebLiniger.FixedPeriod.Quantum.zeroSectorConst
            (volume : MeasureTheory.Measure (AddCircle L)) 1‖ := by rw [hcirc]
      _ = 1 := by
        rw [LinearIsometry.norm_map]
        simp
  have hbv : LLFPB4_betheVec L ε K = LLFPB4_circleChi L ε K := by
    unfold LLFPB4_betheVec
    rw [hnorm]
    simp
  rw [hbv, LinearIsometryEquiv.eq_symm_apply]
  show LiebLiniger.FixedPeriod.Quantum.zeroProductL2Equiv
    (volume : MeasureTheory.Measure (AddCircle L))
    ((LiebLiniger.FixedPeriod.Quantum.zeroSymmetricSectorInclusionEquiv
      (volume : MeasureTheory.Measure (AddCircle L))) (LLFPB4_circleChi L ε K)) = 1
  have h5 : (LiebLiniger.FixedPeriod.Quantum.zeroSymmetricSectorInclusionEquiv
      (volume : MeasureTheory.Measure (AddCircle L))) (LLFPB4_circleChi L ε K) =
      LiebLiniger.FixedPeriod.Quantum.zeroSectorConst
        (volume : MeasureTheory.Measure (AddCircle L)) 1 := hcirc
  rw [h5, LiebLiniger.FixedPeriod.Quantum.zeroProductL2Equiv_const]



end LiebLiniger.FixedPeriod.Quantum
