import NlsGge.Signed.Retained.PeriodicNlsFlow
import NlsGge.Signed.PeriodicInvarianceBorel
import NlsGge.InfiniteVolume.Nls.PathSpacesTopology
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! Conditional DEF-NS-PERIODIC-LAWS trajectory construction.
The full approved flow input is explicit. Joint smoothness follows by the
source differential-polynomial induction, using actual all-Sobolev flow curves.
The trajectory is Borel for the admitted topology of every mixed derivative.
Source/dependency certification and the canonical initial law remain separate. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open NlsGge.NLS38 NlsGge.Pilot NlsGge.Sobolev38 NlsGge.Birkhoff
open NlsGge.InfiniteVolume
open scoped ContDiff
namespace NlsGge.InfiniteVolume.Nls.PeriodicLawsConditional

def dxIter : ℕ → (ℤ → ℂ) → (ℤ → ℂ)
  | 0, f => f
  | k + 1, f => dx (dxIter k f)

theorem dxIter_mem (k m : ℕ) {f : ℤ → ℂ}
    (hf : f ∈ seqSobolev38 ((m + k : ℕ) : ℝ)) :
    dxIter k f ∈ seqSobolev38 (m : ℝ) := by
  induction k generalizing m with
  | zero => exact hf
  | succ k ih =>
    apply dx_mem m
    apply ih
    rwa [show (m + 1) + k = m + (k + 1) by omega]

theorem hn_dxIter_le (k m : ℕ) {f : ℤ → ℂ}
    (hf : f ∈ seqSobolev38 ((m + k : ℕ) : ℝ)) :
    hn m (dxIter k f) ≤ (2 * Real.pi) ^ k * hn (m + k) f := by
  induction k generalizing m with
  | zero => simpa only [dxIter, pow_zero, one_mul, Nat.add_zero] using le_refl (hn m f)
  | succ k ih =>
    have hf' : f ∈ seqSobolev38 (((m + 1) + k : ℕ) : ℝ) := by
      rwa [show (m + 1) + k = m + (k + 1) by omega]
    calc
      hn m (dxIter (k + 1) f) ≤ 2 * Real.pi * hn (m + 1) (dxIter k f) :=
        hn_dx_le m (dxIter_mem k (m + 1) hf')
      _ ≤ 2 * Real.pi * ((2 * Real.pi) ^ k * hn ((m + 1) + k) f) :=
        mul_le_mul_of_nonneg_left (ih (m + 1) hf') (by positivity)
      _ = (2 * Real.pi) ^ (k + 1) * hn (m + (k + 1)) f := by
        rw [show (m + 1) + k = m + (k + 1) by omega, pow_succ]
        ring

theorem dxIter_sub (k : ℕ) (f g : ℤ → ℂ) :
    dxIter k (f - g) = dxIter k f - dxIter k g := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [dxIter, ih, dx_sub]

theorem l1_dxIter (k : ℕ) {f : ℤ → ℂ}
    (hf : f ∈ seqSobolev38 ((1 + k : ℕ) : ℝ)) :
    IsL1 (dxIter k f) ∧ l1 (dxIter k f) ≤ C1 * (2 * Real.pi) ^ k * hn (1 + k) f := by
  obtain ⟨hs, hb⟩ := isL1_of_hn_one _ (dxIter_mem k 1 hf)
  refine ⟨hs, hb.trans ?_⟩
  have hC : 0 ≤ C1 := by unfold C1; exact norm_nonneg _
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hn_dxIter_le k 1 hf) hC

theorem spatial_jet_series (k : ℕ) (f : ℤ → ℂ)
    (hf : ∀ m : ℕ, f ∈ seqSobolev38 (m : ℝ)) :
    iteratedDeriv k (serU f) = serU (dxIter k f) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    exact (hasDerivAt_serU (l1_dxIter k (hf _)).1
      (l1_dxIter (k + 1) (hf _)).1 x).deriv

/-- Every spatial derivative is jointly continuous along any curve continuous
in every integer Sobolev norm. This is not joint spacetime smoothness. -/
theorem continuous_spatial_jets (y : ℝ → ℤ → ℂ)
    (hmem : ∀ (t : ℝ) (m : ℕ), y t ∈ seqSobolev38 (m : ℝ))
    (hc : ∀ m : ℕ, 1 ≤ m → Continuous (fun t =>
      carrierMk38 (m : ℝ) (y t) (hmem t m))) (k : ℕ) :
    Continuous (fun q : ℝ × ℝ => iteratedDeriv k (serU (y q.1)) q.2) := by
  simp_rw [spatial_jet_series k _ (hmem _)]
  apply continuous_serU_curve (fun t => (l1_dxIter k (hmem t _)).1)
  intro t0
  have hlim : Tendsto (fun t => hn (1 + k) (y t - y t0)) (𝓝 t0) (𝓝 0) := by
    have h := tendsto_iff_norm_sub_tendsto_zero.mp ((hc (1 + k) (by omega)).tendsto t0)
    convert h using 1
    funext t
    exact (norm_sub_eq_hn38 (1 + k)
      (carrierMk38 _ (y t) (hmem t _)) (carrierMk38 _ (y t0) (hmem t0 _))).symm
  apply squeeze_zero (fun t => l1_nonneg38 _) _
    (by simpa only [mul_zero] using hlim.const_mul (C1 * (2 * Real.pi) ^ k))
  intro t
  rw [← dxIter_sub]
  exact (l1_dxIter k (sub_mem_nat38 (1 + k) (hmem t _) (hmem t0 _))).2

/-- Fresh reuse of the actual NLS38 all-Sobolev flow, for arbitrary smooth
Fourier data. No canonical law or integrable-system identification is used. -/
theorem nls_series_continuous_spatial_jets (f : ℤ → ℂ)
    (hf : ∀ m : ℕ, f ∈ seqSobolev38 (m : ℝ)) (k : ℕ) :
    Continuous (fun q : ℝ × ℝ => iteratedDeriv k (serU (nlsFlowSeq q.1 f)) q.2) := by
  refine continuous_spatial_jets (fun t => nlsFlowSeq t f) ?_ ?_ k
  · intro t m
    by_cases hm : 1 ≤ m
    · exact nlsFlowSeq_mem m hm t f (hf m)
    · have hm0 : m = 0 := by omega
      subst m
      exact seqSobolev38_mono (by norm_num : ((0 : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ))
        (nlsFlowSeq_mem 1 le_rfl t f (hf 1))
  · intro m hm
    exact (flow_isCutSolM38 m hm (hf m) (le_refl _)).cont


/-- A real continuous linear spatial derivative operator between the genuine
Sobolev carriers, with exactly the required loss of k derivatives. -/
theorem dxIter_apply (k : ℕ) (f : ℤ → ℂ) (n : ℤ) :
    dxIter k f n = (2 * Real.pi * Complex.I * n) ^ k * f n := by
  induction k with
  | zero => simp only [dxIter, pow_zero, one_mul]
  | succ k ih => simp only [dxIter, dx, ih, pow_succ]; ring

def dxL (m k : ℕ) : SobolevCarrier38 ((m + k : ℕ) : ℝ) →L[ℝ]
    SobolevCarrier38 (m : ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun u => carrierMk38 _ (dxIter k (carrierCoe38 _ u))
        (dxIter_mem k m (carrierCoe38_mem _ u))
      map_add' := fun u v => by
        apply carrierExt38
        funext n
        change dxIter k (carrierCoe38 _ (u + v)) n =
          dxIter k (carrierCoe38 _ u) n + dxIter k (carrierCoe38 _ v) n
        rw [coe_add]
        simp only [dxIter_apply, Pi.add_apply, mul_add]
      map_smul' := fun c u => by
        apply carrierExt38
        funext n
        change dxIter k (carrierCoe38 _ (c • u)) n = c • dxIter k (carrierCoe38 _ u) n
        rw [coe_smul]
        simp only [dxIter_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
        ring }
    ((2 * Real.pi) ^ k)
    (fun u => by
      change ‖carrierMk38 (m : ℝ) (dxIter k (carrierCoe38 _ u))
        (dxIter_mem k m (carrierCoe38_mem _ u))‖ ≤ (2 * Real.pi) ^ k * ‖u‖
      rw [norm_carrierMk38_eq_hn]
      simpa only [hn_coe38] using hn_dxIter_le k m (carrierCoe38_mem _ u))

/-- The dispersion is a bounded real linear operator with its actual two
spatial derivatives. -/
def lamL (r : ℝ) : SobolevCarrier38 (r + 2) →L[ℝ] SobolevCarrier38 r :=
  LinearMap.mkContinuous
    { toFun := lam r
      map_add' := fun u v => by
        apply carrierExt38
        funext n
        change carrierCoe38 r (lam r (u + v)) n =
          carrierCoe38 r (lam r u) n + carrierCoe38 r (lam r v) n
        rw [carrierCoe38_lam, carrierCoe38_lam, carrierCoe38_lam, coe_add]
        simp only [Pi.add_apply, mul_add]
      map_smul' := fun c u => by
        apply carrierExt38
        funext n
        change carrierCoe38 r (lam r (c • u)) n = c • carrierCoe38 r (lam r u) n
        rw [carrierCoe38_lam, carrierCoe38_lam, coe_smul]
        simp only [Pi.smul_apply, smul_eq_mul, Complex.real_smul]
        ring }
    (4 * Real.pi ^ 2) (norm_lam_le r)

def rhsCarrier (m : ℕ) (hm : 1 ≤ m) (u : SobolevCarrier38 ((m : ℝ) + 2)) :
    SobolevCarrier38 (m : ℝ) :=
  lamL (m : ℝ) u - J38 (m : ℝ)
    (nonlinC m hm (carrierIncl38 (by linarith : (m : ℝ) ≤ (m : ℝ) + 2) u))

theorem rhsCarrier_coe (m : ℕ) (hm : 1 ≤ m)
    (u : SobolevCarrier38 ((m : ℝ) + 2)) :
    carrierCoe38 _ (rhsCarrier m hm u) = rhsSeq (carrierCoe38 _ u) := by
  funext n
  change carrierCoe38 (m : ℝ) (lam (m : ℝ) u) n -
    carrierCoe38 (m : ℝ) (J38 (m : ℝ) (nonlinC m hm
      (carrierIncl38 (by linarith : (m : ℝ) ≤ (m : ℝ) + 2) u))) n = _
  simp only [carrierCoe38_lam, carrierCoe38_J38, carrierCoe38_nonlinC,
    carrierCoe38_incl38, rhsSeq]
  ring

theorem continuous_rhsCarrier (m : ℕ) (hm : 1 ≤ m) : Continuous (rhsCarrier m hm) :=
  (lamL (m : ℝ)).continuous.sub
    ((J38 (m : ℝ)).continuous.comp ((continuous_nonlinC m hm).comp
      (carrierIncl38 (by linarith : (m : ℝ) ≤ (m : ℝ) + 2)).continuous))

/-- A continuous carrier-valued RHS and the coordinate equation give the
carrier derivative, by the FTC and separation by the actual coordinates. -/
theorem hasDerivAt_of_coordinate_rhs (r : ℝ) (v D : ℝ → SobolevCarrier38 r)
    (hD : Continuous D)
    (hv : ∀ t n, HasDerivAt (fun s => carrierCoe38 r (v s) n)
      (carrierCoe38 r (D t) n) t) (t : ℝ) : HasDerivAt v (D t) t := by
  let w : ℝ → SobolevCarrier38 r := fun t => v 0 + ∫ s in (0 : ℝ)..t, D s
  have hw (t : ℝ) : HasDerivAt w (D t) t :=
    ((hD.integral_hasStrictDerivAt 0 t).hasDerivAt).const_add (v 0)
  have hcoord (t : ℝ) (n : ℤ) : HasDerivAt (fun s => carrierCoe38 r (w s) n)
      (carrierCoe38 r (D t) n) t :=
    (coordC38 r n).hasFDerivAt.comp_hasDerivAt t (hw t)
  have he := eq_of_coord_deriv38 r w v _ hcoord hv (by simp only [w, intervalIntegral.integral_same, add_zero])
  have h := hw t
  rwa [he] at h

theorem rhsSeq_mem (y : ℝ → ℤ → ℂ)
    (hmem : ∀ (t : ℝ) (m : ℕ), y t ∈ seqSobolev38 (m : ℝ))
    (t : ℝ) (m : ℕ) : rhsSeq (y t) ∈ seqSobolev38 (m : ℝ) := by
  have hu : y t ∈ seqSobolev38 (((m + 1 : ℕ) : ℝ) + 2) := by
    simpa only [Nat.cast_add, Nat.cast_ofNat] using hmem t (m + 1 + 2)
  have hd := carrierCoe38_mem _ (rhsCarrier (m + 1) (by omega)
    (carrierMk38 _ (y t) hu))
  rw [rhsCarrier_coe, carrierCoe38_mk] at hd
  exact seqSobolev38_mono (by exact_mod_cast Nat.le_succ m) hd

theorem higher_sobolev_time_derivative (y : ℝ → ℤ → ℂ)
    (hmem : ∀ (t : ℝ) (m : ℕ), y t ∈ seqSobolev38 (m : ℝ))
    (hc : ∀ m : ℕ, 1 ≤ m → Continuous (fun t => carrierMk38 (m : ℝ) (y t) (hmem t m)))
    (heq : ∀ t n, HasDerivAt (fun s => y s n) (rhsSeq (y t) n) t)
    (m : ℕ) (hm : 1 ≤ m) (t : ℝ) :
    HasDerivAt (fun s => carrierMk38 (m : ℝ) (y s) (hmem s m))
      (carrierMk38 (m : ℝ) (rhsSeq (y t)) (rhsSeq_mem y hmem t m)) t := by
  let higher : ℝ → SobolevCarrier38 ((m : ℝ) + 2) := fun s =>
    carrierMk38 _ (y s) (by simpa only [Nat.cast_add, Nat.cast_ofNat] using hmem s (m + 2))
  have hh : Continuous higher := by
    have hc' : ∀ (r : ℝ) (hr : ∀ s, y s ∈ seqSobolev38 r),
        r = ((m + 2 : ℕ) : ℝ) →
          Continuous (fun s => carrierMk38 r (y s) (hr s)) := by
      intro r hr e
      subst r
      exact hc (m + 2) (by omega)
    exact hc' _ _ (by push_cast; rfl)
  have hD := (continuous_rhsCarrier m hm).comp hh
  have h := hasDerivAt_of_coordinate_rhs (m : ℝ)
    (fun s => carrierMk38 (m : ℝ) (y s) (hmem s m))
    (fun s => rhsCarrier m hm (higher s)) hD
    (fun s n => by simpa only [rhsCarrier_coe, higher, carrierCoe38_mk] using heq s n) t
  convert h using 1
  apply carrierExt38
  rw [rhsCarrier_coe]
  rfl

/-- Differentiate a spatial jet in time through bounded real linear operators;
no pointwise differentiation of an unjustified infinite sum is used. -/
theorem time_derivative_spatial_series (y : ℝ → ℤ → ℂ)
    (hmem : ∀ (t : ℝ) (m : ℕ), y t ∈ seqSobolev38 (m : ℝ))
    (hc : ∀ m : ℕ, 1 ≤ m → Continuous (fun t => carrierMk38 (m : ℝ) (y t) (hmem t m)))
    (heq : ∀ t n, HasDerivAt (fun s => y s n) (rhsSeq (y t) n) t)
    (k : ℕ) (t x : ℝ) :
    HasDerivAt (fun s => serU (dxIter k (y s)) x)
      (serU (dxIter k (rhsSeq (y t))) x) t := by
  have h := (evC x).hasFDerivAt.comp_hasDerivAt t
    ((dxL 1 k).hasFDerivAt.comp_hasDerivAt t
      (higher_sobolev_time_derivative y hmem hc heq (1 + k) (by omega) t))
  exact h

/-- Finite differential polynomials in a field's spatial derivatives. -/
inductive SpatialPoly
  | const : ℂ → SpatialPoly
  | jet : ℕ → SpatialPoly
  | add : SpatialPoly → SpatialPoly → SpatialPoly
  | mul : SpatialPoly → SpatialPoly → SpatialPoly
  | conj : SpatialPoly → SpatialPoly

namespace SpatialPoly

def eval (F : ℕ → ℝ × ℝ → ℂ) : SpatialPoly → ℝ × ℝ → ℂ
  | .const c => fun _ => c
  | .jet k => F k
  | .add P Q => fun z => eval F P z + eval F Q z
  | .mul P Q => fun z => eval F P z * eval F Q z
  | .conj P => fun z => star (eval F P z)

def dx : SpatialPoly → SpatialPoly
  | .const _ => .const 0
  | .jet k => .jet (k + 1)
  | .add P Q => .add P.dx Q.dx
  | .mul P Q => .add (.mul P.dx Q) (.mul P Q.dx)
  | .conj P => .conj P.dx

theorem hasDerivAt_eval (F : ℕ → ℝ × ℝ → ℂ)
    (hF : ∀ k t x, HasDerivAt (fun y => F k (t, y)) (F (k + 1) (t, x)) x)
    (P : SpatialPoly) (t x : ℝ) :
    HasDerivAt (fun y => P.eval F (t, y)) (P.dx.eval F (t, x)) x := by
  induction P with
  | const c => exact hasDerivAt_const x c
  | jet k => exact hF k t x
  | add P Q hP hQ => exact hP.add hQ
  | mul P Q hP hQ => exact hP.mul hQ
  | conj P hP => exact hP.star

theorem contDiff_eval {n : ℕ∞ω} (F : ℕ → ℝ × ℝ → ℂ)
    (hF : ∀ k, ContDiff ℝ n (F k)) (P : SpatialPoly) : ContDiff ℝ n (P.eval F) := by
  induction P with
  | const c => exact contDiff_const
  | jet k => exact hF k
  | add P Q hP hQ => exact hP.add hQ
  | mul P Q hP hQ => exact hP.mul hQ
  | conj P hP => exact ((starL ℝ : ℂ ≃L⋆[ℝ] ℂ).toContinuousLinearMap).contDiff.comp hP

theorem iteratedDeriv_eval (F : ℕ → ℝ × ℝ → ℂ)
    (hF : ∀ k t x, HasDerivAt (fun y => F k (t, y)) (F (k + 1) (t, x)) x)
    (P : SpatialPoly) (k : ℕ) (t : ℝ) :
    iteratedDeriv k (fun x => P.eval F (t, x)) =
      fun x => ((dx^[k]) P).eval F (t, x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
    funext x
    exact (hasDerivAt_eval F hF _ t x).deriv

end SpatialPoly

/-- Continuous spatial jets solving a finite differential-polynomial evolution
are jointly smooth. All time derivatives are proved by induction, not assumed. -/
theorem contDiff_of_spatial_evolution (F : ℕ → ℝ × ℝ → ℂ)
    (Q : ℕ → SpatialPoly) (hc : ∀ k, Continuous (F k))
    (hx : ∀ k t x, HasDerivAt (fun y => F k (t, y)) (F (k + 1) (t, x)) x)
    (ht : ∀ k t x, HasDerivAt (fun s => F k (s, x)) ((Q k).eval F (t, x)) t) :
    ∀ k, ContDiff ℝ ∞ (F k) := by
  have hall : ∀ n : ℕ, ∀ k, ContDiff ℝ n (F k) := by
    intro n
    induction n with
    | zero => intro k; exact contDiff_zero.mpr (hc k)
    | succ n ih =>
      intro k
      let A : ℝ × ℝ → ℝ →L[ℝ] ℂ := fun z =>
        (1 : ℝ →L[ℝ] ℝ).smulRight ((Q k).eval F z)
      let B : ℝ × ℝ → ℝ →L[ℝ] ℂ := fun z =>
        (1 : ℝ →L[ℝ] ℝ).smulRight (F (k + 1) z)
      let D : (ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] ℂ := fun z =>
        (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight ((Q k).eval F z) +
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (F (k + 1) z)
      have hA : ContDiff ℝ n A :=
        (contDiff_const : ContDiff ℝ n (fun _ : ℝ × ℝ => (1 : ℝ →L[ℝ] ℝ))).smulRight
          (SpatialPoly.contDiff_eval F ih (Q k))
      have hB : ContDiff ℝ n B :=
        (contDiff_const : ContDiff ℝ n (fun _ : ℝ × ℝ => (1 : ℝ →L[ℝ] ℝ))).smulRight (ih (k + 1))
      have hD : ContDiff ℝ n D :=
        (contDiff_const.smulRight (SpatialPoly.contDiff_eval F ih (Q k))).add
          (contDiff_const.smulRight (ih (k + 1)))
      apply contDiff_succ_iff_hasFDerivAt.mpr
      refine ⟨D, hD, fun z => ?_⟩
      have hd := (hasStrictFDerivAt_uncurry_coprod (u := z) (f := fun t x => F k (t, x))
        (f₁ := fun t x => A (t, x)) (f₂ := fun t x => B (t, x))
        (Filter.Eventually.of_forall fun z => (ht k z.1 z.2).hasFDerivAt)
        (Filter.Eventually.of_forall fun z => (hx k z.1 z.2).hasFDerivAt)
        hA.continuous.continuousAt hB.continuous.continuousAt).hasFDerivAt
      have heD : D z = (A z).coprod (B z) := by
        apply ContinuousLinearMap.ext
        intro v
        rfl
      rw [heD]
      exact hd
  intro k
  exact contDiff_infty.mpr (fun n => hall n k)


open scoped ContDiff

/-- The actual normalized cubic differential polynomial. -/
def cubicPoly : SpatialPoly :=
  .mul (.const (-Complex.I))
    (.add (.mul (.const (-1)) (.jet 2))
      (.mul (.mul (.mul (.const 2) (.jet 0)) (.jet 0)) (.conj (.jet 0))))

def spatialSeries (y : ℝ → ℤ → ℂ) (k : ℕ) (z : ℝ × ℝ) : ℂ :=
  serU (dxIter k (y z.1)) z.2

theorem cubicPoly_eval (y : ℝ → ℤ → ℂ)
    (hmem : ∀ (t : ℝ) (m : ℕ), y t ∈ seqSobolev38 (m : ℝ)) (t x : ℝ) :
    cubicPoly.eval (spatialSeries y) (t, x) = serU (rhsSeq (y t)) x := by
  have hp := pde_coeff (l1_dxIter 0 (hmem t _)).1
    (l1_dxIter 2 (hmem t _)).1 x
  simp only [dxIter] at hp
  have hn : ((‖serU (y t) x‖ ^ 2 : ℝ) : ℂ) =
      serU (y t) x * star (serU (y t) x) := by
    change ((‖serU (y t) x‖ ^ 2 : ℝ) : ℂ) =
      serU (y t) x * (starRingEnd ℂ) (serU (y t) x)
    rw [Complex.mul_conj']
    push_cast
    ring
  rw [hn] at hp
  dsimp only [cubicPoly, SpatialPoly.eval, spatialSeries, dxIter]
  linear_combination Complex.I * hp - serU (rhsSeq (y t)) x * Complex.I_sq

theorem contDiff_series_of_equation (y : ℝ → ℤ → ℂ)
    (hmem : ∀ (t : ℝ) (m : ℕ), y t ∈ seqSobolev38 (m : ℝ))
    (hc : ∀ m : ℕ, 1 ≤ m → Continuous (fun t => carrierMk38 (m : ℝ) (y t) (hmem t m)))
    (heq : ∀ t n, HasDerivAt (fun s => y s n) (rhsSeq (y t) n) t) :
    ContDiff ℝ ∞ (fun q : ℝ × ℝ => serU (y q.1) q.2) := by
  have hx (k : ℕ) (t x : ℝ) :
      HasDerivAt (fun z => spatialSeries y k (t, z))
        (spatialSeries y (k + 1) (t, x)) x :=
    hasDerivAt_serU (l1_dxIter k (hmem t _)).1
      (l1_dxIter (k + 1) (hmem t _)).1 x
  have hcont (k : ℕ) : Continuous (spatialSeries y k) := by
    have h := continuous_spatial_jets y hmem hc k
    simp_rw [spatial_jet_series k _ (hmem _)] at h
    exact h
  have ht (k : ℕ) (t x : ℝ) : HasDerivAt (fun s => spatialSeries y k (s, x))
      (((SpatialPoly.dx^[k]) cubicPoly).eval (spatialSeries y) (t, x)) t := by
    have h := time_derivative_spatial_series y hmem hc heq k t x
    apply h.congr_deriv
    calc
      serU (dxIter k (rhsSeq (y t))) x = iteratedDeriv k (serU (rhsSeq (y t))) x :=
        (congrFun (spatial_jet_series k _ (rhsSeq_mem y hmem t)) x).symm
      _ = iteratedDeriv k (fun z => cubicPoly.eval (spatialSeries y) (t, z)) x := by
        congr 2
        funext z
        exact (cubicPoly_eval y hmem t z).symm
      _ = _ := congrFun (SpatialPoly.iteratedDeriv_eval (spatialSeries y) hx cubicPoly k t) x
  exact contDiff_of_spatial_evolution (spatialSeries y)
    (fun k => (SpatialPoly.dx^[k]) cubicPoly) hcont hx ht 0

/-- Full joint smoothness of the actual Fourier-series solution for every
smooth periodic datum. The time induction uses the unchanged cubic equation. -/
theorem contDiff_nls_series (f : ℤ → ℂ)
    (hf : ∀ m : ℕ, f ∈ seqSobolev38 (m : ℝ)) :
    ContDiff ℝ ∞ (fun q : ℝ × ℝ => serU (nlsFlowSeq q.1 f) q.2) := by
  refine contDiff_series_of_equation (fun t => nlsFlowSeq t f) ?_ ?_ ?_
  · intro t m
    by_cases hm : 1 ≤ m
    · exact nlsFlowSeq_mem m hm t f (hf m)
    · have hm0 : m = 0 := by omega
      subst m
      exact seqSobolev38_mono (by norm_num : ((0 : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ))
        (nlsFlowSeq_mem 1 le_rfl t f (hf 1))
  · intro m hm
    exact (flow_isCutSolM38 m hm (hf m) (le_refl _)).cont
  · exact (nlsFlowSeq_spec f (hf 1)).1.deriv

open NlsGge.Signed.Periodic NlsGge.Signed.Periodic.NlsFlow

theorem contDiff_physicalFlow (L : ℝ) (hL : 0 < L) (u : SmoothPeriodic L) :
    ContDiff ℝ ∞ (fun q : ℝ × ℝ => (physicalFlow L hL q.1 u).val.toFun q.2) := by
  simp_rw [physicalFlow_eq_serU]
  have hf (m : ℕ) : physicalFourier (unitL2 L u) ∈ seqSobolev38 (m : ℝ) :=
    (mem_seqSobolev38_iff _ _).mpr (unitClass_sobolev (periodUnitize L u) m)
  exact contDiff_const.mul ((contDiff_nls_series _ hf).comp
    ((contDiff_fst.div_const (L ^ 2)).prodMk (contDiff_snd.div_const L)))
/-- The forgetful map is literal, with no off-domain branch. -/
def continuousPath (u : SmoothNlsPath) : C(ℝ × ℝ, ℂ) :=
  ⟨u.toFun, u.contDiff.continuous⟩

theorem continuous_continuousPath : Continuous continuousPath := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact SmoothNlsPath.continuous_toFun_apply

theorem measurableEmbedding_continuousPath : MeasurableEmbedding continuousPath := by
  let : PolishSpace SmoothNlsPath := SmoothNlsPath.polishSpace_smoothNlsPath
  apply continuous_continuousPath.measurableEmbedding
  intro u v h
  apply SmoothNlsPath.ext
  exact congrArg DFunLike.coe h

/-- On the admitted mixed-jet Borel space, raw point evaluations determine
measurability of an already smooth path-valued map. No jetwise measurability
hypotheses and no replacement topology are needed. -/
theorem measurable_path_of_evaluations {A : Type*} [MeasurableSpace A]
    (T : A → SmoothNlsPath)
    (h : ∀ q : ℝ × ℝ, Measurable (fun u => (T u).toFun q)) : Measurable T := by
  apply measurableEmbedding_continuousPath.measurable_comp_iff.mp
  apply ContinuousMap.measurable_iff_eval.mpr
  exact h


open NlsGge.ThirdConsultation (finiteGap)

/-- The COMPLETE exact approved external flow statement. This is a named
conditional trust boundary, not a certification of IN-PERIODIC-NLS-FLOW. -/
def FlowStatement : Prop :=
    ∀ (L : ℝ) (hL : 0 < L),
    ∃ S : ℝ → SmoothPeriodic L → SmoothPeriodic L,
      (∀ u, S 0 u = u) ∧
      (∀ (s t : ℝ) u, S (s + t) u = S s (S t u)) ∧
      (∀ u t, unitL2 L (S t u) = nlsFlowL2 (t / L ^ 2) (unitL2 L u)) ∧
      (∀ u : SmoothPeriodic L,
        Continuous (fun p : ℝ × ℝ => (S p.1 u).val.toFun p.2) ∧
        Continuous (fun p : ℝ × ℝ => deriv (S p.1 u).val.toFun p.2) ∧
        Continuous (fun p : ℝ × ℝ => iteratedDeriv 2 (S p.1 u).val.toFun p.2) ∧
        Continuous (fun p : ℝ × ℝ =>
          -Complex.I * (-iteratedDeriv 2 (S p.1 u).val.toFun p.2 +
            2 * ((‖(S p.1 u).val.toFun p.2‖ ^ 2 : ℝ) : ℂ) * (S p.1 u).val.toFun p.2))) ∧
      (∀ (u : SmoothPeriodic L) (t x : ℝ),
        HasDerivAt (fun s => (S s u).val.toFun x)
          (-Complex.I * (-iteratedDeriv 2 (S t u).val.toFun x +
            2 * ((‖(S t u).val.toFun x‖ ^ 2 : ℝ) : ℂ) * (S t u).val.toFun x)) t) ∧
      (∀ (m : ℕ), 1 ≤ m →
        ∃ F : ℝ → PeriodicSobolev L m → PeriodicSobolev L m,
          (∀ t, Continuous (F t)) ∧
          (∀ t u, F t (physicalSobolevEmbedding L hL m u) =
            physicalSobolevEmbedding L hL m (S t u))) ∧
      (∃ Ω : ℤ → (ℤ → ℝ) → ℝ,
        (∀ (u : SmoothPeriodic L), finiteGap (unitL2 L u) →
          ∀ (t : ℝ) (n : ℤ),
            phiL L (S t u) n = Complex.exp (-Complex.I *
              ((t * Ω n (fun k => ‖phiL L u k‖ ^ 2) : ℝ) : ℂ)) * phiL L u n) ∧
        (∀ (u : SmoothPeriodic L), finiteGap (unitL2 L u) →
          ∀ (t : ℝ) (n : ℤ), ‖phiL L (S t u) n‖ ^ 2 = ‖phiL L u n‖ ^ 2) ∧
        (∀ (Λ : Finset ℤ) (t : ℝ),
          MeasurePreserving (finiteRotation Ω Λ t)
            (volume : Measure (Λ → ℂ)) volume) ∧
        (∀ (u : SmoothPeriodic L), finiteGap (unitL2 L u) →
          ∀ (t : ℝ) (j : ℕ),
            NlsGge.Hierarchy.Positive.periodCharge j L (S t u).val.toFun =
              NlsGge.Hierarchy.Positive.periodCharge j L u.val.toFun))

/-- Literal equality to the approved command, preserving its SAME S witness. -/
theorem flow_statement_matches_approved : FlowStatement = (
∀ (L : ℝ) (hL : 0 < L),
    ∃ S : ℝ → SmoothPeriodic L → SmoothPeriodic L,
      (∀ u, S 0 u = u) ∧
      (∀ (s t : ℝ) u, S (s + t) u = S s (S t u)) ∧
      (∀ u t, unitL2 L (S t u) = nlsFlowL2 (t / L ^ 2) (unitL2 L u)) ∧
      (∀ u : SmoothPeriodic L,
        Continuous (fun p : ℝ × ℝ => (S p.1 u).val.toFun p.2) ∧
        Continuous (fun p : ℝ × ℝ => deriv (S p.1 u).val.toFun p.2) ∧
        Continuous (fun p : ℝ × ℝ => iteratedDeriv 2 (S p.1 u).val.toFun p.2) ∧
        Continuous (fun p : ℝ × ℝ =>
          -Complex.I * (-iteratedDeriv 2 (S p.1 u).val.toFun p.2 +
            2 * ((‖(S p.1 u).val.toFun p.2‖ ^ 2 : ℝ) : ℂ) * (S p.1 u).val.toFun p.2))) ∧
      (∀ (u : SmoothPeriodic L) (t x : ℝ),
        HasDerivAt (fun s => (S s u).val.toFun x)
          (-Complex.I * (-iteratedDeriv 2 (S t u).val.toFun x +
            2 * ((‖(S t u).val.toFun x‖ ^ 2 : ℝ) : ℂ) * (S t u).val.toFun x)) t) ∧
      (∀ (m : ℕ), 1 ≤ m →
        ∃ F : ℝ → PeriodicSobolev L m → PeriodicSobolev L m,
          (∀ t, Continuous (F t)) ∧
          (∀ t u, F t (physicalSobolevEmbedding L hL m u) =
            physicalSobolevEmbedding L hL m (S t u))) ∧
      (∃ Ω : ℤ → (ℤ → ℝ) → ℝ,
        (∀ (u : SmoothPeriodic L), finiteGap (unitL2 L u) →
          ∀ (t : ℝ) (n : ℤ),
            phiL L (S t u) n = Complex.exp (-Complex.I *
              ((t * Ω n (fun k => ‖phiL L u k‖ ^ 2) : ℝ) : ℂ)) * phiL L u n) ∧
        (∀ (u : SmoothPeriodic L), finiteGap (unitL2 L u) →
          ∀ (t : ℝ) (n : ℤ), ‖phiL L (S t u) n‖ ^ 2 = ‖phiL L u n‖ ^ 2) ∧
        (∀ (Λ : Finset ℤ) (t : ℝ),
          MeasurePreserving (finiteRotation Ω Λ t)
            (volume : Measure (Λ → ℂ)) volume) ∧
        (∀ (u : SmoothPeriodic L), finiteGap (unitL2 L u) →
          ∀ (t : ℝ) (j : ℕ),
            NlsGge.Hierarchy.Positive.periodCharge j L (S t u).val.toFun =
              NlsGge.Hierarchy.Positive.periodCharge j L u.val.toFun))
) := rfl

/-- The SAME witness of the exact approved interface is the actual physical
flow. Equality is on genuine smooth representatives, not only L² classes. -/
theorem approved_witness_eq_physicalFlow (hFlow : FlowStatement)
    (L : ℝ) (hL : 0 < L) (t : ℝ) (u : SmoothPeriodic L) :
    (hFlow L hL).choose t u = physicalFlow L hL t u := by
  have hmatch := (hFlow L hL).choose_spec.2.2.1 u t
  have he : periodUnitize L ((hFlow L hL).choose t u) =
      periodUnitize L (physicalFlow L hL t u) := by
    apply unitClass_injective
    exact hmatch.trans (unitL2_physicalFlow L hL t u).symm
  have h := congrArg (periodPhysicalize L hL) he
  simpa only [periodPhysicalize_unitize] using h

/-- Joint smoothness and a Borel trajectory in the full mixed-jet topology
for the SAME flow, conditional ONLY on the entire exact approved input. -/
theorem approved_flow_smooth_borel_trajectory (hFlow : FlowStatement)
    (L : ℝ) (hL : 0 < L) :
    let S := (hFlow L hL).choose
    (∀ u : SmoothPeriodic L,
      ContDiff ℝ ∞ (fun q : ℝ × ℝ => (S q.1 u).val.toFun q.2)) ∧
    ∃ T : SmoothPeriodic L → SmoothNlsPath,
      Measurable T ∧
      (∀ (u : SmoothPeriodic L) (q : ℝ × ℝ),
        (T u).toFun q = (S q.1 u).val.toFun q.2) ∧
      (∀ u : SmoothPeriodic L, NlsGge.InfiniteVolume.Nls.evaluate 0 (T u) = u.val) := by
  dsimp only
  let S := (hFlow L hL).choose
  have hsmooth (u : SmoothPeriodic L) :
      ContDiff ℝ ∞ (fun q : ℝ × ℝ => (S q.1 u).val.toFun q.2) := by
    change ContDiff ℝ ∞ (fun q : ℝ × ℝ => ((hFlow L hL).choose q.1 u).val.toFun q.2)
    simp_rw [approved_witness_eq_physicalFlow hFlow L hL]
    exact contDiff_physicalFlow L hL u
  let T : SmoothPeriodic L → SmoothNlsPath := fun u =>
    ⟨fun q => (S q.1 u).val.toFun q.2, hsmooth u⟩
  refine ⟨hsmooth, T, ?_, fun _ _ => rfl, ?_⟩
  · apply measurable_path_of_evaluations T
    intro q
    obtain ⟨F, hF, hcompat⟩ := (hFlow L hL).choose_spec.2.2.2.2.2.1 1 le_rfl
    have hSt : Measurable (S q.1) :=
      Invariance.measurable_of_sobolev_model L hL 1 (S q.1)
        (F q.1) (hF q.1) (hcompat q.1)
    have heval : Measurable (fun u : SmoothPeriodic L => u.val.toFun q.2) :=
      (smoothPeriodic_continuous_eval L).measurable.comp
        (measurable_id.prodMk measurable_const)
    exact heval.comp hSt
  · intro u
    apply SmoothField.ext
    funext x
    change (S 0 u).val.toFun x = u.val.toFun x
    exact congrArg (fun v : SmoothPeriodic L => v.val.toFun x)
      ((hFlow L hL).choose_spec.1 u)


/-- Once an initial Borel probability is supplied, the SAME trajectory gives a
path probability. This does not supply a canonical initial law. -/
theorem approved_flow_pushforward_probability (hFlow : FlowStatement)
    (L : ℝ) (hL : 0 < L) (μ : Measure (SmoothPeriodic L)) [IsProbabilityMeasure μ] :
    let S := (hFlow L hL).choose
    ∃ T : SmoothPeriodic L → SmoothNlsPath,
      Measurable T ∧
      (∀ (u : SmoothPeriodic L) (q : ℝ × ℝ),
        (T u).toFun q = (S q.1 u).val.toFun q.2) ∧
      IsProbabilityMeasure (μ.map T) := by
  obtain ⟨T, hm, he, _⟩ := (approved_flow_smooth_borel_trajectory hFlow L hL).2
  exact ⟨T, hm, he, (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance⟩

end NlsGge.InfiniteVolume.Nls.PeriodicLawsConditional
