import NlsGge.InfiniteVolume.Nls.PathSpaces
import NlsGge.InfiniteVolume.Nls.UniformSobolev
import NlsGge.InfiniteVolume.PositiveEnergy.InverseNorms

/-!
# NS-18: amplitude from two fixed positive grades


`G_m = ∑_k |F_{m,k}|²/k`, the grade cancellation gives `|G_m'| ≤ ρ_{2m} + ρ_{2m+2}`; the
length-uniform interval bound (`UniformSobolev.lean`) and `G_m ≤ ρ_{2m}` give
`sup_I G_m ≤ C_{p,a,m} E_I`, with both fixed weights strictly positive.  IN-TOP-GRADES
(`gradedVector_top`) gives `G_m ≥ |v|^{2m+2}/(m+1)`; take the `(m+1)`-st root.  Order-connected
sets of measure at least one (bounded or not) are treated directly.
-/

noncomputable section
open scoped ContDiff ENNReal NNReal Topology
open MeasureTheory Filter NlsGge.InfiniteVolume

namespace NlsGge.InfiniteVolume.Nls

open NlsGge.InfiniteVolume.PositiveEnergy NlsGge.InfiniteVolume.PositiveEnergy.RiccatiInverse
  NlsGge.Hierarchy.Positive

/-- The top grade bounds the amplitude: `|v|^{2m+2}/(m+1) ≤ G_m`. -/
theorem norm_sq_pow_le_Gj (u : ℝ → ℂ) (m : ℕ) (x : ℝ) :
    (‖u x‖ ^ 2) ^ (m + 1) ≤ ((m : ℝ) + 1) * Gj u m x := by
  have htop : gradedComponent m (m + 1) u x = Complex.I ^ m * (starRingEnd ℂ) (u x) ^ (m + 1) := by
    show gradedVector u m (m + 1) x = _
    rw [gradedVector_top]
  have hterm : ‖gradedComponent m (m + 1) u x‖ ^ 2 / ((m : ℝ) + 1) ≤ Gj u m x := by
    unfold Gj
    exact Finset.single_le_sum
      (f := fun k => ‖gradedComponent m (k + 1) u x‖ ^ 2 / ((k : ℝ) + 1))
      (fun k _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self m))
  have hnorm : ‖gradedComponent m (m + 1) u x‖ ^ 2 = (‖u x‖ ^ 2) ^ (m + 1) := by
    rw [htop, norm_mul, norm_pow, norm_pow, Complex.norm_I, one_pow, one_mul, Complex.norm_conj,
      ← pow_mul, ← pow_mul, mul_comm]
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  rw [← hnorm]
  rw [div_le_iff₀ hm] at hterm
  linarith

theorem amplitude_le_fixed_positive_grades
    (p a : ℝ) (hp : 4 ≤ p) (ha : 0 ≤ a) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ I : Set ℝ, MeasurableSet I → Set.OrdConnected I → (1 : ℝ≥0∞) ≤ volume I →
      ∀ v : SmoothLocal,
        let E := ∫⁻ x in I, PositiveEnergy.energy p a 1 v x
        E < ⊤ → ∀ x ∈ I, ‖v.toFun x‖ ^ 2 ≤ C * E.toReal ^ (1 / ((m : ℝ) + 1)) := by
  have hb : (0 : ℝ) < 1 := one_pos
  set W0 := wR p a 1 m with hW0
  set W1 := wR p a 1 (m + 1) with hW1
  have hW0p : 0 < W0 := wR_pos hb m
  have hW1p : 0 < W1 := wR_pos hb (m + 1)
  set Ctot : ℝ := 4 * (1 / W0) + (1 / W0 + 1 / W1) with hCtot
  have hCtot0 : 0 < Ctot := by positivity
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  refine ⟨(((m : ℝ) + 1) * Ctot) ^ (1 / ((m : ℝ) + 1)), by positivity, ?_⟩
  intro I hIm hIo hvol v E hE x hx
  have hu := contDiff_smoothLocal v
  have hbound := ofReal_le_of_ordConnected (f := Gj v.toFun m) (f' := Gj' v.toFun m)
    (fun y => hasDerivAt_Gj hu m y) (continuous_Gj' hu m) (fun y => Gj_nonneg _ m y)
    (g := fun y => ENNReal.ofReal (1 / W0) * energy p a 1 v y)
    (h := fun y => (ENNReal.ofReal (1 / W0) + ENNReal.ofReal (1 / W1)) * energy p a 1 v y)
    (fun y => (ENNReal.ofReal_le_ofReal (Gj_le_density _ m y)).trans
      (ofReal_density_le_energy hb m v y))
    (fun y => by
      calc ENNReal.ofReal |Gj' v.toFun m y|
          ≤ ENNReal.ofReal (density m v.toFun y + density (m + 1) v.toFun y) :=
            ENNReal.ofReal_le_ofReal (abs_Gj'_le _ m y)
        _ = ENNReal.ofReal (density m v.toFun y) + ENNReal.ofReal (density (m + 1) v.toFun y) :=
            ENNReal.ofReal_add (density_nonneg _ _ _) (density_nonneg _ _ _)
        _ ≤ ENNReal.ofReal (1 / W0) * energy p a 1 v y +
            ENNReal.ofReal (1 / W1) * energy p a 1 v y :=
            add_le_add (ofReal_density_le_energy hb m v y) (ofReal_density_le_energy hb (m + 1) v y)
        _ = _ := (add_mul _ _ _).symm)
    hIo hvol hx
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩)]
    at hbound
  set E' := E.toReal with hE'
  have hE'0 : 0 ≤ E' := ENNReal.toReal_nonneg
  have hEeq : E = ENNReal.ofReal E' := (ENNReal.ofReal_toReal hE.ne).symm
  have hGx : Gj v.toFun m x ≤ Ctot * E' := by
    have h2 : 4 * (ENNReal.ofReal (1 / W0) * E) +
        (ENNReal.ofReal (1 / W0) + ENNReal.ofReal (1 / W1)) * E = ENNReal.ofReal (Ctot * E') := by
      rw [hEeq, hCtot, ← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul (by positivity)]
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    rw [h2] at hbound
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hbound
  have hpow : (‖v.toFun x‖ ^ 2) ^ (m + 1) ≤ ((m : ℝ) + 1) * Ctot * E' := by
    have := norm_sq_pow_le_Gj v.toFun m x
    calc (‖v.toFun x‖ ^ 2) ^ (m + 1) ≤ ((m : ℝ) + 1) * Gj v.toFun m x := this
      _ ≤ ((m : ℝ) + 1) * (Ctot * E') := by gcongr
      _ = ((m : ℝ) + 1) * Ctot * E' := by ring
  have hexp : (1 : ℝ) / ((m : ℝ) + 1) = (((m + 1 : ℕ) : ℝ))⁻¹ := by push_cast; ring
  calc ‖v.toFun x‖ ^ 2 = ((‖v.toFun x‖ ^ 2) ^ (m + 1)) ^ (1 / ((m : ℝ) + 1)) := by
        rw [hexp, Real.pow_rpow_inv_natCast (by positivity) (Nat.succ_ne_zero m)]
    _ ≤ (((m : ℝ) + 1) * Ctot * E') ^ (1 / ((m : ℝ) + 1)) :=
        Real.rpow_le_rpow (by positivity) hpow (by positivity)
    _ = (((m : ℝ) + 1) * Ctot) ^ (1 / ((m : ℝ) + 1)) * E' ^ (1 / ((m : ℝ) + 1)) :=
        Real.mul_rpow (by positivity) hE'0

end NlsGge.InfiniteVolume.Nls
