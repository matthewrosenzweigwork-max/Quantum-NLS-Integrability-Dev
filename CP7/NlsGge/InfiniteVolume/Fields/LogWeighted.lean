import NlsGge.InfiniteVolume.Fields.Weighted

/-!
# Critical logarithmic weighted Fourier spaces (DEF-LOG-WEIGHTED)

The weight is exactly `S(ξ) (1+ξ²)^(-1/2) log(e+|ξ|)^(-q)`.
The coefficient Hilbert carrier, all integer modes, physical Fourier normalization,
localizing cutoffs, auxiliary circles, seminorm topology and Borel structure are
those of DEF-WEIGHTED. The definition permits every real `q`; support and Polishness
claims in the selected probabilistic range are separate theorems. The original
geometric radius remains inside the same precision `S`.
-/

set_option autoImplicit false

namespace NlsGge.InfiniteVolume

/-- The logarithmic factor `ℓ(r) = log(e + |r|)`. -/
noncomputable def logWeightL (r : ℝ) : ℝ := Real.log (Real.exp 1 + |r|)

/-- The logarithmic factor is at least one, including at the zero mode. -/
theorem one_le_logWeightL (r : ℝ) : 1 ≤ logWeightL r := by
  calc
    1 = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (Real.exp 1 + |r|) :=
      Real.log_le_log (Real.exp_pos 1) (le_add_of_nonneg_right (abs_nonneg r))

/-- Positivity makes all real powers of the logarithmic factor classical. -/
theorem logWeightL_pos (r : ℝ) : 0 < logWeightL r :=
  lt_of_lt_of_le zero_lt_one (one_le_logWeightL r)

/-- The positive Fourier weight of `H^log_{S,q,T}` for every real `q`. -/
noncomputable def logSobolevWeight (S : ℝ → ℝ) (hS : ∀ r, 0 < S r)
    (q : ℝ) : PositiveWeight where
  toFun ξ := S ξ * (1 + ξ ^ 2) ^ (-(1 / 2 : ℝ)) * logWeightL ξ ^ (-q)
  pos ξ := mul_pos (mul_pos (hS ξ) (Real.rpow_pos_of_pos (by positivity) _))
    (Real.rpow_pos_of_pos (logWeightL_pos ξ) _)

/-- `H^log_{S,q,T}`: the weighted square-summable Fourier coefficient Hilbert space.
The source interpretation uses `T > 0`, just as for `WeightedCircle`. -/
abbrev LogWeightedCircle (S : ℝ → ℝ) (hS : ∀ r, 0 < S r) (q T : ℝ) :=
  WeightedCircle (logSobolevWeight S hS q) T

/-- `H^log_{S,q,loc}`: smooth fields with all cutoff logarithmic norms finite,
with the same cutoff system and its inherited seminorm topology and Borel structure. -/
abbrev LocalLogWeighted {σ : ℝ} (S : ℝ → ℝ) (hS : ∀ r, 0 < S r) (q : ℝ)
    (sys : GevreyCutoffSystem σ) :=
  LocalSpace sys (logSobolevWeight S hS q)

end NlsGge.InfiniteVolume
