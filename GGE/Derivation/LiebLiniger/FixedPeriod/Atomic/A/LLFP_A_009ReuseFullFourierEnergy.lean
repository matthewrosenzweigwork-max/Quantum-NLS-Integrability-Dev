import LiebLiniger.FixedPeriod.Atomic.A.LLFP_A_009ReusePhysicalSpectralObstruction

/-!
A source-faithful necessary spectral condition for the physical *two-coordinate*
free fourth-derivative form. The full lattice of actual two-particle Fourier
coefficients is used, rather than only an assumed one-dimensional proxy.

The theorem below proves nonsummability on the entire frequency lattice,
starting with the already verified physical antidiagonal coefficients.
It does NOT identify this coefficient condition with the form domain of
a separately constructed physical free Hamiltonian. That final operator
identification and the interacting Gibbs/Umegaki statements remain OPEN.
-/
set_option autoImplicit false
noncomputable section

namespace LLFP.A009Reuse

open MeasureTheory AddCircle

variable (L : ℝ) [Fact (0 < L)]

/-- True coefficient against the normalized product Fourier character
at arbitrary integer indices, with unnormalized physical Haar measure. -/
def bethePhysicalFullFourierCoeff (C k : ℝ) (p : ℤ × ℤ) : ℂ :=
  (1 / (L : ℂ)) *
    (∫ z : AddCircle L × AddCircle L,
      bethePhysicalTwoParticleState L C k z *
        (fourier (-p.1) z.1 * fourier (-p.2) z.2)
      ∂volume.prod volume)

/-- Physical Fourier multiplier for the free fourth derivatives
in both particle coordinates, at arbitrary lattice frequency. -/
def physicalFreeFourthFourierWeight (p : ℤ × ℤ) : ℝ :=
  (2 * Real.pi * (p.1 : ℝ) / L) ^ 4 +
    (2 * Real.pi * (p.2 : ℝ) / L) ^ 4

/-- Actual complete two-coordinate Fourier spectral summand. -/
def bethePhysicalFullFourthTerm (C k : ℝ) (p : ℤ × ℤ) : ℝ :=
  physicalFreeFourthFourierWeight L p *
    ‖bethePhysicalFullFourierCoeff L C k p‖ ^ 2

/-- On the genuine antidiagonal mode (-n,n), the full free fourth
multiplier contributes exactly twice the previously checked one-coordinate
frequency, with every period-dependent normalization preserved. -/
theorem bethePhysicalFullFourthTerm_antidiagonal (C k : ℝ) (n : ℕ) :
    bethePhysicalFullFourthTerm L C k
      (-((n + 1 : ℕ) : ℤ), ((n + 1 : ℕ) : ℤ)) =
      2 * bethePhysicalTwoParticleFourierFourthTerm L C k n := by
  unfold bethePhysicalFullFourthTerm physicalFreeFourthFourierWeight
    bethePhysicalFullFourierCoeff bethePhysicalTwoParticleFourierFourthTerm
    betheFourierFrequency
  simp only [neg_neg, Int.cast_neg, Nat.cast_add, Nat.cast_one]
  push_cast
  ring

/-- A convergent full two-dimensional Fourier fourth-energy would force
the already disproved antidiagonal fourth-energy to converge. Hence the
*complete physical Fourier spectral energy* diverges. -/
theorem bethePhysicalFullFourthTerm_not_summable
    (C k : ℝ) (hC : 0 < C) (hL : 0 < L)
    (hk : 0 < k) (hkupper : k < Real.pi / L) :
    ¬ Summable (bethePhysicalFullFourthTerm L C k) := by
  intro hs
  let e : ℕ → ℤ × ℤ :=
    fun n => (-((n + 1 : ℕ) : ℤ), ((n + 1 : ℕ) : ℤ))
  have he : Function.Injective e := by
    intro a b hab
    have h : ((a + 1 : ℕ) : ℤ) = ((b + 1 : ℕ) : ℤ) := by
      simpa [e] using congrArg Prod.snd hab
    omega
  have hsub := hs.comp_injective he
  have hsweight :
      Summable (fun n : ℕ =>
        2 * bethePhysicalTwoParticleFourierFourthTerm L C k n) := by
    convert hsub using 1
    funext n
    exact (bethePhysicalFullFourthTerm_antidiagonal L C k n).symm
  have hsbase :
      Summable (fun n : ℕ =>
        (1 / 2 : ℝ) * (2 * bethePhysicalTwoParticleFourierFourthTerm L C k n)) :=
    hsweight.mul_left (1 / 2 : ℝ)
  have heq : (fun n : ℕ =>
      (1 / 2 : ℝ) * (2 * bethePhysicalTwoParticleFourierFourthTerm L C k n)) =
      bethePhysicalTwoParticleFourierFourthTerm L C k := by
    funext n
    ring
  exact (bethePhysicalTwoParticleFourierFourth_not_summable L C k
    hC hL hk hkupper) (heq ▸ hsbase)

/-- The complete physical Fourier spectral summand for a one-particle
dispersion W, with both particle frequencies and the original Haar mass. -/
def bethePhysicalFullDispersionTerm (W : ℝ → ℝ) (C k : ℝ)
    (p : ℤ × ℤ) : ℝ :=
  (W (2 * Real.pi * (p.1 : ℝ) / L) +
     W (2 * Real.pi * (p.2 : ℝ) / L)) *
    ‖bethePhysicalFullFourierCoeff L C k p‖ ^ 2

/-- The source's quartic coercive bound on W transfers the already
proved divergence to the genuine full two-particle Fourier coefficients.
The lower-bound constant is not normalized to one. -/
theorem bethePhysicalFullDispersionTerm_not_summable
    (W : ℝ → ℝ) (beta C k : ℝ)
    (hbeta : 0 < beta)
    (hW : ∀ r : ℝ, beta * r ^ 4 ≤ W r)
    (hC : 0 < C) (hL : 0 < L)
    (hk : 0 < k) (hkupper : k < Real.pi / L) :
    ¬ Summable (bethePhysicalFullDispersionTerm L W C k) := by
  intro hs
  have hnonneg (p : ℤ × ℤ) :
      0 ≤ beta * bethePhysicalFullFourthTerm L C k p := by
    unfold bethePhysicalFullFourthTerm physicalFreeFourthFourierWeight
    positivity
  have hcompare (p : ℤ × ℤ) :
      beta * bethePhysicalFullFourthTerm L C k p ≤
        bethePhysicalFullDispersionTerm L W C k p := by
    unfold bethePhysicalFullFourthTerm bethePhysicalFullDispersionTerm
      physicalFreeFourthFourierWeight
    have hweights :
        beta * ((2 * Real.pi * (p.1 : ℝ) / L) ^ 4 +
            (2 * Real.pi * (p.2 : ℝ) / L) ^ 4) ≤
          W (2 * Real.pi * (p.1 : ℝ) / L) +
            W (2 * Real.pi * (p.2 : ℝ) / L) := by
      nlinarith [hW (2 * Real.pi * (p.1 : ℝ) / L),
        hW (2 * Real.pi * (p.2 : ℝ) / L)]
    calc
      beta * (((2 * Real.pi * (p.1 : ℝ) / L) ^ 4 +
          (2 * Real.pi * (p.2 : ℝ) / L) ^ 4) *
          ‖bethePhysicalFullFourierCoeff L C k p‖ ^ 2) =
        (beta * ((2 * Real.pi * (p.1 : ℝ) / L) ^ 4 +
          (2 * Real.pi * (p.2 : ℝ) / L) ^ 4)) *
          ‖bethePhysicalFullFourierCoeff L C k p‖ ^ 2 := by ring
      _ ≤ (W (2 * Real.pi * (p.1 : ℝ) / L) +
          W (2 * Real.pi * (p.2 : ℝ) / L)) *
          ‖bethePhysicalFullFourierCoeff L C k p‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hweights (sq_nonneg _)
  have hsweighted : Summable (fun p : ℤ × ℤ =>
      beta * bethePhysicalFullFourthTerm L C k p) :=
    Summable.of_nonneg_of_le hnonneg hcompare hs
  have hsback := hsweighted.mul_left beta⁻¹
  have heq : (fun p : ℤ × ℤ =>
      beta⁻¹ * (beta * bethePhysicalFullFourthTerm L C k p)) =
      bethePhysicalFullFourthTerm L C k := by
    funext p
    field_simp
  exact (bethePhysicalFullFourthTerm_not_summable L C k hC hL hk hkupper)
    (heq ▸ hsback)

/-- For every positive physical period and repulsive coupling,
the *unique normalized symmetric Bethe profile* has infinite complete
two-coordinate free fourth Fourier spectral energy. This does not
yet discharge the original infinite-dimensional Gibbs proposition. -/
theorem existsUnique_normalized_bethe_full_fourier_obstruction
    (eps : ℝ) (hL : 0 < L) (heps : 0 < eps) :
    ∃! k : ℝ,
      0 < k ∧ k < Real.pi / L ∧
      2 * k * Real.tan (k * L / 2) = eps ∧
      (∫ z : AddCircle L × AddCircle L,
        ‖bethePhysicalTwoParticleState L (bethePhysicalContactAmplitude k L) k z‖ ^ 2
          ∂volume.prod volume) = 1 ∧
      ¬ Summable (bethePhysicalFullFourthTerm L
        (bethePhysicalContactAmplitude k L) k) := by
  obtain ⟨k, ⟨hk, hu, hroot⟩, huniq⟩ :=
    bethe_positive_root_existsUnique L eps hL heps
  have hC := bethePhysicalContactAmplitude_pos k L hL hk hu
  refine ⟨k, ⟨hk, hu, hroot, ?_, ?_⟩, ?_⟩
  · exact bethePhysicalTwoParticleState_unit_norm L k hL hk hu
  · exact bethePhysicalFullFourthTerm_not_summable L
      (bethePhysicalContactAmplitude k L) k hC hL hk hu
  · intro y hy
    exact huniq y ⟨hy.1, hy.2.1, hy.2.2.1⟩


/-- Quartic growth of the *original dispersion* gives divergent complete
two-coordinate Fourier energy in the unique normalized physical Bethe
contact state, at every positive coupling and period. No spectral or
Hilbert-domain identification is smuggled into the hypotheses. -/
theorem existsUnique_normalized_bethe_full_dispersion_obstruction
    (eps beta : ℝ) (W : ℝ → ℝ)
    (hL : 0 < L) (heps : 0 < eps)
    (hbeta : 0 < beta)
    (hW : ∀ r : ℝ, beta * r ^ 4 ≤ W r) :
    ∃! k : ℝ,
      0 < k ∧ k < Real.pi / L ∧
      2 * k * Real.tan (k * L / 2) = eps ∧
      (∫ z : AddCircle L × AddCircle L,
        ‖bethePhysicalTwoParticleState L (bethePhysicalContactAmplitude k L) k z‖ ^ 2
          ∂volume.prod volume) = 1 ∧
      ¬ Summable (bethePhysicalFullDispersionTerm L W
        (bethePhysicalContactAmplitude k L) k) := by
  obtain ⟨k, ⟨hk, hu, hroot⟩, huniq⟩ :=
    bethe_positive_root_existsUnique L eps hL heps
  have hC := bethePhysicalContactAmplitude_pos k L hL hk hu
  refine ⟨k, ⟨hk, hu, hroot, ?_, ?_⟩, ?_⟩
  · exact bethePhysicalTwoParticleState_unit_norm L k hL hk hu
  · exact bethePhysicalFullDispersionTerm_not_summable L W beta
      (bethePhysicalContactAmplitude k L) k hbeta hW hC hL hk hu
  · intro y hy
    exact huniq y ⟨hy.1, hy.2.1, hy.2.2.1⟩

end LLFP.A009Reuse
