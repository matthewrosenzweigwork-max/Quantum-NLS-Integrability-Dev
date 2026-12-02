import LiebLiniger.FixedPeriod.Quantum.Q0005SectorGrowth
import LiebLiniger.FixedPeriod.Quantum.FactorialSeries

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped BigOperators Topology
namespace LiebLiniger.FixedPeriod.Quantum

variable {X : Type} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]
local notation "H" => Lp ℂ 2 μ

/-- A factorial majorant for the actual squared sector norms. The geometric
term makes the first-moment weight summable without changing the source sector
normalization. -/
theorem coherent_exponential_sector_linear_majorant (u : H) (n : ℕ) :
    ((n : ℝ) + 1) * ‖exponentialSector μ n u‖ ≤
      ((1 / 2 : ℝ) ^ n) + ((8 * ‖u‖ ^ 2 : ℝ) ^ n) / (n.factorial : ℝ) := by
  let a : ℝ := ((n : ℝ) + 1) * ‖exponentialSector μ n u‖
  let b : ℝ := (2 : ℝ) ^ n
  have hb : 0 < b := by dsimp [b]; positivity
  have hbn : b * (1 / 2 : ℝ) ^ n = 1 := by
    dsimp [b]
    rw [← mul_pow]
    norm_num
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hsquare : 0 ≤ (b * a - 1) ^ 2 := sq_nonneg _
  have hyoung : a ≤ (1 / 2 : ℝ) ^ n + b * a ^ 2 := by
    have hh : b * a ≤ b * ((1 / 2 : ℝ) ^ n + b * a ^ 2) := by
      rw [mul_add, hbn]
      nlinarith only [hsquare, hb, ha]
    exact le_of_mul_le_mul_left hh hb
  have hp : ((n : ℝ) + 1) ≤ b := by
    simpa only [add_comm, b] using one_add_natCast_le_two_pow n
  have hp2 : (((n : ℝ) + 1) ^ 2) ≤ b ^ 2 := by
    exact pow_le_pow_left₀ (by positivity) hp 2
  have hsq : ‖exponentialSector μ n u‖ ^ 2 =
      (‖u‖ ^ 2) ^ n / (n.factorial : ℝ) :=
    norm_exponentialSector_sq μ n u
  have hfactor : b * a ^ 2 ≤ ((8 * ‖u‖ ^ 2 : ℝ) ^ n) / (n.factorial : ℝ) := by
    calc
      b * a ^ 2 = b * (((n : ℝ) + 1) ^ 2) *
          ‖exponentialSector μ n u‖ ^ 2 := by dsimp [a]; ring
      _ ≤ b * b ^ 2 * ‖exponentialSector μ n u‖ ^ 2 := by
        gcongr
      _ = ((8 * ‖u‖ ^ 2 : ℝ) ^ n) / (n.factorial : ℝ) := by
        rw [hsq]
        dsimp [b]
        have hpow : ((2 : ℝ) ^ n) ^ 3 = (8 : ℝ) ^ n := by
          rw [← pow_mul, Nat.mul_comm, pow_mul]
          norm_num
        calc
          (2 : ℝ) ^ n * ((2 : ℝ) ^ n) ^ 2 *
              ((‖u‖ ^ 2) ^ n / (n.factorial : ℝ)) =
              ((2 : ℝ) ^ n) ^ 3 *
                ((‖u‖ ^ 2) ^ n / (n.factorial : ℝ)) := by ring
          _ = _ := by rw [hpow, mul_pow]; ring
  exact hyoung.trans (by
    simpa only [add_comm] using
      add_le_add_left hfactor ((1 / 2 : ℝ) ^ n))

/-- The linear particle-number moment of the exact physical coherent
sector norm is absolutely summable. This is stronger than its Fock-square
summability and gives absolute convergence of source-field images. -/
theorem summable_coherent_exponential_sector_linear (u : H) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) *
      ‖exponentialSector μ n u‖) := by
  have hg : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have he : Summable (fun n : ℕ => ((8 * ‖u‖ ^ 2 : ℝ) ^ n) /
      (n.factorial : ℝ)) := Real.summable_pow_div_factorial _
  exact Summable.of_nonneg_of_le
    (fun n => by positivity)
    (coherent_exponential_sector_linear_majorant μ u)
    (hg.add he)

/-- Every original finite-number square-root coefficient is bounded by a
single linear particle-number weight; no asymptotic-only assertion. -/
theorem coherent_sqrt_sector_weight_le (n : ℕ) :
    Real.sqrt ((n + 1 : ℕ) : ℝ) + Real.sqrt (n : ℝ) ≤
      3 * ((n : ℝ) + 1) := by
  have hs (x : ℝ) (hx : 0 ≤ x) : Real.sqrt x ≤ x + 1 := by
    have hsq := Real.sq_sqrt hx
    have hnonneg := Real.sqrt_nonneg x
    nlinarith only [hsq, hnonneg, sq_nonneg (Real.sqrt x - (1 / 2 : ℝ))]
  have h1 := hs ((n : ℝ) + 1) (by positivity)
  have h0 := hs (n : ℝ) (by positivity)
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  push_cast at h1 ⊢
  linarith

/-- Summability of the exact square-root-weighted physical coherent sectors.
The source Wick creation and annihilation coefficient is retained exactly. -/
theorem summable_coherent_exponential_sector_field_weight
    (f u : H) :
    Summable (fun n : ℕ =>
      (Real.sqrt ((n + 1 : ℕ) : ℝ) + Real.sqrt (n : ℝ)) *
        ‖f‖ * ‖exponentialSector μ n u‖) := by
  have hs := summable_coherent_exponential_sector_linear μ u
  have hmaj :
      Summable (fun n : ℕ =>
        (3 * ‖f‖) * (((n : ℝ) + 1) * ‖exponentialSector μ n u‖)) :=
    hs.mul_left (3 * ‖f‖)
  apply Summable.of_nonneg_of_le (fun n => by positivity) ?_ hmaj
  intro n
  have hw := coherent_sqrt_sector_weight_le n
  have h := mul_le_mul_of_nonneg_right hw
    (mul_nonneg (norm_nonneg f) (norm_nonneg (exponentialSector μ n u)))
  convert h using 1 <;> ring

/-- Norm-summability of the actual source creation-plus-annihilation field
acting on EACH complete symmetric exponential sector. This is a statement
about the literal operator at epsilon one, not an abstract substitute. -/
theorem summable_source_field_on_coherent_sectors (f u : H) :
    Summable (fun n : ℕ =>
      ‖sourceFiniteParticleFockEmbedding μ
        (sourceFiniteParticleField μ f
          (DirectSum.lof ℂ ℕ (fun j => SymmetricSector μ j)
            n (exponentialSector μ n u)))‖) := by
  have hs := summable_coherent_exponential_sector_field_weight μ f u
  exact Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n =>
    sourceFiniteParticleField_lof_norm_le μ f n
      (exponentialSector μ n u)) hs

/-- The actual coherent-vector finite-particle truncations have an absolutely
summable SOURCE-FIELD image, hence converge in the original Fock norm.
This supplies a noncircular graph-closure input for the finite-particle field. -/
def sourceCoherentFieldLimit (f u : H) : FockSpace μ :=
  ∑' n : ℕ, sourceFiniteParticleFockEmbedding μ
    (sourceFiniteParticleField μ f
      (DirectSum.lof ℂ ℕ (fun j => SymmetricSector μ j)
        n (exponentialSector μ n u)))

theorem tendsto_sourceCoherentFieldTruncation (f u : H) :
    Tendsto (fun N : ℕ =>
      sourceFiniteParticleFockEmbedding μ
        (sourceFiniteParticleField μ f
          (sourceFockTruncation μ (exponentialVector μ u) N)))
      atTop (𝓝 (sourceCoherentFieldLimit μ f u)) := by
  have hs : Summable (fun n : ℕ =>
      sourceFiniteParticleFockEmbedding μ
        (sourceFiniteParticleField μ f
          (DirectSum.lof ℂ ℕ (fun j => SymmetricSector μ j)
            n (exponentialSector μ n u)))) :=
    (summable_source_field_on_coherent_sectors μ f u).of_norm
  have h := hs.hasSum.tendsto_sum_nat
  have heq (N : ℕ) :
      sourceFiniteParticleFockEmbedding μ
        (sourceFiniteParticleField μ f
          (sourceFockTruncation μ (exponentialVector μ u) N)) =
      ∑ n ∈ Finset.range N, sourceFiniteParticleFockEmbedding μ
        (sourceFiniteParticleField μ f
          (DirectSum.lof ℂ ℕ (fun j => SymmetricSector μ j)
            n (exponentialSector μ n u))) := by
    simp only [sourceFockTruncation, map_sum, exponentialVector_apply]
  simpa only [heq, sourceCoherentFieldLimit] using h

/-- The concrete truncations converge both in the original Fock norm AND
in the graph of the actual creation-plus-annihilation field. -/
theorem exists_sourceCoherentField_graph_limit (f u : H) :
    (Tendsto (fun N : ℕ =>
      sourceFiniteParticleFockEmbedding μ
        (sourceFockTruncation μ (exponentialVector μ u) N))
      atTop (𝓝 (exponentialVector μ u))) ∧
    (Tendsto (fun N : ℕ =>
      sourceFiniteParticleFockEmbedding μ
        (sourceFiniteParticleField μ f
          (sourceFockTruncation μ (exponentialVector μ u) N)))
      atTop (𝓝 (sourceCoherentFieldLimit μ f u))) :=
  ⟨tendsto_sourceFockTruncation μ (exponentialVector μ u),
    tendsto_sourceCoherentFieldTruncation μ f u⟩

end LiebLiniger.FixedPeriod.Quantum
