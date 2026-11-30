import NlsGge.Signed.SymbolDefinitions

/-!
# DEF-CONVEX-REFERENCE: convex auxiliary reference and compensation


DEF-CONVEX-REFERENCE (`spec/DEFINITION_REGISTRY.md`, role B01).

* `IsConvexReferenceWith p b s B_S η`: real coefficients `s_j`,
  `|s_j| ≤ B_S ω_j`, `S(0) ≥ η`, and `S''(r) ≥ η F_{p,b}''(r)` for all real `r`,
  with `S(r) = evenSeries s r`.  Derivatives are Mathlib `iteratedDeriv 2`
  (totalized); this is faithful because the coefficient bound in the same
  predicate makes `S` and `F` smooth (`C^∞`) functions.
* `physicalCorrection β a₀ a₂` is the coefficient sequence of
  `S = W + a₀ + a₂ r²`: only the order-zero and order-one coefficients change.
  The physical coefficients `β` are NOT modified; the correction is recorded
  separately and compensated by the positive weight `exp(a₀ Q₀ + a₂ Q₂)`.
* `chargeEnergy σ q = ∑' j, σ_j q_j` is the (totalized) energy against an
  arbitrary charge sequence `q = (Q_{2j}(u))_j`.  The theorem about it is
  stated for every real sequence `q` (hence for the full graded charges of any
  finite Fourier-plane or finite-gap field, DEF-GRADED-CHARGES).
-/
set_option autoImplicit false

noncomputable section

namespace NlsGge.Signed

/-- `S` is a convex auxiliary reference at `(p,b)` with constants `B_S, η`. -/
def IsConvexReferenceWith (p b : ℝ) (s : ℕ → ℝ) (B_S η : ℝ) : Prop :=
  0 < B_S ∧ 0 < η ∧
    (∀ j : ℕ, |s j| ≤ B_S * factorialWeight p b j) ∧
    η ≤ evenSeries s 0 ∧
    (∀ r : ℝ, η * iteratedDeriv 2 (factorialSymbol p b) r ≤
      iteratedDeriv 2 (evenSeries s) r)

/-- `S` is a convex auxiliary reference at `(p,b)` for some constants. -/
def IsConvexReference (p b : ℝ) (s : ℕ → ℝ) : Prop :=
  ∃ B_S η : ℝ, IsConvexReferenceWith p b s B_S η

/-- Coefficients of `S = W + a₀ + a₂ r²`: add `a₀` at order `0`, `a₂` at order `1`. -/
def physicalCorrection (β : ℕ → ℝ) (a₀ a₂ : ℝ) : ℕ → ℝ :=
  fun j => β j + (if j = 0 then a₀ else 0) + (if j = 1 then a₂ else 0)

/-- Energy `∑_j σ_j q_j` of a coefficient sequence `σ` against charge values `q`
(totalized `tsum`; use only after summability). -/
def chargeEnergy (σ q : ℕ → ℝ) : ℝ :=
  ∑' j : ℕ, σ j * q j

/-! ### Elementary facts -/

lemma evenSeries_zero (c : ℕ → ℝ) : evenSeries c 0 = c 0 := by
  unfold evenSeries
  rw [tsum_eq_single 0]
  · simp
  · intro j hj
    simp [hj]

lemma physicalCorrection_zero (β : ℕ → ℝ) (a₀ a₂ : ℝ) :
    physicalCorrection β a₀ a₂ 0 = β 0 + a₀ := by
  simp [physicalCorrection]

lemma physicalCorrection_one (β : ℕ → ℝ) (a₀ a₂ : ℝ) :
    physicalCorrection β a₀ a₂ 1 = β 1 + a₂ := by
  simp [physicalCorrection]

lemma physicalCorrection_of_two_le (β : ℕ → ℝ) (a₀ a₂ : ℝ) {j : ℕ} (hj : 2 ≤ j) :
    physicalCorrection β a₀ a₂ j = β j := by
  have h0 : j ≠ 0 := by omega
  have h1 : j ≠ 1 := by omega
  simp [physicalCorrection, h0, h1]

/-- `S(r) = W(r) + a₀ + a₂ r²` whenever the series of `W` converges at `r`. -/
lemma evenSeries_physicalCorrection (β : ℕ → ℝ) (a₀ a₂ r : ℝ)
    (h : Summable (fun j : ℕ => β j * r ^ (2 * j))) :
    evenSeries (physicalCorrection β a₀ a₂) r = evenSeries β r + a₀ + a₂ * r ^ 2 := by
  have hsplit : ∀ j : ℕ, physicalCorrection β a₀ a₂ j * r ^ (2 * j) =
      β j * r ^ (2 * j) + ((if j = 0 then a₀ else 0) * r ^ (2 * j) +
        (if j = 1 then a₂ else 0) * r ^ (2 * j)) := by
    intro j; unfold physicalCorrection; ring
  have h0 : Summable (fun j : ℕ => (if j = 0 then a₀ else 0) * r ^ (2 * j)) :=
    summable_of_ne_finset_zero (s := {0}) fun j hj => by
      have : j ≠ 0 := by simpa using hj
      simp [this]
  have h1 : Summable (fun j : ℕ => (if j = 1 then a₂ else 0) * r ^ (2 * j)) :=
    summable_of_ne_finset_zero (s := {1}) fun j hj => by
      have : j ≠ 1 := by simpa using hj
      simp [this]
  unfold evenSeries
  simp_rw [hsplit]
  rw [h.tsum_add (h0.add h1), h0.tsum_add h1]
  have e0 : ∑' j : ℕ, (if j = 0 then a₀ else 0) * r ^ (2 * j) = a₀ := by
    rw [tsum_eq_single 0] <;> simp_all
  have e1 : ∑' j : ℕ, (if j = 1 then a₂ else 0) * r ^ (2 * j) = a₂ * r ^ 2 := by
    rw [tsum_eq_single 1] <;> simp_all
  rw [e0, e1]
  ring

end NlsGge.Signed
