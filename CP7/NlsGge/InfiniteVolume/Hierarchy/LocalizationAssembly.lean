import NlsGge.InfiniteVolume.Hierarchy.LocalizationSplit
import NlsGge.InfiniteVolume.Hierarchy.LocalizationWeight
import NlsGge.InfiniteVolume.Analysis.GevreyCutoffs

/-!
# HI-14 final assembly, part 1 (hard-chain, round 64): the open inputs as exact named `Prop`s


before the assembly cites them.  Notation as in static's `F_split` (LocalizationSplit.lean):
`χ_L = χ(·/L)`, `w = u(t) − v(t)`, `a = a_S = weightA S`, `f = mulR (a χ_L) w`,
`F_out = i · a · commAvg j (u t) (v t) χ_L w`, `F_in = i · commAvg j (u t) (v t) a (mulR χ_L w)`.

* `FoutHjBound j`: `‖F_out‖²_{H^j} ≤ C_L L^{-1} e^{-L/S}`;
* `FinHjBound j`: `‖F_in‖²_{H^j} ≤ (C_L/S)² ‖f‖²_{H^{3j−1}}`;
with `C_L ≥ 1` subpolynomial, chosen after `J, u, v, χ, ϑ` and before `L, S, t` (HI-14 quantifier order), under HI-14's
hypotheses on `u, v` and the cutoff properties of HI-14's conclusion.
-/

set_option autoImplicit false
noncomputable section
open scoped ContDiff

namespace NlsGge.InfiniteVolume.Hierarchy.LocalizationAssembly

open NlsGge.InfiniteVolume.Hierarchy NlsGge.InfiniteVolume.Hierarchy.CP7HI14Probe

/-- HI-14's hypotheses on the pair `(u, v)` on `J = [a, b]` (verbatim from the approved statement) -/
def HI14Hyp (j : ℕ) (a b : ℝ) (u v : ℝ → ℝ → ℂ) : Prop :=
  (∃ δ : ℝ, 0 < δ ∧
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => u p.1 p.2) (Set.Ioo (a - δ) (b + δ) ×ˢ Set.univ) ∧
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => v p.1 p.2) (Set.Ioo (a - δ) (b + δ) ×ˢ Set.univ) ∧
    ∀ t ∈ Set.Ioo (a - δ) (b + δ), ∀ x : ℝ,
      HasDerivAt (fun s => u s x) (hiGenerator j (u t) x) t ∧
      HasDerivAt (fun s => v s x) (hiGenerator j (v t) x) t) ∧
  (∀ m : ℕ, m ≤ 5 * j - 3 → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ t ∈ Set.Icc a b, ∀ x : ℝ,
    ‖iteratedDeriv m (u t) x‖ ≤ C * (1 + x ^ 2) ^ (ε / 2) ∧
    ‖iteratedDeriv m (v t) x‖ ≤ C * (1 + x ^ 2) ^ (ε / 2))

/-- the cutoff properties of HI-14's conclusion -/
def CutoffProps (χ ϑ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ χ ∧ ContDiff ℝ ∞ ϑ ∧ NlsGge.InfiniteVolume.Analysis.IsGevrey (3 / 2) χ ∧
    (∀ x, χ x ∈ Set.Icc 0 1) ∧ (∀ x, ϑ x ∈ Set.Icc 0 1) ∧
    (∀ x ∈ Set.Icc (-1) 1, χ x = 1) ∧ tsupport χ ⊆ Set.Icc (-2) 2 ∧
    (∀ x ∈ Set.Icc (-3) 3, ϑ x = 1) ∧ tsupport ϑ ⊆ Set.Icc (-4) 4

/-- `F_out = i a_S [L, χ_L] w` -/
def Fout (j : ℕ) (u v : ℝ → ℝ → ℂ) (χ : ℝ → ℝ) (L S t : ℝ) : ℝ → ℂ :=
  fun x => Complex.I * (((weightA S x : ℝ) : ℂ) *
    commAvg j (u t) (v t) (fun y => χ (y / L)) (fun y => u t y - v t y) x)

/-- `F_in = i [L, a_S] (χ_L w)` -/
def Fin (j : ℕ) (u v : ℝ → ℝ → ℂ) (χ : ℝ → ℝ) (L S t : ℝ) : ℝ → ℂ :=
  fun x => Complex.I * commAvg j (u t) (v t) (weightA S) (mulR (fun y => χ (y / L)) (fun y => u t y - v t y)) x

/-- `f = a_S χ_L w` -/
def locF (u v : ℝ → ℝ → ℂ) (χ : ℝ → ℝ) (L S t : ℝ) : ℝ → ℂ :=
  mulR (fun y => weightA S y * χ (y / L)) (fun y => u t y - v t y)

/-- PROPOSED exact form of static's open `Fout_Hj_bound` -/
def FoutHjBound (j : ℕ) : Prop :=
  ∀ (a b : ℝ), a ≤ b → ∀ (u v : ℝ → ℝ → ℂ), HI14Hyp j a b u v → ∀ (χ ϑ : ℝ → ℝ), CutoffProps χ ϑ →
    ∃ CL : ℕ → ℝ, (∀ L, 1 ≤ CL L) ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ L : ℕ, 1 ≤ L → CL L ≤ K * (L : ℝ) ^ ε) ∧
      ∀ L : ℕ, 1 ≤ L → ∀ S : ℝ, 1 ≤ S → S ≤ L → ∀ t ∈ Set.Icc a b,
        lineSobolevNormSq j (Fout j u v χ L S t) ≤ CL L * (L : ℝ)⁻¹ * Real.exp (-((L : ℝ) / S))

/-- PROPOSED exact form of static's open `Fin_Hj_bound` -/
def FinHjBound (j : ℕ) : Prop :=
  ∀ (a b : ℝ), a ≤ b → ∀ (u v : ℝ → ℝ → ℂ), HI14Hyp j a b u v → ∀ (χ ϑ : ℝ → ℝ), CutoffProps χ ϑ →
    ∃ CL : ℕ → ℝ, (∀ L, 1 ≤ CL L) ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ L : ℕ, 1 ≤ L → CL L ≤ K * (L : ℝ) ^ ε) ∧
      ∀ L : ℕ, 1 ≤ L → ∀ S : ℝ, 1 ≤ S → S ≤ L → ∀ t ∈ Set.Icc a b,
        lineSobolevNormSq j (Fin j u v χ L S t) ≤ (CL L / S) ^ 2 * lineSobolevNormSq (3 * j - 1) (locF u v χ L S t)

end NlsGge.InfiniteVolume.Hierarchy.LocalizationAssembly
