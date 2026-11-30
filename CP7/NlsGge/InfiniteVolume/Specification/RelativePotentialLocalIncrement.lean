import NlsGge.InfiniteVolume.Specification.LocalPotentialRawCutoff
import NlsGge.InfiniteVolume.Fields.GaussianLocalization
import NlsGge.Hierarchy.Positive.Definitions
import NlsGge.InfiniteVolume.Specification.KernelDefinitions
import NlsGge.InfiniteVolume.Fields.LocalSpacesFourierHelpers
import NlsGge.InfiniteVolume.Specification.LocalPotential
import NlsGge.InfiniteVolume.Specification.CellToCircleAdapter
import NlsGge.Signed.ReferenceDefinitions

/-!
CP7 SP-04, reuse5, O3 step 3: the second clause of `relative_potential_local_increment`
(statement.lean, sha256 8d03d7b2...), discharged for the statement's binders plus the two
outer witnesses `huSum`, `hUPlusHSum`.  Self-contained: it copies (in order) the reuse4_o3_d
mixed-zero text, the reuse5 step (e) lift text and the reuse5 step (f) summability text,

statement is not edited and the SP-04 root is NOT assembled here.
Author work at risk.
-/
set_option autoImplicit false
open scoped ContDiff Topology
open Filter

namespace NlsGge.Specification.SP04O3

/-- Eventual vanishing at a point forces vanishing of every iterated derivative there. -/
theorem iteratedDeriv_eq_zero_of_eventually_zero {f : ℝ → ℂ} {y : ℝ} (n : ℕ)
    (h : f =ᶠ[𝓝 y] fun _ => (0 : ℂ)) :
    iteratedDeriv n f y = 0 := by
  rw [h.iteratedDeriv_eq n]
  simp

/-- (A1) A function vanishing on an open set has all iterated derivatives zero on it. -/
theorem iteratedDeriv_eq_zero_of_isOpen_zero {f : ℝ → ℂ} {U : Set ℝ} (hU : IsOpen U)
    (hf : ∀ y ∈ U, f y = 0) {y : ℝ} (hy : y ∈ U) (n : ℕ) :
    iteratedDeriv n f y = 0 := by
  apply iteratedDeriv_eq_zero_of_eventually_zero n
  filter_upwards [hU.mem_nhds hy] with z hz
  exact hf z hz

/-- (A2) For smooth `f` vanishing on an open `U`, every iterated derivative of `f`
vanishes on `closure U`. -/
theorem iteratedDeriv_eq_zero_of_closure_zero {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    {U : Set ℝ} (hU : IsOpen U) (hfU : ∀ y ∈ U, f y = 0) (n : ℕ) {y : ℝ}
    (hy : y ∈ closure U) :
    iteratedDeriv n f y = 0 := by
  have hcont : Continuous (iteratedDeriv n f) :=
    hf.continuous_iteratedDeriv n (by simp)
  have hclosed : IsClosed {z : ℝ | iteratedDeriv n f z = 0} :=
    isClosed_eq hcont continuous_const
  have hsub : U ⊆ {z : ℝ | iteratedDeriv n f z = 0} := fun z hz =>
    iteratedDeriv_eq_zero_of_isOpen_zero hU hfU hz n
  exact (closure_minimal hsub hclosed) hy

/-- (B) Pointwise dichotomy for smooth fields with disjoint supports: at every point
either all iterated derivatives of `h` vanish, or all iterated derivatives of `k` do. -/
theorem allDerivs_zero_of_disjoint_support {h k : ℝ → ℂ} (hh : ContDiff ℝ ∞ h)
    (hk : ContDiff ℝ ∞ k) (hdisj : Disjoint (Function.support h) (Function.support k))
    (x : ℝ) :
    (∀ n : ℕ, iteratedDeriv n h x = 0) ∨ (∀ n : ℕ, iteratedDeriv n k x = 0) := by
  by_cases hx : x ∈ closure (Function.support h)
  · right
    intro n
    have hopen : IsOpen (Function.support h) := hh.continuous.isOpen_support
    have hkU : ∀ y ∈ Function.support h, k y = 0 := by
      intro y hy
      by_contra hne
      exact Set.disjoint_left.mp hdisj hy (Function.mem_support.mpr hne)
    exact iteratedDeriv_eq_zero_of_closure_zero hk hopen hkU n hx
  · left
    intro n
    have hnhds : (closure (Function.support h))ᶜ ∈ 𝓝 x :=
      (isClosed_closure.isOpen_compl).mem_nhds hx
    apply iteratedDeriv_eq_zero_of_eventually_zero n
    filter_upwards [hnhds] with z hz
    by_contra hne
    exact hz (subset_closure (Function.mem_support.mpr hne))


/-! ## Step (c): jet locality of the graded densities.

Lemma (c3): if two smooth fields have all iterated derivatives equal at a point x,
then `density j` agrees at x.  Proof: induction on j, with a stronger hypothesis-free
conclusion (all orders r of every graded component agree at x).  No Rolle argument. -/

open NlsGge.Hierarchy.Positive
open scoped ComplexConjugate

/-- `(c0)` conjugation commutes with iterated derivatives. -/
theorem iteratedDeriv_conj_comp (n : ℕ) : ∀ g : ℝ → ℂ,
    iteratedDeriv n (fun y => conj (g y)) = fun y => conj (iteratedDeriv n g y) := by
  induction n with
  | zero => intro g; simp
  | succ n ih =>
    intro g
    have hd : deriv (fun y => conj (g y)) = fun y => conj (deriv g y) := deriv.star'
    rw [iteratedDeriv_succ', iteratedDeriv_succ', hd, ih]

theorem contDiff_conj_comp {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun y => conj (f y)) :=
  Complex.conjCLE.contDiff.comp hf

/-- Finite-order `ContDiffAt` from a global smooth field. -/
theorem cdAt {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (r : ℕ) (x : ℝ) : ContDiffAt ℝ r f x :=
  (hf.of_le (by simp)).contDiffAt

/-- `(c1)` every graded component of a smooth field is smooth. -/
theorem contDiff_gradedComponent (j : ℕ) : ∀ (m : ℕ) (f : ℝ → ℂ), ContDiff ℝ ∞ f →
    ContDiff ℝ ∞ (fun y => gradedComponent j m f y) := by
  induction j with
  | zero =>
    intro m f hf
    by_cases hm : m = 1
    · subst hm
      have e : (fun y => gradedComponent 0 1 f y) = fun y => conj (f y) :=
        funext (gradedComponent_zero_one f)
      rw [e]
      exact contDiff_conj_comp hf
    · have e : (fun y => gradedComponent 0 m f y) = fun _ => (0 : ℂ) :=
        funext (fun y => gradedComponent_zero_of_ne f m hm y)
      rw [e]
      exact contDiff_const
  | succ j ih =>
    intro m f hf
    by_cases hm : m = 0
    · subst hm
      have e : (fun y => gradedComponent (j+1) 0 f y) = fun _ => (0 : ℂ) :=
        funext (fun y => gradedComponent_grade_zero (j+1) f y)
      rw [e]
      exact contDiff_const
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
      have e : (fun y => gradedComponent (j+1) m f y) = fun y =>
          -(Complex.I / (m : ℂ)) * deriv (fun z => gradedComponent j m f z) y
            + Complex.I * conj (f y) * gradedComponent j (m - 1) f y
            - Complex.I * f y * gradedComponent j (m + 1) f y :=
        funext (fun y => gradedComponent_succ j m hm1 f y)
      rw [e]
      have hF := ih m f hf
      have hd : ContDiff ℝ ∞ (deriv (fun z => gradedComponent j m f z)) :=
        (contDiff_infty_iff_deriv.mp hF).2
      have hG := ih (m - 1) f hf
      have hH := ih (m + 1) f hf
      have hc : ContDiff ℝ ∞ (fun y => conj (f y)) := contDiff_conj_comp hf
      exact (((contDiff_const.mul hd).add ((contDiff_const.mul hc).mul hG)).sub
        ((contDiff_const.mul hf).mul hH))

/-- `(c2a)` Leibniz congruence: equal jets of the two factors give equal jets of products. -/
theorem iteratedDeriv_mul_congr (r : ℕ) {x : ℝ} {a b a' b' : ℝ → ℂ}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (ha' : ContDiff ℝ ∞ a')
    (hb' : ContDiff ℝ ∞ b')
    (hA : ∀ n : ℕ, iteratedDeriv n a x = iteratedDeriv n a' x)
    (hB : ∀ n : ℕ, iteratedDeriv n b x = iteratedDeriv n b' x) :
    iteratedDeriv r (fun y => a y * b y) x = iteratedDeriv r (fun y => a' y * b' y) x := by
  rw [iteratedDeriv_fun_mul (cdAt ha r x) (cdAt hb r x),
    iteratedDeriv_fun_mul (cdAt ha' r x) (cdAt hb' r x)]
  exact Finset.sum_congr rfl (fun i _ => by rw [hA i, hB (r - i)])

/-- `(c2b)` additive congruence for the three-term shape `A + B - C`. -/
theorem iteratedDeriv_add_sub_congr (r : ℕ) {x : ℝ} {A B C A' B' C' : ℝ → ℂ}
    (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) (hC : ContDiff ℝ ∞ C)
    (hA' : ContDiff ℝ ∞ A') (hB' : ContDiff ℝ ∞ B') (hC' : ContDiff ℝ ∞ C')
    (eA : ∀ n : ℕ, iteratedDeriv n A x = iteratedDeriv n A' x)
    (eB : ∀ n : ℕ, iteratedDeriv n B x = iteratedDeriv n B' x)
    (eC : ∀ n : ℕ, iteratedDeriv n C x = iteratedDeriv n C' x) :
    iteratedDeriv r (fun y => A y + B y - C y) x =
      iteratedDeriv r (fun y => A' y + B' y - C' y) x := by
  rw [iteratedDeriv_fun_sub ((cdAt hA r x).add (cdAt hB r x)) (cdAt hC r x),
    iteratedDeriv_fun_sub ((cdAt hA' r x).add (cdAt hB' r x)) (cdAt hC' r x),
    iteratedDeriv_fun_add (cdAt hA r x) (cdAt hB r x),
    iteratedDeriv_fun_add (cdAt hA' r x) (cdAt hB' r x), eA r, eB r, eC r]

/-- Jets of `c * conj f` depend only on the jet of `f`. -/
theorem iteratedDeriv_const_conj_congr {f g : ℝ → ℂ} {x : ℝ} (c : ℂ)
    (hjet : ∀ n : ℕ, iteratedDeriv n f x = iteratedDeriv n g x) (n : ℕ) :
    iteratedDeriv n (fun y => c * conj (f y)) x =
      iteratedDeriv n (fun y => c * conj (g y)) x := by
  simp only [iteratedDeriv_const_mul_field, iteratedDeriv_conj_comp, hjet n]

/-- Jets of `c * f` depend only on the jet of `f`. -/
theorem iteratedDeriv_const_mul_congr {f g : ℝ → ℂ} {x : ℝ} (c : ℂ)
    (hjet : ∀ n : ℕ, iteratedDeriv n f x = iteratedDeriv n g x) (n : ℕ) :
    iteratedDeriv n (fun y => c * f y) x = iteratedDeriv n (fun y => c * g y) x := by
  simp only [iteratedDeriv_const_mul_field, hjet n]

/-- `(c2)` JET LOCALITY OF GRADED COMPONENTS.  If `f` and `g` have all iterated
derivatives equal at `x`, then every order-`r` derivative of every graded component
`F_{j,m}` agrees at `x`. -/
theorem iteratedDeriv_gradedComponent_congr (j : ℕ) : ∀ (m r : ℕ) (f g : ℝ → ℂ) (x : ℝ),
    ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
    (∀ n : ℕ, iteratedDeriv n f x = iteratedDeriv n g x) →
    iteratedDeriv r (fun y => gradedComponent j m f y) x =
      iteratedDeriv r (fun y => gradedComponent j m g y) x := by
  induction j with
  | zero =>
    intro m r f g x hf hg hjet
    by_cases hm : m = 1
    · subst hm
      have e1 : (fun y => gradedComponent 0 1 f y) = fun y => conj (f y) :=
        funext (gradedComponent_zero_one f)
      have e2 : (fun y => gradedComponent 0 1 g y) = fun y => conj (g y) :=
        funext (gradedComponent_zero_one g)
      rw [e1, e2, iteratedDeriv_conj_comp r f, iteratedDeriv_conj_comp r g]
      simp only [hjet r]
    · have e1 : (fun y => gradedComponent 0 m f y) = fun _ => (0 : ℂ) :=
        funext (fun y => gradedComponent_zero_of_ne f m hm y)
      have e2 : (fun y => gradedComponent 0 m g y) = fun _ => (0 : ℂ) :=
        funext (fun y => gradedComponent_zero_of_ne g m hm y)
      rw [e1, e2]
  | succ j ih =>
    intro m r f g x hf hg hjet
    by_cases hm : m = 0
    · subst hm
      have e1 : (fun y => gradedComponent (j+1) 0 f y) = fun _ => (0 : ℂ) :=
        funext (fun y => gradedComponent_grade_zero (j+1) f y)
      have e2 : (fun y => gradedComponent (j+1) 0 g y) = fun _ => (0 : ℂ) :=
        funext (fun y => gradedComponent_grade_zero (j+1) g y)
      rw [e1, e2]
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
      have ef : (fun y => gradedComponent (j+1) m f y) = fun y =>
          -(Complex.I / (m : ℂ)) * deriv (fun z => gradedComponent j m f z) y
            + Complex.I * conj (f y) * gradedComponent j (m - 1) f y
            - Complex.I * f y * gradedComponent j (m + 1) f y :=
        funext (fun y => gradedComponent_succ j m hm1 f y)
      have eg : (fun y => gradedComponent (j+1) m g y) = fun y =>
          -(Complex.I / (m : ℂ)) * deriv (fun z => gradedComponent j m g z) y
            + Complex.I * conj (g y) * gradedComponent j (m - 1) g y
            - Complex.I * g y * gradedComponent j (m + 1) g y :=
        funext (fun y => gradedComponent_succ j m hm1 g y)
      rw [ef, eg]
      have hdF : ContDiff ℝ ∞ (deriv (fun z => gradedComponent j m f z)) :=
        (contDiff_infty_iff_deriv.mp (contDiff_gradedComponent j m f hf)).2
      have hdG : ContDiff ℝ ∞ (deriv (fun z => gradedComponent j m g z)) :=
        (contDiff_infty_iff_deriv.mp (contDiff_gradedComponent j m g hg)).2
      have hGf := contDiff_gradedComponent j (m - 1) f hf
      have hGg := contDiff_gradedComponent j (m - 1) g hg
      have hHf := contDiff_gradedComponent j (m + 1) f hf
      have hHg := contDiff_gradedComponent j (m + 1) g hg
      have hcf : ContDiff ℝ ∞ (fun y => Complex.I * conj (f y)) :=
        contDiff_const.mul (contDiff_conj_comp hf)
      have hcg : ContDiff ℝ ∞ (fun y => Complex.I * conj (g y)) :=
        contDiff_const.mul (contDiff_conj_comp hg)
      have hIf : ContDiff ℝ ∞ (fun y => Complex.I * f y) := contDiff_const.mul hf
      have hIg : ContDiff ℝ ∞ (fun y => Complex.I * g y) := contDiff_const.mul hg
      have eA : ∀ n : ℕ,
          iteratedDeriv n (fun y => -(Complex.I / (m : ℂ)) * deriv (fun z => gradedComponent j m f z) y) x =
          iteratedDeriv n (fun y => -(Complex.I / (m : ℂ)) * deriv (fun z => gradedComponent j m g z) y) x := by
        intro n
        rw [iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
          ← iteratedDeriv_succ', ← iteratedDeriv_succ', ih m (n + 1) f g x hf hg hjet]
      have eB : ∀ n : ℕ,
          iteratedDeriv n (fun y => Complex.I * conj (f y) * gradedComponent j (m - 1) f y) x =
          iteratedDeriv n (fun y => Complex.I * conj (g y) * gradedComponent j (m - 1) g y) x :=
        fun n => iteratedDeriv_mul_congr n hcf hGf hcg hGg
          (iteratedDeriv_const_conj_congr Complex.I hjet) (fun k => ih (m - 1) k f g x hf hg hjet)
      have eC : ∀ n : ℕ,
          iteratedDeriv n (fun y => Complex.I * f y * gradedComponent j (m + 1) f y) x =
          iteratedDeriv n (fun y => Complex.I * g y * gradedComponent j (m + 1) g y) x :=
        fun n => iteratedDeriv_mul_congr n hIf hHf hIg hHg
          (iteratedDeriv_const_mul_congr Complex.I hjet) (fun k => ih (m + 1) k f g x hf hg hjet)
      have hc1f : ContDiff ℝ ∞ (fun y => -(Complex.I / (m : ℂ)) * deriv (fun z => gradedComponent j m f z) y) :=
        contDiff_const.mul hdF
      have hc1g : ContDiff ℝ ∞ (fun y => -(Complex.I / (m : ℂ)) * deriv (fun z => gradedComponent j m g z) y) :=
        contDiff_const.mul hdG
      exact iteratedDeriv_add_sub_congr r hc1f (hcf.mul hGf) (hIf.mul hHf)
        hc1g (hcg.mul hGg) (hIg.mul hHg) eA eB eC
  
/-- `(c3)` LOCALITY OF THE POSITIVE DENSITY: `density j` at `x` depends only on the
jet of the field at `x`. -/
theorem density_congr_of_jet {j : ℕ} {f g : ℝ → ℂ} {x : ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (hjet : ∀ n : ℕ, iteratedDeriv n f x = iteratedDeriv n g x) :
    density j f x = density j g x := by
  unfold density
  apply Finset.sum_congr rfl
  intro m _
  have h0 := iteratedDeriv_gradedComponent_congr j m 0 f g x hf hg hjet
  simp only [iteratedDeriv_zero] at h0
  rw [h0]

/-- `(c3')` locality of the squared `j`-th derivative (direct from the jet). -/
theorem sq_iteratedDeriv_congr_of_jet {j : ℕ} {f g : ℝ → ℂ} {x : ℝ}
    (hjet : ∀ n : ℕ, iteratedDeriv n f x = iteratedDeriv n g x) :
    ‖iteratedDeriv j f x‖ ^ 2 = ‖iteratedDeriv j g x‖ ^ 2 := by
  rw [hjet j]


/-! ## Step (d): pointwise and integrated/summed mixed increment.

Fields: `A = u`, `B = u + H`, `C = u + K`, `D = u + H + K`, with `Disjoint (support H) (support K)`.
Pointwise: the mixed combination `D - B - C + A` of every density / squared-derivative
integrand vanishes (case split (b) and jet locality (c)).  Integrated and summed: because
each relevant integrand is continuous on the interval, integrals split, and each summand
of the nonlinear series is a multiple of the integral of the same integrand. -/

open NlsGge.Signed

theorem continuous_density {j : ℕ} {F : ℝ → ℂ} (hF : ContDiff ℝ ∞ F) :
    Continuous (fun x => density j F x) := by
  unfold density
  exact continuous_finsetSum _ (fun m _ => ((contDiff_gradedComponent j m F hF).continuous.norm).pow 2)

theorem continuous_sq_iteratedDeriv {j : ℕ} {F : ℝ → ℂ} (hF : ContDiff ℝ ∞ F) :
    Continuous (fun x => ‖iteratedDeriv j F x‖ ^ 2) :=
  ((hF.continuous_iteratedDeriv j (by simp)).norm).pow 2

theorem continuous_energy {j : ℕ} {F : ℝ → ℂ} (hF : ContDiff ℝ ∞ F) :
    Continuous (fun x => density j F x - ‖iteratedDeriv j F x‖ ^ 2) :=
  (continuous_density hF).sub (continuous_sq_iteratedDeriv hF)

/-- Splitting the periodic charge integrand: the `j`-th term is `s j` times the integral
of the energy integrand (the density minus the squared derivative). -/
theorem relativeNonlinearTerm_eq_integral (s : ℕ → ℝ) (T : ℝ) (j : ℕ) {F : ℝ → ℂ}
    (hF : ContDiff ℝ ∞ F) :
    relativeNonlinearTerm s T F j =
      s j * ∫ x in (0 : ℝ)..T, (density j F x - ‖iteratedDeriv j F x‖ ^ 2) := by
  unfold relativeNonlinearTerm periodCharge
  rw [intervalIntegral.integral_sub ((continuous_density hF).intervalIntegrable _ _)
    ((continuous_sq_iteratedDeriv hF).intervalIntegrable _ _)]


/-- Jets of a sum at a point, for smooth summands. -/
theorem iteratedDeriv_add_jets {A B : ℝ → ℂ} {x : ℝ} (hA : ContDiff ℝ ∞ A)
    (hB : ContDiff ℝ ∞ B) (n : ℕ) :
    iteratedDeriv n (fun y => A y + B y) x = iteratedDeriv n A x + iteratedDeriv n B x :=
  iteratedDeriv_fun_add (cdAt hA n x) (cdAt hB n x)

/-- Adding a summand whose jet vanishes at `x` does not change the jet at `x`. -/
theorem jets_of_zero_jet {A H : ℝ → ℂ} {x : ℝ} (hA : ContDiff ℝ ∞ A) (hH : ContDiff ℝ ∞ H)
    (hH0 : ∀ n : ℕ, iteratedDeriv n H x = 0) (n : ℕ) :
    iteratedDeriv n (fun y => A y + H y) x = iteratedDeriv n A x := by
  rw [iteratedDeriv_add_jets hA hH, hH0 n, add_zero]

/-- Energy-level locality at a point (density and squared `j`-th derivative). -/
theorem energy_congr_of_jet {j : ℕ} {F G : ℝ → ℂ} {x : ℝ} (hF : ContDiff ℝ ∞ F)
    (hG : ContDiff ℝ ∞ G) (hjet : ∀ n : ℕ, iteratedDeriv n F x = iteratedDeriv n G x) :
    density j F x - ‖iteratedDeriv j F x‖ ^ 2 = density j G x - ‖iteratedDeriv j G x‖ ^ 2 := by
  rw [density_congr_of_jet (j := j) (x := x) hF hG hjet, sq_iteratedDeriv_congr_of_jet (j := j) hjet]

/-- POINTWISE MIXED ZERO, density level. -/
theorem density_mixed_zero_pointwise {j : ℕ} {u H K : ℝ → ℂ} (hu : ContDiff ℝ ∞ u)
    (hH : ContDiff ℝ ∞ H) (hK : ContDiff ℝ ∞ K)
    (hdisj : Disjoint (Function.support H) (Function.support K)) (x : ℝ) :
    density j (fun y => u y + H y + K y) x - density j (fun y => u y + H y) x
      - density j (fun y => u y + K y) x + density j u x = 0 := by
  have huH : ContDiff ℝ ∞ (fun y => u y + H y) := hu.add hH
  have huK : ContDiff ℝ ∞ (fun y => u y + K y) := hu.add hK
  have hD : ContDiff ℝ ∞ (fun y => u y + H y + K y) := huH.add hK
  rcases allDerivs_zero_of_disjoint_support hH hK hdisj x with hH0 | hK0
  · have eBA := density_congr_of_jet (j := j) (x := x) huH hu (fun n => jets_of_zero_jet hu hH hH0 n)
    have eDC := density_congr_of_jet (j := j) (x := x) hD huK (fun n => by
      rw [iteratedDeriv_add_jets (x := x) huH hK, jets_of_zero_jet hu hH hH0 n, iteratedDeriv_add_jets (x := x) hu hK])
    linarith
  · have eCA := density_congr_of_jet (j := j) (x := x) huK hu (fun n => jets_of_zero_jet hu hK hK0 n)
    have eDB := density_congr_of_jet (j := j) (x := x) hD huH (fun n => jets_of_zero_jet huH hK hK0 n)
    linarith

/-- POINTWISE MIXED ZERO, energy level (density minus squared `j`-th derivative). -/
theorem energy_mixed_zero_pointwise {j : ℕ} {u H K : ℝ → ℂ} (hu : ContDiff ℝ ∞ u)
    (hH : ContDiff ℝ ∞ H) (hK : ContDiff ℝ ∞ K)
    (hdisj : Disjoint (Function.support H) (Function.support K)) (x : ℝ) :
    (density j (fun y => u y + H y + K y) x - ‖iteratedDeriv j (fun y => u y + H y + K y) x‖ ^ 2)
      - (density j (fun y => u y + H y) x - ‖iteratedDeriv j (fun y => u y + H y) x‖ ^ 2)
      - (density j (fun y => u y + K y) x - ‖iteratedDeriv j (fun y => u y + K y) x‖ ^ 2)
      + (density j u x - ‖iteratedDeriv j u x‖ ^ 2) = 0 := by
  have huH : ContDiff ℝ ∞ (fun y => u y + H y) := hu.add hH
  have huK : ContDiff ℝ ∞ (fun y => u y + K y) := hu.add hK
  have hD : ContDiff ℝ ∞ (fun y => u y + H y + K y) := huH.add hK
  rcases allDerivs_zero_of_disjoint_support hH hK hdisj x with hH0 | hK0
  · have eBA := energy_congr_of_jet (j := j) (x := x) huH hu (fun n => jets_of_zero_jet hu hH hH0 n)
    have eDC := energy_congr_of_jet (j := j) (x := x) hD huK (fun n => by
      rw [iteratedDeriv_add_jets (x := x) huH hK, jets_of_zero_jet hu hH hH0 n, iteratedDeriv_add_jets (x := x) hu hK])
    linarith
  · have eCA := energy_congr_of_jet (j := j) (x := x) huK hu (fun n => jets_of_zero_jet hu hK hK0 n)
    have eDB := energy_congr_of_jet (j := j) (x := x) hD huH (fun n => jets_of_zero_jet huH hK hK0 n)
    linarith

/-- Integrated form: four continuous integrands with pointwise-vanishing mixed combination
have vanishing mixed integral. -/
theorem intervalIntegral_mixed_zero {T : ℝ} {eA eB eC eD : ℝ → ℝ} (hA : Continuous eA)
    (hB : Continuous eB) (hC : Continuous eC) (hD : Continuous eD)
    (hpt : ∀ x, eD x - eB x - eC x + eA x = 0) :
    (∫ x in (0 : ℝ)..T, eD x) - (∫ x in (0 : ℝ)..T, eB x)
      - (∫ x in (0 : ℝ)..T, eC x) + (∫ x in (0 : ℝ)..T, eA x) = 0 := by
  have hk : ∀ x, eD x - eC x = eB x - eA x := fun x => by linarith [hpt x]
  have i1 : ∫ x in (0 : ℝ)..T, (eD x - eC x) = (∫ x in (0 : ℝ)..T, eD x) - ∫ x in (0 : ℝ)..T, eC x :=
    intervalIntegral.integral_sub (hD.intervalIntegrable (0 : ℝ) T : IntervalIntegrable eD MeasureTheory.volume 0 T)
      (hC.intervalIntegrable (0 : ℝ) T : IntervalIntegrable eC MeasureTheory.volume 0 T)
  have i2 : ∫ x in (0 : ℝ)..T, (eB x - eA x) = (∫ x in (0 : ℝ)..T, eB x) - ∫ x in (0 : ℝ)..T, eA x :=
    intervalIntegral.integral_sub (hB.intervalIntegrable (0 : ℝ) T : IntervalIntegrable eB MeasureTheory.volume 0 T)
      (hA.intervalIntegrable (0 : ℝ) T : IntervalIntegrable eA MeasureTheory.volume 0 T)
  have i3 : ∫ x in (0 : ℝ)..T, (eD x - eC x) = ∫ x in (0 : ℝ)..T, (eB x - eA x) :=
    intervalIntegral.integral_congr (fun x _ => hk x)
  linarith

/-- Periodic-charge mixed zero (the compensation charges `Q_0`, `Q_2` use this). -/
theorem periodCharge_mixed_zero (j : ℕ) (T : ℝ) {u H K : ℝ → ℂ} (hu : ContDiff ℝ ∞ u)
    (hH : ContDiff ℝ ∞ H) (hK : ContDiff ℝ ∞ K)
    (hdisj : Disjoint (Function.support H) (Function.support K)) :
    periodCharge j T (fun y => u y + H y + K y) - periodCharge j T (fun y => u y + H y)
      - periodCharge j T (fun y => u y + K y) + periodCharge j T u = 0 := by
  have huH : ContDiff ℝ ∞ (fun y => u y + H y) := hu.add hH
  have huK : ContDiff ℝ ∞ (fun y => u y + K y) := hu.add hK
  have hD : ContDiff ℝ ∞ (fun y => u y + H y + K y) := huH.add hK
  unfold periodCharge
  exact intervalIntegral_mixed_zero (T := T)
    (eA := fun x => density j u x) (eB := fun x => density j (fun y => u y + H y) x)
    (eC := fun x => density j (fun y => u y + K y) x)
    (eD := fun x => density j (fun y => u y + H y + K y) x)
    (continuous_density hu) (continuous_density huH) (continuous_density huK)
    (continuous_density hD) (fun x => density_mixed_zero_pointwise (j := j) hu hH hK hdisj x)

/-- O3 CORE, term level: the mixed combination of the `j`-th nonlinear terms vanishes. -/
theorem relativeNonlinearTerm_mixed_zero (s : ℕ → ℝ) (T : ℝ) (j : ℕ) {u H K : ℝ → ℂ}
    (hu : ContDiff ℝ ∞ u) (hH : ContDiff ℝ ∞ H) (hK : ContDiff ℝ ∞ K)
    (hdisj : Disjoint (Function.support H) (Function.support K)) :
    relativeNonlinearTerm s T (fun y => u y + H y + K y) j
      - relativeNonlinearTerm s T (fun y => u y + H y) j
      - relativeNonlinearTerm s T (fun y => u y + K y) j
      + relativeNonlinearTerm s T u j = 0 := by
  have huH : ContDiff ℝ ∞ (fun y => u y + H y) := hu.add hH
  have huK : ContDiff ℝ ∞ (fun y => u y + K y) := hu.add hK
  have hD : ContDiff ℝ ∞ (fun y => u y + H y + K y) := huH.add hK
  rw [relativeNonlinearTerm_eq_integral s T j hD, relativeNonlinearTerm_eq_integral s T j huH,
    relativeNonlinearTerm_eq_integral s T j huK, relativeNonlinearTerm_eq_integral s T j hu]
  have hz := intervalIntegral_mixed_zero (T := T)
    (eA := fun x => density j u x - ‖iteratedDeriv j u x‖ ^ 2)
    (eB := fun x => density j (fun y => u y + H y) x - ‖iteratedDeriv j (fun y => u y + H y) x‖ ^ 2)
    (eC := fun x => density j (fun y => u y + K y) x - ‖iteratedDeriv j (fun y => u y + K y) x‖ ^ 2)
    (eD := fun x => density j (fun y => u y + H y + K y) x
      - ‖iteratedDeriv j (fun y => u y + H y + K y) x‖ ^ 2)
    (continuous_energy hu) (continuous_energy huH) (continuous_energy huK)
    (continuous_energy hD)
    (fun x => energy_mixed_zero_pointwise (j := j) hu hH hK hdisj x)
  linear_combination (s j) * hz

/-- O3 CORE, scalar level: the mixed combination of the relative scalars vanishes, for any
summability witnesses (the scalar does not depend on the witness). -/
theorem relativeScalarOnDomain_mixed_zero (β : ℕ → ℝ) (a₀ a₂ T : ℝ) {u H K : ℝ → ℂ}
    (hu : ContDiff ℝ ∞ u) (hH : ContDiff ℝ ∞ H) (hK : ContDiff ℝ ∞ K)
    (hdisj : Disjoint (Function.support H) (Function.support K))
    (huSum : HasRelativeScalar (physicalCorrection β a₀ a₂) T u)
    (hHSum : HasRelativeScalar (physicalCorrection β a₀ a₂) T (fun y => u y + H y))
    (hKSum : HasRelativeScalar (physicalCorrection β a₀ a₂) T (fun y => u y + K y))
    (hHKSum : HasRelativeScalar (physicalCorrection β a₀ a₂) T (fun y => u y + H y + K y)) :
    relativeScalarOnDomain β a₀ a₂ T (fun y => u y + H y + K y) hHKSum
      - relativeScalarOnDomain β a₀ a₂ T (fun y => u y + H y) hHSum
      - relativeScalarOnDomain β a₀ a₂ T (fun y => u y + K y) hKSum
      + relativeScalarOnDomain β a₀ a₂ T u huSum = 0 := by
  unfold relativeScalarOnDomain
  have hsum4 : ∑' j, (relativeNonlinearTerm (physicalCorrection β a₀ a₂) T (fun y => u y + H y + K y) j
      - relativeNonlinearTerm (physicalCorrection β a₀ a₂) T (fun y => u y + H y) j
      - relativeNonlinearTerm (physicalCorrection β a₀ a₂) T (fun y => u y + K y) j
      + relativeNonlinearTerm (physicalCorrection β a₀ a₂) T u j) =
      (∑' j, relativeNonlinearTerm (physicalCorrection β a₀ a₂) T (fun y => u y + H y + K y) j)
      - (∑' j, relativeNonlinearTerm (physicalCorrection β a₀ a₂) T (fun y => u y + H y) j)
      - (∑' j, relativeNonlinearTerm (physicalCorrection β a₀ a₂) T (fun y => u y + K y) j)
      + (∑' j, relativeNonlinearTerm (physicalCorrection β a₀ a₂) T u j) := by
    rw [Summable.tsum_add (Summable.sub (Summable.sub hHKSum hHSum) hKSum) huSum,
      Summable.tsum_sub (Summable.sub hHKSum hHSum) hKSum, Summable.tsum_sub hHKSum hHSum]
  have hzero : ∑' j, (relativeNonlinearTerm (physicalCorrection β a₀ a₂) T (fun y => u y + H y + K y) j
      - relativeNonlinearTerm (physicalCorrection β a₀ a₂) T (fun y => u y + H y) j
      - relativeNonlinearTerm (physicalCorrection β a₀ a₂) T (fun y => u y + K y) j
      + relativeNonlinearTerm (physicalCorrection β a₀ a₂) T u j) = 0 := by
    simp only [fun j => relativeNonlinearTerm_mixed_zero (physicalCorrection β a₀ a₂) T j hu hH hK hdisj,
      tsum_zero]
  have hT : (∑' j, relativeNonlinearTerm (physicalCorrection β a₀ a₂) T (fun y => u y + H y + K y) j)
      - (∑' j, relativeNonlinearTerm (physicalCorrection β a₀ a₂) T (fun y => u y + H y) j)
      - (∑' j, relativeNonlinearTerm (physicalCorrection β a₀ a₂) T (fun y => u y + K y) j)
      + (∑' j, relativeNonlinearTerm (physicalCorrection β a₀ a₂) T u j) = 0 := by
    rw [← hsum4, hzero]
  linear_combination hT - a₀ * periodCharge_mixed_zero 0 T hu hH hK hdisj
    - a₂ * periodCharge_mixed_zero 1 T hu hH hK hdisj

/-- Lift disjointness: the periodic lifts of two cell fields with disjoint supports have
disjoint supports (both evaluate at the same representative `toIocMod`). -/
theorem cellPeriodicLift_apply_toIocMod (T a : ℝ) (hT : 0 < T) (f : ℝ → ℂ) (x : ℝ) :
    NlsGge.InfiniteVolume.cellPeriodicLift T a hT f x = f (toIocMod hT a x) := by
  letI : Fact (0 < T) := ⟨hT⟩
  show AddCircle.liftIoc T a f (x : AddCircle T) = f (toIocMod hT a x)
  have hcoe : (x : AddCircle T) = ((toIocMod hT a x : ℝ) : AddCircle T) := by
    apply QuotientAddGroup.eq.mpr
    rw [AddSubgroup.mem_zmultiples_iff]
    exact ⟨-toIocDiv hT a x, by rw [neg_zsmul]; linarith [toIocMod_add_toIocDiv_zsmul hT a x]⟩
  rw [hcoe]
  exact AddCircle.liftIoc_coe_apply (toIocMod_mem_Ioc hT a x)

theorem cellPeriodicLift_support_disjoint (T a : ℝ) (hT : 0 < T) {h k : ℝ → ℂ}
    (hdisj : Disjoint (Function.support h) (Function.support k)) :
    Disjoint (Function.support (NlsGge.InfiniteVolume.cellPeriodicLift T a hT h))
      (Function.support (NlsGge.InfiniteVolume.cellPeriodicLift T a hT k)) := by
  rw [Set.disjoint_left]
  intro x hxh hxk
  rw [Function.mem_support, cellPeriodicLift_apply_toIocMod] at hxh hxk
  exact Set.disjoint_left.mp hdisj (Function.mem_support.mpr hxh) (Function.mem_support.mpr hxk)

end NlsGge.Specification.SP04O3

set_option autoImplicit false
open scoped ContDiff Topology
open Filter

namespace NlsGge.Specification.SP04O3E

open NlsGge.InfiniteVolume

/-- The cell lift agrees with the cell representative on the closed-open cell `Ioc`. -/
theorem cellPeriodicLift_eq_of_mem_Ioc (T a : ℝ) (hT : 0 < T) (f : ℝ → ℂ)
    {y : ℝ} (hy : y ∈ Set.Ioc a (a + T)) :
    cellPeriodicLift T a hT f y = f y := by
  letI : Fact (0 < T) := ⟨hT⟩
  exact AddCircle.liftIoc_coe_apply hy

/-- Near the left endpoint `a` the lift vanishes. -/
theorem lift_zero_near_start (T a : ℝ) (hT : 0 < T) (h : ℝ → ℂ)
    (hsupp : tsupport h ⊆ Set.Ioo a (a + T)) :
    ∃ δ > 0, ∀ y : ℝ, dist y a < δ → cellPeriodicLift T a hT h y = 0 := by
  have hs0 : a ∉ tsupport h := fun hm => lt_irrefl a (hsupp hm).1
  have hsT : a + T ∉ tsupport h := fun hm => lt_irrefl (a + T) (hsupp hm).2
  obtain ⟨ε₁, hε₁, h₁⟩ := Metric.eventually_nhds_iff.mp (notMem_tsupport_iff_eventuallyEq.mp hs0)
  obtain ⟨ε₂, hε₂, h₂⟩ := Metric.eventually_nhds_iff.mp (notMem_tsupport_iff_eventuallyEq.mp hsT)
  refine ⟨min (min ε₁ ε₂) T, lt_min (lt_min hε₁ hε₂) hT, fun y hy => ?_⟩
  have hyε₁ : dist y a < ε₁ := lt_of_lt_of_le hy ((min_le_left _ _).trans (min_le_left _ _))
  have hyε₂ : dist y a < ε₂ := lt_of_lt_of_le hy ((min_le_left _ _).trans (min_le_right _ _))
  have hyT : dist y a < T := lt_of_lt_of_le hy (min_le_right _ _)
  have hyT' : |y - a| < T := by rw [← Real.dist_eq]; exact hyT
  have hy'' := abs_lt.mp hyT'
  by_cases hya : a < y
  · have hmem : y ∈ Set.Ioc a (a + T) := ⟨hya, by linarith [hy''.2]⟩
    rw [cellPeriodicLift_eq_of_mem_Ioc T a hT h hmem]
    exact h₁ hyε₁
  · push Not at hya
    have hmem : y + T ∈ Set.Ioc a (a + T) := ⟨by linarith [hy''.1], by linarith⟩
    have hdist : dist (y + T) (a + T) < ε₂ := by
      rw [dist_add_right]
      exact hyε₂
    rw [← cellPeriodicLift_periodic T a hT h y]
    rw [cellPeriodicLift_eq_of_mem_Ioc T a hT h hmem]
    exact h₂ hdist

/-- Near every lattice point `a + n T` the lift vanishes. -/
theorem lift_zero_near_lattice (T a : ℝ) (hT : 0 < T) (h : ℝ → ℂ)
    (hsupp : tsupport h ⊆ Set.Ioo a (a + T)) (n : ℤ) :
    ∃ δ > 0, ∀ x : ℝ, dist x (a + n * T) < δ → cellPeriodicLift T a hT h x = 0 := by
  obtain ⟨δ, hδ, hz⟩ := lift_zero_near_start T a hT h hsupp
  refine ⟨δ, hδ, fun x hx => ?_⟩
  have hper : cellPeriodicLift T a hT h (x - n * T) = cellPeriodicLift T a hT h x :=
    (cellPeriodicLift_periodic T a hT h).sub_int_mul_eq n
  rw [← hper]
  apply hz
  rw [Real.dist_eq] at hx
  rw [Real.dist_eq, show x - (n : ℝ) * T - a = x - (a + (n : ℝ) * T) by ring]
  exact hx

/-- A non-lattice point lies in an open cell `(a + n T, a + (n+1) T)`. -/
theorem exists_cell_of_not_lattice (T a x0 : ℝ) (hT : 0 < T)
    (hlat : ∀ n : ℤ, x0 ≠ a + n * T) :
    ∃ n : ℤ, a + n * T < x0 ∧ x0 < a + (n + 1) * T := by
  refine ⟨⌊(x0 - a) / T⌋, ?_, ?_⟩
  · have h1 := Int.floor_le ((x0 - a) / T)
    have hne : ((⌊(x0 - a) / T⌋ : ℤ) : ℝ) ≠ (x0 - a) / T := by
      intro heq
      apply hlat ⌊(x0 - a) / T⌋
      rw [eq_div_iff hT.ne'] at heq
      linarith
    have hlt := lt_of_le_of_ne h1 hne
    rw [lt_div_iff₀ hT] at hlt
    linarith
  · have h2 := Int.lt_floor_add_one ((x0 - a) / T)
    rw [div_lt_iff₀ hT] at h2
    linarith [show (((⌊(x0 - a) / T⌋ : ℤ) : ℝ) + 1) * T
        = ((⌊(x0 - a) / T⌋ : ℤ) : ℝ) * T + T by ring]

/-- Smoothness of the periodic cell lift of a smooth field supported in the open cell. -/
theorem contDiff_cellPeriodicLift (T a : ℝ) (hT : 0 < T) (h : ℝ → ℂ)
    (hh : ContDiff ℝ ∞ h) (hsupp : tsupport h ⊆ Set.Ioo a (a + T)) :
    ContDiff ℝ ∞ (cellPeriodicLift T a hT h) := by
  rw [contDiff_iff_contDiffAt]
  intro x0
  by_cases hlat : ∃ n : ℤ, x0 = a + n * T
  · obtain ⟨n, rfl⟩ := hlat
    obtain ⟨δ, hδ, hz⟩ := lift_zero_near_lattice T a hT h hsupp n
    refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    exact Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun y hy => hz y hy⟩
  · push Not at hlat
    obtain ⟨n, hn1, hn2⟩ := exists_cell_of_not_lattice T a x0 hT hlat
    have hlin : ContDiff ℝ ∞ (fun x : ℝ => x - (n : ℝ) * T) := contDiff_id.sub contDiff_const
    have hsm : ContDiff ℝ ∞ (fun x : ℝ => h (x - (n : ℝ) * T)) := hh.comp hlin
    refine hsm.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hn1 hn2] with x hx
    have hper : cellPeriodicLift T a hT h (x - n * T) = cellPeriodicLift T a hT h x :=
      (cellPeriodicLift_periodic T a hT h).sub_int_mul_eq n
    have hmem : x - (n : ℝ) * T ∈ Set.Ioo a (a + T) :=
      ⟨by linarith [hx.1], by linarith [hx.2, show ((n : ℝ) + 1) * T = (n : ℝ) * T + T by ring]⟩
    rw [← hper, cellPeriodicLift_eq_of_mem_Ioo T a hT h hmem]

end NlsGge.Specification.SP04O3E

set_option autoImplicit false
noncomputable section
open MeasureTheory

namespace NlsGge.Specification.SP04Draft

open NlsGge.InfiniteVolume

theorem periodicFourierCoeff_add_of_continuous (T : ℝ) (u v : ℝ → ℂ) (hu : Continuous u) (hv : Continuous v)
    (n : ℤ) :
    periodicFourierCoeff T (fun x => u x + v x) n = periodicFourierCoeff T u n + periodicFourierCoeff T v n := by
  unfold periodicFourierCoeff
  rw [← mul_add, ← intervalIntegral.integral_add]
  · congr 1
    apply intervalIntegral.integral_congr
    intro x _
    simp only [add_mul]
  · exact (hu.mul (by fun_prop)).intervalIntegrable _ _
  · exact (hv.mul (by fun_prop)).intervalIntegrable _ _

theorem uPlusH_weightedCircle_realization (w : PositiveWeight) (T a : ℝ) (hT : 0 < T)
    (u h : ℝ → ℂ) (hu : Continuous u) (hh : Continuous h)
    (hhs : Function.support h ⊆ Set.Ioo a (a + T))
    (cu ch : NlsGge.InfiniteVolume.WeightedCircle w T)
    (hcu : ∀ n : ℤ, (cu : ℤ → ℂ) n = periodicFourierCoeff T u n)
    (hch : ∀ n : ℤ, (ch : ℤ → ℂ) n = cellFourierCoeff T h n) :
    ∃ c : NlsGge.InfiniteVolume.WeightedCircle w T, ∀ n : ℤ,
      (c : ℤ → ℂ) n = periodicFourierCoeff T (fun x => u x + cellPeriodicLift T a hT h x) n := by
  have hend : h a = h (a + T) := by
    have h1 : h a = 0 := by
      by_contra hne
      have := hhs (show a ∈ Function.support h from hne)
      exact lt_irrefl a this.1
    have h2 : h (a + T) = 0 := by
      by_contra hne
      have := hhs (show a + T ∈ Function.support h from hne)
      exact lt_irrefl (a + T) this.2
    rw [h1, h2]
  have hcont : Continuous (cellPeriodicLift T a hT h) :=
    cellPeriodicLift_continuous T a hT h hend hh.continuousOn
  refine ⟨cu + ch, fun n => ?_⟩
  have hadd : ((cu + ch : NlsGge.InfiniteVolume.WeightedCircle w T) : ℤ → ℂ) n =
      (cu : ℤ → ℂ) n + (ch : ℤ → ℂ) n := rfl
  rw [hadd, hcu, hch]
  rw [periodicFourierCoeff_add_of_continuous T u (cellPeriodicLift T a hT h) hu hcont n]
  rw [periodicFourierCoeff_cellPeriodicLift T a hT h hhs n]

end NlsGge.Specification.SP04Draft
end

set_option autoImplicit false

open scoped ContDiff Topology
open Filter

namespace NlsGge.Specification.SP04O3F

open NlsGge.InfiniteVolume
open NlsGge.Specification NlsGge.Signed NlsGge.Hierarchy.Positive

/-- Adding two periodic functions gives a periodic function. -/
theorem periodic_add_of {L : ℝ} {u v : ℝ → ℂ} (hu : Function.Periodic u L)
    (hv : Function.Periodic v L) : Function.Periodic (fun x => u x + v x) L :=
  fun x => by simp only [hu x, hv x]

/-- `u + cellPeriodicLift f` is periodic when `u` is periodic. -/
theorem periodic_add_lift (L a : ℝ) (hL : 0 < L) {u : ℝ → ℂ}
    (hu : Function.Periodic u L) (f : ℝ → ℂ) :
    Function.Periodic (fun x => u x + cellPeriodicLift L a hL f x) L :=
  periodic_add_of hu (cellPeriodicLift_periodic L a hL f)

/-- Smoothness of `u + cellPeriodicLift k`, from the step (e) lift lemma. -/
theorem contDiff_add_lift {L a : ℝ} (hL : 0 < L) {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u)
    {k : ℝ → ℂ} (hk : ContDiff ℝ ∞ k) (hkcell : tsupport k ⊆ Set.Ioo a (a + L)) :
    ContDiff ℝ ∞ (fun x => u x + cellPeriodicLift L a hL k x) :=
  hu.add (NlsGge.Specification.SP04O3E.contDiff_cellPeriodicLift L a hL k hk hkcell)

/-- Summability of the literal relative series for `u + K`, with `K` a cell-supported change.
Weighted-circle witness from the realization lemma, then the scalar route. -/
theorem uPlusK_hasRelativeScalar {p b : ℝ} (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ)
    (a₀ a₂ : ℝ)
    (hS : IsConvexReference p b (physicalCorrection β a₀ a₂))
    (s : ℝ) (hs₁ : 1 / 2 < s) (hs₂ : s < 1 - 1 / p)
    (L a : ℝ) (hL : 0 < L)
    (u : ℝ → ℂ) (hu : ContDiff ℝ ∞ u) (huper : Function.Periodic u L)
    (cu : WeightedCircle (convexSobolevWeight (lt_trans (by norm_num) hp) hS s) L)
    (hcu : ∀ n : ℤ, (cu : ℤ → ℂ) n = periodicFourierCoeff L u n)
    (k : ℝ → ℂ) (hk : ContDiff ℝ ∞ k) (hkcell : tsupport k ⊆ Set.Ioo a (a + L))
    (ck : WeightedCircle (convexSobolevWeight (lt_trans (by norm_num) hp) hS s) L)
    (hck : ∀ n : ℤ, (ck : ℤ → ℂ) n = cellFourierCoeff L k n) :
    HasRelativeScalar (physicalCorrection β a₀ a₂) L
      (fun x => u x + cellPeriodicLift L a hL k x) := by
  obtain ⟨c, hc⟩ := NlsGge.Specification.SP04Draft.uPlusH_weightedCircle_realization
    (convexSobolevWeight (lt_trans (by norm_num) hp) hS s) L a hL u k hu.continuous
    hk.continuous ((subset_tsupport k).trans hkcell) cu ck hcu hck
  obtain ⟨hsum, -⟩ := sourcePeriodicField_relativeScalar hp hb a₀ a₂ hS s hs₁ hs₂ hL
    (fun x => u x + cellPeriodicLift L a hL k x)
    (contDiff_add_lift hL hu hk hkcell) (periodic_add_lift L a hL huper k) c hc
  exact hsum

/-- Summability of the literal relative series for `u + H + K`, with `H` and `K`
cell-supported changes; two realization steps, then the scalar route. -/
theorem uPlusHPlusK_hasRelativeScalar {p b : ℝ} (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ)
    (a₀ a₂ : ℝ)
    (hS : IsConvexReference p b (physicalCorrection β a₀ a₂))
    (s : ℝ) (hs₁ : 1 / 2 < s) (hs₂ : s < 1 - 1 / p)
    (L a : ℝ) (hL : 0 < L)
    (u : ℝ → ℂ) (hu : ContDiff ℝ ∞ u) (huper : Function.Periodic u L)
    (cu : WeightedCircle (convexSobolevWeight (lt_trans (by norm_num) hp) hS s) L)
    (hcu : ∀ n : ℤ, (cu : ℤ → ℂ) n = periodicFourierCoeff L u n)
    (h : ℝ → ℂ) (hh : ContDiff ℝ ∞ h) (hhcell : tsupport h ⊆ Set.Ioo a (a + L))
    (ch : WeightedCircle (convexSobolevWeight (lt_trans (by norm_num) hp) hS s) L)
    (hch : ∀ n : ℤ, (ch : ℤ → ℂ) n = cellFourierCoeff L h n)
    (k : ℝ → ℂ) (hk : ContDiff ℝ ∞ k) (hkcell : tsupport k ⊆ Set.Ioo a (a + L))
    (ck : WeightedCircle (convexSobolevWeight (lt_trans (by norm_num) hp) hS s) L)
    (hck : ∀ n : ℤ, (ck : ℤ → ℂ) n = cellFourierCoeff L k n) :
    HasRelativeScalar (physicalCorrection β a₀ a₂) L
      (fun x => (u x + cellPeriodicLift L a hL h x) + cellPeriodicLift L a hL k x) := by
  obtain ⟨c1, hc1⟩ := NlsGge.Specification.SP04Draft.uPlusH_weightedCircle_realization
    (convexSobolevWeight (lt_trans (by norm_num) hp) hS s) L a hL u h hu.continuous
    hh.continuous ((subset_tsupport h).trans hhcell) cu ch hcu hch
  obtain ⟨c2, hc2⟩ := NlsGge.Specification.SP04Draft.uPlusH_weightedCircle_realization
    (convexSobolevWeight (lt_trans (by norm_num) hp) hS s) L a hL
    (fun x => u x + cellPeriodicLift L a hL h x) k
    (contDiff_add_lift hL hu hh hhcell).continuous hk.continuous
    ((subset_tsupport k).trans hkcell) c1 ck hc1 hck
  obtain ⟨hsum, -⟩ := sourcePeriodicField_relativeScalar hp hb a₀ a₂ hS s hs₁ hs₂ hL
    (fun x => (u x + cellPeriodicLift L a hL h x) + cellPeriodicLift L a hL k x)
    (contDiff_add_lift hL (contDiff_add_lift hL hu hh hhcell) hk hkcell)
    (periodic_add_lift L a hL (periodic_add_lift L a hL huper h) k) c2 hc2
  exact hsum

end NlsGge.Specification.SP04O3F


set_option autoImplicit false

namespace NlsGge.Specification.SP04O3G

open NlsGge.InfiniteVolume
open NlsGge.Specification
open NlsGge.Signed
open NlsGge.Hierarchy.Positive
open Filter
open scoped ContDiff Topology
open NlsGge.Specification.SP04O3F

/-- Second clause of `relative_potential_local_increment` (statement.lean), with the
statement's binders.  The two outer witnesses `huSum` and `hUPlusHSum` are the ones the
first clause quantifies over; they are taken as arguments so the clause is stated exactly
as the source conjunct.  The mixed increment is discharged by
`relativeScalarOnDomain_mixed_zero` (copied from reuse4_o3_d.lean in this file). -/
theorem relative_potential_mixed_increment
    {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    (B : ℝ) (hB : 0 < B) (β : ℕ → ℝ)
    (hβ : ∀ j : ℕ, |β j| ≤ B * factorialWeight p b j)
    (a₀ a₂ : ℝ) (ha₀ : 0 ≤ a₀) (ha₂ : 0 ≤ a₂)
    (hS : IsConvexReference p b (physicalCorrection β a₀ a₂))
    (s : ℝ) (hs₁ : 1 / 2 < s) (hs₂ : s < 1 - 1 / p)
    (r : CollaredRegion) {σ : ℝ} (hσ₁ : 1 < σ) (hσp : σ < p / 2)
    (ζ : ℝ → ℝ)
    (hζGevrey : NlsGge.InfiniteVolume.Analysis.IsGevrey σ ζ)
    (hζcompact : HasCompactSupport ζ)
    (hζone : ∀ x ∈ closure r.interior, ζ =ᶠ[𝓝 x] 1)
    (auxOrigin auxPeriod : ℝ) (hAuxPeriod : 0 < auxPeriod)
    (hζcell : tsupport ζ ⊆ Set.Ioo auxOrigin (auxOrigin + auxPeriod))
    (L a : ℝ) (hL : 0 < L)
    (hAcell : closure r.interior ⊆ Set.Ioo a (a + L))
    (u : ℝ → ℂ) (hu : ContDiff ℝ ∞ u)
    (huper : Function.Periodic u L)
    (cu : WeightedCircle (convexSobolevWeight (lt_trans (by norm_num) hp) hS s) L)
    (hcu : ∀ n : ℤ, (cu : ℤ → ℂ) n = periodicFourierCoeff L u n)
    (h : ℝ → ℂ) (hh : ContDiff ℝ ∞ h)
    (hhsupp : Function.support h ⊆ closure r.interior)
    (ch : WeightedCircle (convexSobolevWeight (lt_trans (by norm_num) hp) hS s) L)
    (hch : ∀ n : ℤ, (ch : ℤ → ℂ) n = cellFourierCoeff L h n)
    (huSum : HasRelativeScalar (physicalCorrection β a₀ a₂) L u)
    (hUPlusHSum : HasRelativeScalar (physicalCorrection β a₀ a₂) L
      (fun x => u x + cellPeriodicLift L a hL h x)) :
    ∀ (k : ℝ → ℂ) (hk : ContDiff ℝ ∞ k)
      (hkcompact : HasCompactSupport k)
      (hkcell : tsupport k ⊆ Set.Ioo a (a + L))
      (ck : WeightedCircle (convexSobolevWeight (lt_trans (by norm_num) hp) hS s) L)
      (hck : ∀ n : ℤ, (ck : ℤ → ℂ) n = cellFourierCoeff L k n),
      Disjoint (Function.support h) (Function.support k) →
      let kLfield : ℝ → ℂ := cellPeriodicLift L a hL k
      let uPlusK : ℝ → ℂ := fun x => u x + kLfield x
      let uPlusHPlusK : ℝ → ℂ := fun x => (u x + cellPeriodicLift L a hL h x) + kLfield x
      ∃ (hUPlusKSum : HasRelativeScalar (physicalCorrection β a₀ a₂) L uPlusK)
        (hUPlusHPlusKSum : HasRelativeScalar (physicalCorrection β a₀ a₂) L uPlusHPlusK),
        (relativeScalarOnDomain β a₀ a₂ L uPlusHPlusK hUPlusHPlusKSum -
            relativeScalarOnDomain β a₀ a₂ L
              (fun x => u x + cellPeriodicLift L a hL h x) hUPlusHSum -
            relativeScalarOnDomain β a₀ a₂ L uPlusK hUPlusKSum +
            relativeScalarOnDomain β a₀ a₂ L u huSum = 0) := by
  intro k hk hkcompact hkcell ck hck hdisj
  intro kLfield uPlusK uPlusHPlusK
  have h1 : tsupport h ⊆ closure r.interior := closure_minimal hhsupp isClosed_closure
  have hhcell : tsupport h ⊆ Set.Ioo a (a + L) := h1.trans hAcell
  have hUK := NlsGge.Specification.SP04O3F.uPlusK_hasRelativeScalar hp hb β a₀ a₂ hS s hs₁ hs₂
    L a hL u hu huper cu hcu k hk hkcell ck hck
  have hUHK := NlsGge.Specification.SP04O3F.uPlusHPlusK_hasRelativeScalar hp hb β a₀ a₂ hS s
    hs₁ hs₂ L a hL u hu huper cu hcu h hh hhcell ch hch k hk hkcell ck hck
  refine ⟨hUK, hUHK, ?_⟩
  exact NlsGge.Specification.SP04O3.relativeScalarOnDomain_mixed_zero β a₀ a₂ L hu
    (NlsGge.Specification.SP04O3E.contDiff_cellPeriodicLift L a hL h hh hhcell)
    (NlsGge.Specification.SP04O3E.contDiff_cellPeriodicLift L a hL k hk hkcell)
    (NlsGge.Specification.SP04O3.cellPeriodicLift_support_disjoint L a hL hdisj)
    huSum hUPlusHSum hUK hUHK

end NlsGge.Specification.SP04O3G


namespace NlsGge.Specification.SP04O4A

open NlsGge.InfiniteVolume NlsGge.InfiniteVolume.Analysis NlsGge.Signed

/-- The adapters' `hST07` premise, proved from the certified ST-07 cross-circle clause. -/
theorem hST07_of_certified {p b σ : ℝ} (hp : 2 < p) (hb : 0 < b)
    (hσ₁ : 1 < σ) (hσp : σ < p / 2) {S : ℕ → ℝ} (hS : IsConvexReference p b S) :
    ∀ (ψ : ℝ → ℝ), IsGevrey σ ψ → HasCompactSupport ψ →
      ∀ (T L : ℝ) (_hT : 0 < T) (hL : 0 < L),
        (∃ a : ℝ, tsupport ψ ⊆ Set.Ioo a (a + T)) →
        ∀ t h : ℝ,
          ∃ A : WeightedCircle
              (convexSobolevWeight (lt_trans (by norm_num) hp) hS t) L →L[ℂ]
              WeightedCircle
              (convexSobolevWeight (lt_trans (by norm_num) hp) hS t) T,
            ∀ (c : WeightedCircle
                (convexSobolevWeight (lt_trans (by norm_num) hp) hS t) L) (n : ℤ),
              ((A c : ℤ → ℂ) n) = cellFourierCoeff T
                (fun x => (ψ x : ℂ) *
                  convexFieldOfCoeffs (lt_trans (by norm_num) hp) hb hS t hL c (x + h)) n := by
  obtain ⟨H1, -⟩ := NlsGge.Thermodynamic.gaussian_localization_harmonic_lift p b hp hb S hS σ
    hσ₁ hσp
  intro ψ hψ hψc T L hT hL hcell t h
  exact H1 ψ (And.intro hψ hψc) T L hT hL hcell t h

end NlsGge.Specification.SP04O4A

namespace NlsGge.Specification.SP04O4B

open NlsGge.InfiniteVolume NlsGge.InfiniteVolume.Analysis NlsGge.Signed
open NlsGge.Specification NlsGge.Hierarchy.Positive

/-- Aux witness `hAuxUSum`: summability of the first-clause auxiliary field
`cellPeriodicLift auxPeriod auxOrigin (ζ * u)`.  The weighted-circle witness is the
zero-extended cutoff multiplier of `cu` (rev3 adapter, using the certified ST-07 clause);
its coefficients are `cellFourierCoeff` of `ζ u`, which is the zeta-u coefficient identity. -/
theorem auxU_hasRelativeScalar {p b σ : ℝ} (hp : 2 < p) (hb : 0 < b)
    (hσ₁ : 1 < σ) (hσp : σ < p / 2) (β : ℕ → ℝ) (a₀ a₂ : ℝ)
    (hS : IsConvexReference p b (physicalCorrection β a₀ a₂))
    (s : ℝ) (hs₁ : 1 / 2 < s) (hs₂ : s < 1 - 1 / p)
    (ζ : ℝ → ℝ) (hζGevrey : IsGevrey σ ζ) (hζcompact : HasCompactSupport ζ)
    (auxOrigin auxPeriod : ℝ) (hAuxPeriod : 0 < auxPeriod)
    (hζcell : tsupport ζ ⊆ Set.Ioo auxOrigin (auxOrigin + auxPeriod))
    (L : ℝ) (hL : 0 < L)
    (u : ℝ → ℂ) (hu : ContDiff ℝ ∞ u) (huper : Function.Periodic u L)
    (cu : WeightedCircle (convexSobolevWeight (lt_trans (by norm_num) hp) hS s) L)
    (hcu : ∀ n : ℤ, (cu : ℤ → ℂ) n = periodicFourierCoeff L u n) :
    HasRelativeScalar (physicalCorrection β a₀ a₂) auxPeriod
      (cellPeriodicLift auxPeriod auxOrigin hAuxPeriod (fun x => (ζ x : ℂ) * u x)) := by
  obtain ⟨c, hcoef, -⟩ := rev3_rawCutoff_weightedRepresentation hp hb hσ₁ hσp hS
    (NlsGge.Specification.SP04O4A.hST07_of_certified hp hb hσ₁ hσp hS) s hL u hu huper cu hcu
    ζ hζGevrey hζcompact auxOrigin auxPeriod hAuxPeriod hζcell
  have hsF : Function.support (fun x => (ζ x : ℂ) * u x) ⊆ tsupport ζ := fun x hx =>
    subset_tsupport ζ (fun hz => hx (by simp [hz]))
  have hFcell : tsupport (fun x => (ζ x : ℂ) * u x) ⊆
      Set.Ioo auxOrigin (auxOrigin + auxPeriod) :=
    (closure_minimal hsF (isClosed_tsupport ζ)).trans hζcell
  have hFsupp : Function.support (fun x => (ζ x : ℂ) * u x) ⊆
      Set.Ioo auxOrigin (auxOrigin + auxPeriod) :=
    hsF.trans hζcell
  have hFc : ContDiff ℝ ∞ (fun x => (ζ x : ℂ) * u x) :=
    (Complex.ofRealCLM.contDiff.comp hζGevrey.1).mul hu
  have hlift : ContDiff ℝ ∞
      (cellPeriodicLift auxPeriod auxOrigin hAuxPeriod (fun x => (ζ x : ℂ) * u x)) :=
    NlsGge.Specification.SP04O3E.contDiff_cellPeriodicLift auxPeriod auxOrigin hAuxPeriod _
      hFc hFcell
  have hper := cellPeriodicLift_periodic auxPeriod auxOrigin hAuxPeriod
    (fun x => (ζ x : ℂ) * u x)
  have hc : ∀ n : ℤ, (c : ℤ → ℂ) n = periodicFourierCoeff auxPeriod
      (cellPeriodicLift auxPeriod auxOrigin hAuxPeriod (fun x => (ζ x : ℂ) * u x)) n := by
    intro n
    rw [periodicFourierCoeff_cellPeriodicLift auxPeriod auxOrigin hAuxPeriod _ hFsupp n]
    exact hcoef n
  obtain ⟨hsum, -⟩ := sourcePeriodicField_relativeScalar hp hb a₀ a₂ hS s hs₁ hs₂ hAuxPeriod
    (cellPeriodicLift auxPeriod auxOrigin hAuxPeriod (fun x => (ζ x : ℂ) * u x))
    hlift hper c hc
  exact hsum

/-- Aux witness `hAuxUPlusHSum`: summability of `cellPeriodicLift auxPeriod auxOrigin (ζ * u + h)`.
Weighted-circle witness from the rev3 supported-change adapter (certified ST-07 clause);
its coefficients are `cellFourierCoeff` of `ζ u + h`. -/
theorem auxUPlusH_hasRelativeScalar {p b σ : ℝ} (hp : 2 < p) (hb : 0 < b)
    (hσ₁ : 1 < σ) (hσp : σ < p / 2) (β : ℕ → ℝ) (a₀ a₂ : ℝ)
    (hS : IsConvexReference p b (physicalCorrection β a₀ a₂))
    (s : ℝ) (hs₁ : 1 / 2 < s) (hs₂ : s < 1 - 1 / p)
    (r : CollaredRegion) (ζ : ℝ → ℝ) (hζGevrey : IsGevrey σ ζ)
    (hζcompact : HasCompactSupport ζ)
    (hζone : ∀ x ∈ closure r.interior, ζ =ᶠ[𝓝 x] 1)
    (auxOrigin auxPeriod : ℝ) (hAuxPeriod : 0 < auxPeriod)
    (hζcell : tsupport ζ ⊆ Set.Ioo auxOrigin (auxOrigin + auxPeriod))
    {L a : ℝ} (hL : 0 < L)
    (hAcell : closure r.interior ⊆ Set.Ioo a (a + L))
    (u : ℝ → ℂ) (hu : ContDiff ℝ ∞ u) (huper : Function.Periodic u L)
    (cu : WeightedCircle (convexSobolevWeight (lt_trans (by norm_num) hp) hS s) L)
    (hcu : ∀ n : ℤ, (cu : ℤ → ℂ) n = periodicFourierCoeff L u n)
    (h : ℝ → ℂ) (hh : ContDiff ℝ ∞ h)
    (hhsupp : Function.support h ⊆ closure r.interior)
    (ch : WeightedCircle (convexSobolevWeight (lt_trans (by norm_num) hp) hS s) L)
    (hch : ∀ n : ℤ, (ch : ℤ → ℂ) n = cellFourierCoeff L h n) :
    HasRelativeScalar (physicalCorrection β a₀ a₂) auxPeriod
      (cellPeriodicLift auxPeriod auxOrigin hAuxPeriod (fun x => (ζ x : ℂ) * u x + h x)) := by
  obtain ⟨c, hcoef, -, -⟩ := rev3_rawCutoff_supportedChange_weightedRepresentation hp hb
    hσ₁ hσp hS (NlsGge.Specification.SP04O4A.hST07_of_certified hp hb hσ₁ hσp hS) s r ζ
    hζGevrey hζcompact hζone auxOrigin auxPeriod hAuxPeriod hζcell hL hAcell u hu huper cu hcu
    h hh hhsupp ch hch
  have hAaux : closure r.interior ⊆ Set.Ioo auxOrigin (auxOrigin + auxPeriod) := by
    intro x hx
    have hζx : ζ x = 1 := (hζone x hx).eq_of_nhds
    have hs : x ∈ Function.support ζ := by
      change ζ x ≠ 0
      rw [hζx]
      norm_num
    exact hζcell (subset_tsupport ζ hs)
  have hKc : IsClosed (tsupport ζ ∪ closure r.interior) :=
    (isClosed_tsupport ζ).union isClosed_closure
  have hKI : tsupport ζ ∪ closure r.interior ⊆ Set.Ioo auxOrigin (auxOrigin + auxPeriod) :=
    Set.union_subset hζcell hAaux
  have hsF2 : Function.support (fun x => (ζ x : ℂ) * u x + h x) ⊆
      tsupport ζ ∪ closure r.interior := by
    intro x hx
    by_contra hK
    rw [Set.mem_union, not_or] at hK
    have hζ0 : ζ x = 0 := image_eq_zero_of_notMem_tsupport hK.1
    have hh0 : h x = 0 := by
      by_contra hne
      exact hK.2 (hhsupp hne)
    apply hx
    simp [hζ0, hh0]
  have hF2c : ContDiff ℝ ∞ (fun x => (ζ x : ℂ) * u x + h x) :=
    ((Complex.ofRealCLM.contDiff.comp hζGevrey.1).mul hu).add hh
  have hF2sub : tsupport (fun x => (ζ x : ℂ) * u x + h x) ⊆
      Set.Ioo auxOrigin (auxOrigin + auxPeriod) :=
    (closure_minimal hsF2 hKc).trans hKI
  have hF2supp : Function.support (fun x => (ζ x : ℂ) * u x + h x) ⊆
      Set.Ioo auxOrigin (auxOrigin + auxPeriod) :=
    hsF2.trans hKI
  have hlift : ContDiff ℝ ∞
      (cellPeriodicLift auxPeriod auxOrigin hAuxPeriod (fun x => (ζ x : ℂ) * u x + h x)) :=
    NlsGge.Specification.SP04O3E.contDiff_cellPeriodicLift auxPeriod auxOrigin hAuxPeriod _
      hF2c hF2sub
  have hper := cellPeriodicLift_periodic auxPeriod auxOrigin hAuxPeriod
    (fun x => (ζ x : ℂ) * u x + h x)
  have hc : ∀ n : ℤ, (c : ℤ → ℂ) n = periodicFourierCoeff auxPeriod
      (cellPeriodicLift auxPeriod auxOrigin hAuxPeriod (fun x => (ζ x : ℂ) * u x + h x)) n := by
    intro n
    rw [periodicFourierCoeff_cellPeriodicLift auxPeriod auxOrigin hAuxPeriod _ hF2supp n]
    exact hcoef n
  obtain ⟨hsum, -⟩ := sourcePeriodicField_relativeScalar hp hb a₀ a₂ hS s hs₁ hs₂ hAuxPeriod
    (cellPeriodicLift auxPeriod auxOrigin hAuxPeriod (fun x => (ζ x : ℂ) * u x + h x))
    hlift hper c hc
  exact hsum

end NlsGge.Specification.SP04O4B

namespace NlsGge.Specification.SP04O3H

open NlsGge.InfiniteVolume
open NlsGge.Specification NlsGge.Signed NlsGge.Hierarchy.Positive
open scoped ContDiff Topology

/-- Witness for the first-clause conjunct `huSum`: the smooth periodic field `u`
with its all-mode weighted carrier `cu`, via the scalar route. -/
theorem huSum_hasRelativeScalar {p b : ℝ} (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ)
    (a₀ a₂ : ℝ)
    (hS : IsConvexReference p b (physicalCorrection β a₀ a₂))
    (s : ℝ) (hs₁ : 1 / 2 < s) (hs₂ : s < 1 - 1 / p)
    (L : ℝ) (hL : 0 < L)
    (u : ℝ → ℂ) (hu : ContDiff ℝ ∞ u) (huper : Function.Periodic u L)
    (cu : WeightedCircle (convexSobolevWeight (lt_trans (by norm_num) hp) hS s) L)
    (hcu : ∀ n : ℤ, (cu : ℤ → ℂ) n = periodicFourierCoeff L u n) :
    HasRelativeScalar (physicalCorrection β a₀ a₂) L u := by
  obtain ⟨hsum, -⟩ := sourcePeriodicField_relativeScalar hp hb a₀ a₂ hS s hs₁ hs₂ hL
    u hu huper cu hcu
  exact hsum

/-- A support contained in `closure R`, with `closure R` inside `I`, gives `tsupport ⊆ I`. -/
theorem tsupport_subset_of_closure_bound {h : ℝ → ℂ} {R I : Set ℝ}
    (hhsupp : Function.support h ⊆ closure R) (hR : closure R ⊆ I) :
    tsupport h ⊆ I :=
  (closure_minimal hhsupp isClosed_closure).trans hR

/-- Witness for the first-clause conjunct `hUPlusHSum`: `u + cellPeriodicLift h`. -/
theorem hUPlusHSum_hasRelativeScalar {p b : ℝ} (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ)
    (a₀ a₂ : ℝ)
    (hS : IsConvexReference p b (physicalCorrection β a₀ a₂))
    (s : ℝ) (hs₁ : 1 / 2 < s) (hs₂ : s < 1 - 1 / p)
    (L a : ℝ) (hL : 0 < L)
    (u : ℝ → ℂ) (hu : ContDiff ℝ ∞ u) (huper : Function.Periodic u L)
    (cu : WeightedCircle (convexSobolevWeight (lt_trans (by norm_num) hp) hS s) L)
    (hcu : ∀ n : ℤ, (cu : ℤ → ℂ) n = periodicFourierCoeff L u n)
    (h : ℝ → ℂ) (hh : ContDiff ℝ ∞ h) (hhcell : tsupport h ⊆ Set.Ioo a (a + L))
    (ch : WeightedCircle (convexSobolevWeight (lt_trans (by norm_num) hp) hS s) L)
    (hch : ∀ n : ℤ, (ch : ℤ → ℂ) n = cellFourierCoeff L h n) :
    HasRelativeScalar (physicalCorrection β a₀ a₂) L
      (fun x => u x + cellPeriodicLift L a hL h x) :=
  NlsGge.Specification.SP04O3F.uPlusK_hasRelativeScalar hp hb β a₀ a₂ hS s hs₁ hs₂
    L a hL u hu huper cu hcu h hh hhcell ch hch

end NlsGge.Specification.SP04O3H

namespace NlsGge.Specification.SP04O2A

open NlsGge.InfiniteVolume NlsGge.Signed NlsGge.Hierarchy.Positive
open Filter MeasureTheory
open scoped ContDiff Topology

/-! ## Periodicity of the graded densities and derivatives -/

theorem periodic_deriv {T : ℝ} {g : ℝ → ℂ} (hg : Function.Periodic g T) (x : ℝ) :
    deriv g (x + T) = deriv g x := by
  have hfun : (fun y => g (y + T)) = g := funext hg
  have h1 : deriv (fun y => g (y + T)) x = deriv g (x + T) := deriv_comp_add_const g T x
  rw [hfun] at h1
  exact h1.symm

theorem periodic_iteratedDeriv {T : ℝ} {F : ℝ → ℂ} (hF : Function.Periodic F T) (n : ℕ) :
    Function.Periodic (iteratedDeriv n F) T := by
  induction n with
  | zero =>
      intro x
      rw [iteratedDeriv_zero]
      exact hF x
  | succ n ih =>
      intro x
      rw [iteratedDeriv_succ]
      exact periodic_deriv ih x

theorem gc_periodic {T : ℝ} {F : ℝ → ℂ} (hF : Function.Periodic F T) (j : ℕ) :
    ∀ (m : ℕ) (x : ℝ), gradedComponent j m F (x + T) = gradedComponent j m F x := by
  induction j with
  | zero =>
      intro m x
      by_cases hm : m = 1
      · subst hm
        simp [gradedComponent, gradedVector, oneBasedSeed, hF x]
      · simp [gradedComponent, gradedVector, oneBasedSeed, hm]
  | succ j ih =>
      intro m x
      rcases Nat.eq_zero_or_pos m with hm0 | hm
      · subst hm0
        rw [gradedComponent_grade_zero, gradedComponent_grade_zero]
      · have hm1 : 1 ≤ m := hm
        have hg : Function.Periodic (fun y => gradedComponent j m F y) T := fun y => ih m y
        have hd : deriv (fun y => gradedComponent j m F y) (x + T) =
            deriv (fun y => gradedComponent j m F y) x := periodic_deriv hg x
        have e1 : gradedComponent j (m - 1) F (x + T) = gradedComponent j (m - 1) F x :=
          ih (m - 1) x
        have e2 : gradedComponent j (m + 1) F (x + T) = gradedComponent j (m + 1) F x :=
          ih (m + 1) x
        rw [gradedComponent_succ j m hm1 F (x + T), gradedComponent_succ j m hm1 F x]
        rw [hd, e1, e2, hF x]

theorem density_periodic {T : ℝ} {F : ℝ → ℂ} (hF : Function.Periodic F T) (j : ℕ) :
    Function.Periodic (fun x => density j F x) T := by
  intro x
  show density j F (x + T) = density j F x
  unfold density
  exact Finset.sum_congr rfl (fun m _ => by rw [gc_periodic hF j m x])

theorem energy_periodic {T : ℝ} {F : ℝ → ℂ} (hF : Function.Periodic F T) (j : ℕ) :
    Function.Periodic (fun x => density j F x - ‖iteratedDeriv j F x‖ ^ 2) T := by
  intro x
  show density j F (x + T) - ‖iteratedDeriv j F (x + T)‖ ^ 2 =
    density j F x - ‖iteratedDeriv j F x‖ ^ 2
  have h1 : density j F (x + T) = density j F x := density_periodic hF j x
  have h2 : iteratedDeriv j F (x + T) = iteratedDeriv j F x := periodic_iteratedDeriv hF j x
  rw [h1, h2]

/-! ## Cell integrals -/

/-- A function vanishing outside `Ioo p q` has equal interval and full-line integrals. -/
theorem integral_eq_of_zero_outside {p q : ℝ} (hpq : p ≤ q) {Ψ : ℝ → ℝ}
    (hΨ : ∀ x, x ∉ Set.Ioo p q → Ψ x = 0) :
    ∫ x in p..q, Ψ x = ∫ x, Ψ x := by
  rw [intervalIntegral.integral_of_le hpq]
  apply MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  exact hΨ x (fun h => hx (Set.Ioo_subset_Ioc_self h))

/-! ## Jet-local functionals -/

/-- A real functional of smooth fields that depends only on the jet at the point,
is periodic when its argument is, and is continuous on smooth fields. -/
structure JetFunctional where
  Φ : (ℝ → ℂ) → ℝ → ℝ
  congr : ∀ (F G : ℝ → ℂ) (x : ℝ), ContDiff ℝ ∞ F → ContDiff ℝ ∞ G →
    (∀ n : ℕ, iteratedDeriv n F x = iteratedDeriv n G x) → Φ F x = Φ G x
  per : ∀ (F : ℝ → ℂ) (T : ℝ), Function.Periodic F T → Function.Periodic (Φ F) T
  cont : ∀ F : ℝ → ℂ, ContDiff ℝ ∞ F → Continuous (Φ F)

namespace JetFunctional

variable (J : JetFunctional)

/-- Agreement of two smooth fields on a neighbourhood gives equal values. -/
theorem point_eq {F G : ℝ → ℂ} {x : ℝ} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    (hFG : F =ᶠ[𝓝 x] G) : J.Φ F x = J.Φ G x :=
  J.congr F G x hF hG (fun n => hFG.iteratedDeriv_eq n)

end JetFunctional

/-! ## Cell reduction for a periodic lift -/

/-- Periodic reduction from the cell `(0,T)` to the cell `(c, c+T)`. -/
theorem periodic_integral_shift (J : JetFunctional) {T c : ℝ} {X Y : ℝ → ℂ}
    (hX : Function.Periodic X T) (hY : Function.Periodic Y T) :
    ∫ x in (0 : ℝ)..T, (J.Φ X x - J.Φ Y x) = ∫ x in c..c + T, (J.Φ X x - J.Φ Y x) := by
  have hper : Function.Periodic (fun x => J.Φ X x - J.Φ Y x) T := fun x => by
    have h1 : J.Φ X (x + T) = J.Φ X x := J.per X T hX x
    have h2 : J.Φ Y (x + T) = J.Φ Y x := J.per Y T hY x
    show J.Φ X (x + T) - J.Φ Y (x + T) = J.Φ X x - J.Φ Y x
    rw [h1, h2]
  have hs := hper.intervalIntegral_add_eq 0 c
  rw [zero_add] at hs
  exact hs

/-- Physical cell identity: the periodic difference over one period equals the integral of
the single-change difference, once the lift agrees with `h` on the open cell. -/
theorem cell_phys (J : JetFunctional) {L a : ℝ} (hL : 0 < L) (u : ℝ → ℂ)
    (hu : ContDiff ℝ ∞ u) (huper : Function.Periodic u L) (h : ℝ → ℂ)
    (hh : ContDiff ℝ ∞ h) (hhcell : tsupport h ⊆ Set.Ioo a (a + L)) :
    ∫ x in (0 : ℝ)..L,
        (J.Φ (fun y => u y + cellPeriodicLift L a hL h y) x - J.Φ u x) =
      ∫ x, (J.Φ (fun y => u y + h y) x - J.Φ u x) := by
  have hHs : ContDiff ℝ ∞ (cellPeriodicLift L a hL h) :=
    NlsGge.Specification.SP04O3E.contDiff_cellPeriodicLift L a hL h hh hhcell
  have hUH : ContDiff ℝ ∞ (fun y => u y + cellPeriodicLift L a hL h y) := hu.add hHs
  have hUh : ContDiff ℝ ∞ (fun y => u y + h y) := hu.add hh
  have hpUH : Function.Periodic (fun y => u y + cellPeriodicLift L a hL h y) L := fun x => by
    show u (x + L) + cellPeriodicLift L a hL h (x + L) = u x + cellPeriodicLift L a hL h x
    rw [huper x, cellPeriodicLift_periodic L a hL h x]
  have hshift := periodic_integral_shift J (c := a) hpUH huper
  rw [hshift]
  have hEq : Set.EqOn (fun x => J.Φ (fun y => u y + cellPeriodicLift L a hL h y) x - J.Φ u x)
      (fun x => J.Φ (fun y => u y + h y) x - J.Φ u x) (Set.Ioo a (a + L)) := by
    intro x hx
    have hev : (fun y => u y + cellPeriodicLift L a hL h y) =ᶠ[𝓝 x] (fun y => u y + h y) := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      rw [cellPeriodicLift_eq_of_mem_Ioo L a hL h hy]
    show J.Φ (fun y => u y + cellPeriodicLift L a hL h y) x - J.Φ u x =
      J.Φ (fun y => u y + h y) x - J.Φ u x
    rw [J.point_eq hUH hUh hev]
  rw [intervalIntegral.integral_congr_Ioo_of_le (by linarith) hEq]
  apply integral_eq_of_zero_outside (by linarith)
  intro x hx
  have hxT : x ∉ tsupport h := fun hm => hx (hhcell hm)
  have hh0 : h =ᶠ[𝓝 x] (0 : ℝ → ℂ) := notMem_tsupport_iff_eventuallyEq.mp hxT
  have hev : (fun y => u y + h y) =ᶠ[𝓝 x] u := by
    filter_upwards [hh0] with y hy
    simp [hy]
  have := J.point_eq (hu.add hh) hu hev
  simp only [this, sub_self]

/-- Aggregate cell identity for a field `F` whose lift is taken on its own period cell. -/
theorem cell_aux (J : JetFunctional) {T c : ℝ} (hT : 0 < T) (F F' : ℝ → ℂ)
    (hF : ContDiff ℝ ∞ F) (hF' : ContDiff ℝ ∞ F')
    (hFcell : tsupport F ⊆ Set.Ioo c (c + T)) (hF'cell : tsupport F' ⊆ Set.Ioo c (c + T))
    (hzero : ∀ x, x ∉ Set.Ioo c (c + T) → J.Φ F' x - J.Φ F x = 0) :
    ∫ x in (0 : ℝ)..T,
        (J.Φ (cellPeriodicLift T c hT F') x - J.Φ (cellPeriodicLift T c hT F) x) =
      ∫ x, (J.Φ F' x - J.Φ F x) := by
  have hL' : ContDiff ℝ ∞ (cellPeriodicLift T c hT F') :=
    NlsGge.Specification.SP04O3E.contDiff_cellPeriodicLift T c hT F' hF' hF'cell
  have hL : ContDiff ℝ ∞ (cellPeriodicLift T c hT F) :=
    NlsGge.Specification.SP04O3E.contDiff_cellPeriodicLift T c hT F hF hFcell
  have hshift := periodic_integral_shift J (c := c)
    (cellPeriodicLift_periodic T c hT F') (cellPeriodicLift_periodic T c hT F)
  rw [hshift]
  have hEq : Set.EqOn
      (fun x => J.Φ (cellPeriodicLift T c hT F') x - J.Φ (cellPeriodicLift T c hT F) x)
      (fun x => J.Φ F' x - J.Φ F x) (Set.Ioo c (c + T)) := by
    intro x hx
    have ev1 : cellPeriodicLift T c hT F' =ᶠ[𝓝 x] F' := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      rw [cellPeriodicLift_eq_of_mem_Ioo T c hT F' hy]
    have ev2 : cellPeriodicLift T c hT F =ᶠ[𝓝 x] F := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      rw [cellPeriodicLift_eq_of_mem_Ioo T c hT F hy]
    show J.Φ (cellPeriodicLift T c hT F') x - J.Φ (cellPeriodicLift T c hT F) x =
      J.Φ F' x - J.Φ F x
    rw [J.point_eq hL' hF' ev1, J.point_eq hL hF ev2]
  rw [intervalIntegral.integral_congr_Ioo_of_le (by linarith) hEq]
  apply integral_eq_of_zero_outside (by linarith)
  exact fun x hx => hzero x hx

end NlsGge.Specification.SP04O2A

set_option autoImplicit false

namespace NlsGge.Specification.SP04O2B

open NlsGge.InfiniteVolume NlsGge.Signed NlsGge.Hierarchy.Positive NlsGge.Specification
open NlsGge.Specification.SP04O2A
open Filter MeasureTheory
open scoped ContDiff Topology

/-- Pointwise single-change identity (jet locality with `ζ = 1` near `tsupport h`). -/
theorem pw_eq (J : JetFunctional) {u h : ℝ → ℂ} {ζ : ℝ → ℝ} (hu : ContDiff ℝ ∞ u)
    (hh : ContDiff ℝ ∞ h) (hζu : ContDiff ℝ ∞ (fun y => (ζ y : ℂ) * u y))
    (hζh : ContDiff ℝ ∞ (fun y => (ζ y : ℂ) * u y + h y))
    (hζ1 : ∀ x ∈ tsupport h, ζ =ᶠ[𝓝 x] 1) (x : ℝ) :
    J.Φ (fun y => (ζ y : ℂ) * u y + h y) x - J.Φ (fun y => (ζ y : ℂ) * u y) x =
      J.Φ (fun y => u y + h y) x - J.Φ u x := by
  by_cases hx : x ∈ tsupport h
  · have hζx : ∀ᶠ y in 𝓝 x, ζ y = 1 := hζ1 x hx
    have hA : (fun y => (ζ y : ℂ) * u y) =ᶠ[𝓝 x] u := by
      filter_upwards [hζx] with y hy
      simp [hy]
    have hB : (fun y => (ζ y : ℂ) * u y + h y) =ᶠ[𝓝 x] (fun y => u y + h y) := by
      filter_upwards [hζx] with y hy
      simp [hy]
    rw [J.point_eq hζh (hu.add hh) hB, J.point_eq hζu hu hA]
  · have hh0 : h =ᶠ[𝓝 x] (0 : ℝ → ℂ) := notMem_tsupport_iff_eventuallyEq.mp hx
    have hA : (fun y => (ζ y : ℂ) * u y + h y) =ᶠ[𝓝 x] (fun y => (ζ y : ℂ) * u y) := by
      filter_upwards [hh0] with y hy
      simp [hy]
    have hB : (fun y => u y + h y) =ᶠ[𝓝 x] u := by
      filter_upwards [hh0] with y hy
      simp [hy]
    rw [J.point_eq hζh hζu hA, J.point_eq (hu.add hh) hu hB]
    ring

/-- Single-change pointwise vanishing off `tsupport h`. -/
theorem pw_zero (J : JetFunctional) {u h : ℝ → ℂ} (hu : ContDiff ℝ ∞ u)
    (hh : ContDiff ℝ ∞ h) {x : ℝ} (hx : x ∉ tsupport h) :
    J.Φ (fun y => u y + h y) x - J.Φ u x = 0 := by
  have hh0 : h =ᶠ[𝓝 x] (0 : ℝ → ℂ) := notMem_tsupport_iff_eventuallyEq.mp hx
  have hB : (fun y => u y + h y) =ᶠ[𝓝 x] u := by
    filter_upwards [hh0] with y hy
    simp [hy]
  rw [J.point_eq (hu.add hh) hu hB, sub_self]

/-- GENERIC CELL IDENTITY: the physical one-period difference of `J` equals the auxiliary
one-period difference of `J`, for the same single change. -/
theorem gen_diff (J : JetFunctional) {L a T c : ℝ} (hL : 0 < L) (hT : 0 < T)
    (u : ℝ → ℂ) (hu : ContDiff ℝ ∞ u) (huper : Function.Periodic u L)
    (h : ℝ → ℂ) (hh : ContDiff ℝ ∞ h) (hhcell : tsupport h ⊆ Set.Ioo a (a + L))
    (ζ : ℝ → ℝ) (hζ1 : ∀ x ∈ tsupport h, ζ =ᶠ[𝓝 x] 1)
    (hζu : ContDiff ℝ ∞ (fun y => (ζ y : ℂ) * u y))
    (hζh : ContDiff ℝ ∞ (fun y => (ζ y : ℂ) * u y + h y))
    (hFcell : tsupport (fun y => (ζ y : ℂ) * u y) ⊆ Set.Ioo c (c + T))
    (hF'cell : tsupport (fun y => (ζ y : ℂ) * u y + h y) ⊆ Set.Ioo c (c + T))
    (hhaux : tsupport h ⊆ Set.Ioo c (c + T)) :
    ∫ x in (0 : ℝ)..L, (J.Φ (fun y => u y + cellPeriodicLift L a hL h y) x - J.Φ u x) =
      ∫ x in (0 : ℝ)..T, (J.Φ (cellPeriodicLift T c hT (fun y => (ζ y : ℂ) * u y + h y)) x -
          J.Φ (cellPeriodicLift T c hT (fun y => (ζ y : ℂ) * u y)) x) := by
  have hzero : ∀ x, x ∉ Set.Ioo c (c + T) →
      J.Φ (fun y => (ζ y : ℂ) * u y + h y) x - J.Φ (fun y => (ζ y : ℂ) * u y) x = 0 :=
    fun x hx => (pw_eq J hu hh hζu hζh hζ1 x).trans (pw_zero J hu hh (fun hm => hx (hhaux hm)))
  rw [cell_phys J hL u hu huper h hh hhcell,
    cell_aux J hT (fun y => (ζ y : ℂ) * u y) (fun y => (ζ y : ℂ) * u y + h y) hζu hζh
      hFcell hF'cell hzero]
  congr 1
  funext x
  exact (pw_eq J hu hh hζu hζh hζ1 x).symm

/-- Continuity of the energy integrand for a smooth field. -/
theorem energy_intervalIntegrable {j : ℕ} {F : ℝ → ℂ} (hF : ContDiff ℝ ∞ F) (p q : ℝ) :
    IntervalIntegrable (fun x => density j F x - ‖iteratedDeriv j F x‖ ^ 2) volume p q :=
  (NlsGge.Specification.SP04O3.continuous_energy (j := j) hF).intervalIntegrable p q

theorem density_intervalIntegrable {j : ℕ} {F : ℝ → ℂ} (hF : ContDiff ℝ ∞ F) (p q : ℝ) :
    IntervalIntegrable (fun x => density j F x) volume p q :=
  (NlsGge.Specification.SP04O3.continuous_density (j := j) hF).intervalIntegrable p q

/-- Energy-level physical nonlinear-term difference as one cell integral. -/
theorem relNT_energy_phys (s : ℕ → ℝ) (j : ℕ) {L a : ℝ} (hL : 0 < L) (u : ℝ → ℂ)
    (hu : ContDiff ℝ ∞ u) (h : ℝ → ℂ) (hh : ContDiff ℝ ∞ h)
    (hhcell : tsupport h ⊆ Set.Ioo a (a + L)) :
    relativeNonlinearTerm s L (fun y => u y + cellPeriodicLift L a hL h y) j
        - relativeNonlinearTerm s L u j =
      s j * ∫ x in (0 : ℝ)..L,
        ((density j (fun y => u y + cellPeriodicLift L a hL h y) x
            - ‖iteratedDeriv j (fun y => u y + cellPeriodicLift L a hL h y) x‖ ^ 2)
          - (density j u x - ‖iteratedDeriv j u x‖ ^ 2)) := by
  have hHs : ContDiff ℝ ∞ (cellPeriodicLift L a hL h) :=
    NlsGge.Specification.SP04O3E.contDiff_cellPeriodicLift L a hL h hh hhcell
  have hUH : ContDiff ℝ ∞ (fun y => u y + cellPeriodicLift L a hL h y) := hu.add hHs
  rw [NlsGge.Specification.SP04O3.relativeNonlinearTerm_eq_integral s L j hUH,
    NlsGge.Specification.SP04O3.relativeNonlinearTerm_eq_integral s L j hu, ← mul_sub,
    ← intervalIntegral.integral_sub (energy_intervalIntegrable hUH 0 L)
      (energy_intervalIntegrable hu 0 L)]

/-- Energy-level auxiliary nonlinear-term difference as one cell integral. -/
theorem relNT_energy_aux (s : ℕ → ℝ) (j : ℕ) {T c : ℝ} (hT : 0 < T) (F F' : ℝ → ℂ)
    (hF : ContDiff ℝ ∞ F) (hF' : ContDiff ℝ ∞ F')
    (hFcell : tsupport F ⊆ Set.Ioo c (c + T)) (hF'cell : tsupport F' ⊆ Set.Ioo c (c + T)) :
    relativeNonlinearTerm s T (cellPeriodicLift T c hT F') j
        - relativeNonlinearTerm s T (cellPeriodicLift T c hT F) j =
      s j * ∫ x in (0 : ℝ)..T,
        ((density j (cellPeriodicLift T c hT F') x
            - ‖iteratedDeriv j (cellPeriodicLift T c hT F') x‖ ^ 2)
          - (density j (cellPeriodicLift T c hT F) x
            - ‖iteratedDeriv j (cellPeriodicLift T c hT F) x‖ ^ 2)) := by
  have hL' : ContDiff ℝ ∞ (cellPeriodicLift T c hT F') :=
    NlsGge.Specification.SP04O3E.contDiff_cellPeriodicLift T c hT F' hF' hF'cell
  have hL : ContDiff ℝ ∞ (cellPeriodicLift T c hT F) :=
    NlsGge.Specification.SP04O3E.contDiff_cellPeriodicLift T c hT F hF hFcell
  rw [NlsGge.Specification.SP04O3.relativeNonlinearTerm_eq_integral s T j hL',
    NlsGge.Specification.SP04O3.relativeNonlinearTerm_eq_integral s T j hL, ← mul_sub,
    ← intervalIntegral.integral_sub (energy_intervalIntegrable hL' 0 T)
      (energy_intervalIntegrable hL 0 T)]

/-- Density-level physical period charge difference as one cell integral. -/
theorem periodCharge_diff_phys (j : ℕ) {L a : ℝ} (hL : 0 < L) (u : ℝ → ℂ)
    (hu : ContDiff ℝ ∞ u) (h : ℝ → ℂ) (hh : ContDiff ℝ ∞ h)
    (hhcell : tsupport h ⊆ Set.Ioo a (a + L)) :
    periodCharge j L (fun y => u y + cellPeriodicLift L a hL h y) - periodCharge j L u =
      ∫ x in (0 : ℝ)..L,
        (density j (fun y => u y + cellPeriodicLift L a hL h y) x - density j u x) := by
  have hHs : ContDiff ℝ ∞ (cellPeriodicLift L a hL h) :=
    NlsGge.Specification.SP04O3E.contDiff_cellPeriodicLift L a hL h hh hhcell
  have hUH : ContDiff ℝ ∞ (fun y => u y + cellPeriodicLift L a hL h y) := hu.add hHs
  unfold periodCharge
  rw [← intervalIntegral.integral_sub (density_intervalIntegrable hUH 0 L)
    (density_intervalIntegrable hu 0 L)]

/-- Density-level auxiliary period charge difference as one cell integral. -/
theorem periodCharge_diff_aux (j : ℕ) {T c : ℝ} (hT : 0 < T) (F F' : ℝ → ℂ)
    (hF : ContDiff ℝ ∞ F) (hF' : ContDiff ℝ ∞ F')
    (hFcell : tsupport F ⊆ Set.Ioo c (c + T)) (hF'cell : tsupport F' ⊆ Set.Ioo c (c + T)) :
    periodCharge j T (cellPeriodicLift T c hT F') - periodCharge j T (cellPeriodicLift T c hT F) =
      ∫ x in (0 : ℝ)..T,
        (density j (cellPeriodicLift T c hT F') x - density j (cellPeriodicLift T c hT F) x) := by
  have hL' : ContDiff ℝ ∞ (cellPeriodicLift T c hT F') :=
    NlsGge.Specification.SP04O3E.contDiff_cellPeriodicLift T c hT F' hF' hF'cell
  have hL : ContDiff ℝ ∞ (cellPeriodicLift T c hT F) :=
    NlsGge.Specification.SP04O3E.contDiff_cellPeriodicLift T c hT F hF hFcell
  unfold periodCharge
  rw [← intervalIntegral.integral_sub (density_intervalIntegrable hL' 0 T)
    (density_intervalIntegrable hL 0 T)]

/-- Support of the auxiliary field `ζ u + h` lies in the auxiliary cell. -/
theorem tsupport_zeta_mul_subset (ζ : ℝ → ℝ) (u : ℝ → ℂ) {c T : ℝ}
    (hζcell : tsupport ζ ⊆ Set.Ioo c (c + T)) :
    tsupport (fun y => (ζ y : ℂ) * u y) ⊆ Set.Ioo c (c + T) := by
  have hs : Function.support (fun y => (ζ y : ℂ) * u y) ⊆ tsupport ζ := fun x hx =>
    subset_tsupport ζ (fun hz => hx (by simp [hz]))
  exact (closure_minimal hs (isClosed_tsupport ζ)).trans hζcell

theorem tsupport_zeta_mul_add_subset (ζ : ℝ → ℝ) (u h : ℝ → ℂ) {c T : ℝ}
    (hζcell : tsupport ζ ⊆ Set.Ioo c (c + T)) (hhaux : tsupport h ⊆ Set.Ioo c (c + T)) :
    tsupport (fun y => (ζ y : ℂ) * u y + h y) ⊆ Set.Ioo c (c + T) := by
  have hs : Function.support (fun y => (ζ y : ℂ) * u y + h y) ⊆
      tsupport ζ ∪ tsupport h := by
    intro x hx
    by_contra hK
    rw [Set.mem_union, not_or] at hK
    have hζ0 : ζ x = 0 := image_eq_zero_of_notMem_tsupport hK.1
    have hh0 : h x = 0 := image_eq_zero_of_notMem_tsupport hK.2
    apply hx
    simp [hζ0, hh0]
  have hK : IsClosed (tsupport ζ ∪ tsupport h) := (isClosed_tsupport ζ).union (isClosed_tsupport h)
  exact (closure_minimal hs hK).trans (Set.union_subset hζcell hhaux)

/-- The single change's support lies in the auxiliary cell, given `ζ = 1` on the region. -/
theorem tsupport_subset_aux_of_zeta_one {r : Set ℝ} {ζ : ℝ → ℝ} {h : ℝ → ℂ} {c T : ℝ}
    (hζone : ∀ x ∈ closure r, ζ =ᶠ[𝓝 x] 1) (hζcell : tsupport ζ ⊆ Set.Ioo c (c + T))
    (hhsupp : Function.support h ⊆ closure r) :
    tsupport h ⊆ Set.Ioo c (c + T) := by
  have h1 : tsupport h ⊆ closure r := closure_minimal hhsupp isClosed_closure
  intro x hx
  have hζx : ζ x = 1 := (hζone x (h1 hx)).eq_of_nhds
  have hs : x ∈ Function.support ζ := by
    change ζ x ≠ 0
    rw [hζx]
    norm_num
  exact hζcell (subset_tsupport ζ hs)

end NlsGge.Specification.SP04O2B

set_option autoImplicit false

namespace NlsGge.Specification.SP04O2C

open NlsGge.InfiniteVolume NlsGge.Signed NlsGge.Hierarchy.Positive NlsGge.Specification
open NlsGge.Specification.SP04O2A NlsGge.Specification.SP04O2B
open Filter MeasureTheory
open scoped ContDiff Topology

/-- FIRST-CLAUSE IDENTITY (O2): the physical one-period increment of the relative scalar
equals the auxiliary-circle increment, for the single change `h` and the cutoff `ζ` equal to
one near `tsupport h`.  The four relative scalars are taken as their literal summability
witnesses; the identity holds for every witness. -/
theorem relativeScalar_local_identity (β : ℕ → ℝ) (a₀ a₂ : ℝ) {L a : ℝ} (hL : 0 < L)
    (u : ℝ → ℂ) (hu : ContDiff ℝ ∞ u) (huper : Function.Periodic u L)
    (h : ℝ → ℂ) (hh : ContDiff ℝ ∞ h) (hhcell : tsupport h ⊆ Set.Ioo a (a + L))
    (ζ : ℝ → ℝ) (hζc : ContDiff ℝ ∞ ζ) (hζ1 : ∀ x ∈ tsupport h, ζ =ᶠ[𝓝 x] 1)
    {auxOrigin auxPeriod : ℝ} (hAux : 0 < auxPeriod)
    (hζcell : tsupport ζ ⊆ Set.Ioo auxOrigin (auxOrigin + auxPeriod))
    (hhaux : tsupport h ⊆ Set.Ioo auxOrigin (auxOrigin + auxPeriod))
    (hsum1 : HasRelativeScalar (physicalCorrection β a₀ a₂) L
      (fun x => u x + cellPeriodicLift L a hL h x))
    (hsum0 : HasRelativeScalar (physicalCorrection β a₀ a₂) L u)
    (ht1 : HasRelativeScalar (physicalCorrection β a₀ a₂) auxPeriod
      (cellPeriodicLift auxPeriod auxOrigin hAux (fun x => (ζ x : ℂ) * u x + h x)))
    (ht0 : HasRelativeScalar (physicalCorrection β a₀ a₂) auxPeriod
      (cellPeriodicLift auxPeriod auxOrigin hAux (fun x => (ζ x : ℂ) * u x))) :
    relativeScalarOnDomain β a₀ a₂ L (fun x => u x + cellPeriodicLift L a hL h x) hsum1
        - relativeScalarOnDomain β a₀ a₂ L u hsum0 =
      relativeScalarOnDomain β a₀ a₂ auxPeriod
          (cellPeriodicLift auxPeriod auxOrigin hAux (fun x => (ζ x : ℂ) * u x + h x)) ht1
        - relativeScalarOnDomain β a₀ a₂ auxPeriod
          (cellPeriodicLift auxPeriod auxOrigin hAux (fun x => (ζ x : ℂ) * u x)) ht0 := by
  have hζu : ContDiff ℝ ∞ (fun y => (ζ y : ℂ) * u y) :=
    (Complex.ofRealCLM.contDiff.comp hζc).mul hu
  have hζh : ContDiff ℝ ∞ (fun y => (ζ y : ℂ) * u y + h y) := hζu.add hh
  have hFcell := tsupport_zeta_mul_subset ζ u hζcell
  have hF'cell := tsupport_zeta_mul_add_subset ζ u h hζcell hhaux
  have hrel : ∀ j : ℕ,
      relativeNonlinearTerm (physicalCorrection β a₀ a₂) L
          (fun y => u y + cellPeriodicLift L a hL h y) j
        - relativeNonlinearTerm (physicalCorrection β a₀ a₂) L u j =
      relativeNonlinearTerm (physicalCorrection β a₀ a₂) auxPeriod
          (cellPeriodicLift auxPeriod auxOrigin hAux (fun y => (ζ y : ℂ) * u y + h y)) j
        - relativeNonlinearTerm (physicalCorrection β a₀ a₂) auxPeriod
          (cellPeriodicLift auxPeriod auxOrigin hAux (fun y => (ζ y : ℂ) * u y)) j := by
    intro j
    rw [relNT_energy_phys _ j hL u hu h hh hhcell,
      relNT_energy_aux _ j hAux _ _ hζu hζh hFcell hF'cell]
    congr 1
    exact gen_diff
      ({ Φ := fun F x => density j F x - ‖iteratedDeriv j F x‖ ^ 2
         congr := fun F G x hF hG hjet =>
           NlsGge.Specification.SP04O3.energy_congr_of_jet (j := j) hF hG hjet
         per := fun F T hF => energy_periodic hF j
         cont := fun F hF => NlsGge.Specification.SP04O3.continuous_energy (j := j) hF })
      hL hAux u hu huper h hh hhcell ζ hζ1 hζu hζh hFcell hF'cell hhaux
  have hPC : ∀ j : ℕ,
      periodCharge j L (fun y => u y + cellPeriodicLift L a hL h y) - periodCharge j L u =
      periodCharge j auxPeriod
          (cellPeriodicLift auxPeriod auxOrigin hAux (fun y => (ζ y : ℂ) * u y + h y))
        - periodCharge j auxPeriod
          (cellPeriodicLift auxPeriod auxOrigin hAux (fun y => (ζ y : ℂ) * u y)) := by
    intro j
    rw [periodCharge_diff_phys j hL u hu h hh hhcell,
      periodCharge_diff_aux j hAux _ _ hζu hζh hFcell hF'cell]
    exact gen_diff
      ({ Φ := fun F x => density j F x
         congr := fun F G x hF hG hjet =>
           NlsGge.Specification.SP04O3.density_congr_of_jet (j := j) hF hG hjet
         per := fun F T hF => density_periodic hF j
         cont := fun F hF => NlsGge.Specification.SP04O3.continuous_density (j := j) hF })
      hL hAux u hu huper h hh hhcell ζ hζ1 hζu hζh hFcell hF'cell hhaux
  have hs1 : Summable (relativeNonlinearTerm (physicalCorrection β a₀ a₂) L
      (fun x => u x + cellPeriodicLift L a hL h x)) := hsum1
  have hs0 : Summable (relativeNonlinearTerm (physicalCorrection β a₀ a₂) L u) := hsum0
  have ht1s : Summable (relativeNonlinearTerm (physicalCorrection β a₀ a₂) auxPeriod
      (cellPeriodicLift auxPeriod auxOrigin hAux (fun x => (ζ x : ℂ) * u x + h x))) := ht1
  have ht0s : Summable (relativeNonlinearTerm (physicalCorrection β a₀ a₂) auxPeriod
      (cellPeriodicLift auxPeriod auxOrigin hAux (fun x => (ζ x : ℂ) * u x))) := ht0
  have hA := (hs1.tsum_sub hs0).symm
  have hB := (ht1s.tsum_sub ht0s).symm
  have hC : ∑' j : ℕ, (relativeNonlinearTerm (physicalCorrection β a₀ a₂) L
        (fun y => u y + cellPeriodicLift L a hL h y) j
        - relativeNonlinearTerm (physicalCorrection β a₀ a₂) L u j) =
      ∑' j : ℕ, (relativeNonlinearTerm (physicalCorrection β a₀ a₂) auxPeriod
        (cellPeriodicLift auxPeriod auxOrigin hAux (fun y => (ζ y : ℂ) * u y + h y)) j
        - relativeNonlinearTerm (physicalCorrection β a₀ a₂) auxPeriod
        (cellPeriodicLift auxPeriod auxOrigin hAux (fun y => (ζ y : ℂ) * u y)) j) :=
    tsum_congr hrel
  have hP0 := hPC 0
  have hP1 := hPC 1
  unfold relativeScalarOnDomain
  linear_combination hA + hC - hB - a₀ * hP0 - a₂ * hP1

end NlsGge.Specification.SP04O2C


set_option autoImplicit false
open NlsGge.InfiniteVolume
open NlsGge.Specification
open NlsGge.Signed
open NlsGge.Hierarchy.Positive
open Filter
open scoped ContDiff Topology

theorem relative_potential_local_increment
    {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    (B : ℝ) (hB : 0 < B) (β : ℕ → ℝ)
    (hβ : ∀ j : ℕ, |β j| ≤ B * factorialWeight p b j)
    (a₀ a₂ : ℝ) (ha₀ : 0 ≤ a₀) (ha₂ : 0 ≤ a₂)
    (hS : IsConvexReference p b (physicalCorrection β a₀ a₂))
    (s : ℝ) (hs₁ : 1 / 2 < s) (hs₂ : s < 1 - 1 / p)
    (r : CollaredRegion) {σ : ℝ} (hσ₁ : 1 < σ) (hσp : σ < p / 2)
    (ζ : ℝ → ℝ)
    (hζGevrey : NlsGge.InfiniteVolume.Analysis.IsGevrey σ ζ)
    (hζcompact : HasCompactSupport ζ)
    (hζone : ∀ x ∈ closure r.interior, ζ =ᶠ[𝓝 x] 1)
    (auxOrigin auxPeriod : ℝ) (hAuxPeriod : 0 < auxPeriod)
    (hζcell : tsupport ζ ⊆ Set.Ioo auxOrigin (auxOrigin + auxPeriod))
    (L a : ℝ) (hL : 0 < L)
    (hAcell : closure r.interior ⊆ Set.Ioo a (a + L))
    (u : ℝ → ℂ) (hu : ContDiff ℝ ∞ u)
    (huper : Function.Periodic u L)
    (cu : WeightedCircle
      (convexSobolevWeight (lt_trans (by norm_num) hp) hS s) L)
    (hcu : ∀ n : ℤ,
      (cu : ℤ → ℂ) n = periodicFourierCoeff L u n)
    (h : ℝ → ℂ) (hh : ContDiff ℝ ∞ h)
    (hhsupp : Function.support h ⊆ closure r.interior)
    (ch : WeightedCircle
      (convexSobolevWeight (lt_trans (by norm_num) hp) hS s) L)
    (hch : ∀ n : ℤ,
      (ch : ℤ → ℂ) n = cellFourierCoeff L h n) :
    let hLfield : ℝ → ℂ := cellPeriodicLift L a hL h
    let uPlusH : ℝ → ℂ := fun x => u x + hLfield x
    let zetaU : ℝ → ℂ := fun x => (ζ x : ℂ) * u x
    let zetaUPlusH : ℝ → ℂ := fun x => (ζ x : ℂ) * u x + h x
    let auxU : ℝ → ℂ := cellPeriodicLift auxPeriod auxOrigin hAuxPeriod zetaU
    let auxUPlusH : ℝ → ℂ :=
      cellPeriodicLift auxPeriod auxOrigin hAuxPeriod zetaUPlusH
    ∃ (huSum : HasRelativeScalar (physicalCorrection β a₀ a₂) L u)
      (hUPlusHSum : HasRelativeScalar (physicalCorrection β a₀ a₂) L uPlusH)
      (hAuxUSum : HasRelativeScalar (physicalCorrection β a₀ a₂) auxPeriod auxU)
      (hAuxUPlusHSum :
        HasRelativeScalar (physicalCorrection β a₀ a₂) auxPeriod auxUPlusH),
      (relativeScalarOnDomain β a₀ a₂ L uPlusH hUPlusHSum -
          relativeScalarOnDomain β a₀ a₂ L u huSum =
        relativeScalarOnDomain β a₀ a₂ auxPeriod auxUPlusH hAuxUPlusHSum -
          relativeScalarOnDomain β a₀ a₂ auxPeriod auxU hAuxUSum) ∧
      ∀ (k : ℝ → ℂ) (hk : ContDiff ℝ ∞ k)
        (hkcompact : HasCompactSupport k)
        (hkcell : tsupport k ⊆ Set.Ioo a (a + L))
        (ck : WeightedCircle
          (convexSobolevWeight (lt_trans (by norm_num) hp) hS s) L)
        (hck : ∀ n : ℤ,
          (ck : ℤ → ℂ) n = cellFourierCoeff L k n),
        Disjoint (Function.support h) (Function.support k) →
        let kLfield : ℝ → ℂ := cellPeriodicLift L a hL k
        let uPlusK : ℝ → ℂ := fun x => u x + kLfield x
        let uPlusHPlusK : ℝ → ℂ := fun x => uPlusH x + kLfield x
        ∃ (hUPlusKSum :
            HasRelativeScalar (physicalCorrection β a₀ a₂) L uPlusK)
          (hUPlusHPlusKSum :
            HasRelativeScalar (physicalCorrection β a₀ a₂) L uPlusHPlusK),
          (relativeScalarOnDomain β a₀ a₂ L uPlusHPlusK hUPlusHPlusKSum -
              relativeScalarOnDomain β a₀ a₂ L uPlusH hUPlusHSum -
              relativeScalarOnDomain β a₀ a₂ L uPlusK hUPlusKSum +
              relativeScalarOnDomain β a₀ a₂ L u huSum = 0) := by
  intro hLfield uPlusH zetaU zetaUPlusH auxU auxUPlusH
  have hhcell : tsupport h ⊆ Set.Ioo a (a + L) :=
    NlsGge.Specification.SP04O3H.tsupport_subset_of_closure_bound hhsupp hAcell
  have hus : HasRelativeScalar (physicalCorrection β a₀ a₂) L u :=
    NlsGge.Specification.SP04O3H.huSum_hasRelativeScalar hp hb β a₀ a₂ hS s hs₁ hs₂ L hL u hu
      huper cu hcu
  have hup : HasRelativeScalar (physicalCorrection β a₀ a₂) L
      (fun x => u x + cellPeriodicLift L a hL h x) :=
    NlsGge.Specification.SP04O3H.hUPlusHSum_hasRelativeScalar hp hb β a₀ a₂ hS s hs₁ hs₂ L a hL
      u hu huper cu hcu h hh hhcell ch hch
  have hau : HasRelativeScalar (physicalCorrection β a₀ a₂) auxPeriod
      (cellPeriodicLift auxPeriod auxOrigin hAuxPeriod (fun x => (ζ x : ℂ) * u x)) :=
    NlsGge.Specification.SP04O4B.auxU_hasRelativeScalar hp hb hσ₁ hσp β a₀ a₂ hS s hs₁ hs₂ ζ
      hζGevrey hζcompact auxOrigin auxPeriod hAuxPeriod hζcell L hL u hu huper cu hcu
  have hau' : HasRelativeScalar (physicalCorrection β a₀ a₂) auxPeriod
      (cellPeriodicLift auxPeriod auxOrigin hAuxPeriod (fun x => (ζ x : ℂ) * u x + h x)) :=
    NlsGge.Specification.SP04O4B.auxUPlusH_hasRelativeScalar hp hb hσ₁ hσp β a₀ a₂ hS s hs₁ hs₂ r
      ζ hζGevrey hζcompact hζone auxOrigin auxPeriod hAuxPeriod hζcell hL hAcell u hu huper cu hcu
      h hh hhsupp ch hch
  have hζ1 : ∀ x ∈ tsupport h, ζ =ᶠ[𝓝 x] 1 := fun x hx =>
    hζone x (closure_minimal hhsupp isClosed_closure hx)
  have hhaux : tsupport h ⊆ Set.Ioo auxOrigin (auxOrigin + auxPeriod) :=
    NlsGge.Specification.SP04O2B.tsupport_subset_aux_of_zeta_one hζone hζcell hhsupp
  have hid := NlsGge.Specification.SP04O2C.relativeScalar_local_identity β a₀ a₂ hL u hu huper
    h hh hhcell ζ hζGevrey.1 hζ1 hAuxPeriod hζcell hhaux hup hus hau' hau
  exact ⟨hus, hup, hau, hau', hid,
    NlsGge.Specification.SP04O3G.relative_potential_mixed_increment hp hb B hB β hβ a₀ a₂ ha₀ ha₂
      hS s hs₁ hs₂ r hσ₁ hσp ζ hζGevrey hζcompact hζone auxOrigin auxPeriod hAuxPeriod hζcell L a hL
      hAcell u hu huper cu hcu h hh hhsupp ch hch hus hup⟩

