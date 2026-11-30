import NlsGge.InfiniteVolume.Hierarchy.TemporalJetEvolution

/-!
# The concrete normalized temporal derivation on spatial jet polynomials

HI-09: when a time derivative hits a polynomial coefficient, substitution of
the actual hierarchy equation and its spatial derivatives yields another finite
jet polynomial. No temporal coefficient identity is assumed here.
-/
set_option autoImplicit false
noncomputable section
open MvPolynomial
open scoped ContDiff ComplexConjugate

namespace NlsGge.InfiniteVolume.Hierarchy.TemporalSupport
open CP7HI09Probe

/-- The two normalized independent-field evolution polynomials. -/
def evolutionPoly (j : ℕ) (b : Bool) : JetPoly :=
  if b then C ((2 : ℂ) ^ (2 * j)) * (pABC (2 * j + 1)).2.2
  else -C ((2 : ℂ) ^ (2 * j)) * (pABC (2 * j + 1)).2.1

/-- Temporal differentiation of a spatial jet is the corresponding spatial
derivative of the literal normalized evolution polynomial. -/
def timeJetDer (j : ℕ) : Derivation ℂ JetPoly JetPoly :=
  mkDerivation ℂ (fun v => (jetDer^[v.1]) (evolutionPoly j v.2))

theorem timeJetDer_X (j : ℕ) (v : ℕ × Bool) :
    timeJetDer j (X v) = (jetDer^[v.1]) (evolutionPoly j v.2) :=
  mkDerivation_X _ _ _

theorem timeJetDer_C (j : ℕ) (c : ℂ) : timeJetDer j (C c) = 0 := by
  rw [← MvPolynomial.algebraMap_eq]
  exact (timeJetDer j).map_algebraMap c

/-- The concrete temporal and spatial derivations commute on every finite
polynomial; the identity holds before evaluation at any field. -/
theorem timeJetDer_jetDer (j : ℕ) (P : JetPoly) :
    timeJetDer j (jetDer P) = jetDer (timeJetDer j P) := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [jetDer_C, timeJetDer_C, map_zero, map_zero]
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P v hP =>
    have hv : timeJetDer j (jetDer (X v)) = jetDer (timeJetDer j (X v)) := by
      rw [jetDer_X, timeJetDer_X, timeJetDer_X, Function.iterate_succ_apply']
    simp only [Derivation.leibniz, smul_eq_mul, map_add, hP, hv]
    ring

theorem jetDer_iterate_tau (P : JetPoly) (k : ℕ) :
    (jetDer^[k]) (τc P) = τc ((jetDer^[k]) P) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, τc_jetDer]

/-- The literal normalized r evolution is the real-reduction conjugate of
the normalized q evolution, including its sign and power of two. -/
theorem evolutionPoly_tau (j : ℕ) : τc (evolutionPoly j false) = evolutionPoly j true := by
  simp only [evolutionPoly, Bool.false_eq_true, ite_false, ite_true,
    map_mul, map_neg, map_pow, map_ofNat, (τc_pABC (2 * j + 1)).2.1]
  ring

theorem eval_evolutionPoly_false {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u)
    (j : ℕ) (x : ℝ) :
    eval (jets u (cf u) x) (evolutionPoly j false) = hiGenerator j u x := by
  rw [hiGenerator_eq_eval hu]
  simp only [evolutionPoly, Bool.false_eq_true, ite_false, map_mul, map_neg, eval_C]

/-- Every spatial derivative of an evaluated polynomial is the evaluation of
the corresponding spatial polynomial derivative. Differentiability precedes deriv. -/
theorem iteratedDeriv_eval_jetPoly {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u)
    (P : JetPoly) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun y => eval (jets u (cf u) y) P) x =
      eval (jets u (cf u) x) ((jetDer^[k]) P) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv k (fun y => eval (jets u (cf u) y) P) =
      (fun y => eval (jets u (cf u) y) ((jetDer^[k]) P)) from funext ih,
        (hasDerivAt_eval_jets u (cf u) hu (contDiff_cf hu) _ x).deriv,
        Function.iterate_succ_apply']

/-- Each actual spatial jet along a coordinate-update curve satisfies the
equation obtained by differentiating the genuine normalized generator. -/
theorem hasDerivAt_update_spatial_jet {S : Finset ℕ}
    {u : (S → ℝ) → ℝ → ℂ} (hu : IsJointSolution S u)
    (j : S) (k : ℕ) (t : S → ℝ) (x : ℝ) :
    HasDerivAt (fun s => iteratedDeriv k (u (Function.update t j s)) x)
      (iteratedDeriv k (hiGenerator j.val (u t)) x) (t j) := by
  have hf : ContDiff ℝ ∞ (fun s => iteratedDeriv k (u s) x) :=
    (contDiff_spatial_jet hu.1 k).comp (f := fun s : S → ℝ => (s, x))
      (contDiff_id.prodMk contDiff_const)
  have h := ((hf.differentiable (by simp) t).hasFDerivAt.comp_hasDerivAt_of_eq
    (t j) (hasDerivAt_update t j (t j)) (by simp : t = Function.update t j (t j)))
  change HasDerivAt _ (timeDerivative j (fun s => iteratedDeriv k (u s) x) t) _ at h
  rw [timeDerivative_spatial_jet hu] at h
  exact h

/-- The normalized evolution polynomial supplies every temporal derivative
of every q/r jet on the actual real reduction. -/
theorem hasDerivAt_update_jet {S : Finset ℕ}
    {u : (S → ℝ) → ℝ → ℂ} (hu : IsJointSolution S u)
    (j : S) (v : ℕ × Bool) (t : S → ℝ) (x : ℝ) :
    HasDerivAt (fun s => jets (u (Function.update t j s))
      (cf (u (Function.update t j s))) x v)
        (eval (jets (u t) (cf (u t)) x) ((jetDer^[v.1]) (evolutionPoly j.val v.2))) (t j) := by
  have hslice (s : S → ℝ) : ContDiff ℝ ∞ (u s) :=
    hu.1.comp (contDiff_const.prodMk contDiff_id)
  have hgen : hiGenerator j.val (u t) =
      fun y => eval (jets (u t) (cf (u t)) y) (evolutionPoly j.val false) :=
    funext (fun y => (eval_evolutionPoly_false (hslice t) j.val y).symm)
  have hd := hasDerivAt_update_spatial_jet hu j v.1 t x
  rw [hgen, iteratedDeriv_eval_jetPoly (hslice t)] at hd
  rcases v with ⟨k, b⟩
  cases b with
  | false => simpa only [jets, Bool.false_eq_true, ite_false] using hd
  | true =>
    have he : (fun s => jets (u (Function.update t j s))
        (cf (u (Function.update t j s))) x (k, true)) =
        fun s => conj (iteratedDeriv k (u (Function.update t j s)) x) := by
      funext s
      exact congrFun (iteratedDeriv_conj _ (hslice _) k) x
    rw [he, ← evolutionPoly_tau, jetDer_iterate_tau,
      eval_τc _ (jets_swap (hslice t) x)]
    exact hd.star

/-- The full polynomial chain rule for the concrete temporal derivation.
This realizes the coefficient-differentiation branch of the mixed induction. -/
theorem hasDerivAt_update_eval_jetPoly {S : Finset ℕ}
    {u : (S → ℝ) → ℝ → ℂ} (hu : IsJointSolution S u)
    (j : S) (P : JetPoly) (t : S → ℝ) (x : ℝ) :
    HasDerivAt (fun s => eval (jets (u (Function.update t j s))
      (cf (u (Function.update t j s))) x) P)
        (eval (jets (u t) (cf (u t)) x) (timeJetDer j.val P)) (t j) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp only [eval_C, timeJetDer_C, map_zero]
    exact hasDerivAt_const (t j) c
  | add P Q hP hQ =>
    simp only [map_add]
    exact hP.add hQ
  | mul_X P v hP =>
    simp only [map_mul, eval_X, Derivation.leibniz, smul_eq_mul, map_add, timeJetDer_X]
    convert hP.mul (hasDerivAt_update_jet hu j v t x) using 1
    · rw [show Function.update t j (t j) = t from by simp]
      ring

end NlsGge.InfiniteVolume.Hierarchy.TemporalSupport
