import NlsGge.InfiniteVolume.Hierarchy.GeneratorsVariational
import NlsGge.InfiniteVolume.Hierarchy.LocalizationParam
import NlsGge.InfiniteVolume.Hierarchy.LocalizationOperator
import NlsGge.InfiniteVolume.Hierarchy.LocalizationVariation

/-! CP7 HI-14 (static): joint smoothness of the concrete charge and generator along the two-parameter family
`u + p₁ f + p₂ g`.  The jets of the family are affine in `p`; `P_j` and the Riccati density are polynomials in the jets
(`hiGenerator_eq_eval`, `riccatiDensity_eq_eval`); the positive local charge differs from the Riccati local charge by a
parameter-independent constant (`localCharge_eq_riccati_add_const`). -/
set_option autoImplicit false
noncomputable section
open MvPolynomial MeasureTheory
open scoped ContDiff ComplexConjugate
namespace NlsGge.InfiniteVolume.Hierarchy
open NlsGge.Hierarchy.Positive

/-- the two-parameter family `u + p₁ f + p₂ g` -/
def v2 (u f g : ℝ → ℂ) (p : ℝ × ℝ) : ℝ → ℂ := fun x => u x + (p.1 : ℂ) * f x + (p.2 : ℂ) * g x

theorem v2_smooth {u f g : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (p : ℝ × ℝ) : ContDiff ℝ ∞ (v2 u f g p) :=
  (hu.add (contDiff_const.mul hf)).add (contDiff_const.mul hg)

theorem jets_v2 {u f g : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (p : ℝ × ℝ) (x : ℝ) (w : ℕ × Bool) :
    jets (v2 u f g p) (cf (v2 u f g p)) x w =
      jets u (cf u) x w + (p.1 : ℂ) * jets f (cf f) x w + (p.2 : ℂ) * jets g (cf g) x w := by
  have h : v2 u f g p = vary (vary u f p.1) g p.2 := rfl
  have hv : ContDiff ℝ ∞ (vary u f p.1) := hu.add (contDiff_const.mul hf)
  rw [h, jets_vary hv hg, jets_vary hu hf]

theorem contDiff_jets_x {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (w : ℕ × Bool) :
    ContDiff ℝ ∞ (fun x => jets f (cf f) x w) := by
  rcases w with ⟨k, b⟩
  cases b
  · simp only [jets, Bool.false_eq_true, ↓reduceIte]
    exact iteratedDeriv_smooth hf k
  · simp only [jets, ↓reduceIte, cf]
    exact iteratedDeriv_smooth (contDiff_cf hf) k

theorem contDiff_eval_v2 {u f g : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (P : JetPoly) :
    ContDiff ℝ ∞ (fun r : (ℝ × ℝ) × ℝ => eval (jets (v2 u f g r.1) (cf (v2 u f g r.1)) r.2) P) := by
  have hJ : ∀ w : ℕ × Bool, ContDiff ℝ ∞ (fun r : (ℝ × ℝ) × ℝ =>
      jets (v2 u f g r.1) (cf (v2 u f g r.1)) r.2 w) := by
    intro w
    have e : (fun r : (ℝ × ℝ) × ℝ => jets (v2 u f g r.1) (cf (v2 u f g r.1)) r.2 w) = fun r =>
        jets u (cf u) r.2 w + (r.1.1 : ℂ) * jets f (cf f) r.2 w + (r.1.2 : ℂ) * jets g (cf g) r.2 w :=
      funext fun r => jets_v2 hu hf hg r.1 r.2 w
    rw [e]
    have h2 : ContDiff ℝ ∞ (fun r : (ℝ × ℝ) × ℝ => r.2) := contDiff_snd
    have hp1 : ContDiff ℝ ∞ (fun r : (ℝ × ℝ) × ℝ => (r.1.1 : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_fst.fst)
    have hp2 : ContDiff ℝ ∞ (fun r : (ℝ × ℝ) × ℝ => (r.1.2 : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_fst.snd)
    exact ((contDiff_jets_x hu w).comp h2).add (hp1.mul ((contDiff_jets_x hf w).comp h2)) |>.add
      (hp2.mul ((contDiff_jets_x hg w).comp h2))
  induction P using MvPolynomial.induction_on with
  | C a => simpa using contDiff_const
  | add P Q hP hQ => simpa only [map_add] using hP.add hQ
  | mul_X P v hP => simpa only [map_mul, eval_X] using hP.mul (hJ v)

theorem contDiff_hiGenerator_v2 {u f g : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (j : ℕ) : ContDiff ℝ ∞ (fun r : (ℝ × ℝ) × ℝ => hiGenerator j (v2 u f g r.1) r.2) := by
  have e : (fun r : (ℝ × ℝ) × ℝ => hiGenerator j (v2 u f g r.1) r.2) = fun r =>
      -((2 : ℂ) ^ (2 * j)) * eval (jets (v2 u f g r.1) (cf (v2 u f g r.1)) r.2) (pABC (2 * j + 1)).2.1 :=
    funext fun r => hiGenerator_eq_eval (v2_smooth hu hf hg r.1) j r.2
  rw [e]
  exact contDiff_const.mul (contDiff_eval_v2 hu hf hg _)

theorem contDiff_riccati_v2 {u f g : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (j : ℕ) : ContDiff ℝ ∞ (fun r : (ℝ × ℝ) × ℝ => riccatiDensity j (v2 u f g r.1) r.2) := by
  have e : (fun r : (ℝ × ℝ) × ℝ => riccatiDensity j (v2 u f g r.1) r.2) = fun r =>
      (eval (jets (v2 u f g r.1) (cf (v2 u f g r.1)) r.2) (Fc j)).re :=
    funext fun r => riccatiDensity_eq_eval j (v2 u f g r.1) r.2
  rw [e]
  exact Complex.reCLM.contDiff.comp (contDiff_eval_v2 hu hf hg _)

theorem tsupport_lin_subset {f g : ℝ → ℂ} {a b : ℝ} (hfs : tsupport f ⊆ Set.Ioo a b)
    (hgs : tsupport g ⊆ Set.Ioo a b) (e d : ℝ) :
    tsupport (fun x => (e : ℂ) * f x + (d : ℂ) * g x) ⊆ Set.Ioo a b := by
  refine (closure_mono ?_).trans ((closure_union (s := Function.support f) (t := Function.support g)).subset.trans
    (Set.union_subset hfs hgs))
  intro x hx
  by_contra hcon
  simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hcon
  exact hx (by simp [hcon.1, hcon.2])

theorem chargeTwoParamC2_concrete (j : ℕ) : ChargeTwoParamC2 j := by
  intro u f g hu hf hg a b hab hfs hgs
  set c₀ : ℝ := (∫ x in a..b, density j u x) - ∫ x in a..b, riccatiDensity j u x with hc₀
  have hconst : ∀ p : ℝ × ℝ, (∫ x in a..b, density j (v2 u f g p) x) =
      (∫ x in a..b, riccatiDensity j (v2 u f g p) x) + c₀ := by
    intro p
    have hφs : ContDiff ℝ ∞ (fun x => (p.1 : ℂ) * f x + (p.2 : ℂ) * g x) :=
      (contDiff_const.mul hf).add (contDiff_const.mul hg)
    obtain ⟨c, hc⟩ := localCharge_eq_riccati_add_const j hu hφs hab (tsupport_lin_subset hfs hgs p.1 p.2)
    have h0 : vary u (fun x => (p.1 : ℂ) * f x + (p.2 : ℂ) * g x) 0 = u := by
      funext x; simp [vary]
    have h1 : vary u (fun x => (p.1 : ℂ) * f x + (p.2 : ℂ) * g x) 1 = v2 u f g p := by
      funext x; simp only [vary, v2]; push_cast; ring
    have e0 := hc 0
    have e1 := hc 1
    rw [h0] at e0
    rw [h1] at e1
    rw [e1]
    have : c = c₀ := by rw [hc₀]; linarith
    rw [this]
  have hF : ContDiff ℝ 2 (fun r : (ℝ × ℝ) × ℝ => riccatiDensity j (v2 u f g r.1) r.2) :=
    (contDiff_riccati_v2 hu hf hg j).of_le (by norm_num)
  have hI := contDiff_two_param_integral (fun p x => riccatiDensity j (v2 u f g p) x) hF a b
  have e : (fun p : ℝ × ℝ => ∫ x in a..b, density j (fun x => u x + (p.1 : ℂ) * f x + (p.2 : ℂ) * g x) x) =
      fun p => (∫ x in a..b, riccatiDensity j (v2 u f g p) x) + c₀ := funext hconst
  rw [e]
  exact hI.add contDiff_const

#print axioms chargeTwoParamC2_concrete

theorem pairingDerivative_concrete (j : ℕ) : PairingDerivative j := by
  intro u f g hu hf hg a b
  set Gf : (ℝ × ℝ) × ℝ → ℂ := fun r => hiGenerator j (v2 u (fun _ => 0) g r.1) r.2 with hGf
  have hG : ContDiff ℝ ∞ Gf := contDiff_hiGenerator_v2 hu contDiff_const hg j
  have hv : ∀ δ : ℝ, v2 u (fun _ => 0) g (0, δ) = fun y => u y + (δ : ℂ) * g y := by
    intro δ; funext y; simp [v2]
  set F : ℝ → ℝ → ℂ := fun δ x => starRingEnd ℂ (f x) * (Complex.I * hiGenerator j (fun y => u y + (δ : ℂ) * g y) x)
    with hF
  have hFe : (fun r : ℝ × ℝ => F r.1 r.2) = fun r =>
      starRingEnd ℂ (f r.2) * (Complex.I * Gf ((0, r.1), r.2)) := by
    funext r; simp only [hF, hGf, hv]
  have hF1 : ContDiff ℝ 1 (fun r : ℝ × ℝ => F r.1 r.2) := by
    rw [hFe]
    have hmap : ContDiff ℝ ∞ (fun r : ℝ × ℝ => (((0 : ℝ), r.1), r.2)) :=
      (contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd
    refine ContDiff.of_le (n := ∞) ?_ (by norm_num)
    exact (Complex.conjCLE.contDiff.comp (hf.comp contDiff_snd)).mul
      (contDiff_const.mul (hG.comp hmap))
  have hmain := hasFDerivAt_param_integral F hF1 a b 0
  have hd := hmain.hasDerivAt
  have hcont := continuous_paramDeriv F hF1 0
  have hval : (∫ t in a..b, paramDeriv F 0 t) 1 = ∫ t in a..b, conj (f t) * linearizedGenerator j u g t := by
    rw [ContinuousLinearMap.intervalIntegral_apply (hcont.intervalIntegrable a b)]
    refine intervalIntegral.integral_congr fun t _ => ?_
    have hs := (hasFDerivAt_param_slice F hF1 0 t).hasDerivAt
    have hGd : Differentiable ℝ (fun δ : ℝ => Complex.I * hiGenerator j (fun y => u y + (δ : ℂ) * g y) t) := by
      have e : (fun δ : ℝ => Complex.I * hiGenerator j (fun y => u y + (δ : ℂ) * g y) t) =
          fun δ => Complex.I * Gf ((0, δ), t) := by
        funext δ; simp only [hGf, hv]
      rw [e]
      have hmap : ContDiff ℝ ∞ (fun δ : ℝ => (((0 : ℝ), δ), t)) :=
        (contDiff_const.prodMk contDiff_id).prodMk contDiff_const
      exact (contDiff_const.mul (hG.comp hmap)).differentiable (by simp)
    have h2 : deriv (fun δ => F δ t) 0 = conj (f t) * linearizedGenerator j u g t := by
      have e : (fun δ => F δ t) = fun δ : ℝ => conj (f t) *
          (Complex.I * hiGenerator j (fun y => u y + (δ : ℂ) * g y) t) := rfl
      rw [e, deriv_const_mul _ (hGd 0)]
      rfl
    rw [← h2]
    exact hs.deriv.symm
  rw [hval] at hd
  exact hd

#print axioms pairingDerivative_concrete

theorem generatorVariational_proved (j : ℕ) : GeneratorVariational j :=
  generator_variational_normalization j

/-- **Formal self-adjointness of the linearization of `i P_j`, unconditional** (clause (1) is the production theorem
`generator_variational_normalization`; both regularity premises are proved above). -/
theorem linearized_selfAdjoint_unconditional (j : ℕ) (u f g : ℝ → ℂ) (hu : ContDiff ℝ ∞ u)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (a b : ℝ) (hab : a < b) (hfs : tsupport f ⊆ Set.Ioo a b)
    (hgs : tsupport g ⊆ Set.Ioo a b) :
    (∫ x in a..b, conj (f x) * linearizedGenerator j u g x).re =
      (∫ x in a..b, conj (g x) * linearizedGenerator j u f x).re :=
  linearized_selfAdjoint j (generatorVariational_proved j) (chargeTwoParamC2_concrete j)
    (pairingDerivative_concrete j) u f g hu hf hg a b hab hfs hgs

#print axioms linearized_selfAdjoint_unconditional


/-- The averaged linearization `L_{q,r} f = ∫₀¹ D𝓗(r + θ(q−r))[f] dθ`, `𝓗 = i P_j`. -/
def avgLinearization (j : ℕ) (q r f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ θ in (0 : ℝ)..1, linearizedGenerator j (fun y => r y + (θ : ℂ) * (q y - r y)) f x

/-- **Fundamental theorem of calculus for `𝓗 = i P_j`**: `i (P_j(q) − P_j(r)) = L_{q,r}(q − r)`. -/
theorem generator_difference_eq_avgLinearization (j : ℕ) {q r : ℝ → ℂ} (hq : ContDiff ℝ ∞ q)
    (hr : ContDiff ℝ ∞ r) (x : ℝ) :
    Complex.I * (hiGenerator j q x - hiGenerator j r x) =
      avgLinearization j q r (fun y => q y - r y) x := by
  set w : ℝ → ℂ := fun y => q y - r y with hw
  have hws : ContDiff ℝ ∞ w := hq.sub hr
  set φ : ℝ → ℂ := fun θ => Complex.I * hiGenerator j (fun y => r y + (θ : ℂ) * w y) x with hφ
  have hv : ∀ θ : ℝ, v2 r w (fun _ => 0) (θ, 0) = fun y => r y + (θ : ℂ) * w y := by
    intro θ; funext y; simp [v2]
  have hφs : ContDiff ℝ ∞ φ := by
    have h0 : ContDiff ℝ ∞ (fun _ : ℝ => (0 : ℂ)) := contDiff_const
    have hG := contDiff_hiGenerator_v2 hr hws h0 j
    have e : φ = fun θ => Complex.I * hiGenerator j (v2 r w (fun _ => 0) (θ, 0)) x := by
      funext θ; simp only [hφ, hv]
    rw [e]
    have hmap : ContDiff ℝ ∞ (fun θ : ℝ => ((θ, (0 : ℝ)), x)) :=
      (contDiff_id.prodMk contDiff_const).prodMk contDiff_const
    have h2 := hG.comp hmap
    exact contDiff_const.mul h2
  have hder : ∀ θ : ℝ, HasDerivAt φ (linearizedGenerator j (fun y => r y + (θ : ℂ) * w y) w x) θ := by
    intro θ
    have hd : DifferentiableAt ℝ φ θ := (hφs.differentiable (by simp)) θ
    have h1 : linearizedGenerator j (fun y => r y + (θ : ℂ) * w y) w x = deriv φ θ := by
      unfold linearizedGenerator
      have e : (fun ε : ℝ => Complex.I * hiGenerator j (fun y => (r y + (θ : ℂ) * w y) + (ε : ℂ) * w y) x) =
          fun ε => φ (θ + ε) := by
        funext ε; simp only [hφ]; congr 3; funext y; push_cast; ring
      rw [e]
      have h0 : HasDerivAt φ (deriv φ θ) (θ + 0) := by simpa using hd.hasDerivAt
      exact (h0.comp_const_add θ 0).deriv
    rw [h1]; exact hd.hasDerivAt
  have hint : IntervalIntegrable (fun θ : ℝ => linearizedGenerator j (fun y => r y + (θ : ℂ) * w y) w x) volume 0 1 := by
    have : (fun θ : ℝ => linearizedGenerator j (fun y => r y + (θ : ℂ) * w y) w x) = deriv φ := by
      funext θ; exact (hder θ).deriv.symm
    rw [this]
    exact ((contDiff_infty_iff_deriv.mp hφs).2.continuous).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hder θ) hint
  unfold avgLinearization
  rw [hftc]
  simp only [hφ]
  have e0 : (fun y => r y + ((0 : ℝ) : ℂ) * w y) = r := by funext y; simp
  have e1 : (fun y => r y + ((1 : ℝ) : ℂ) * w y) = q := by funext y; simp [hw]
  rw [e0, e1]
  ring

/-- **`w_t = J₀ L_{u,v} w`** with `J₀ = ·(−i)`, `w = u − v`, for solutions `u_t = P_j(u)`, `v_t = P_j(v)`. -/
theorem difference_flow_eq (j : ℕ) {u v : ℝ → ℝ → ℂ} {t : ℝ}
    (hu : ContDiff ℝ ∞ (u t)) (hv : ContDiff ℝ ∞ (v t)) (x : ℝ)
    (hut : HasDerivAt (fun s => u s x) (hiGenerator j (u t) x) t)
    (hvt : HasDerivAt (fun s => v s x) (hiGenerator j (v t) x) t) :
    HasDerivAt (fun s => u s x - v s x)
      (-Complex.I * avgLinearization j (u t) (v t) (fun y => u t y - v t y) x) t := by
  have h := hut.sub hvt
  have e : -Complex.I * avgLinearization j (u t) (v t) (fun y => u t y - v t y) x =
      hiGenerator j (u t) x - hiGenerator j (v t) x := by
    rw [← generator_difference_eq_avgLinearization j hu hv x]
    rw [← mul_assoc, show -Complex.I * Complex.I = 1 by simp]
    ring
  rw [e]; exact h

#print axioms generator_difference_eq_avgLinearization
#print axioms difference_flow_eq


end NlsGge.InfiniteVolume.Hierarchy
