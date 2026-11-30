import NlsGge.InfiniteVolume.Nls.BorelClasses

/-! # DEF-NS-DOMAIN: the canonical field domain and the time-zero inverse

CP7 DEF-NS-DOMAIN (`spec/DEFINITION_REGISTRY.md`): `𝒟_{p,a,b} = e₀(𝒫_{p,a,b})` and `Ψ_{p,a,b}` the
inverse of `e₀` restricted to the class.  The definitions use only admitted objects (`evaluate`,
`borelPathClass`, `SmoothLocal`).  `trajectory` is the inverse on the domain, extended by the zero
smooth path outside it (the Borel extension of NS-13, chosen so that the map is total).  That
`trajectory` is a genuine two-sided inverse is the theorem NS-03, not part of this definition.
-/

noncomputable section
open NlsGge.InfiniteVolume

namespace NlsGge.InfiniteVolume.Nls

/-- The zero smooth path. -/
def zeroNlsPath : SmoothNlsPath := ⟨fun _ => 0, contDiff_const⟩

/-- `𝒟_{p,a,b} = e₀(𝒫_{p,a,b})`. -/
def canonicalDomain (p a b : ℝ) : Set SmoothLocal :=
  evaluate 0 '' borelPathClass p a b

open scoped Classical in
/-- `Ψ_{p,a,b}`: on the domain a path of the class with this time-zero field (unique once
evaluation is injective on the class, NS-07); the zero path outside the domain. -/
def trajectory (p a b : ℝ) (v : SmoothLocal) : SmoothNlsPath :=
  if h : v ∈ canonicalDomain p a b then Classical.choose h else zeroNlsPath

end NlsGge.InfiniteVolume.Nls
