import NlsGge.InfiniteVolume.Nls.BorelClassAveraged
import NlsGge.InfiniteVolume.Nls.Uniqueness

/-!
# NS-07 helper: evaluation at every real time is injective on the Borel class

Members of the class lie in the averaged-energy class (`mem_borelPathClass_inAveragedEnergyClass`),
and certified NS-01 gives uniqueness from one time slice.
-/

noncomputable section
namespace NlsGge.InfiniteVolume.Nls
open NlsGge.InfiniteVolume

theorem evaluate_injOn_borelPathClass (p a b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (ha₀ : p / 2 < a) (ha₁ : a < p - 1) (t : ℝ) :
    Set.InjOn (evaluate t) (borelPathClass p a b) := fun u hu v hv h =>
  eq_of_same_field_averagedEnergy p a b hp hb ha₀ ha₁ u v
    (mem_borelPathClass_inAveragedEnergyClass p a b u hu)
    (mem_borelPathClass_inAveragedEnergyClass p a b v hv) t h

end NlsGge.InfiniteVolume.Nls
