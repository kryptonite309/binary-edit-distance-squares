import F4Start
import F4Part0


namespace Grid91.F4
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem coverage : k.Span 0 7242 :=
  part0
theorem lower : (691 : ℝ) / 2500 < Edit91.C91 := reduce_bound initial coverage
#print axioms lower
#print axioms Edit91.converges
end Grid91.F4
