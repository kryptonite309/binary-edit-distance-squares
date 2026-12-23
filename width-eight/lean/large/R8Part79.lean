import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked79 : k.sectionOK 308000000 4000000 := by native_decide
theorem part79 : k.Span 308000000 312000000 := k.section_sound checked79
#print axioms part79
end Grid91.R8
