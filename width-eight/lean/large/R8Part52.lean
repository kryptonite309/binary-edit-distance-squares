import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked52 : k.sectionOK 200000000 4000000 := by native_decide
theorem part52 : k.Span 200000000 204000000 := k.section_sound checked52
#print axioms part52
end Grid91.R8
