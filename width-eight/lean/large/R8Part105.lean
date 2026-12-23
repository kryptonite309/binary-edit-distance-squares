import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked105 : k.sectionOK 412000000 4000000 := by native_decide
theorem part105 : k.Span 412000000 416000000 := k.section_sound checked105
#print axioms part105
end Grid91.R8
