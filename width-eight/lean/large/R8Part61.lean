import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked61 : k.sectionOK 236000000 4000000 := by native_decide
theorem part61 : k.Span 236000000 240000000 := k.section_sound checked61
#print axioms part61
end Grid91.R8
