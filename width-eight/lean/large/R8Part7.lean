import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked7 : k.sectionOK 20000000 4000000 := by native_decide
theorem part7 : k.Span 20000000 24000000 := k.section_sound checked7
#print axioms part7
end Grid91.R8
