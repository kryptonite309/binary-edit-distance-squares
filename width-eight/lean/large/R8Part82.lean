import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked82 : k.sectionOK 320000000 4000000 := by native_decide
theorem part82 : k.Span 320000000 324000000 := k.section_sound checked82
#print axioms part82
end Grid91.R8
