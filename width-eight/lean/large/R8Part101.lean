import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked101 : k.sectionOK 396000000 4000000 := by native_decide
theorem part101 : k.Span 396000000 400000000 := k.section_sound checked101
#print axioms part101
end Grid91.R8
