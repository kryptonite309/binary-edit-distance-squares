import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked88 : k.sectionOK 344000000 4000000 := by native_decide
theorem part88 : k.Span 344000000 348000000 := k.section_sound checked88
#print axioms part88
end Grid91.R8
