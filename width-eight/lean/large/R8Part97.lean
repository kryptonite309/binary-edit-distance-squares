import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked97 : k.sectionOK 380000000 4000000 := by native_decide
theorem part97 : k.Span 380000000 384000000 := k.section_sound checked97
#print axioms part97
end Grid91.R8
