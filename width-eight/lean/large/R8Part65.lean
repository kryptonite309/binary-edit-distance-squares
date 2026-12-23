import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked65 : k.sectionOK 252000000 4000000 := by native_decide
theorem part65 : k.Span 252000000 256000000 := k.section_sound checked65
#print axioms part65
end Grid91.R8
