import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked11 : k.sectionOK 36000000 4000000 := by native_decide
theorem part11 : k.Span 36000000 40000000 := k.section_sound checked11
#print axioms part11
end Grid91.R8
