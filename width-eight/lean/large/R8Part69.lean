import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked69 : k.sectionOK 268000000 4000000 := by native_decide
theorem part69 : k.Span 268000000 272000000 := k.section_sound checked69
#print axioms part69
end Grid91.R8
