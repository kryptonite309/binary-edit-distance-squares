import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked16 : k.sectionOK 56000000 4000000 := by native_decide
theorem part16 : k.Span 56000000 60000000 := k.section_sound checked16
#print axioms part16
end Grid91.R8
