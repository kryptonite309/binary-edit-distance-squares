import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked59 : k.sectionOK 228000000 4000000 := by native_decide
theorem part59 : k.Span 228000000 232000000 := k.section_sound checked59
#print axioms part59
end Grid91.R8
