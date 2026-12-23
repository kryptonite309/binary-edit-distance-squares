import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked53 : k.sectionOK 204000000 4000000 := by native_decide
theorem part53 : k.Span 204000000 208000000 := k.section_sound checked53
#print axioms part53
end Grid91.R8
