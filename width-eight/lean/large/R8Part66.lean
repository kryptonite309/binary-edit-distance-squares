import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked66 : k.sectionOK 256000000 4000000 := by native_decide
theorem part66 : k.Span 256000000 260000000 := k.section_sound checked66
#print axioms part66
end Grid91.R8
