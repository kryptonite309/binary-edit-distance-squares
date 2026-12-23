import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked113 : k.sectionOK 444000000 4000000 := by native_decide
theorem part113 : k.Span 444000000 448000000 := k.section_sound checked113
#print axioms part113
end Grid91.R8
