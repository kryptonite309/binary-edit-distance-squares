import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked12 : k.sectionOK 40000000 4000000 := by native_decide
theorem part12 : k.Span 40000000 44000000 := k.section_sound checked12
#print axioms part12
end Grid91.R8
