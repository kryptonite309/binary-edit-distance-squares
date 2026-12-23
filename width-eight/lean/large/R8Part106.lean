import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked106 : k.sectionOK 416000000 4000000 := by native_decide
theorem part106 : k.Span 416000000 420000000 := k.section_sound checked106
#print axioms part106
end Grid91.R8
