import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked4 : k.sectionOK 8000000 4000000 := by native_decide
theorem part4 : k.Span 8000000 12000000 := k.section_sound checked4
#print axioms part4
end Grid91.R8
