import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked3 : k.sectionOK 4000000 4000000 := by native_decide
theorem part3 : k.Span 4000000 8000000 := k.section_sound checked3
#print axioms part3
end Grid91.R8
