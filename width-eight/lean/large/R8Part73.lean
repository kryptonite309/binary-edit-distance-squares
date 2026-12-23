import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked73 : k.sectionOK 284000000 4000000 := by native_decide
theorem part73 : k.Span 284000000 288000000 := k.section_sound checked73
#print axioms part73
end Grid91.R8
