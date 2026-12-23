import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked76 : k.sectionOK 296000000 4000000 := by native_decide
theorem part76 : k.Span 296000000 300000000 := k.section_sound checked76
#print axioms part76
end Grid91.R8
