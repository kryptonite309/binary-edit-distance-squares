import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked75 : k.sectionOK 292000000 4000000 := by native_decide
theorem part75 : k.Span 292000000 296000000 := k.section_sound checked75
#print axioms part75
end Grid91.R8
