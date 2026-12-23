import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked74 : k.sectionOK 288000000 4000000 := by native_decide
theorem part74 : k.Span 288000000 292000000 := k.section_sound checked74
#print axioms part74
end Grid91.R8
