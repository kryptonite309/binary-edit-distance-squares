import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked94 : k.sectionOK 368000000 4000000 := by native_decide
theorem part94 : k.Span 368000000 372000000 := k.section_sound checked94
#print axioms part94
end Grid91.R8
