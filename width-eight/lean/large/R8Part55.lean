import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked55 : k.sectionOK 212000000 4000000 := by native_decide
theorem part55 : k.Span 212000000 216000000 := k.section_sound checked55
#print axioms part55
end Grid91.R8
