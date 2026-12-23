import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked81 : k.sectionOK 316000000 4000000 := by native_decide
theorem part81 : k.Span 316000000 320000000 := k.section_sound checked81
#print axioms part81
end Grid91.R8
