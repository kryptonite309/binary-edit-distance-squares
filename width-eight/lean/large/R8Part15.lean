import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked15 : k.sectionOK 52000000 4000000 := by native_decide
theorem part15 : k.Span 52000000 56000000 := k.section_sound checked15
#print axioms part15
end Grid91.R8
