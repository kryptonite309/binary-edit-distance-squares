import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked33 : k.sectionOK 124000000 4000000 := by native_decide
theorem part33 : k.Span 124000000 128000000 := k.section_sound checked33
#print axioms part33
end Grid91.R8
