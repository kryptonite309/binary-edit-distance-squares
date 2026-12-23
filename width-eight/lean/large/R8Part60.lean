import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked60 : k.sectionOK 232000000 4000000 := by native_decide
theorem part60 : k.Span 232000000 236000000 := k.section_sound checked60
#print axioms part60
end Grid91.R8
