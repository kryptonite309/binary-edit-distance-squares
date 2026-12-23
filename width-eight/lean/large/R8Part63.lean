import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked63 : k.sectionOK 244000000 4000000 := by native_decide
theorem part63 : k.Span 244000000 248000000 := k.section_sound checked63
#print axioms part63
end Grid91.R8
