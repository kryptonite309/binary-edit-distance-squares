import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked42 : k.sectionOK 160000000 4000000 := by native_decide
theorem part42 : k.Span 160000000 164000000 := k.section_sound checked42
#print axioms part42
end Grid91.R8
