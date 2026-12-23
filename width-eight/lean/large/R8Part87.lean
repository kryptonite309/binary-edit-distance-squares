import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked87 : k.sectionOK 340000000 4000000 := by native_decide
theorem part87 : k.Span 340000000 344000000 := k.section_sound checked87
#print axioms part87
end Grid91.R8
