import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked104 : k.sectionOK 408000000 4000000 := by native_decide
theorem part104 : k.Span 408000000 412000000 := k.section_sound checked104
#print axioms part104
end Grid91.R8
