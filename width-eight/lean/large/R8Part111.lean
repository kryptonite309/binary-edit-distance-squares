import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked111 : k.sectionOK 436000000 4000000 := by native_decide
theorem part111 : k.Span 436000000 440000000 := k.section_sound checked111
#print axioms part111
end Grid91.R8
