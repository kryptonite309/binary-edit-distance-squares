import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked98 : k.sectionOK 384000000 4000000 := by native_decide
theorem part98 : k.Span 384000000 388000000 := k.section_sound checked98
#print axioms part98
end Grid91.R8
