import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked22 : k.sectionOK 80000000 4000000 := by native_decide
theorem part22 : k.Span 80000000 84000000 := k.section_sound checked22
#print axioms part22
end Grid91.R8
