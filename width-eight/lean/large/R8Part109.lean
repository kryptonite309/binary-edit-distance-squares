import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked109 : k.sectionOK 428000000 4000000 := by native_decide
theorem part109 : k.Span 428000000 432000000 := k.section_sound checked109
#print axioms part109
end Grid91.R8
