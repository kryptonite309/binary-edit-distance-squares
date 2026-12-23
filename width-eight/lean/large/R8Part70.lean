import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked70 : k.sectionOK 272000000 4000000 := by native_decide
theorem part70 : k.Span 272000000 276000000 := k.section_sound checked70
#print axioms part70
end Grid91.R8
