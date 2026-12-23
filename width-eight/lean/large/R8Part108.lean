import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked108 : k.sectionOK 424000000 4000000 := by native_decide
theorem part108 : k.Span 424000000 428000000 := k.section_sound checked108
#print axioms part108
end Grid91.R8
