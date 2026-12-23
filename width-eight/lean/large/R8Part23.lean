import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked23 : k.sectionOK 84000000 4000000 := by native_decide
theorem part23 : k.Span 84000000 88000000 := k.section_sound checked23
#print axioms part23
end Grid91.R8
