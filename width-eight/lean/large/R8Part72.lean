import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked72 : k.sectionOK 280000000 4000000 := by native_decide
theorem part72 : k.Span 280000000 284000000 := k.section_sound checked72
#print axioms part72
end Grid91.R8
