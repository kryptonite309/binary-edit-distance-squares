import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked71 : k.sectionOK 276000000 4000000 := by native_decide
theorem part71 : k.Span 276000000 280000000 := k.section_sound checked71
#print axioms part71
end Grid91.R8
