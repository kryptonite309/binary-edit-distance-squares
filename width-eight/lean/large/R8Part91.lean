import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked91 : k.sectionOK 356000000 4000000 := by native_decide
theorem part91 : k.Span 356000000 360000000 := k.section_sound checked91
#print axioms part91
end Grid91.R8
