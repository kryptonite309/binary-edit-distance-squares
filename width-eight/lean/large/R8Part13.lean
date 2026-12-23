import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked13 : k.sectionOK 44000000 4000000 := by native_decide
theorem part13 : k.Span 44000000 48000000 := k.section_sound checked13
#print axioms part13
end Grid91.R8
