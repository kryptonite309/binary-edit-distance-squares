import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked56 : k.sectionOK 216000000 4000000 := by native_decide
theorem part56 : k.Span 216000000 220000000 := k.section_sound checked56
#print axioms part56
end Grid91.R8
