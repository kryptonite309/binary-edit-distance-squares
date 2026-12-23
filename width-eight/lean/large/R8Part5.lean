import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked5 : k.sectionOK 12000000 4000000 := by native_decide
theorem part5 : k.Span 12000000 16000000 := k.section_sound checked5
#print axioms part5
end Grid91.R8
