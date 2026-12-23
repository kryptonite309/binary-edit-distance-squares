import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked6 : k.sectionOK 16000000 4000000 := by native_decide
theorem part6 : k.Span 16000000 20000000 := k.section_sound checked6
#print axioms part6
end Grid91.R8
