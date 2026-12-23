import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked0 : k.sectionOK 0 32768 := by native_decide
theorem part0 : k.Span 0 32768 := k.section_sound checked0
#print axioms part0
end Grid91.R8
