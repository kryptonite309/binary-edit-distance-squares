import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked51 : k.sectionOK 196000000 4000000 := by native_decide
theorem part51 : k.Span 196000000 200000000 := k.section_sound checked51
#print axioms part51
end Grid91.R8
