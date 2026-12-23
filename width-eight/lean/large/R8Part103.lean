import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked103 : k.sectionOK 404000000 4000000 := by native_decide
theorem part103 : k.Span 404000000 408000000 := k.section_sound checked103
#print axioms part103
end Grid91.R8
