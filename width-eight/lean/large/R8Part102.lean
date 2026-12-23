import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked102 : k.sectionOK 400000000 4000000 := by native_decide
theorem part102 : k.Span 400000000 404000000 := k.section_sound checked102
#print axioms part102
end Grid91.R8
