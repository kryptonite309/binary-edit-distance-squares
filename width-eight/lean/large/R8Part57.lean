import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked57 : k.sectionOK 220000000 4000000 := by native_decide
theorem part57 : k.Span 220000000 224000000 := k.section_sound checked57
#print axioms part57
end Grid91.R8
