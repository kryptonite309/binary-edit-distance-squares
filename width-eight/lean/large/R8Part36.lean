import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked36 : k.sectionOK 136000000 4000000 := by native_decide
theorem part36 : k.Span 136000000 140000000 := k.section_sound checked36
#print axioms part36
end Grid91.R8
