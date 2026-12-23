import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked99 : k.sectionOK 388000000 4000000 := by native_decide
theorem part99 : k.Span 388000000 392000000 := k.section_sound checked99
#print axioms part99
end Grid91.R8
