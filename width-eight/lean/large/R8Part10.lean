import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked10 : k.sectionOK 32000000 4000000 := by native_decide
theorem part10 : k.Span 32000000 36000000 := k.section_sound checked10
#print axioms part10
end Grid91.R8
