import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked30 : k.sectionOK 112000000 4000000 := by native_decide
theorem part30 : k.Span 112000000 116000000 := k.section_sound checked30
#print axioms part30
end Grid91.R8
