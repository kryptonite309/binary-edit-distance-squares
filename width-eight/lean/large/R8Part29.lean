import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked29 : k.sectionOK 108000000 4000000 := by native_decide
theorem part29 : k.Span 108000000 112000000 := k.section_sound checked29
#print axioms part29
end Grid91.R8
