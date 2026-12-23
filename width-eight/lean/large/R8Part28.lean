import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked28 : k.sectionOK 104000000 4000000 := by native_decide
theorem part28 : k.Span 104000000 108000000 := k.section_sound checked28
#print axioms part28
end Grid91.R8
