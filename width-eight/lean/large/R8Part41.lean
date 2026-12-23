import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked41 : k.sectionOK 156000000 4000000 := by native_decide
theorem part41 : k.Span 156000000 160000000 := k.section_sound checked41
#print axioms part41
end Grid91.R8
