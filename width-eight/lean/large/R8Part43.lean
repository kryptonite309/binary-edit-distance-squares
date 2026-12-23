import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked43 : k.sectionOK 164000000 4000000 := by native_decide
theorem part43 : k.Span 164000000 168000000 := k.section_sound checked43
#print axioms part43
end Grid91.R8
