import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked48 : k.sectionOK 184000000 4000000 := by native_decide
theorem part48 : k.Span 184000000 188000000 := k.section_sound checked48
#print axioms part48
end Grid91.R8
