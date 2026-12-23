import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked62 : k.sectionOK 240000000 4000000 := by native_decide
theorem part62 : k.Span 240000000 244000000 := k.section_sound checked62
#print axioms part62
end Grid91.R8
