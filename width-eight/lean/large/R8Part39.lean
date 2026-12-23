import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked39 : k.sectionOK 148000000 4000000 := by native_decide
theorem part39 : k.Span 148000000 152000000 := k.section_sound checked39
#print axioms part39
end Grid91.R8
