import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked40 : k.sectionOK 152000000 4000000 := by native_decide
theorem part40 : k.Span 152000000 156000000 := k.section_sound checked40
#print axioms part40
end Grid91.R8
