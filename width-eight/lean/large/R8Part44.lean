import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked44 : k.sectionOK 168000000 4000000 := by native_decide
theorem part44 : k.Span 168000000 172000000 := k.section_sound checked44
#print axioms part44
end Grid91.R8
