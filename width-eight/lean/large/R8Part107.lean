import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked107 : k.sectionOK 420000000 4000000 := by native_decide
theorem part107 : k.Span 420000000 424000000 := k.section_sound checked107
#print axioms part107
end Grid91.R8
