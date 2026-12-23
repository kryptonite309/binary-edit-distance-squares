import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked47 : k.sectionOK 180000000 4000000 := by native_decide
theorem part47 : k.Span 180000000 184000000 := k.section_sound checked47
#print axioms part47
end Grid91.R8
