import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked89 : k.sectionOK 348000000 4000000 := by native_decide
theorem part89 : k.Span 348000000 352000000 := k.section_sound checked89
#print axioms part89
end Grid91.R8
