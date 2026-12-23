import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked90 : k.sectionOK 352000000 4000000 := by native_decide
theorem part90 : k.Span 352000000 356000000 := k.section_sound checked90
#print axioms part90
end Grid91.R8
