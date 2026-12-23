import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked93 : k.sectionOK 364000000 4000000 := by native_decide
theorem part93 : k.Span 364000000 368000000 := k.section_sound checked93
#print axioms part93
end Grid91.R8
