import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked24 : k.sectionOK 88000000 4000000 := by native_decide
theorem part24 : k.Span 88000000 92000000 := k.section_sound checked24
#print axioms part24
end Grid91.R8
