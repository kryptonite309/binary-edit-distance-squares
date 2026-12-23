import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked38 : k.sectionOK 144000000 4000000 := by native_decide
theorem part38 : k.Span 144000000 148000000 := k.section_sound checked38
#print axioms part38
end Grid91.R8
