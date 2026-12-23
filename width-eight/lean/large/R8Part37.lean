import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked37 : k.sectionOK 140000000 4000000 := by native_decide
theorem part37 : k.Span 140000000 144000000 := k.section_sound checked37
#print axioms part37
end Grid91.R8
