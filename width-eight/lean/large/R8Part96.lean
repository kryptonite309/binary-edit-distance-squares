import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked96 : k.sectionOK 376000000 4000000 := by native_decide
theorem part96 : k.Span 376000000 380000000 := k.section_sound checked96
#print axioms part96
end Grid91.R8
