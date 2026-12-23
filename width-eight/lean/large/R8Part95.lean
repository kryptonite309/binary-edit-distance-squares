import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked95 : k.sectionOK 372000000 4000000 := by native_decide
theorem part95 : k.Span 372000000 376000000 := k.section_sound checked95
#print axioms part95
end Grid91.R8
