import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked26 : k.sectionOK 96000000 4000000 := by native_decide
theorem part26 : k.Span 96000000 100000000 := k.section_sound checked26
#print axioms part26
end Grid91.R8
