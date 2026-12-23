import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked64 : k.sectionOK 248000000 4000000 := by native_decide
theorem part64 : k.Span 248000000 252000000 := k.section_sound checked64
#print axioms part64
end Grid91.R8
