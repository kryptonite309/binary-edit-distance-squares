import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked84 : k.sectionOK 328000000 4000000 := by native_decide
theorem part84 : k.Span 328000000 332000000 := k.section_sound checked84
#print axioms part84
end Grid91.R8
