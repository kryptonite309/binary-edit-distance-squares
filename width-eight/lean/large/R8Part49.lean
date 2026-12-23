import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked49 : k.sectionOK 188000000 4000000 := by native_decide
theorem part49 : k.Span 188000000 192000000 := k.section_sound checked49
#print axioms part49
end Grid91.R8
