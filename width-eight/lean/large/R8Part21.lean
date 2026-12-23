import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked21 : k.sectionOK 76000000 4000000 := by native_decide
theorem part21 : k.Span 76000000 80000000 := k.section_sound checked21
#print axioms part21
end Grid91.R8
