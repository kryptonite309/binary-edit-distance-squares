import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked2 : k.sectionOK 500000 3500000 := by native_decide
theorem part2 : k.Span 500000 4000000 := k.section_sound checked2
#print axioms part2
end Grid91.R8
