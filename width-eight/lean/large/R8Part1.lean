import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked1 : k.sectionOK 32768 467232 := by native_decide
theorem part1 : k.Span 32768 500000 := k.section_sound checked1
#print axioms part1
end Grid91.R8
