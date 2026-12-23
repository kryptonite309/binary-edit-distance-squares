import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked35 : k.sectionOK 132000000 4000000 := by native_decide
theorem part35 : k.Span 132000000 136000000 := k.section_sound checked35
#print axioms part35
end Grid91.R8
