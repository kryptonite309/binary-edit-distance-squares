import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked20 : k.sectionOK 72000000 4000000 := by native_decide
theorem part20 : k.Span 72000000 76000000 := k.section_sound checked20
#print axioms part20
end Grid91.R8
