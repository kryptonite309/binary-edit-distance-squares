import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked85 : k.sectionOK 332000000 4000000 := by native_decide
theorem part85 : k.Span 332000000 336000000 := k.section_sound checked85
#print axioms part85
end Grid91.R8
