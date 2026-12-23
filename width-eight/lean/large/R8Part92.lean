import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked92 : k.sectionOK 360000000 4000000 := by native_decide
theorem part92 : k.Span 360000000 364000000 := k.section_sound checked92
#print axioms part92
end Grid91.R8
