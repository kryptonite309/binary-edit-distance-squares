import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked67 : k.sectionOK 260000000 4000000 := by native_decide
theorem part67 : k.Span 260000000 264000000 := k.section_sound checked67
#print axioms part67
end Grid91.R8
