import F4Data


namespace Grid91.F4
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked0 : k.sectionOK 0 7242 := by native_decide
theorem part0 : k.Span 0 7242 := k.section_sound checked0
#print axioms part0
end Grid91.F4
