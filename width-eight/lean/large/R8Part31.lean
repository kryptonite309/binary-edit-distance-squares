import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked31 : k.sectionOK 116000000 4000000 := by native_decide
theorem part31 : k.Span 116000000 120000000 := k.section_sound checked31
#print axioms part31
end Grid91.R8
