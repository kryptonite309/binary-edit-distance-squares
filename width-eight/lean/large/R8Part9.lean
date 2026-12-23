import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked9 : k.sectionOK 28000000 4000000 := by native_decide
theorem part9 : k.Span 28000000 32000000 := k.section_sound checked9
#print axioms part9
end Grid91.R8
