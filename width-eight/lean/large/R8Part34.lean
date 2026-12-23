import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked34 : k.sectionOK 128000000 4000000 := by native_decide
theorem part34 : k.Span 128000000 132000000 := k.section_sound checked34
#print axioms part34
end Grid91.R8
