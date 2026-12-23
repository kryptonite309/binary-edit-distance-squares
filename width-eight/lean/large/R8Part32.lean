import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked32 : k.sectionOK 120000000 4000000 := by native_decide
theorem part32 : k.Span 120000000 124000000 := k.section_sound checked32
#print axioms part32
end Grid91.R8
