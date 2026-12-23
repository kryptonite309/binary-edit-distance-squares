import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked18 : k.sectionOK 64000000 4000000 := by native_decide
theorem part18 : k.Span 64000000 68000000 := k.section_sound checked18
#print axioms part18
end Grid91.R8
