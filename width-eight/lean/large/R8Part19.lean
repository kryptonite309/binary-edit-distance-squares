import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked19 : k.sectionOK 68000000 4000000 := by native_decide
theorem part19 : k.Span 68000000 72000000 := k.section_sound checked19
#print axioms part19
end Grid91.R8
