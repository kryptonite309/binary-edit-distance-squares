import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked100 : k.sectionOK 392000000 4000000 := by native_decide
theorem part100 : k.Span 392000000 396000000 := k.section_sound checked100
#print axioms part100
end Grid91.R8
