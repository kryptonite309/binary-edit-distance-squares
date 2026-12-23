import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
def diagnostics : IO Unit := do
  let s : State := (decode false 7 10886,decode false 7 143985)
  let (i,b) := k.d.index s
  let f := k.side s
  let g := k.side s.swap
  let gap := f.slack + g.slack
  let minH := f.value + g.value
  let zero := { k with amount := fun _ _ _ => 0 }
  let missing := { k with d := { k.d with size := 0 } }
  let bad := { k with d := { k.d with prices := #[] } }
  let broken := { k with d := { k.d with index := fun _ => ((i+1)%k.d.size,b) } }
  let allPairs := options.all fun u => options.all fun v => k.book.pair (join s u v)
  unless !b && k.test s && k.test s.swap && allPairs && decide (0 < gap ∧ 0 < minH) &&
         !zero.test s && !missing.test s && !bad.test s && !broken.test s &&
         k.sectionOK (i/128*128) (min 128 (k.d.size - i/128*128)) do
    throw (IO.userError "control failed")
  IO.println s!"index={i} minH={minH} gap={gap} pairs=36 controls=4 passed"
#eval diagnostics
theorem initial : k.ready 448333724 := by native_decide
#print axioms initial
end Grid91.R8
