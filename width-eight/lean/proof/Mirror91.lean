module
public import Base91
@[expose] public section
namespace Grid91.Colour
open BinaryInput
set_option autoImplicit false

def inv (a : Arm) : Arm := a.map fun t => (!t.1,t.2)
def flip (s : State) : State := (inv s.1,inv s.2)
theorem swap (s : State) : (flip s).swap = flip s.swap := rfl

theorem twice (s : State) : flip (flip s) = s := by
  have t (a : Arm) : inv (inv a) = a := by simp [inv,Function.comp_def]
  exact Prod.ext (t _) (t _)

theorem reflected (a : Arm) (z : Bool) : armId (!z) (inv a) = armId z a := by
  induction a with
  | nil => rfl
  | cons p a ih =>
    change armId (!z) ((!p.1,p.2)::inv a) = _
    rw [armId,armId,ih]
    cases p with | mk b d => cases b <;> cases z <;> rfl

theorem reflected_decode (w i : Nat) (b : Bool) :
    decode (!b) w i = inv (decode b w i) := by
  induction w generalizing i with
  | zero => rfl
  | succ w ih =>
    rw [decode,decode,ih]
    have e (a : Bool) : (a != (!b)) = (!(a != b)) := by cases a <;> cases b <;> rfl
    rw [e]; rfl

structure Mirrored (d : Data) : Prop where
  row : ∀ i r, d.stateAt i (!r) = flip (d.stateAt i r)
  addr : ∀ s, s.1 ≠ [] → d.index (flip s) = ((d.index s).1,!(d.index s).2)

theorem Mirrored.lookup {d : Data} (m : Mirrored d) (s : State) (a : s.1 ≠ []) :
    d.lookup (flip s) = d.lookup s := by
  simp only [Data.lookup,m.addr s a,m.row]
  have iff : ∀ t, flip s = flip t ↔ s = t := by
    intro t
    exact ⟨fun h => by simpa only [twice] using congrArg flip h,congrArg flip⟩
  simp only [iff]

theorem slide_flip (a : Arm) (h : Bool) (c : Int) :
    slide (!h) c (inv a) = ((slide h c a).1,inv (slide h c a).2) := by
  induction a with
  | nil => rfl
  | cons p a ih =>
    rcases p with ⟨b,f⟩
    change slide (!h) c ((!b,f)::inv a) = _
    rw [slide,ih,slide]
    have e : cost (!h) (!b) = cost h b := by cases h <;> cases b <;> rfl
    rw [e]; rfl

theorem advance_flip (w) (s : State) (h) (c) :
    advance w (flip s) (!h) c = ((advance w s h c).1,flip (advance w s h c).2) := by
  dsimp only [advance,flip]
  rw [slide_flip]
  unfold inv
  simp only [List.map_take,List.map_cons]

structure Respect (b : Book) : Prop where
  pos : 0 < b.w
  quote : priceOK b
  val : ∀ s, s.1 ≠ [] → b.lookup (flip s) = b.lookup s

variable {b : Book} (m : Respect b)
include m in
theorem price (s : State) (a : s.1.length = b.w) (h) :
    b.price ((flip s).1.map Prod.fst) (!h) = b.price (s.1.map Prod.fst) h := by
  have f := List.all_eq_true.mp m.quote _ (in_cube b.w (s.1.map Prod.fst) (by simp [a]))
  have e : b.quote ((flip s).1.map Prod.fst) = (b.quote (s.1.map Prod.fst)).swap := by
    simpa only [flip,inv,List.map_map,Function.comp_def] using (beq_iff_eq.mp f)
  unfold Book.price
  rw [e]; cases h <;> rfl

include m in
theorem step (s : State) (a : s.1.length = b.w) (h c) :
    b.step (flip s) (!h) c = b.step s h c := by
  have ne : (advance b.w s h c).2.1 ≠ [] := by
    have t := m.pos
    generalize b.w = w at *
    cases w with
    | zero => omega
    | succ n => simp [advance]
  dsimp only [Book.step]
  rw [advance_flip,price m s a]
  let g := (advance b.w s h c).1
  let z := b.price (s.1.map Prod.fst) h
  let pay := fun o : Option Int =>
    let v := (b.num z g : Int)*o.getD 0
    let d := (b.den z g : Int)
    let u := (v+d-1)/d
    (o.isSome && decide (b.good z ∧ v ≤ u*d),u)
  exact congrArg pay (m.val _ ne)

theorem perms : (scenarios.map Prod.swap).Perm scenarios := by
  exact .cons _ ((List.Perm.swap _ _ _).trans
    (.cons _ (.cons _ (.cons _ (.swap _ _ _)))))

include m in
theorem scores (s : State) (a : s.1.length = b.w) :
    (b.shared (flip s)).Perm (b.shared s) := by
  rw [Book.shared_eq,Book.shared_eq]
  let h := fun p : Int × Int =>
    ((b.cached s false p.1).1 && (b.cached s true p.2).1,
     (b.cached s false p.1).2 + (b.cached s true p.2).2)
  have r := List.Perm.map h perms
  rw [List.map_map] at r
  suffices b.scores (flip s) = List.map (h ∘ Prod.swap) scenarios by
    rw [this]; exact r
  have e (d : Bool) (k : Int) : b.cached (flip s) (!d) k = b.cached s d k := by
    unfold Book.cached
    simp only [step m s a]
  unfold Book.scores
  apply congrArg (fun f => List.map f scenarios)
  funext p
  have x : b.cached (flip s) false p.1 = _ := e true p.1
  have y : b.cached (flip s) true p.2 = _ := e false p.2
  dsimp only [Function.comp_def,h]
  rw [x,y,Bool.and_comm,Int.add_comm]
  rfl

theorem top {l r : List (Bool × Int)} (h : l.Perm r) :
    Book.top l = Book.top r := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [Book.top,ih]
  | swap a b _ => simp only [Book.top,← Int.max_assoc]; rw [Int.max_comm a.2 b.2]
  | trans _ _ ih jh => exact ih.trans jh

include m in
theorem pair (s : State) (a : s.1.length = b.w) (c : s.2.length = b.w) :
    b.pair s → b.pair (flip s) := by
  have h := m.pos
  have a0 : s.1 ≠ [] := by intro e; rw [e,List.length_nil] at a; omega
  have c0 : s.swap.1 ≠ [] := by
    change s.2 ≠ []; intro e; rw [e,List.length_nil] at c; omega
  have u := scores m s a
  have v := scores m s.swap c
  intro z
  simp only [Book.pair,Bool.and_eq_true,decide_eq_true_eq] at z ⊢
  simp only [swap,u.all_eq,v.all_eq,top u,top v,Book.known,Book.P,m.val s a0,m.val s.swap c0]
  exact z

variable (d : Data)
def single (b : Book) (i : Nat) :=
  let s := d.stateAt i false
  decide (s.1.length = b.w ∧ s.2.length = b.w) && d.needed b i false

include m in
theorem both (u : Mirrored d) (i) (ok : single d b i) : d.check2 b i := by
  simp only [single,Bool.and_eq_true,decide_eq_true_eq] at ok
  refine (Bool.and_eq_true _ _).mpr ⟨ok.2,?_⟩
  let s := d.stateAt i false
  have a : s.1.length = b.w := ok.1.1
  have c : s.2.length = b.w := ok.1.2
  have h := m.pos
  have c0 : s.swap.1 ≠ [] := by
    change s.2 ≠ []; intro e; rw [e,List.length_nil] at c; omega
  have row : d.stateAt i true = flip s := u.row i false
  have e := ok.2
  simp only [Data.needed] at e ⊢
  rw [row,swap]
  change (if (d.index (flip s.swap)).1 < i ∧ d.stateAt (d.index (flip s.swap)).1
      (d.index (flip s.swap)).2 = flip s.swap then true else b.pair (flip s)) = true
  rw [u.addr _ c0]
  simp only [u.row]
  split at e
  · rename_i small
    exact ite_eq_left (And.intro small.1 (congrArg flip small.2))
  · split
    · rfl
    · exact pair m s a c e

def group (b : Book) (lo len : Nat) := (List.range len).all fun j => single d b (lo+j)
def sectionOK (b : Book) (lo len : Nat) := (List.range ((len+1023)/1024)).all fun k =>
  group d b (lo+k*1024) (min 1024 (len-k*1024))

include m in
theorem span (u : Mirrored d) {lo len} (h : sectionOK d b lo len) :
    d.Span b lo (lo+len) := by
  apply d.section_sound b
  apply List.all_eq_true.mpr
  intro k hk
  apply List.all_eq_true.mpr
  intro j hj
  exact both m d u _ (List.all_eq_true.mp (List.all_eq_true.mp h _ hk) _ hj)

end Grid91.Colour
