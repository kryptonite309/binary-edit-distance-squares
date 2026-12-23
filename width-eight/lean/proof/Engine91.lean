module
public import Init
@[expose] public section
set_option autoImplicit false
namespace BinaryInput
/-- Finite binary strings. -/
abbrev Bits := List Bool

/-- Each word of length $n$ exactly once, partitioned by its first bit. -/
def cube : Nat → List Bits
  | 0 => [[]]
  | n+1 => ((cube n).map (false :: ·)) ++ ((cube n).map (true :: ·))

end BinaryInput
namespace Grid91
open BinaryInput
def cost (a b : Bool) : Nat := if a=b then 0 else 1
def scenarios : List (Int × Int) :=
  [(-1,-1),(-1,0),(0,-1),(0,0),(0,1),(1,0),(1,1)]

abbrev Arm := List (Bool × Int)
abbrev State := Arm × Arm

def slide (h : Bool) (c : Int) : Arm → Int × Arm
  | [] => (c,[])
  | (b,f)::bs =>
    let (u,revised) := slide h c bs
    let g := min 1 (f + min (u+1) (cost h b : Int))
    (g,(b,f+u-g)::revised)

def advance (w : Nat) (S : State) (h : Bool) (c : Int) : Int × State :=
  let (g,line) := slide h c S.2
  (g, ((h,-g)::S.1).take w, line)

def seed (w : Nat) : State :=
  (List.replicate w (false,1),List.replicate w (false,1))

structure Book where
  w : Nat
  X : Nat
  T : Nat
  D : Nat
  B : Nat
  M : Nat
  quote : Bits → Nat × Nat
  lookup : State → Option Int

namespace Book
variable (b : Book)
def known (s : State) := (b.lookup s).isSome
def P (s : State) := (b.lookup s).getD 0
def price (a : Bits) (h : Bool) :=
  if h then (b.quote a).swap else b.quote a

def good (z : Nat × Nat) : Prop :=
  0 < z.1 ∧ 0 < z.2 ∧ 100*b.X*b.T*z.1 ≤ 99*b.D*b.D*z.2
instance (z) : Decidable (b.good z) := by unfold good; infer_instance

def num (z : Nat × Nat) (g : Int) :=
  b.B*b.X*z.1*(if g = -1 then b.D else if g = 0 then 1 else b.T)
def den (z : Nat × Nat) (g : Int) :=
  2*b.D*z.2*(if g = -1 then b.T else if g = 0 then 1 else b.D)

def charge (z : Nat × Nat) (g : Int) (r : State) : Bool × Int :=
  let a : Int := (b.num z g : Int)*b.P r
  let d : Int := b.den z g
  let u := (a+d-1)/d
  (b.known r && decide (b.good z ∧ a ≤ u*d), u)

def step (s : State) (h : Bool) (c : Int) :=
  let t := advance b.w s h c
  b.charge (b.price (s.1.map Prod.fst) h) t.1 t.2

/- Evaluate only six transitions, sharing them among the seven scenarios. -/
def cached (s : State) (h : Bool) : Int → Bool × Int :=
  let l := b.step s h (-1)
  let m := b.step s h 0
  let r := b.step s h 1
  fun c => if c = -1 then l else if c = 0 then m else r

def scores (s : State) : List (Bool × Int) :=
  let f := b.cached s false
  let g := b.cached s true
  scenarios.map fun c => ((f c.1).1 && (g c.2).1, (f c.1).2 + (g c.2).2)

def top : List (Bool × Int) → Int
  | [] => -(10^100)
  | a::as => max a.2 (top as)

def worst (s : State) := top (b.scores s)

def row (s : State) : Bool :=
  let h := b.P s + b.P s.swap
  let a := b.scores s
  let r := b.scores s.swap
  b.known s.swap && a.all Prod.fst &&
    decide (b.P s ≤ (b.M : Int) ∧ 0 < h ∧ top a + top r < (b.B : Int)*h)

def fastStep (s : State) (h : Bool) (c : Int) : Bool × Int :=
  let (g,r) := advance b.w s h c
  let z := b.price (s.1.map Prod.fst) h
  let opt := b.lookup r
  let a := (b.num z g : Int)*opt.getD 0
  let d := (b.den z g : Int)
  let u := (a+d-1)/d
  (opt.isSome && decide (b.good z ∧ a ≤ u*d),u)

abbrev Triple := (Bool × Int) × (Bool × Int) × (Bool × Int)
def triple (s : State) (h : Bool) : Triple :=
  (b.fastStep s h (-1),b.fastStep s h 0,b.fastStep s h 1)

def fetch (a : Triple) (c : Int) : Bool × Int :=
  if c = -1 then a.1 else if c = 0 then a.2.1 else a.2.2

def shared (s : State) :=
  let f := b.triple s false
  let g := b.triple s true
  scenarios.map fun c => ((fetch f c.1).1 && (fetch g c.2).1, (fetch f c.1).2 + (fetch g c.2).2)

def pair (s : State) : Bool :=
  let a := b.shared s
  let r := b.shared s.swap
  let p := b.P s
  let q := b.P s.swap
  b.known s && b.known s.swap && a.all Prod.fst && r.all Prod.fst &&
    decide (p ≤ (b.M:Int) ∧ q ≤ (b.M:Int) ∧ 0 < p+q ∧ top a + top r < (b.B:Int)*(p+q))

end Book
def bitsId : Bits → Nat
  | [] => 0
  | a::xs => a.toNat + 2*bitsId xs

def armId (inv : Bool) : Arm → Nat
  | [] => 0
  | (a,d)::xs => (a != inv).toNat * 3 + (d+1).toNat + 6*armId inv xs

def decode (inv : Bool) : Nat → Nat → Arm
  | 0, _ => []
  | w+1, n => ((decide (3 ≤ n%6) != inv),(n%3 : Nat)- (1 : Int)) :: decode inv w (n/6)

/- The index is only a suggestion. Every successful lookup compares both
   entire arms with an actual checked row, including the colour choice. -/
structure Data where
  w : Nat
  size : Nat
  stateAt : Nat → Bool → State
  valueAt : Nat → Int
  index : State → Nat × Bool
  prices : Array (Nat × Nat)

namespace Data
variable (d : Data)
def lookup (s : State) : Option Int :=
  let (i,inv) := d.index s
  if i < d.size ∧ s = d.stateAt i inv then some (d.valueAt i) else none

end Data
namespace Colour
def priceOK (b : Book) := (cube b.w).all fun xs =>
  b.quote (xs.map Bool.not) == (b.quote xs).swap

end Colour
end Grid91
namespace Grid91.Tail
open BinaryInput
abbrev Letter := Bool × Int

def valid (v : Letter) : Prop := -1 ≤ v.2 ∧ v.2 ≤ 1

instance (v : Letter) : Decidable (valid v) := by unfold valid; infer_instance

def join (s : State) (u v : Letter) : State := (s.1 ++ [u],s.2 ++ [v])

def front (n : Nat) (s : State) : State := (s.1.take n,s.2.take n)

def digit (n : Nat) (a : Arm) : Letter := (a.drop n).headD (false,0)

def tint (a : Arm) : Bool := (a.headD (false,0)).1

def fits (n : Nat) (s : State) : Prop := s.1.length = n ∧ s.2.length = n

instance (n : Nat) (s : State) : Decidable (fits n s) := by unfold fits; infer_instance

def shape (n : Nat) (s : State) : Prop :=
  fits (n+1) s ∧ valid (digit n s.1) ∧ valid (digit n s.2)

instance (n : Nat) (s : State) : Decidable (shape n s) := by unfold shape; infer_instance

structure Sheet where
  d : Data
  X : Nat
  T : Nat
  D : Nat
  B : Nat
  M : Nat
  amount : Nat → Bool → Int → Int

namespace Sheet
variable (k : Sheet)
def get (s : State) (u : Letter) : Option Int :=
  (k.d.lookup s).map fun i => k.amount i.toNat (u.1 != tint s.2) u.2

def read (t : State) : Option Int :=
  if shape k.d.w t then k.get (front k.d.w t) (digit k.d.w t.1) else none

def book : Book := ⟨k.d.w+1,k.X,k.T,k.D,k.B,k.M,
  fun xs => k.d.prices[bitsId (xs.take k.d.w)]?.getD (0,0),k.read⟩

def enter (h : Bool) (v : Letter) (c : Int) : Int :=
  min 1 (v.2 + min (c+1) (cost h v.1 : Int))

def carry (h : Bool) (v : Letter) (c : Int) : Letter := (v.1,v.2+c-enter h v c)

def rim (s : State) : Letter := digit (k.d.w-1) s.1

def step (s : State) (h : Bool) (c : Int) : Bool × Int :=
  let (g,t) := advance k.d.w s h c
  let z := k.book.price (s.1.map Prod.fst) h
  let opt := k.get t (k.rim s)
  let a := (k.book.num z g : Int)*opt.getD 0
  let d := (k.book.den z g : Int)
  let r := (a+d-1)/d
  (opt.isSome && decide (k.book.good z ∧ a ≤ r*d),r)

end Sheet
end Grid91.Tail
namespace Grid91.Tail
open BinaryInput
def options : List Letter :=
  [(false,-1),(false,0),(false,1),(true,-1),(true,0),(true,1)]

namespace Sheet
variable (k : Sheet)
def trio (s : State) (h : Bool) : Book.Triple :=
  (k.step s h (-1),k.step s h 0,k.step s h 1)

def sound (t : Book.Triple) := t.1.1 && t.2.1.1 && t.2.2.1

def score (t : Book.Triple) (r : Int) := (Book.fetch t r).2

def higher (t : Book.Triple) (r : Int) : Int := max (score t r) (score t (min 1 (r+1)))

def cap (f g : Book.Triple) (v : Letter) : Int :=
  max (-(10^100)) (if v.1 then higher f v.2 + score g v.2 else score f v.2 + higher g v.2)

end Sheet
end Grid91.Tail
namespace Grid91.Tail.Sheet
structure Minima where
  ok : Bool
  value : Int
  slack : Int

variable (k : Sheet)
def reduce (f g : Book.Triple) (pay : Letter → Int) : List Letter → Minima
  | [] => ⟨true,10^100,10^100⟩
  | v::vs =>
    let r := reduce f g pay vs
    let x := pay v
    ⟨decide (x ≤ (k.M : Int)) && r.ok,min x r.value,min ((k.B:Int)*x - cap f g v) r.slack⟩

def side (s : State) : Minima :=
  match k.d.lookup s.swap with
  | none => ⟨false,0,0⟩
  | some i =>
    let f := k.trio s false
    let g := k.trio s true
    let t := tint s.1
    let r := k.reduce f g (fun v => k.amount i.toNat (v.1 != t) v.2) options
    ⟨sound f && sound g && r.ok,r.value,r.slack⟩

def test (s : State) : Bool :=
  let a := k.side s
  let b := k.side s.swap
  decide (fits k.d.w s ∧ valid (k.rim s) ∧ valid (k.rim s.swap)) &&
    a.ok && b.ok && decide (0 < a.value + b.value ∧ 0 < a.slack + b.slack)

def Covers (s : State) : Prop :=
  ∀ u v, valid u → valid v → k.book.pair (join s u v)

end Grid91.Tail.Sheet
namespace Grid91.Tail.Sheet
variable (k : Sheet)
def one (i : Nat) : Bool :=
  let s := k.d.stateAt i false
  let (j,rev) := k.d.index s.swap
  decide (fits k.d.w s) &&
    (if j < i ∧ k.d.stateAt j rev = s.swap then true else k.test s)

def group (lo len : Nat) := (List.range len).all fun j => k.one (lo+j)

def sectionOK (lo len : Nat) := (List.range ((len+1023)/1024)).all fun j =>
  k.group (lo+j*1024) (min 1024 (len-j*1024))

def Span (lo hi : Nat) := ∀ i, lo ≤ i → i < hi → k.one i

def ready (n : Nat) :=
  decide (k.d.size = n ∧ 0 < k.d.w) && k.book.known (seed k.book.w) && Colour.priceOK k.book

end Grid91.Tail.Sheet
namespace Grid91.Pages
abbrev Blocks := Array String

@[inline] def digit (s : String) (i : Nat) : Nat :=
  if h : (⟨i⟩ : String.Pos.Raw) < s.rawEndPos then
    (s.getUTF8Byte ⟨i⟩ h).toNat - 48
  else 0

@[inline] def four (s : String) (i : Nat) : Nat :=
  ((digit s i * 64 + digit s (i+1))*64 + digit s (i+2))*64 + digit s (i+3)

@[inline] def five (s : String) (i : Nat) : Nat :=
  four s i * 64 + digit s (i+4)

@[inline] def six (s : String) (i : Nat) : Nat :=
  five s i * 64 + digit s (i+5)

def page (p : Blocks) (i : Nat) := p.getD (i >>> 13) ""

def startAt (i len : Nat) := (i &&& 8191)*len

def key (p : Blocks) (len i : Nat) := six (page p i) (startAt i len)

def offset (d : Blocks) (j : Nat) := five (page d j) (startAt j 5)

def lowerBound (p : Blocks) (len target : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | fuel+1, lo, hi =>
    if lo ≥ hi then lo else
    let k := (lo+hi) >>> 1
    if key p len k < target then lowerBound p len target fuel (k+1) hi
    else lowerBound p len target fuel lo k

def hint (p d : Blocks) (len target : Nat) : Nat :=
  let j := target >>> 8
  lowerBound p len target 9 (offset d j) (offset d (j+1))

def sized (p : Blocks) (n len : Nat) : Bool :=
  decide (p.size = (n+8191)/8192) &&
  (List.range p.size).all fun i =>
    decide ((p.getD i "").utf8ByteSize = min 8192 (n - i*8192)*len)

def make (w n len : Nat) (prices : Array (Nat × Nat)) (p d : Blocks) : Data :=
  let m := 6^w
  let un := (Array.range m).map fun i => (decode false w i,decode true w i)
  let arm := fun (inv : Bool) (i : Nat) =>
    let pair := un.getD i ([],[])
    if inv then pair.2 else pair.1
  let locate := fun (s : State) =>
    let inv := (s.1.headD (false,0)).1
    let u := armId inv s.1
    let r := (u/6*3+u%3)*m + armId inv s.2
    (hint p d len r,inv)
  ⟨w,n,fun i inv =>
    let r := key p len i
    let t := r/m
    (arm inv (t/3*6+t%3),arm inv (r%m)),
    fun i => (i : Int),locate,prices⟩

end Grid91.Pages
namespace Grid91.Colour
end Grid91.Colour
namespace Grid91.Pages
open Tail
def column (b : Bool) (r : Int) : Nat :=
  let e := b.toNat*3 + (r+1).toNat
  if e = 5 then 2 else e

def amount (p : Blocks) (i : Nat) (b : Bool) (r : Int) : Int :=
  let off := startAt i 31 + 6 + 5*column b r
  (five (page p i) off : Int) - 536870912

def sheet (w n X T D B M : Nat) (prices : Array (Nat × Nat)) (p d : Blocks) : Sheet :=
  ⟨make w n 31 prices p d,X,T,D,B,M,amount p⟩

end Grid91.Pages
