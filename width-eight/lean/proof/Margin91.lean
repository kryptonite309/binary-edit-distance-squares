module
public import Scores91

/- A directional minimum is charged against the opposite potential.
   No independence assumption is required for the two worst cases. -/
@[expose] public section
namespace Grid91.Tail.Sheet
set_option autoImplicit false


variable (k : Sheet)


theorem reduce_ok (f g pay) {l v} (hv : v ∈ l) (ok : (k.reduce f g pay l).ok) :
    pay v ≤ (k.M:Int) ∧ (k.reduce f g pay l).value ≤ pay v ∧
    (k.reduce f g pay l).slack ≤ (k.B:Int)*pay v - cap f g v := by
  induction l with
  | nil => contradiction
  | cons x xs ih =>
    simp only [reduce,Bool.and_eq_true,decide_eq_true_eq] at ok ⊢
    rcases List.mem_cons.mp hv with rfl | h
    · exact ⟨ok.1,min_le_left _ _,min_le_left _ _⟩
    · obtain ⟨a,b,c⟩ := ih h ok.2
      exact ⟨a,le_trans (min_le_right _ _) b,le_trans (min_le_right _ _) c⟩


structure SideBound (t : State) (a : Minima) : Prop where
  found : k.book.known t.swap
  allowed : (k.book.shared t).all Prod.fst
  upper : k.book.P t.swap ≤ (k.book.M:Int)
  lower : a.value ≤ k.book.P t.swap
  margin : a.slack ≤ (k.book.B:Int)*k.book.P t.swap - Book.top (k.book.shared t)

theorem side_ok {s u v} (hs : fits k.d.w s) (p : 0 < k.d.w) (hr : valid (k.rim s))
    (hu : valid u) (hv : valid v) (ok : (k.side s).ok) :
    k.SideBound (join s u v) (k.side s) := by
  have eq : (join s u v).swap = join s.swap v u := rfl
  have eval := k.read_join (s := s.swap) ⟨hs.2,hs.1⟩ hv hu
  unfold side at ok ⊢
  cases e : k.d.lookup s.swap with
  | none => rw [e] at ok; contradiction
  | some i =>
    rw [e] at ok
    simp only [Bool.and_eq_true] at ok
    have z := k.scores_ok hs p hr u hv ok.1.1 ok.1.2
    let pay := fun v : Letter => k.amount i.toNat (v.1 != tint s.1) v.2
    have r := k.reduce_ok (k.trio s false) (k.trio s true) pay (listed hv) ok.2
    have er : k.book.lookup (join s u v).swap = some (pay v) := by
      rw [eq,eval,get,e]
      rfl
    have val : k.book.P (join s u v).swap = pay v := by rw [Book.P,er]; rfl
    refine ⟨by rw [Book.known,er]; rfl,z.1,?_,?_,?_⟩
    · rw [val]; exact r.1
    · rw [val]; exact r.2.1
    · rw [val]; exact le_trans r.2.2 (sub_le_sub_left z.2 _)



theorem strict_pair {p q x y r s t u B : Int}
    (h : 0 < x+y) (i : 0 < r+s) (a : x ≤ q) (b : y ≤ p)
    (c : r ≤ B*q - t) (d : s ≤ B*p - u) : 0 < p+q ∧ t+u < B*(p+q) := by
  rw [Int.mul_add]; omega

theorem test_ok {s} (p : 0 < k.d.w) (ok : k.test s) : k.Covers s := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨hs,h1,h2⟩,ha⟩,hb⟩,hp,hq⟩ := ok
  intro u v hu hv
  have a := k.side_ok hs p h1 hu hv ha
  have b : k.SideBound (join s u v).swap (k.side s.swap) :=
    k.side_ok (s := s.swap) ⟨hs.2,hs.1⟩ p h2 hv hu hb
  obtain ⟨a1,a2,a3,a4,a5⟩ := a
  obtain ⟨b1,b2,b3,b4,b5⟩ := b
  simp only [Prod.swap_swap] at b1 b3 b4 b5
  simp only [Book.pair,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨⟨b1,a1⟩,a2⟩,b2⟩,b3,a3,strict_pair hp hq a4 b4 a5 b5⟩

theorem exchange (b : Book) {t} (h : b.pair t) : b.pair t.swap := by
  simp only [Book.pair,Bool.and_eq_true,decide_eq_true_eq,Prod.swap_swap] at h ⊢
  obtain ⟨⟨⟨⟨a,b'⟩,c⟩,d⟩,e,f,g,h⟩ := h
  rw [Int.add_comm (b.P t.swap),Int.add_comm (Book.top (b.shared t.swap))]
  exact ⟨⟨⟨⟨b',a⟩,d⟩,c⟩,f,e,g,h⟩

theorem covers_swap {s} (h : k.Covers s) : k.Covers s.swap := by
  intro u v hu hv
  rw [show join s.swap u v = (join s v u).swap from rfl]
  exact exchange k.book (t := join s v u) (h v u hv hu)

#print axioms test_ok
end Grid91.Tail.Sheet
