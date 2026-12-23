module
public import Reflections91

/- Coverage of all rows follows by strong induction. A successful shortcut
   must identify the exact reversed state at a strictly smaller index. -/
@[expose] public section
namespace Grid91.Tail.Sheet
set_option autoImplicit false
variable (k : Sheet)




theorem section_sound {lo len} (h : k.sectionOK lo len) : k.Span lo (lo+len) := by
  intro i l r
  have hk : (i-lo)/1024 < (len+1023)/1024 := by omega
  have blk := List.all_eq_true.mp h _ (List.mem_range.mpr hk)
  have hj : (i-lo)%1024 < min 1024 (len - (i-lo)/1024*1024) := by omega
  have hh := List.all_eq_true.mp blk _ (List.mem_range.mpr hj)
  rwa [show lo + (i-lo)/1024*1024 + (i-lo)%1024 = i by omega] at hh

theorem merge {lo mid hi} (a : k.Span lo mid) (b : k.Span mid hi) : k.Span lo hi := by
  intro i l r
  by_cases h : i < mid
  · exact a i l h
  · exact b i (by omega) r

theorem rows (m : Colour.Mirrored k.d) (p : 0 < k.d.w) (q : Colour.priceOK k.book)
    (span : k.Span 0 k.d.size) (i) (hi : i < k.d.size) (bit) :
    k.Covers (k.d.stateAt i bit) := by
  induction i using Nat.strongRecOn generalizing bit with
  | ind i ih =>
    have e := span i (Nat.zero_le i) hi
    simp only [one,Bool.and_eq_true,decide_eq_true_eq] at e
    let s := k.d.stateAt i false
    have h : k.Covers s := by
      obtain ⟨_,w⟩ := e
      split at w
      · rename_i earlier
        have prev := ih _ earlier.1 (Nat.lt_trans earlier.1 hi) (k.d.index s.swap).2
        rw [earlier.2] at prev
        have both := k.covers_swap (s := s.swap) prev
        rw [Prod.swap_swap] at both
        exact both
      · exact k.test_ok p w
    cases bit
    · exact h
    · rw [show k.d.stateAt i true = Colour.flip s from m.row i false]
      exact k.covers_flip (k.respects m p q) e.1 h


theorem complete (m : Colour.Mirrored k.d) {n} (start : k.ready n) (span : k.Span 0 n) :
    k.book.Valid := by
  simp only [ready,Bool.and_eq_true,decide_eq_true_eq] at start
  obtain ⟨⟨⟨rfl,p⟩,init⟩,q⟩ := start
  refine ⟨init,?_⟩
  intro t ht
  obtain ⟨s,u,v,rfl,hu,hv,ok⟩ := k.known ht
  simp only [Data.lookup] at ok
  split at ok
  · rename_i e
    rw [e.2]
    exact (k.book.pair_ok (k.rows m p q span _ e.1 _ u v hu hv)).1
  · contradiction

#print axioms section_sound
#print axioms complete
end Grid91.Tail.Sheet
