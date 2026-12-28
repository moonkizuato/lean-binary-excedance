module
public import WordBases.ThirdTrace

/-! A dichotomy for arbitrary heights, without any sieve hypothesis. -/
@[expose] public section
namespace WordBases.Window
open SequenceProofs RisingRows Head

variable {h s r m n i j : ℕ}

theorem spaced_second_pair (bound : r < 2^s) (width : s=0 ∨ 2^s ≤ 2*r)
    (wr : wt r+1=h) (wm : wt m=h) (wn : wt n=h)
    (p : 1 ∈ validGaps h s r m n) (q : 2 ∈ validGaps h s r m n) :
    Restricted s r ∧ 7≤h := by
  have l := (two_gaps bound width wr wm wn p q (by decide)).2
  have g := later_twin_prefix bound width wr wm wn p q
  have u : (minor h (stretch s r 1) m n)^2=1 := p
  have v : (minor h (stretch s r 2) m n)^2=1 := q
  rw [minor_stretch bound,sq,Int.mul_eq_one_iff_eq_one_or_neg_one] at u v
  norm_num at u v
  have t : Restricted s r := by
    rcases l with pos|neg
    · exact restrict_signed wr wm wn g pos (by omega)
    · apply restrict_signed wr wn wm g
      · rw [reversed_minor,neg,neg_neg]
      · rw [reversed_minor]; omega
  refine ⟨t,?_⟩
  obtain ⟨a,b,e,_,k,_⟩ := t.1
  omega

private theorem equal_pair (hi : i∈validGaps h s r m n) (hj : j∈validGaps h s r m n)
    (ne : i%2≠j%2) (inj : Set.InjOn (fun t => t%2) (validGaps h s r m n)) :
    validGaps h s r m n={i,j} := by
  ext k
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor
  · intro hk
    rcases (show k%2=i%2 ∨ k%2=j%2 by omega) with l|l
    · exact .inl (inj hk hi l)
    · exact .inr (inj hk hj l)
  · rintro (rfl|rfl) <;> assumption

theorem gap_alternative (bound : r < 2^s) (width : s=0 ∨ 2^s ≤ 2*r)
    (wr : wt r+1=h) (wm : wt m=h) (wn : wt n=h)
    (p : i ∈ validGaps h s r m n) (q : j ∈ validGaps h s r m n) (lt : i<j) :
    (TwinPattern h s r m n ∧ validGaps h s r m n={0,1}) ∨
    (Restricted s r ∧ 7≤h ∧ validGaps h s r m n={1,2}) := by
  rcases (two_gaps bound width wr wm wn p q lt).1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have g := twin_necessary bound width wr wm wn p q
    exact .inl ⟨g,g.exact⟩
  · obtain ⟨e,l⟩ := spaced_second_pair bound width wr wm wn p q
    exact .inr ⟨e,l,equal_pair p q (by decide) (first_gap_parity bound width wr wm wn)⟩

end WordBases.Window
