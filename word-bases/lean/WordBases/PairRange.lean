module
public import WordBases.OddPlanes
public import WordBases.OddHeights
public import WordBases.OddShortCases
public import WordBases.OddRepeated
public import WordBases.OddLast

/-! The second pair of valid gap lengths requires a zero at
height at least 28 in the moving word. There is no census premise. -/
@[expose] public section
namespace WordBases.Window.Head
open SequenceProofs RisingRows

namespace FilterOdd

theorem rejected (l : List ℕ) (mem : l ∈ traces) : certify l=true := by
  simp only [traces,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact checked_7
  · exact checked_7_7
  · exact checked_7_11
  · exact checked_7_23
  · exact checked_19
  · exact checked_19_19
  · exact checked_19_19_19
  · exact checked_19_19_23
  · exact checked_19_23
  · exact checked_19_23_23

variable {s r h m n : ℕ}

private theorem hit (g : Restricted s r)
    (small : ∀ k ∈ heights (s-3) r, k<28) : certify (heights (s-3) r)=true := by
  obtain ⟨⟨i,j,good,_,_,_,_,tail,e⟩,p⟩ := g
  have first : starts (heights (s-3) r) := by
    intro k t q
    rw [e,List.cons.injEq] at q
    omega
  have mem := all_traces _ first p (ordered _ _).1 small
  apply rejected
  rcases List.mem_cons.mp mem with z|z
  · rw [e] at z; contradiction
  exact z

theorem late_signed (wr : wt r+1=h) (wm : wt m=h) (wn : wt n=h)
    (p : Prefix110 s r) (a : minor h r m n=3) (b : minor h (2^s+r) m n=2) :
    ∃ k ∈ heights (s-3) r, 28≤k := by
  by_contra! small
  have test := hit (restrict_signed wr wm wn p a b) small
  obtain ⟨d,rfl,l,g⟩ := p
  obtain ⟨u,v,path,eu,ev,fu,fv⟩ := trace110 l g
  have t : Double 2 (scaleRow 3 u) (scaleRow 2 v) (lead (wt m) m) (lead (wt n) n) := by
    rw [← eu,← ev,wr,wm,wn]
    refine ⟨by decide,le_rfl,?_,?_⟩
    · have e := lead_det h r m n
      rw [a] at e
      simp only [opposite,det] at e ⊢
      linarith
    · rw [lead_det,b]
  obtain ⟨c,f⟩ := normalized t
  cases path with
  | alone => exact lone_zero c f
  | more a _ _ =>
    rw [show d+3-3=d by omega,certify,← fu,← fv] at test
    exact impossible (i:=m) (j:=n) test a rfl rfl c f

end FilterOdd
end WordBases.Window.Head

namespace WordBases.Window
open Head SequenceProofs RisingRows
variable {s r h m n i j : ℕ}

theorem late_zero (bound : r < 2^s) (width : s=0 ∨ 2^s ≤ 2*r)
    (wr : wt r+1=h) (wm : wt m=h) (wn : wt n=h)
    (p : 1 ∈ validGaps h s r m n) (q : 2 ∈ validGaps h s r m n) :
    ∃ k ∈ heights (s-3) r, 28≤k ∧ k≤h := by
  have l := (two_gaps bound width wr wm wn p q (by decide)).2
  have g := later_twin_prefix bound width wr wm wn p q
  have u : (minor h (stretch s r 1) m n)^2=1 := p
  have v : (minor h (stretch s r 2) m n)^2=1 := q
  rw [minor_stretch bound,sq,Int.mul_eq_one_iff_eq_one_or_neg_one] at u v
  norm_num at u v
  have z : ∃ k ∈ heights (s-3) r, 28≤k := by
    rcases l with pos|neg
    · exact FilterOdd.late_signed wr wm wn g pos (by omega)
    · apply FilterOdd.late_signed wr wn wm g
      · rw [reversed_minor,neg,neg_neg]
      · rw [reversed_minor]; omega
  obtain ⟨k,e,f⟩ := z
  exact ⟨k,e,f,wr ▸ (FilterOdd.ordered _ _).2 k e⟩

theorem gap_through_27 (bound : r < 2^s) (width : s=0 ∨ 2^s ≤ 2*r)
    (wr : wt r+1=h) (wm : wt m=h) (wn : wt n=h) (small : h≤27)
    (p : i ∈ validGaps h s r m n) (q : j ∈ validGaps h s r m n) (lt : i<j) :
    TwinPattern h s r m n ∧ validGaps h s r m n={0,1} := by
  apply (gap_alternative bound width wr wm wn p q lt).resolve_right
  rintro ⟨_,_,e⟩
  obtain ⟨k,_,a,b⟩ := late_zero bound width wr wm wn (by rw [e];simp) (by rw [e];simp)
  omega

end WordBases.Window
