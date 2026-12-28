module
public import WordBases.GapHistory

/-! What the two-unit obstruction implies about the actual word codes. -/
@[expose] public section
namespace WordBases.Window
open SequenceProofs RisingRows Head

variable {h s r m n : ℕ} {a : ℤ}

/-- The weight-two example, lifted by a common suffix of ones. -/
def TwinPattern (h s r m n : ℕ) : Prop :=
  ∃ j : ℕ, h=j+2 ∧ s=j+1 ∧ r+1=2^s ∧
    ((m=appendOnes 6 j ∧ n=appendOnes 10 j) ∨ (m=appendOnes 10 j ∧ n=appendOnes 6 j))

theorem TwinPattern.swap (p : TwinPattern h s r m n) : TwinPattern h s r n m := by
  obtain ⟨j,c,d,e,w⟩ := p
  exact ⟨j,c,d,e,by tauto⟩

private theorem oriented_pair {u v : Row} (hist : History s r u v) (fv : Fixed v)
    (wr : wt r+1=h) (wm : wt m=h) (wn : wt n=h)
    (t : Double a u v (lead (wt m) m) (lead (wt n) n)) :
    (a=1 ∧ TwinPattern h s r m n) ∨ (a=2 ∧ Prefix110 s r) := by
  have y := fixed_lead m
  have z := fixed_lead n
  cases hist with
  | pure l c =>
    obtain ⟨e,j,w,em,en⟩ := bare_pair t (wm.trans wn.symm)
    exact .inl ⟨e,j,by omega,by omega,c,.inr ⟨em,en⟩⟩
  | first => exact (first_forbidden y z t).elim
  | again => exact (next_forbidden y z t).elim
  | growing g e => exact (large_forbidden g e fv y z t).elim
  | bad g => exact (g.excludes t.light).elim
  | six g =>
    have d := g.volume (lead (wt m) m) (lead (wt n) n)
    rw [t.full] at d
    have lo := t.lo
    have hi := t.hi
    omega
  | three p d =>
    have e := d.volume (lead (wt m) m) (lead (wt n) n)
    rw [t.full] at e
    have lo := t.lo
    have hi := t.hi
    exact .inr ⟨by omega,p⟩

private theorem classify_pos (bound : r < 2^s) (width : s=0 ∨ 2^s ≤ 2*r)
    (wr : wt r+1=h) (wm : wt m=h) (wn : wt n=h)
    (lo : 1≤a) (hi : a≤2) (p : minor h r m n=3) (q : minor h (2^s+r) m n=a) :
    (a=1 ∧ TwinPattern h s r m n) ∨ (a=2 ∧ Prefix110 s r) := by
  have wv : wt (2^s+r) = h := by simpa [stretch,wr] using stretch_weight bound 0
  have o := history bound width
  rw [wr] at o
  have fv := fixed_lead (2^s+r)
  rw [wv] at fv
  apply oriented_pair o fv wr wm wn
  rw [wm,wn]
  refine ⟨lo,hi,?_,?_⟩
  · have e := lead_det h r m n
    rw [p] at e
    simp only [opposite,det] at e ⊢
    linarith
  · rw [lead_det,q]

theorem reversed_minor (h x m n : ℕ) : minor h x n m = -minor h x m n := by
  unfold minor vol pos neg
  push_cast
  ring

private theorem classify_signed (bound : r < 2^s) (width : s=0 ∨ 2^s ≤ 2*r)
    (wr : wt r+1=h) (wm : wt m=h) (wn : wt n=h)
    (lo : 1≤a) (hi : a≤2)
    (e : (minor h r m n=3 ∧ minor h (2^s+r) m n=a) ∨
      (minor h r m n= -3 ∧ minor h (2^s+r) m n= -a)) :
    (a=1 ∧ TwinPattern h s r m n) ∨ (a=2 ∧ Prefix110 s r) := by
  rcases e with ⟨p,q⟩|⟨p,q⟩
  · exact classify_pos bound width wr wm wn lo hi p q
  · have b := classify_pos bound width wr wn wm lo hi
      (by rw [reversed_minor,p,neg_neg]) (by rw [reversed_minor,q,neg_neg])
    exact b.imp_left fun ⟨u,v⟩ => ⟨u,v.swap⟩

private theorem unit_sign {x : ℤ} (h : x^2=1) : x=1 ∨ x= -1 := by
  rw [sq,Int.mul_eq_one_iff_eq_one_or_neg_one] at h
  tauto

theorem twin_necessary (bound : r < 2^s) (width : s=0 ∨ 2^s ≤ 2*r)
    (wr : wt r+1=h) (wm : wt m=h) (wn : wt n=h)
    (p : 0 ∈ validGaps h s r m n) (q : 1 ∈ validGaps h s r m n) :
    TwinPattern h s r m n := by
  have l := (two_gaps bound width wr wm wn p q (by decide)).2
  have u := unit_sign (x:=minor h (stretch s r 0) m n) p
  have v := unit_sign (x:=minor h (stretch s r 1) m n) q
  rw [minor_stretch bound] at u v
  norm_num at u v
  exact (classify_signed (a:=1) bound width wr wm wn le_rfl (by decide) (by omega)).elim
    And.right (fun w => (by omega))

theorem later_twin_prefix (bound : r < 2^s) (width : s=0 ∨ 2^s ≤ 2*r)
    (wr : wt r+1=h) (wm : wt m=h) (wn : wt n=h)
    (p : 1 ∈ validGaps h s r m n) (q : 2 ∈ validGaps h s r m n) :
    Prefix110 s r := by
  have l := (two_gaps bound width wr wm wn p q (by decide)).2
  have u := unit_sign (x:=minor h (stretch s r 1) m n) p
  have v := unit_sign (x:=minor h (stretch s r 2) m n) q
  rw [minor_stretch bound] at u v
  norm_num at u v
  exact (classify_signed (a:=2) bound width wr wm wn (by decide) le_rfl (by omega)).elim
    (fun w => (by omega)) And.right

end WordBases.Window
