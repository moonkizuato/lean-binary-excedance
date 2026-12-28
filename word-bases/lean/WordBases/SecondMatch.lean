module
public import WordBases.FirstMatch

/-! Scalar tests with two distinct light nodes in increasing order. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly
variable {n u v a b : ℕ}

private theorem asLine (n w a : ℕ) :
    entry n w a=lineValue w ((n+1).choose a) ((n+2).choose a) ((n+3).choose a) := rfl

def PairNodes (u v : ℕ) : Prop := (u=1 ∧ v=2) ∨ (u=1 ∧ v=3) ∨ (u=2 ∧ v=3)

theorem pair_nodes (hu : AllowedNode u) (hv : AllowedNode v) (lt : u<v)
    (s : (doubleScore n u v a b).natAbs=1) : PairNodes u v := by
  by_contra ne
  unfold AllowedNode at hu hv
  unfold PairNodes at ne
  have top : v=6 := by omega
  subst v
  rcases (show u=1 ∨ u=2 ∨ u=3 by omega) with rfl|rfl|rfl <;>
    simp only [doubleScore,asLine,line1,line2,line3,line6] at s <;>
    ring_nf at s <;> omega

private theorem residual_second :
    ∀ n : Fin 5, ∀ a : Fin 7, 3≤a.val → a.val+4≤n.val+6 →
      (doubleScore (n.val+3) 1 2 a.val (n.val+6)).natAbs≠1 ∧
      (doubleScore (n.val+3) 1 3 a.val (n.val+6)).natAbs≠1 ∧
      (doubleScore (n.val+3) 2 3 a.val (n.val+6)).natAbs≠1 := by
  decide +kernel

private theorem second_range (p : 0<a) (q : a<b) (e : Ends (n+6) a b)
    (g : PairNodes u v) (s : (doubleScore (n+3) u v a b).natAbs=1) :
    (a=1 ∧ b=2) ∨ (a=1 ∧ b=n+5) ∨ (a=n+4 ∧ b=n+5) ∨
    (b=n+6 ∧ (a=1 ∨ a=2 ∨ a=n+3 ∨ a=n+4 ∨ a=n+5)) := by
  by_contra ne
  unfold Ends at e
  have h : n<5 ∧ a<7 ∧ 3≤a ∧ a+4≤n+6 ∧ b=n+6 := by omega
  obtain ⟨hn,ha,lo,hi,rfl⟩ := h
  obtain ⟨x,y,z⟩ := residual_second ⟨n,hn⟩ ⟨a,ha⟩ lo hi
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact x s
  · exact y s
  exact z s

def SecondMatch (n u v a b : ℕ) : Prop :=
  (u=1 ∧ v=2 ∧ a=n+4 ∧ b=n+5) ∨
  (u=1 ∧ v=3 ∧ a=n+4 ∧ b=n+6) ∨
  (u=2 ∧ v=3 ∧ a=n+5 ∧ b=n+6)

set_option maxHeartbeats 1000000 in
theorem second_match (p : 0<a) (q : a<b) (e : Ends (n+6) a b)
    (hu : AllowedNode u) (hv : AllowedNode v) (lt : u<v)
    (s : (doubleScore (n+3) u v a b).natAbs=1) : SecondMatch n u v a b := by
  have g := pair_nodes hu hv lt s
  have t : (twiceValue n u a*twiceValue n v b-twiceValue n u b*twiceValue n v a).natAbs=4 := by
    rw [show twiceValue n u a*twiceValue n v b-twiceValue n u b*twiceValue n v a=
          4*doubleScore (n+3) u v a b by unfold twiceValue doubleScore;ring,
      Int.natAbs_mul,s]
    rfl
  unfold SecondMatch
  have sq := sq_nonneg (n:ℤ)
  rcases second_range p q e g s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl|rfl|rfl|rfl|rfl⟩ <;>
    rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp only [val1,val2,valBack3,valBack2,valBack1,valBack0,line1,line2,line3] at t <;>
    ring_nf at t <;> omega

end WordBases.Pieces.WindowPoly
