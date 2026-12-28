module
public import WordBases.DescentList

/-! A common final one from a finite cover. Both possible determinant signs and both row types occur. -/
@[expose] public section
namespace WordBases.Window.Descent
open SequenceProofs RisingRows
variable {h a b c : ℕ} {x y z : Gaps}

def badAt (h : ℕ) (x y z : Gaps) : Prop :=
  y.length=h ∧ z.length=y.length ∧
    ((x.length=y.length ∧ front x≠0) ∨
     (x.length+1=y.length ∧ (front x≠0 ∨ front y≠0 ∨ front z≠0)))

def safe (h : ℕ) : Prop :=
  ∀ {x y z : Gaps}, badAt h x y z → vol (headRow x y) (columns y) (columns z)=1 → False

theorem safe_previous (cert : Cover) (ht : h=6 ∨ h=7) : safe h := by
  intro x y z t d
  exact exclude cert ⟨by rw [t.1];exact ht,t.2⟩ d

private theorem last_bit (p : 0<x.length) (e : front x=0) : word x % 2=1 := by
  cases x with
  | nil => simp at p
  | cons g gs =>
    change g=0 at e
    rw [word,e,pow_zero,one_mul]
    omega

private theorem leading (len : x.length=y.length ∨ x.length+1=y.length) :
    headRow x y = rowAt y.length (word x) := by
  rw [headRow,columns_eq]
  rcases len with l|l
  · rw [ite_eq_left l,l]
  · rw [ite_eq_right (by omega),← l]
    have p : wt (word x)+1 < x.length+1+1 := by rw [word_wt]; omega
    simp only [lowerRow,rowAt,B_above p,Nat.add_sub_cancel]

private theorem signed (cert : safe h) (ht : 2≤h)
    (first : (wt a=h ∧ a%2≠1) ∨ (wt a+1=h ∧ (a%2≠1 ∨ b%2≠1 ∨ c%2≠1)))
    (mid : wt b=h) (last : wt c=h) (d : minor h a b c=1) : False := by
  obtain ⟨x,rfl⟩ := word_exists a
  obtain ⟨y,rfl⟩ := word_exists b
  obtain ⟨z,rfl⟩ := word_exists c
  simp only [word_wt] at first mid last
  have l : x.length=y.length ∨ x.length+1=y.length := by omega
  have t : badAt h x y z := by
    refine ⟨by omega,by omega,?_⟩
    rcases first with ⟨le,bad⟩|⟨le,bad⟩
    · exact .inl ⟨by omega,fun a => bad (last_bit (by omega) a)⟩
    · refine .inr ⟨by omega,?_⟩
      rcases bad with u|u|u
      · exact .inl (fun a => u (last_bit (by omega) a))
      · exact .inr (.inl (fun a => u (last_bit (by omega) a)))
      · exact .inr (.inr (fun a => u (last_bit (by omega) a)))
  apply cert t
  rw [leading l,columns_eq,columns_eq,mid,last]
  exact d

private theorem impossible (cert : safe h) (ht : 2≤h)
    (first : (wt a=h ∧ a%2≠1) ∨ (wt a+1=h ∧ (a%2≠1 ∨ b%2≠1 ∨ c%2≠1)))
    (mid : wt b=h) (last : wt c=h) (d : (minor h a b c)^2=1) : False := by
  rw [sq,Int.mul_eq_one_iff_eq_one_or_neg_one] at d
  rcases d with ⟨p,_⟩|⟨p,_⟩
  · exact signed cert ht first mid last p
  · have swap : minor h a c b = -minor h a b c := by
      unfold minor vol pos neg
      push_cast
      ring
    apply signed cert ht _ last mid (a:=a)
    · rw [swap,p,neg_neg]
    · omega

private theorem rotate (h a b c : ℕ) : minor h b c a=minor h a b c := by
  unfold minor vol pos neg
  push_cast
  ring

theorem common_of_safe (cert : safe h) (ht : 2≤h) (first : wt a=h ∨ wt a+1=h)
    (mid : wt b=h) (last : wt c=h) (d : (minor h a b c)^2=1) :
    a%2=1 ∧ b%2=1 ∧ c%2=1 := by
  rcases first with eq|eq
  · refine ⟨?_,?_,?_⟩
    · by_contra p
      exact impossible cert ht (.inl ⟨eq,p⟩) mid last d
    · by_contra p
      apply impossible cert ht (.inl ⟨mid,p⟩) last eq
      rw [rotate,d]
    · by_contra p
      apply impossible cert ht (.inl ⟨last,p⟩) eq mid
      rw [rotate h b c a,rotate,d]
  · by_contra p
    exact impossible cert ht (.inr ⟨eq,by omega⟩) mid last d

theorem common_one (cert : Cover) (ht : h=6 ∨ h=7) (first : wt a=h ∨ wt a+1=h)
    (mid : wt b=h) (last : wt c=h) (d : (minor h a b c)^2=1) :
    a%2=1 ∧ b%2=1 ∧ c%2=1 :=
  common_of_safe (safe_previous cert ht) (by omega) first mid last d

end WordBases.Window.Descent
