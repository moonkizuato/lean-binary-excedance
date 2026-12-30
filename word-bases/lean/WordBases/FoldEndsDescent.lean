module
public import WordBases.FoldEndsReciprocal

/-! Every positive integral solution descends to the seed (1,1). -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds
open Finset
noncomputable section
variable {z x y B : ℝ} {i j a b w k n d q r s : ℕ} {v : List ℕ}

variable {m u : ℕ}

theorem descend (hm : 2 ≤ m) (h : u^2+4*m=3*m^2+2) :
    ∃ a b : ℕ, 0 < a ∧ a < m ∧ b^2+4*a=3*a^2+2 ∧ advance (a,b)=(m,u) := by
  have e : 4*u+4 < 7*m := by
    by_contra! t
    have q : (7*m-4)^2 ≤ (4*u)^2 := Nat.pow_le_pow_left (by omega) 2
    have f : 7*m=7*m-4+4 := by omega
    nlinarith [congrArg (fun x => x^2) f]
  have g : 6*m < 4*u+4 := by
    by_contra! t
    have q : (4*u)^2 ≤ (6*m-4)^2 := Nat.pow_le_pow_left (by omega) 2
    have f : 6*m=6*m-4+4 := by omega
    nlinarith [congrArg (fun x => x^2) f]
  have j : 12*m ≤ 7*u+8 := by
    by_contra! t
    have q : (7*u)^2 ≤ (12*m-8)^2 := Nat.pow_le_pow_left (by omega) 2
    have f : 12*m=12*m-8+8 := by omega
    nlinarith [congrArg (fun x => x^2) f]
  let a := 7*m-(4*u+4)
  let b := 7*u+8-12*m
  have p : 7*m=a+4*u+4 := by unfold a;omega
  have r : 7*u+8=b+12*m := by unfold b;omega
  refine ⟨a,b,by omega,by omega,?_,?_⟩
  · have f : (a:ℤ)=7*(m:ℤ)-4*u-4 := by omega
    have t : (b:ℤ)=7*(u:ℤ)+8-12*m := by omega
    have l : (u:ℤ)^2+4*m=3*(m:ℤ)^2+2 := by exact_mod_cast h
    have k : (b:ℤ)^2+4*a=3*(a:ℤ)^2+2 := by rw [f,t];linarith only [l]
    exact_mod_cast k
  simp only [advance,Prod.mk.injEq]
  omega

def sequence : ℕ → State
  | 0 => (1,1)
  | k+1 => advance (sequence k)

theorem reaches (hm : 0 < m) (h : u^2+4*m=3*m^2+2) :
    ∃ k, sequence k=(m,u) := by
  induction m using Nat.strong_induction_on generalizing u with
  | ind m ih =>
    by_cases c : m=1
    · subst m
      have q : u=1 := by nlinarith
      exact ⟨0,by rw [q];rfl⟩
    obtain ⟨a,b,p,t,g,r⟩ := descend (by omega : 2 ≤ m) h
    obtain ⟨k,f⟩ := ih a t p g
    exact ⟨k+1,by rw [sequence,f,r]⟩


theorem sequence_tail (k : ℕ) : sequence (3+k)=parameters k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc,sequence,parameters,ih]

theorem Pell.reaches (h : Pell m u) : ∃ k, parameters k=(m,u) := by
  have f := h.1
  obtain ⟨k,e⟩ := SparseEnds.reaches (by omega : 0 < m) h.2
  have p : 3 ≤ k := by
    by_contra! t
    have d : k=0 ∨ k=1 ∨ k=2 := by omega
    have g : (sequence k).1 < 512 := by
      rcases d with rfl|rfl|rfl <;> decide
    rw [e] at g
    exact (not_lt_of_ge f) g
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le p
  exact ⟨l,by rw [← sequence_tail,e]⟩

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds
