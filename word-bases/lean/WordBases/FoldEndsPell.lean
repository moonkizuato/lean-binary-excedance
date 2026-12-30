module
public import WordBases.FoldEndsProduct

/-! An unbounded sequence of integer parameters for rational two-way ties. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds
open Finset
noncomputable section
variable {z x y B : ℝ} {i j a b w k n d q r s : ℕ} {v : List ℕ}

variable {m u : ℕ}

def Pell (m u : ℕ) := 512 ≤ m ∧ u^2 + 4*m = 3*m^2+2

def advance (p : State) : State :=
  (7*p.1+4*p.2-4,12*p.1+7*p.2-8)

def parameters : ℕ → State
  | 0 => (1231,2131)
  | k+1 => advance (parameters k)

def radius (m u : ℕ) := (m-1)^2+m*u

theorem initial_pell : Pell 1231 2131 := by norm_num [Pell]

theorem Pell.advance (h : Pell m u) :
    Pell (SparseEnds.advance (m,u)).1 (SparseEnds.advance (m,u)).2 := by
  have g := h.1
  have h' : (u:ℤ)^2 + 4*m=3*(m:ℤ)^2+2 := by exact_mod_cast h.2
  simp only [SparseEnds.advance]
  refine ⟨by omega,?_⟩
  apply Int.ofNat_inj.mp
  rw [Int.natCast_add,Int.natCast_pow,Int.natCast_mul,Int.natCast_add,Int.natCast_mul,
    Int.natCast_pow,Int.ofNat_sub (by omega : 8 ≤ 12*m+7*u),Int.ofNat_sub (by omega : 4 ≤ 7*m+4*u)]
  push_cast
  linarith only [h']

theorem parameters_spec (k : ℕ) :
    1231+k ≤ (parameters k).1 ∧ Pell (parameters k).1 (parameters k).2 := by
  induction k with
  | zero => exact ⟨le_rfl,initial_pell⟩
  | succ k ih =>
    rw [parameters]
    refine ⟨?_,ih.2.advance⟩
    simp only [advance]
    omega

theorem parameters_increase : StrictMono (fun k => (parameters k).1) := by
  refine strictMono_nat_of_lt_succ (fun k => ?_)
  have := (parameters_spec k).1
  simp only [parameters,advance]
  omega

theorem Pell.radius_pos (h : Pell m u) : 0 < radius m u := by
  have g := h.1
  unfold radius
  exact Nat.add_pos_left (pow_pos (by omega) _) _

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds
