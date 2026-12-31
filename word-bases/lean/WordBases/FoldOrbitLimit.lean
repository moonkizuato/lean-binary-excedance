module
public import WordBases.FoldOrbitScale

/-! The square-root law gives unboundedly many changes for every fixed arc and a normalized limit. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds
variable {p q₀ : State} {A D L W : ℕ}

theorem scale_grows (C : ℝ) :
    ∃ N : ℕ, start ≤ N ∧ ∀ n : ℕ, N ≤ n → C < lengthScale n := by
  obtain ⟨k,t⟩ := exists_nat_gt (C^2+1)
  refine ⟨max start k,le_max_left ..,?_⟩
  intro n g
  have d : 2 ≤ n := by unfold start at *;omega
  have v : (k:ℝ) ≤ n := by exact_mod_cast (show k ≤ n by omega)
  obtain ⟨l,r⟩ := scale_spec d
  nlinarith only [t,v,l,r]

theorem many (h : Arc u v) (k : ℕ) :
    ∃ N : ℕ, start ≤ N ∧ ∀ n : ℕ, N ≤ n → k < tally u v n := by
  obtain ⟨N,p,q⟩ := scale_grows (((k:ℝ)+2)/density u v)
  refine ⟨N,p,?_⟩
  intro n g
  have l := (div_lt_iff₀ h.density_pos).mp (q n g)
  have t := (square_root_law h (p.trans g)).1
  exact_mod_cast (show (k:ℝ) < tally u v n by linarith only [l,t])

theorem count_limit (h : Arc u v) (p : 0 < x) :
    ∃ N : ℕ, start ≤ N ∧ ∀ n : ℕ, N ≤ n →
      |(tally u v n:ℝ)/lengthScale n-density u v| < x := by
  obtain ⟨N,t,r⟩ := scale_grows (2/x)
  refine ⟨N,t,?_⟩
  intro n g
  have d := (scale_spec (show 2 ≤ n by unfold start at t;omega)).1
  have l := (div_lt_iff₀ p).mp (r n g)
  obtain ⟨a,b⟩ := square_root_law h (t.trans g)
  rw [abs_lt,lt_sub_iff_add_lt,sub_lt_iff_lt_add,lt_div_iff₀ d,div_lt_iff₀ d]
  constructor <;> linarith only [a,b,l]

theorem standard_arc : Arc (27/4) (6751/1000) :=
  ⟨le_rfl,by norm_num,le_rfl⟩

theorem long_run (k : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ x y, Zone n x ∧ Zone n y ∧ x < y ∧
        (∀ z : ℝ, x ≤ z → z ≤ y → Only n z 3) ∧
        k < (changes n x y).ncard ∧
        (visits n x y).ncard=(changes n x y).ncard+1 := by
  obtain ⟨N,t,r⟩ := many standard_arc k
  refine ⟨N,?_⟩
  intro n g
  obtain ⟨p,q,w,e⟩ := standard_arc.weights (t.trans g)
  refine ⟨_,_,p,q,e,?_,r n g,visit_count p q w e⟩
  intro z a b
  rcases a.eq_or_lt with f|f
  · rw [← f]
    have v := (sample_spec standard_arc.pos (show 2 ≤ n by have := p.len;omega)).2
    exact p.upper_only (by rw [v,junction_two])
  exact after p (between p q f.le b) w f

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement
