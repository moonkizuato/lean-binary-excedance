module
public import WordBases.FoldSpaceMaximum
public import WordBases.FoldSpaceFiniteMass

/-! The real spacing formula, uniform bounds on the maximum, and the epsilon definition of the nth-root limit. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing
open Finset
noncomputable section
variable {z B C : ℝ} {n k j : ℕ}

def rho (z : ℝ) : ℝ :=
  if h : 0<z then base z (finite_winner h).choose else 0

theorem rho_spec (hz : 0<z) :
    1<rho z ∧ Tests z (rho z) ∧ ∃ k : ℕ, 0<k ∧ base z k=rho z := by
  rw [rho,dite_eq_left hz]
  obtain ⟨a,b,c⟩ := (finite_winner hz).choose_spec
  exact ⟨b,c,(finite_winner hz).choose,a,rfl⟩

theorem spacing_formula (hz : 0<z) :
    (∀ k : ℕ, 0<k → base z k ≤ rho z) ∧ ∃ k : ℕ, 0<k ∧ base z k=rho z := by
  obtain ⟨a,b,c⟩ := rho_spec hz
  exact ⟨fun _ hk => (base_le hz hk (zero_lt_one.trans a)).mpr (b _ hk),c⟩

theorem exact_rate (hz : 0<z) : Optimal z (rho z) := by
  obtain ⟨p,t,k,hk,g⟩ := rho_spec hz
  refine ⟨upper ⟨hz,p.le,t⟩,?_⟩
  rw [← g]
  obtain ⟨bp,e⟩ := base_spec hz hk
  exact attain hz bp hk ((score_zero z bp k).mp e).le

theorem rho_le (hz : 0<z) (hb : 0<B) : rho z ≤ B ↔ Tests z B := by
  constructor
  · intro h k hk
    exact (base_le hz hk hb).mp (((spacing_formula hz).1 k hk).trans h)
  intro t
  obtain ⟨k,hk,q⟩ := (spacing_formula hz).2
  rw [← q]
  exact (base_le hz hk hb).mpr (t k hk)

theorem le_rho (hz : 0<z) (hb : 0<B) :
    B ≤ rho z ↔ ∃ k : ℕ, 0<k ∧ (B^k)^2 ≤ (k:ℝ)*z^2*B^k+2*z^2 := by
  constructor
  · intro h
    obtain ⟨k,hk,q⟩ := (spacing_formula hz).2
    rw [← q] at h
    refine ⟨k,hk,?_⟩
    exact le_of_not_gt (fun bad => h.not_gt ((base_lt hz hk hb).mpr bad))
  rintro ⟨k,hk,g⟩
  exact le_trans (le_of_not_gt (fun bad => g.not_gt ((base_lt hz hk hb).mp bad)))
    ((spacing_formula hz).1 k hk)

theorem two_sided (hz : 0<z) :
    ∃ c : ℝ, 0<c ∧ ∀ n : ℕ, c*rho z^n ≤ peak z n ∧ peak z n ≤ rho z^n := by
  obtain ⟨c,cp,s⟩ := (exact_rate hz).lower
  refine ⟨c,cp,fun n => ?_⟩
  obtain ⟨u,a,b⟩ := s n
  obtain ⟨_,best,v,e,r⟩ := peak_spec hz n
  refine ⟨b.trans (best _ a),?_⟩
  have h := (exact_rate hz).upper v
  rwa [e,r] at h

theorem nth_root_limit (hz : 0<z) :
    ∀ ε : ℝ, 0<ε → ∃ N : ℕ, ∀ n : ℕ, N≤n → |root n (peak z n) - rho z| < ε := by
  intro ε h
  have p := zero_lt_one.trans (rho_spec hz).1
  let C := max (rho z/2) (rho z-ε/2)
  have cp : 0<C := lt_of_lt_of_le (by linarith : 0<rho z/2) (le_max_left ..)
  have c : C<rho z := max_lt (by linarith) (by linarith)
  have d : rho z-ε<C := lt_of_lt_of_le (by linarith : rho z-ε<rho z-ε/2) (le_max_right ..)
  obtain ⟨N,g⟩ := (exact_rate hz).eventually exists_nat_gt cp c
  obtain ⟨_,_,q⟩ := two_sided hz
  refine ⟨N+1,fun n hn => ?_⟩
  obtain ⟨v,a,b⟩ := g n (by omega)
  obtain ⟨xp,r⟩ := root_spec (by omega : 0<n) (peak_spec hz n).1
  have lo : C < root n (peak z n) := by
    by_contra! bad
    have f := pow_le_pow_left₀ xp.le bad n
    rw [r] at f
    exact b.not_ge (((peak_spec hz n).2.1 _ a).trans f)
  have hi : root n (peak z n) ≤ rho z := by
    rw [← pow_le_pow_iff_left₀ xp.le p.le (by omega : n≠0),r]
    exact (q n).2
  exact abs_lt.mpr ⟨by linarith only [lo,d],by linarith only [hi,h]⟩

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing
