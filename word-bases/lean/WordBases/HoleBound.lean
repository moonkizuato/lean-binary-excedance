module
public import WordBases.HoleVolume

/-! The two missing nodes are forced to lie at the ends. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly
open Finset
variable {d a b : ℕ}

private theorem small_choose {i : ℕ} (l : i≤a) (t : a≤d/2) :
    d.choose i≤d.choose a := by
  induction l using Nat.decreasingInduction with
  | self => rfl
  | of_succ k hk ih =>
    exact (Nat.choose_le_succ_of_lt_half_left (by omega)).trans ih

theorem inner_choose {i : ℕ} (l : i≤a) (t : i+a≤d) :
    d.choose i≤d.choose a := by
  by_cases h : a≤d/2
  · exact small_choose l h
  rw [← Nat.choose_symm (show a≤d by omega)]
  exact small_choose (by omega) (by omega)

theorem twice_two (n : ℕ) :
    n.choose 2 * 2=n*(n-1) := by
  simpa using Nat.choose_succ_right_eq n 1

private theorem six_three (n : ℕ) :
    n.choose 3 * 6=n*(n-1)*(n-2) := by
  rw [show 6=3*2 by decide,← mul_assoc,Nat.choose_succ_right_eq n 2,
      mul_right_comm,twice_two]

private theorem edge_cost (h : 6≤d) (l : 3≤b) (u : b+2≤d) :
    d*(d-1)<(b-1)*d.choose b := by
  have p : 0<d*(d-1) := Nat.mul_pos (by omega) (by omega)
  have e := twice_two d
  by_cases last : b+2=d
  · rw [Nat.choose_symm_of_eq_add last.symm]
    have g : 0<d.choose 2 := by omega
    rw [← e,mul_comm (d.choose 2)]
    exact Nat.mul_lt_mul_of_pos_right (by omega) g
  have m := inner_choose l (d:=d) (by omega)
  have r : d*(d-1)<2*d.choose 3 := by
    have t := Nat.mul_lt_mul_of_pos_left (show 3<d-2 by omega) p
    rw [← six_three] at t
    omega
  exact r.trans_le (Nat.mul_le_mul (by omega) m)

private theorem inside_cost (h : 6≤d) (l : 2≤a) (v : a<b) (u : b+2≤d) :
    d*(d*(d-1))<(b-a)*d.choose a*d.choose b := by
  have p := inner_choose l (d:=d) (by omega)
  have q := inner_choose (show 2≤b by omega) (d:=d) (by omega)
  have e := twice_two d
  have r : 2*d < d.choose 2 := by
    have t := Nat.mul_lt_mul_of_pos_left (show 4<d-1 by omega) (show 0<d by omega)
    omega
  have g : 0<d.choose 2 := by omega
  calc
    _ = (2*d)*d.choose 2 := by rw [← e];ring
    _ < d.choose 2*d.choose 2 := Nat.mul_lt_mul_of_pos_right r g
    _ ≤ (b-a)*d.choose a*d.choose b :=
      Nat.mul_le_mul (p.trans (Nat.le_mul_of_pos_left _ (by omega))) q

private theorem edge_cases (h : 6≤d) (p : 1≤a) (q : a<b) (r : b<d)
    (small : (b-a)*d.choose a*d.choose b ≤ d*(d*(d-1))) :
    (a=1 ∧ b=2) ∨ (a=1 ∧ b+1=d) ∨ (a+2=d ∧ b+1=d) := by
  by_cases left : a=1
  · subst a
    by_cases mid : 3≤b ∧ b+2≤d
    · have cost := Nat.mul_lt_mul_of_pos_left (edge_cost h mid.1 mid.2) (show 0<d by omega)
      rw [Nat.choose_one_right,mul_comm (b-1),mul_assoc] at small
      omega
    omega
  by_cases last : b+1=d
  · by_cases lo : a+2=d
    · omega
    have cost := edge_cost (b:=d-a) h (by omega) (by omega)
    rw [Nat.choose_symm (by omega)] at cost
    have e : d.choose b=d := by rw [Nat.choose_symm_of_eq_add last.symm,Nat.choose_one_right]
    rw [e,mul_comm _ d] at small
    have v := Nat.le_of_mul_le_mul_left small (by omega)
    rw [show d-a-1=b-a by omega] at cost
    omega
  exact (not_lt.mpr small (inside_cost h (by omega) q (by omega))).elim

def Ends (d a b : ℕ) : Prop :=
  (b=d ∧ (a≤2 ∨ d≤a+3 ∨ d≤10)) ∨
  (a=1 ∧ b=2) ∨ (a=1 ∧ b+1=d) ∨ (a+2=d ∧ b+1=d)

theorem volume_ends {n : ℕ} {k : Fin n → ℕ} (h : Missing k a b)
    (large : 4≤n) (small : volume k≤(n+2)*(n+1)) :
    Ends (n+2) a b := by
  have p := h.apos
  have q := h.lt
  have r := h.bound
  by_cases last : b=n+2
  · left
    refine ⟨last,?_⟩
    by_contra ne
    have f : volume k=(n+1).choose a := by
      rw [missing_volume h,last,Nat.choose_self,Nat.choose_eq_zero_of_lt
        (show n+1<n+2 by omega)]
      simp
    rw [f] at small
    have m := inner_choose (a:=a) (d:=n+1) (show 3≤a by omega) (by omega)
    have t := Nat.mul_le_mul_right 6 (m.trans small)
    rw [six_three] at t
    obtain ⟨u,eq⟩ := Nat.exists_eq_add_of_le (show 9≤n by omega)
    subst n
    simp only [show 9+u+1-1=9+u by omega,show 9+u+1-2=8+u by omega] at t
    nlinarith [Nat.zero_le (u^3)]
  right
  apply edge_cases (by omega) p q (by omega)
  rw [← missing_product h,show n+2-1=n+1 by omega]
  exact Nat.mul_le_mul_left _ small

end WordBases.Pieces.WindowPoly
