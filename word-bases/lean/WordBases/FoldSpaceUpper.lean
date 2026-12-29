module
public import WordBases.FoldSpaceIndex

/-! Uniform bound for the mass of every prescribed sum vector from a quadratic comparison at each integer spacing. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing
open Finset
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {z B : K} {n m i a b w s x y l r : ℕ}

def energy (z : K) (i s : ℕ) (v : List ℕ) : K :=
  ∑ p ∈ antidiagonal s, flow z i p.1 p.2 v ^ 2

theorem energy_nil (z : K) (i s : ℕ) : energy z i s [] ≤ 1 := by
  by_cases eq : i+i=s
  · rw [energy,sum_eq_single_of_mem (i,i) (mem_antidiagonal.mpr eq)]
    · simp [flow_nil]
    · intro p hp ne
      simp only [flow_nil,ite_eq_right (show ¬(p.1=i ∧ p.2=i) by
        intro h; exact ne (Prod.ext h.1 h.2))]
      simp
  · unfold energy
    rw [sum_eq_zero]
    · exact zero_le_one
    · intro p hp
      rw [mem_antidiagonal] at hp
      rw [flow_nil,ite_eq_right (by omega)]
      simp

theorem energy_step (h : Rate z B) (low : z ≤ 1) (hw : 0<w)
    (i s : ℕ) (v : List ℕ) :
    energy z i s (w::v) ≤ B^w * energy z (i+1) (s+w) v := by
  refine le_of_eq_of_le ?_ (transfer_norm h low hw i s (fun q => flow z (i+1) q.1 q.2 v))
  unfold energy
  refine sum_congr rfl (fun p hp => ?_)
  rw [flow_transfer z _ _ _ _ hw,mem_antidiagonal.mp hp]

theorem energy_upper (h : Rate z B) (low : z ≤ 1)
    (i s : ℕ) (v : List ℕ) : energy z i s v ≤ B^v.sum := by
  induction v generalizing i s with
  | nil => simpa using energy_nil z i s
  | cons w v ih =>
    cases w with
    | zero => simpa only [energy,flow_zero,List.sum_cons,zero_add] using ih (i+1) s
    | succ w =>
      rw [List.sum_cons,pow_add]
      exact (energy_step h low (by omega) _ _ _).trans
        (mul_le_mul_of_nonneg_left (ih _ _) (pow_nonneg h.base.le _))

theorem mass_nonneg (hz : 0≤z) (v : List ℕ) : 0≤mass z v :=
  sum_nonneg (fun _ _ => pow_nonneg hz _)

theorem upper_low (h : Rate z B) (low : z≤1) (v : List ℕ) :
    mass z v ≤ B^v.length := by
  by_cases t : v.sum=2*v.length
  · have p : mass z v ^ 2 ≤ energy z 0 0 v := by
      rw [mass_flow,energy]
      exact single_le_sum (f:=fun p : State => flow z 0 p.1 p.2 v ^ 2)
        (fun _ _ => sq_nonneg _) (mem_antidiagonal.mpr (show (0,0).1+(0,0).2=0 by rfl))
    have r := p.trans (energy_upper h low 0 0 v)
    rw [t,mul_comm 2,pow_mul,pow_two,pow_two] at r
    exact (mul_self_le_mul_self_iff (mass_nonneg h.pos.le _) (pow_nonneg h.base.le _)).mpr r
  rw [mass_invalid z _ t]
  exact pow_nonneg h.base.le _

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing
