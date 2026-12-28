module
public import WordBases.GoldenRate

/-! For each positive rational less than the golden ratio, every sufficiently late row of the construction has one height beating its N-th power. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Golden
open Finset
variable {n m q k a b c d u v i j r s t w : ℕ}

variable {N A E U R D X Y Z P : ℕ}

theorem length_le (t : ℕ) : t≤row t := by
  have a := mid t
  unfold free at a
  omega

theorem short (t : ℕ) : row t < 2^(2*tip t+1) := by
  have z : row t < (tip t+1)^2 := by
    have f := mid t
    unfold tip free at *
    ring_nf at f ⊢
    omega
  have e : tip t+1≤2^tip t := Nat.lt_two_pow_self
  refine z.trans_le ((Nat.pow_le_pow_left e _).trans ?_)
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem ample (le : d≤t) : d*(2*tip t+1+(2*tip t+1))≤2*free t-2 := by
  apply le_trans (Nat.mul_le_mul_right _ le)
  unfold tip free
  ring_nf
  omega

theorem total_rate (ha : 0<a) (lt : a^2<a*b+b^2) (late : 3*a^2+1≤t) :
    row t*a^row t < b^row t*totalNew (row t) := by
  have h := (bounds t).2.2.1
  have c := mid t
  have p := absorb lt rfl (ample late)
    (show row t=2*free t-2+(2*tip t+1) by omega) (short t) ha
  rw [Nat.sub_add_cancel (by omega : 2≤2*free t)] at p
  exact p.trans_le (Nat.mul_le_mul_left _
    ((Nat.le_mul_of_pos_left _ (by positivity)).trans (fibonacci t)))

theorem large_height (ha : 0<a) (lt : a^2<a*b+b^2) (late : 3*a^2+1≤t) :
    ∃ k < row t, a^row t < b^row t*(added 0 (row t-(k+1)) k).ncard := by
  by_contra! small
  have z := total_rate ha lt late
  unfold totalNew at z
  rw [mul_sum] at z
  have e := sum_le_sum (s:=range (row t)) (fun k hk => small k (mem_range.mp hk))
  rw [sum_const,card_range,smul_eq_mul] at e
  exact z.not_ge e

theorem golden (a b L : ℕ) (ha : 0<a) (lt : a^2<a*b+b^2) :
    ∃ q k, L≤q+(k+1) ∧ a^(q+(k+1)) < b^(q+(k+1))*(added 0 q k).ncard := by
  let t := 3*a^2+1+L
  have e : L≤row t := le_trans (by unfold t;omega) (length_le t)
  obtain ⟨k,small,z⟩ := large_height ha lt (by unfold t;omega : 3*a^2+1≤t)
  refine ⟨row t-(k+1),k,?_⟩
  rw [Nat.sub_add_cancel small]
  exact ⟨e,z⟩

theorem at_305 :
    1441926787200863235144634997410920071168 ≤ totalNew 305 := by
  have h := fibonacci 0
  rw [← Nat.fastFib_eq] at h
  exact le_trans (by decide +kernel) h

theorem height_91 :
    144193127389285171678596328710080093774 ≤ (added 0 214 90).ncard := by
  have h := diagonal (t:=0) (q:=214) (w:=40) (by decide)
  apply le_trans _ h
  unfold weightAt
  rw [Nat.choose_eq_fast_choose]
  decide +kernel

end WordBases.Pieces.WindowPoly.Path.Shift.Golden
