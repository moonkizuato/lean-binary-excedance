module
public import WordBases.FactorSlices
public import WordBases.UniformDelay
public import WordBases.SharpEight

/-! Stable profile sets, a convolution with constant offset, and the
logical interface between whole-piece certificates and sharpness. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly
open Finset
variable {K L p m n : ℕ}

theorem exact_control (control : WholeControl K L) (small : p≤K) (ready : L≤m) (t n : ℕ) :
    exactLists p (m+t) n = exactLists p m n := by
  ext c
  simp only [exactLists,Set.mem_ofPred_eq]
  by_cases ok : c ∈ Profiles.allowed n
  · have bd := fun i => (ok.2 i).2
    have stab (h : (single 0 c).ncard≤K) :
        (single (m+t) c).ncard = (single m c).ncard := by
      rw [control_sets control ok h ready,(up_injective.iterate t).injOn.ncard_image]
    constructor
    · rintro ⟨_,h⟩
      exact ⟨ok,(stab ((zero_le_offset (m+t) bd).trans (h.le.trans small))).symm.trans h⟩
    rintro ⟨_,h⟩
    exact ⟨ok,(stab ((zero_le_offset m bd).trans (h.le.trans small))).trans h⟩
  simp [ok]

theorem exact_stable (small : p≤K) (ready : delayLimit K ≤ m) (t n : ℕ) :
    exactLists p (m+t) n = exactLists p m n :=
  exact_control (uniform_control K) small ready t n

theorem heads_stable (small : p≤K) (ready : delayLimit K ≤ m) (t n : ℕ) :
    primeHeads p (m+t) n = primeHeads p m n := by
  rw [primeHeads,primeHeads,exact_stable small ready]

/-- Once the offset is large enough the suffix may use the same offset
as the head, simultaneously for all target counts 1 through K. -/
theorem factor_control (control : WholeControl K L) (ne : p≠0) (small : p≤K)
    (ready : L≤m) (n : ℕ) :
    (exactLists p m (n+1)).ncard =
      ∑ k ∈ range (n+1), ∑ ab ∈ p.divisorsAntidiagonal,
        (primeHeads ab.1 m (k+1)).ncard * (exactLists ab.2 m (n-k)).ncard := by
  rw [factor_sum ne]
  refine sum_congr rfl fun k _ => sum_congr rfl fun ab h => ?_
  have e := (Nat.mem_divisorsAntidiagonal.mp h).1
  have b : ab.2 ∣ p := ⟨ab.1,by rw [Nat.mul_comm,e]⟩
  rw [exact_control control ((Nat.le_of_dvd (Nat.pos_of_ne_zero ne) b).trans small) ready]

theorem factor_stable (ne : p≠0) (small : p≤K) (ready : delayLimit K ≤ m) (n : ℕ) :
    (exactLists p m (n+1)).ncard =
      ∑ k ∈ range (n+1), ∑ ab ∈ p.divisorsAntidiagonal,
        (primeHeads ab.1 m (k+1)).ncard * (exactLists ab.2 m (n-k)).ncard :=
  factor_control (uniform_control K) ne small ready n

/-- A lower bound k for the initial count whenever any new set arrives. -/
def ArrivalFloor (k : ℕ) : Prop :=
  ∀ {n} (c : Fin n → ℕ), c ∈ Profiles.allowed n → ∀ m S,
    S ∈ single m c → S ∉ (up^[m]) '' single 0 c → k ≤ (single 0 c).ncard

theorem arrival_floor (control : WholeControl K 0) : ArrivalFloor (K+1) := by
  intro n c ok m S mem late
  by_contra! h
  have t := control_sets control ok (show (single 0 c).ncard ≤ K by omega) le_rfl m
  rw [zero_add] at t
  exact late (t ▸ mem)

/-- The premise about all whole pieces is explicit. The upper bound is
unconditional and uses a concrete width-eight profile. -/
theorem sharp_if_seven (control : WholeControl 7 0) :
    IsGreatest {k | ArrivalFloor k} 8 :=
  ⟨arrival_floor control,fun _ h => Eight.threshold_upper h⟩

end WordBases.Pieces.WindowPoly
