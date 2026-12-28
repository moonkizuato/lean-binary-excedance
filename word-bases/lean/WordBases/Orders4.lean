module
public import WordBases.Branches

/-! The thirteen weak orderings of the first three positive period multiples. -/
@[expose] public section
namespace WordBases
namespace Large

set_option maxHeartbeats 2000000 in
theorem mixed (i j k d : ℕ) (hd : 32 ≤ d) :
    det4 (51840*(i+1),0,0) (0,51840*(j+1)+1,0) (1,51840*(k+1),0) (d,0,1) ≠ -1 := by
  have order :
      (j = i ∧ k = i) ∨
      (j = i ∧ i < k) ∨
      (k = i ∧ i < j) ∨
      (k = j ∧ i < j) ∨
      (i < j ∧ j < k) ∨
      (i < k ∧ k < j) ∨
      (k = j ∧ j < i) ∨
      (k = i ∧ j < i) ∨
      (j < i ∧ i < k) ∨
      (j = i ∧ k < i) ∨
      (k < i ∧ i < j) ∨
      (j < k ∧ k < i) ∨
      (k < j ∧ j < i) := by omega
  rcases order with h|h|h|h|h|h|h|h|h|h|h|h|h
  · rw [show 51840*(j+1) = (51840*(i+1)) by omega,
        show 51840*(k+1) = (51840*(i+1)) by omega]
    exact cone000 (51840*(i+1)) d (by omega) hd
  · rw [show 51840*(j+1) = (51840*(i+1)) by omega,
        show 51840*(k+1) = (51840*(i+1))+(51840*(k-i)) by omega]
    exact cone001 (51840*(i+1)) (51840*(k-i)) d (by omega) (by omega) hd
  · rw [show 51840*(j+1) = (51840*(i+1))+(51840*(j-i)) by omega,
        show 51840*(k+1) = (51840*(i+1)) by omega]
    exact cone010 (51840*(i+1)) (51840*(j-i)) d (by omega) (by omega) hd
  · rw [show 51840*(j+1) = (51840*(i+1))+(51840*(j-i)) by omega,
        show 51840*(k+1) = (51840*(i+1))+(51840*(j-i)) by omega]
    exact cone011 (51840*(i+1)) (51840*(j-i)) d (by omega) (by omega) hd
  · rw [show 51840*(j+1) = (51840*(i+1))+(51840*(j-i)) by omega,
        show 51840*(k+1) = (51840*(i+1))+(51840*(j-i))+(51840*(k-j)) by omega]
    exact cone012 (51840*(i+1)) (51840*(j-i)) (51840*(k-j)) d (by omega) (by omega) (by omega) hd
  · rw [show 51840*(j+1) = (51840*(i+1))+(51840*(k-i))+(51840*(j-k)) by omega,
        show 51840*(k+1) = (51840*(i+1))+(51840*(k-i)) by omega]
    exact cone021 (51840*(i+1)) (51840*(k-i)) (51840*(j-k)) d (by omega) (by omega) (by omega) hd
  · rw [show 51840*(i+1) = (51840*(j+1))+(51840*(i-j)) by omega,
        show 51840*(k+1) = (51840*(j+1)) by omega]
    exact cone100 (51840*(j+1)) (51840*(i-j)) d (by omega) (by omega) hd
  · rw [show 51840*(i+1) = (51840*(j+1))+(51840*(i-j)) by omega,
        show 51840*(k+1) = (51840*(j+1))+(51840*(i-j)) by omega]
    exact cone101 (51840*(j+1)) (51840*(i-j)) d (by omega) (by omega) hd
  · rw [show 51840*(i+1) = (51840*(j+1))+(51840*(i-j)) by omega,
        show 51840*(k+1) = (51840*(j+1))+(51840*(i-j))+(51840*(k-i)) by omega]
    exact cone102 (51840*(j+1)) (51840*(i-j)) (51840*(k-i)) d (by omega) (by omega) (by omega) hd
  · rw [show 51840*(i+1) = (51840*(k+1))+(51840*(i-k)) by omega,
        show 51840*(j+1) = (51840*(k+1))+(51840*(i-k)) by omega]
    exact cone110 (51840*(k+1)) (51840*(i-k)) d (by omega) (by omega) hd
  · rw [show 51840*(i+1) = (51840*(k+1))+(51840*(i-k)) by omega,
        show 51840*(j+1) = (51840*(k+1))+(51840*(i-k))+(51840*(j-i)) by omega]
    exact cone120 (51840*(k+1)) (51840*(i-k)) (51840*(j-i)) d (by omega) (by omega) (by omega) hd
  · rw [show 51840*(i+1) = (51840*(j+1))+(51840*(k-j))+(51840*(i-k)) by omega,
        show 51840*(k+1) = (51840*(j+1))+(51840*(k-j)) by omega]
    exact cone201 (51840*(j+1)) (51840*(k-j)) (51840*(i-k)) d (by omega) (by omega) (by omega) hd
  · rw [show 51840*(i+1) = (51840*(k+1))+(51840*(j-k))+(51840*(i-j)) by omega,
        show 51840*(j+1) = (51840*(k+1))+(51840*(j-k)) by omega]
    exact cone210 (51840*(k+1)) (51840*(j-k)) (51840*(i-j)) d (by omega) (by omega) (by omega) hd

end Large
end WordBases
