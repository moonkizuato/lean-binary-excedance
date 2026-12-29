module
public import WordBases.FoldSpaceUniform

/-! Equally spaced positive digits with two boundary digits. The two current endpoints lie in the preceding interval and have a prescribed sum. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing
open Finset
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {z : K} {i a b w k m : ℕ}

def inside (k : ℕ) : ℕ → List ℕ
  | 0 => [k+1]
  | m+1 => 2*k :: gap k (inside k m)

def periodic (k m : ℕ) := (k+1) :: gap k (inside k m)

def normal (i k a b : ℕ) := a ≤ i ∧ b ≤ i ∧ a+b+k=2*i+1

theorem gap_size (hk : 0<k) (v : List ℕ) :
    (gap k v).length+1=k+v.length := by
  rw [gap,List.length_append,List.length_replicate]
  omega

theorem inside_size (hk : 0<k) (m : ℕ) : (inside k m).length=k*m+1 := by
  induction m with
  | zero => simp [inside]
  | succ m ih =>
    rw [inside,List.length_cons,gap_size hk,ih,Nat.mul_succ]
    omega

theorem periodic_size (hk : 0<k) (m : ℕ) : (periodic k m).length=k*(m+1)+1 := by
  rw [periodic,List.length_cons,gap_size hk,inside_size hk,Nat.mul_succ]
  omega

theorem normal.split (h : normal i k a b) : 2*k=(i-a)+(i-b)+k+1 := by
  unfold normal at h
  omega

theorem normal.last (h : normal i k a b) : k+1=(i-a)+(i-b)+1+1 := by
  unfold normal at h
  omega

theorem normal.step {p : ℕ} (hp : p<k) (i : ℕ) :
    normal (i+k) k (i+p+1) (i+k-p) := by
  unfold normal
  omega

theorem normal.pair (h : normal i k a b) :
    normal (i+k+k) k (a+2*k) (b+2*k) := by
  unfold normal at *
  omega

theorem flow_nn (hz : 0≤z) (i a b : ℕ) (v : List ℕ) : 0≤flow z i a b v :=
  sum_nonneg (fun _ _ => pow_nonneg hz _)

def blocks (z : K) (k : ℕ) : ℕ → K
  | 0 => 1
  | 1 => k*z^2
  | m+2 => k*z^2*blocks z k (m+1)+2*z^2*blocks z k m

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem gap_active (z : K) (v : List ℕ) (hk : 0<k) (ha : a ≤ i) (hb : b ≤ i)
    (eq : w=(i-a)+(i-b)+k+1) :
    flow z i a b (w::gap k v)=
      z * flow z (i+k) a (b+w) v + z * flow z (i+k) (a+w) b v +
      z^2 * ∑ p ∈ range k, flow z (i+k) (i+p+1) (i+k-p) v := by
  rw [active z _ ha hb eq]
  simp only [skip _ _ _ _ _ hk]

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing
