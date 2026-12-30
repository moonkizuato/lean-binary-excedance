module
public import WordBases.FoldEndsSuffix

/-! A double split at the first mark survives precisely on a centered interval. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds
open Finset
noncomputable section
variable {z x y B : ℝ} {i j a b w k n d q r s : ℕ} {v : List ℕ}

def pair (n i j k : ℕ) : List ℕ :=
  List.replicate i 0 ++ n :: (List.replicate j 0 ++ n :: List.replicate k 0)

def ends (n : ℕ) := pair n 0 (n-2) 0

theorem pair_length (n i j k : ℕ) : (pair n i j k).length=i+j+k+2 := by
  simp [pair]
  omega

theorem ends_length (h : 2 ≤ n) : (ends n).length=n := by
  rw [ends,pair_length]
  omega

theorem one_site (z : ℝ) (e : w=2*n) (g : i+1+k=n) :
    flow z i 0 0 (w::List.replicate k 0) = z^2 := by
  rw [last z (by omega : 0 < w) (by omega : 0+0+w=n+n) g]
  simp only [move,ready,past,edge]
  split_ifs <;> first | omega | simp

theorem two_single (z : ℝ) (g : i+1+j+1+k=n) :
    (piece z i 0 0 (List.replicate j 0 ++ n :: List.replicate k 0) 0 n +
     piece z i 0 0 (List.replicate j 0 ++ n :: List.replicate k 0) n 0) = 2*z^2 := by
  rw [right_price z 0 _ (by omega) (by omega),left_price z 0 _ (by omega) (by omega),
    zeros,zeros,last z (by omega : 0 < n) (by omega : 0+(0+n)+n=n+n) g,
    last z (by omega : 0 < n) (by omega : 0+n+0+n=n+n) g]
  have a : i+1+j<n := by omega
  simp [move,ready,past,edge,a,not_le.mpr a]
  ring

theorem two_double (z : ℝ) (g : i+1+j+1+k=n) (h : q < n-1) :
    piece z i 0 0 (List.replicate j 0 ++ n :: List.replicate k 0) (q+1) (n-(q+1)) =
      if max i k ≤ q ∧ q < n-1-max i k then z^4 else 0 := by
  rw [piece,zeros,last z (by omega : 0 < n) (by omega : 0+(q+1)+(0+(n-(q+1)))+n=n+n) g]
  have h₁ : n-(q+1)≠0 := by omega
  have h₂ : n-(q+1)≠n := by omega
  have h₃ : q+1≠n := by omega
  have h₄ : i+1+j<n := by omega
  simp [move,ready,past,edge,exitWeight,fits,inc,h₁,h₂,h₃,h₄]
  split_ifs <;> first | omega | ring


theorem pair_mass (z : ℝ) (g : i+j+k+2=n) :
    mass z (pair n i j k)=2*z^2 + ((n-1-2*max i k : ℕ):ℝ)*z^4 := by
  have h : i+1+j+1+k=n := by omega
  rw [mass_flow,pair,zeros,zero_add,endpoints z _ _ _ _ (by omega : 0 < n),two_single z h]
  congr 1
  calc
    _ = ∑ p ∈ range (n-1), if max i k ≤ p ∧ p < n-1-max i k then z^4 else 0 :=
      sum_congr rfl (fun _ hp => two_double z h (mem_range.mp hp))
    _ = _ := by
      rw [← sum_filter]
      have e : {p ∈ range (n-1) | max i k ≤ p ∧ p < n-1-max i k} =
          Ico (max i k) (n-1-max i k) := by
        ext p
        rw [mem_filter,mem_range,mem_Ico]
        omega
      rw [e,sum_const,nsmul_eq_mul,Nat.card_Ico,show n-1-max i k-max i k=n-1-2*max i k by omega]

theorem ends_mass (z : ℝ) (h : 2 ≤ n) :
    mass z (ends n)=z^2*side z n := by
  rw [ends,pair_mass z (show 0+(n-2)+0+2=n by omega),side,max_self,mul_zero,Nat.sub_zero,
    Nat.cast_sub (by omega : 1≤n),Nat.cast_one]
  ring

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds
