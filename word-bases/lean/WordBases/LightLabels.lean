module
public import WordBases.LightMinor

/-! Solving the last scalar equation. For width at least four, the light
row completely determines the remaining labels. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly
open Finset
variable {n : ℕ}

theorem excess_perm (k : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    excess (k ∘ σ)=excess k := by
  rw [excess,excess,sum_sub_distrib,sum_sub_distrib]
  exact congrArg (fun x : ℤ => x - ∑ j : Fin n, (j.val:ℤ))
    (Equiv.sum_comp σ (fun i => (k i:ℤ)))

theorem volume_perm (k : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    volume (k ∘ σ)=volume k := by
  change ((pascalWindow k).submatrix σ id).det.natAbs=_
  rw [Matrix.det_permute]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e|e <;> rw [e] <;>
    simp [volume]

theorem excess_last (n : ℕ) : excess (lastRaised (n+1))=1 := by
  rw [excess,Fin.sum_univ_castSucc]
  have t (i : Fin n) : lastRaised (n+1) i.castSucc = i.val := by
    rw [lastRaised,Fin.val_castSucc,ite_eq_right (by omega)]
  simp only [t,Fin.val_castSucc,sub_self,sum_const_zero,zero_add]
  simp [lastRaised]

private theorem excess_shift (n : ℕ) :
    excess (fun i : Fin (n+1) => i.val+1)=(n:ℤ)+1 := by
  simp [excess]

private theorem nodes_sorted {k : Fin (n+1) → ℕ} (h : StrictMono k) (big : 2≤n)
    {a b : ℤ} (type : (a=0 ∧ b=1) ∨ (a=1 ∧ b=2))
    (eq : n+2=volume k*(b*excess k-((n:ℤ)+2)*a).natAbs) :
    (a=0 ∧ k=lastRaised (n+1)) ∨ (a=1 ∧ ∀ i, k i=i.val) := by
  have nz : 0<volume k := Nat.pos_of_mul_pos_right
    (show 0<volume k*(b*excess k-((n:ℤ)+2)*a).natAbs by omega)
  have lo : volume k≤n+1+1 := Nat.le_of_dvd (by omega)
    ⟨(b*excess k-((n:ℤ)+2)*a).natAbs,eq⟩
  rcases pascal_gap h nz lo with all|⟨v,alts⟩
  · right
    refine ⟨?_,all⟩
    rcases type with ⟨rfl,rfl⟩|g
    · have z : excess k=0 := by simp [excess,all]
      simp [z] at eq
    exact g.1
  have one : (b*excess k-((n:ℤ)+2)*a).natAbs=1 := by
    rw [v] at eq
    apply Nat.mul_left_cancel (show 0<n+2 by omega)
    rw [mul_one]
    exact eq.symm
  rcases alts with rfl|rfl
  · rw [excess_shift] at one
    rcases type with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  · rw [excess_last] at one
    left
    exact ⟨by rcases type with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega,rfl⟩

theorem light_labels {k : Fin (n+1) → ℕ} (big : 2≤n)
    {a b : ℤ} (type : (a=0 ∧ b=1) ∨ (a=1 ∧ b=2))
    (u : (lightArray k a b).det^2=1) :
    ∃ σ : Equiv.Perm (Fin (n+1)),
      (a=0 ∧ k ∘ σ=lastRaised (n+1)) ∨ (a=1 ∧ ∀ i, k (σ i)=i.val) := by
  let σ := Tuple.sort k
  have eq := light_abs k a b u
  rw [← volume_perm k σ,← excess_perm k σ] at eq
  have inj : Function.Injective k := by
    intro i j e
    by_contra ne
    have same : lightArray k a b i.succ=lightArray k a b j.succ := by
      funext l
      simp only [lightArray,Matrix.of_apply,Fin.cons_succ,e]
    rw [Matrix.det_zero_of_row_eq (by simpa using ne) same] at u
    norm_num at u
  have h : StrictMono (k ∘ σ) :=
    (Tuple.monotone_sort k).strictMono_of_injective (inj.comp σ.injective)
  exact ⟨σ,nodes_sorted h big type eq⟩

end WordBases.Pieces.WindowPoly
