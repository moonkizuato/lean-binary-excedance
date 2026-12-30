module
public import WordBases.FoldEndsWeight

/-! Existence of a weight tie at each sufficiently large length, by completeness of the reals. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds
open Finset
noncomputable section
variable {z x y B : ℝ} {i j a b w k n d q r s : ℕ} {v : List ℕ}

theorem zero_between {f : ℝ → ℝ} {C : ℝ} (h : 0 < C) (g : 0 < B)
    (a : f 0 < 0) (b : 0 < f B)
    (slope : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ B → f y-f x ≤ C*(y-x)) :
    ∃ z, 0 < z ∧ z < B ∧ f z=0 := by
  let S := {x : ℝ | 0 ≤ x ∧ x ≤ B ∧ f x < 0}
  have l : 0 ∈ S := ⟨le_rfl,g.le,a⟩
  have u : B ∈ upperBounds S := fun _ hx => hx.2.1
  obtain ⟨s,p⟩ := Real.exists_isLUB ⟨0,l⟩ ⟨B,u⟩
  have lo := p.1 l
  have hi := p.2 u
  have r : f s ≤ 0 := by
    by_contra! q
    have d : s-f s/C ∈ upperBounds S := by
      intro x hx
      have k := slope x s hx.1 (p.1 hx) hi
      rw [le_sub_comm,div_le_iff₀ h]
      linarith only [k,hx.2.2]
    linarith only [p.2 d,div_pos q h]
  have upper : s < B := lt_of_le_of_ne hi (fun e => b.not_ge (e ▸ r))
  have z : f s=0 := by
    refine le_antisymm r ?_
    by_contra! q
    let t := min (B-s) (-f s/(2*C))
    have pt : 0 < t := lt_min (sub_pos.mpr upper) (div_pos (neg_pos.mpr q) (by positivity))
    have v : s+t ≤ B := by have : t ≤ B-s := min_le_left ..;linarith
    have w : 2*C*t ≤ -f s := by
      have k : t ≤ -f s/(2*C) := min_le_right ..
      rw [le_div_iff₀ (by positivity : 0 < 2*C)] at k
      linarith
    have e := slope s (s+t) lo (by linarith) v
    have m : s+t ∈ S := ⟨by linarith,v,by linarith⟩
    linarith only [p.1 m,pt]
  exact ⟨s,lt_of_le_of_ne lo (fun e => a.ne (e.symm ▸ z)),upper,z⟩

theorem fixed_tie (hn : 1429155 ≤ n) :
    ∃ z : ℝ, 0 < z ∧ z < 1/512 ∧ splitValue z n=side z n := by
  have g : 3 ≤ n := by omega
  have p : side (1/512) n < splitValue (1/512) n := by
    rcases eq_or_lt_of_le hn with rfl|r
    · exact limit_signs.2
    exact afterwards (by norm_num) (by decide) limit_signs.2.le r
  obtain ⟨l,r,_⟩ := halves g
  obtain ⟨z,k,u,e⟩ := zero_between (f:=fun x => splitValue x n-side x n)
    (C:=2*lower n*((higher n:ℝ)+1)+2*higher n*((lower n:ℝ)+1))
    (by positivity) (by norm_num : (0:ℝ) < 1/512)
    (by norm_num [splitValue,rate,side]) (sub_pos.mpr p)
    (fun _ _ hx he hy => gap_upper hx he (by linarith) g)
  exact ⟨z,k,u,sub_eq_zero.mp e⟩

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds
