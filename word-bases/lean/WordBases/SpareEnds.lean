module
public import WordBases.SpareCost

/-! Include the origin and keep the largest label in both endpoint products.
The reflection interchanges the two products and preserves the label set. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Spare
open Finset Matrix
variable {N n M s u v a b : ℕ}

def reflect (M t : ℕ) := if t=M then M else M-t

theorem reflect_mem {t : ℕ} (h : t ∈ Icc 1 M) : reflect M t ∈ Icc 1 M := by
  have := mem_Icc.mp h
  rw [mem_Icc,reflect]
  split <;> omega

theorem reflect_twice {t : ℕ} (h : t ∈ Icc 1 M) : reflect M (reflect M t)=t := by
  have := mem_Icc.mp h
  unfold reflect
  split_ifs <;> omega

structure Span (M : ℕ) (y : Fin n → ℕ) : Prop where
  inj : Function.Injective y
  mem : ∀ i, y i ∈ Icc 1 M
  last : ∃ i, y i=M
  left : ∏ i, y i ≤ (n+1).factorial
  right : ∏ i, reflect M (y i) ≤ (n+1).factorial

variable {y : Fin n → ℕ}

theorem Span.mirror (h : Span M y) : Span M (reflect M ∘ y) := by
  refine ⟨?_,fun i => reflect_mem (h.mem i),?_,h.right,?_⟩
  · intro i j eq
    apply h.inj
    rw [← reflect_twice (h.mem i),← reflect_twice (h.mem j)]
    exact congrArg (reflect M) eq
  · obtain ⟨i,e⟩ := h.last
    exact ⟨i,by simp [e,reflect]⟩
  simp only [Function.comp_apply,reflect_twice (h.mem _)]
  exact h.left

theorem Span.permute (h : Span M y) (σ : Equiv.Perm (Fin n)) : Span M (y ∘ σ) := by
  refine ⟨h.inj.comp σ.injective,fun i => h.mem (σ i),?_,?_,?_⟩
  · obtain ⟨i,e⟩ := h.last
    exact ⟨σ.symm i,by simpa using e⟩
  · exact (Equiv.prod_comp σ y).le.trans h.left
  exact (Equiv.prod_comp σ (fun i => reflect M (y i))).le.trans h.right

theorem Span.top {v : Fin (n+1) → ℕ} (h : Span M v) (hmo : StrictMono v) :
    v (Fin.last n)=M := by
  obtain ⟨i,rfl⟩ := h.last
  exact le_antisymm (mem_Icc.mp (h.mem _)).2 (hmo.monotone (Fin.le_last _))

theorem Span.one (h : Span M y) (big : n+1<M) : ∃ i, y i=1 := by
  by_contra! no
  let σ := Tuple.sort y
  let z := y ∘ σ
  have f := h.permute σ
  have hy : StrictMono z := (Tuple.monotone_sort y).strictMono_of_injective f.inj
  have pos (i) : 2≤z i := by
    have v : z i ∈ Icc 1 M := f.mem i
    have e : z i≠1 := no (σ i)
    have := mem_Icc.mp v
    omega
  have strict : StrictMono (fun i => z i-2) := by
    intro i j ij
    have := pos i
    have := hy ij
    dsimp only
    omega
  have low (i) : i.val+2≤z i := by
    have := sorted_bound strict i
    have := pos i
    omega
  obtain ⟨i,e⟩ : ∃ i, z i=M := f.last
  have eq := index_prod (n+1)
  rw [Fin.prod_univ_succ] at eq
  simp only [Fin.val_zero,zero_add,one_mul,Fin.val_succ] at eq
  apply (not_lt_of_ge f.left)
  rw [← eq]
  exact prod_lt_prod₀ (fun j _ => by omega) (fun j _ => low j)
    ⟨i,mem_univ _,show i.val+1+1<z i by omega⟩

end WordBases.Pieces.WindowPoly.Spare
