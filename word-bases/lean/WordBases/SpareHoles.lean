module
public import WordBases.SpareDiameter

/-! Order the missing positions by their distance to the nearer endpoint.
Every distance is at least two and each occurs at most twice. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Spare
open Finset Matrix
variable {N n M s u v a b : ℕ}

def fold (M t : ℕ) := min t (M-t)

structure Holes (M : ℕ) (y : Fin n → ℕ) (t : Fin (s+1) → ℕ) : Prop where
  inj : Function.Injective t
  image : univ.image t=Icc 1 M \ univ.image y
  mono : Monotone (fold M ∘ t)

variable {y : Fin n → ℕ} {t : Fin (s+1) → ℕ}

theorem Span.sub (h : Span M y) : univ.image y ⊆ Icc 1 M :=
  image_subset_iff.mpr (fun i _ => h.mem i)

theorem Span.holes (h : Span M y) (width : M=n+1+s) :
    ∃ t : Fin (s+1) → ℕ, Holes M y t := by
  let S := Icc 1 M \ univ.image y
  have card : #S=s+1 := by
    dsimp only [S]
    rw [card_sdiff_of_subset h.sub,Nat.card_Icc,card_image_of_injective _ h.inj,card_univ,
      Fintype.card_fin];omega
  let v := S.orderEmbOfFin card
  let σ := Tuple.sort (fold M ∘ v)
  refine ⟨v ∘ σ,v.injective.comp σ.injective,?_,Tuple.monotone_sort (fold M ∘ v)⟩
  rw [← image_image,image_univ_of_surjective σ.surjective]
  exact image_orderEmbOfFin_univ S card

theorem Holes.where_at (g : Holes M y t) (i) : t i ∈ Icc 1 M ∧ t i ∉ univ.image y :=
  mem_sdiff.mp (g.image ▸ mem_image_of_mem t (mem_univ i) :
    t i ∈ Icc 1 M \ univ.image y)

theorem Holes.limits (g : Holes M y t) (h : Span M y) (big : n+1<M) (i) :
    2≤t i ∧ t i+2≤M := by
  obtain ⟨l,no⟩ := g.where_at i
  obtain ⟨j,hj⟩ := h.one big
  obtain ⟨k,hk⟩ := h.mirror.one big
  obtain ⟨m,hm⟩ := h.last
  have ne (v) : y v ≠ t i := fun e => no (mem_image.mpr ⟨v,mem_univ _,e⟩)
  have := ne j
  have := ne m
  have := ne k
  have := mem_Icc.mp l
  simp only [Function.comp_apply,reflect] at hk
  split at hk <;> omega

theorem Holes.folded (g : Holes M y t) (h : Span M y) (big : n+1<M) :
    Folded M (fold M ∘ t) := by
  refine ⟨g.mono,?_,?_,?_⟩
  · intro i
    have := g.limits h big i
    simp only [Function.comp_apply,fold]
    omega
  · intro i
    have := g.limits h big i
    simp only [Function.comp_apply,fold]
    omega
  intro i hi
  by_contra! e
  let j : Fin (s+1) := ⟨1,by omega⟩
  have two (v : Fin (s+1)) (le : v ≤ i) : t v=2 ∨ t v=M-2 := by
    have ub := (g.mono le).trans_lt e
    have := g.limits h big v
    simp only [Function.comp_apply,fold] at ub
    omega
  have ij : (0 : Fin (s+1))<j := by change 0<1;decide
  have ji : j < i := by change 1 < i.val;omega
  have a := two 0 (ij.trans ji).le
  have b := two j ji.le
  have c := two i le_rfl
  have := g.inj.ne ij.ne
  have := g.inj.ne ji.ne
  have := g.inj.ne (ij.trans ji).ne
  omega

end WordBases.Pieces.WindowPoly.Spare
