module
public import WordBases.PathCount

/-! All choices of distinct words in the two layers. Repeated words must
be expressly excluded when the determinant may vanish. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path
open SequenceProofs Finset Matrix
variable {n q k w t : ℕ}

variable {e : Fin q → ℕ} {t : Fin k → ℕ} {y : Fin (k+1) → ℕ} {a : ℕ}

def pool (q k : ℕ) : Set (Finset ℕ) :=
  {S | ∃ W : Fin (q+(k+1)) → ℕ, Function.Injective W ∧
    (∀ i, wt (W i)=profile q k i) ∧ (∀ i, W i<2^(wt (W i)+1)) ∧ codes W=S}

theorem positive_sub (q k : ℕ) (p : 0<a) : level q k a ⊆ pool q k := by
  rintro _ ⟨W,d,w,b,rfl⟩
  exact ⟨W,diag_inj p d,w,b,rfl⟩

theorem words_inj (s : Split e t) (hy : StrictMono y) (hi : Bounded (q+k+1) y) :
    Function.Injective (words e y) := by
  intro i j eq
  have hw := congrArg wt eq
  rw [word_weights s.edge hi,word_weights s.edge hi] at hw
  cases i using Fin.addCases <;> cases j using Fin.addCases
  · rename_i i j
    rw [words,Fin.append_left,Fin.append_left] at eq
    have := s.einj (Edge.read_inj (light_range e s.edge i) (light_range e s.edge j) eq)
    rw [this]
  · rename_i i j
    have := i.isLt
    rw [profile,Fin.append_left,Fin.append_right] at hw
    omega
  · rename_i i j
    have := j.isLt
    rw [profile,Fin.append_right,Fin.append_left] at hw
    omega
  rename_i i j
  rw [words,Fin.append_right,Fin.append_right] at eq
  have := hy.injective (Edge.read_inj (hi i) (hi j) eq)
  rw [this]

def lists (q k : ℕ) : Set ((Fin (k+1) → ℕ) × (Fin k → ℕ)) :=
  {z | StrictMono z.1 ∧ Bounded (q+k+1) z.1 ∧ StrictMono z.2 ∧ Bounded (q+k) z.2}

theorem lists_pool (q k : ℕ) : (lists q k).ncard=(pool q k).ncard := by
  apply Set.ncard_congr (fun z _ => make q z.1 z.2)
  · rintro ⟨y,t⟩ ⟨hy,hi,ht,hj⟩
    obtain ⟨e,s⟩ := split_of_cuts hj ht.injective
    exact ⟨words e y,words_inj s hy hi,word_weights s.edge hi,word_small _ _,(s.make_eq y).symm⟩
  · rintro ⟨y,t⟩ ⟨z,u⟩ ⟨hy,hi,ht,hj⟩ ⟨hz,hk,hu,hl⟩ e
    obtain ⟨f,g⟩ := recover_sets hi hk hj hl e
    exact Prod.ext (mono_eq hy hz f) (mono_eq ht hu g)
  rintro S ⟨W,inj,w,b,rfl⟩
  obtain ⟨e,y,t,s,st,hy,hi,eq⟩ := canonical inj w b
  exact ⟨(y,t),⟨hy,hi,st,s.cut⟩,(s.make_eq y).trans eq.symm⟩

theorem pool_count (q k : ℕ) :
    (pool q k).ncard=(q+k+1).choose (k+1)*(q+k).choose k := by
  let U := (Icc 1 (q+k+1)).powersetCard (k+1) ×ˢ (Icc 1 (q+k)).powersetCard k
  have card : (↑U : Set (Finset ℕ × Finset ℕ)).ncard =
      (q+k+1).choose (k+1)*(q+k).choose k := by
    simp [U,card_powersetCard,Nat.card_Icc]
  rw [← lists_pool,← card]
  apply Set.ncard_congr (fun z _ => (univ.image z.1,univ.image z.2))
  · rintro ⟨y,t⟩ ⟨hy,hi,ht,hj⟩
    exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨hi.sub,
      by rw [card_image_of_injective _ hy.injective,card_univ,Fintype.card_fin]⟩,
      mem_powersetCard.mpr ⟨hj.sub,
      by rw [card_image_of_injective _ ht.injective,card_univ,Fintype.card_fin]⟩⟩
  · rintro ⟨y,t⟩ ⟨z,u⟩ ⟨hy,_,ht,_⟩ ⟨hz,_,hu,_⟩ e
    exact Prod.ext (mono_eq hy hz (congrArg Prod.fst e)) (mono_eq ht hu (congrArg Prod.snd e))
  rintro ⟨Y,T⟩ h
  obtain ⟨b,c⟩ := mem_product.mp h
  obtain ⟨i,d⟩ := mem_powersetCard.mp b
  obtain ⟨j,e⟩ := mem_powersetCard.mp c
  exact ⟨(Y.orderEmbOfFin d,T.orderEmbOfFin e),
    ⟨(Y.orderEmbOfFin d).strictMono,fun l => i (orderEmbOfFin_mem _ d l),
    (T.orderEmbOfFin e).strictMono,fun l => j (orderEmbOfFin_mem _ e l)⟩,
    Prod.ext (image_orderEmbOfFin_univ Y d) (image_orderEmbOfFin_univ T e)⟩

theorem pool_finite (q k : ℕ) : (pool q k).Finite := by
  apply Set.finite_of_ncard_ne_zero
  rw [pool_count]
  exact (Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))).ne'

end WordBases.Pieces.WindowPoly.Path
