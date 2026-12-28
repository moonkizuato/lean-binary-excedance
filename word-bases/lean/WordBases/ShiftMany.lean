module
public import WordBases.ShiftOuter

/-! Counting distinct first arrivals in the mirror construction. Choices
of outer marks and of the inner parameter are recovered independently. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift
open SequenceProofs Finset Matrix
variable {n q k m s w a b : ℕ}

variable {p r d : ℕ}

def sorted (n k : ℕ) := {f : Fin k → ℕ | Sorted n f}

theorem sorted_count (n k : ℕ) : (sorted n k).ncard=n.choose k := by
  have z := card_powersetCard (s:=range n) (n:=k)
  rw [card_range] at z
  rw [← z,← Set.ncard_coe_finset]
  apply Set.ncard_congr (fun f _ => univ.image f)
  · intro f h
    refine mem_powersetCard.mpr ⟨?_,?_⟩
    · intro x b
      obtain ⟨j,_,rfl⟩ := mem_image.mp b
      exact mem_range.mpr (h.bound j)
    rw [card_image_of_injective _ h.strict.injective,card_univ,Fintype.card_fin]
  · exact fun _ _ a b e => mono_eq a.strict b.strict e
  intro S h
  obtain ⟨b,c⟩ := mem_powersetCard.mp h
  exact ⟨S.orderEmbOfFin c,⟨(S.orderEmbOfFin c).strictMono,fun i =>
    mem_range.mp (b (orderEmbOfFin_mem _ c i))⟩,image_orderEmbOfFin_univ _ c⟩

def choices (a p r d : ℕ) :=
  (Set.Iio (r-2*p)) ×ˢ sorted (a-1) (2*d+1)

theorem choices_count (a p r d : ℕ) :
    (choices a p r d).ncard=(r-2*p)*(a-1).choose (2*d+1) := by
  rw [choices,Set.ncard_prod,sorted_count]
  have e : Set.Iio (r-2*p)=(range (r-2*p) : Set ℕ) := by ext i;simp
  rw [e,Set.ncard_coe_finset,card_range]

def sample (a p r d : ℕ) (z : ℕ × (Fin (2*d+1) → ℕ)) : Pair (d+1+4+(d+1)) :=
  asPair (frame a p r z.1 (outer a z.2))

theorem sample_inj (hp : 0<p) (ha : 0<a) (r d) :
    Set.InjOn (sample a p r d) (choices a p r d) := by
  rintro ⟨u,f⟩ ⟨hu,hf⟩ ⟨v,g⟩ ⟨hv,hg⟩ e
  have left := frame_span hp hu (Nat.succ_pos d) (outer_span ha hf) (outer_inner ha hf)
  have right := frame_span hp hv (Nat.succ_pos d) (outer_span ha hg) (outer_inner ha hg)
  have pair := frame_inj (left.asPair_inj right e)
  exact Prod.ext pair.2 (outer_inj pair.1)

theorem lower_bound (hp : 0<p) (ha : 0<a) (h : a+p+1=2*p*r)
    (dim : q+(2*d+7)=width a p r) :
    (r-2*p)*(a-1).choose (2*d+1) ≤ (added 0 q (2*d+6)).ncard := by
  rw [first_count,show 2*d+6=d+1+4+(d+1) by omega,← choices_count,← (sample_inj hp ha r d).ncard_image]
  apply Set.ncard_le_ncard _ (finite_keys _ _)
  rintro _ ⟨⟨u,f⟩,⟨hu,hf⟩,rfl⟩
  exact frame_key hp hu (Nat.succ_pos d) ha h (by omega) (outer_span ha hf) (outer_inner ha hf)

theorem six_family (s d : ℕ) (hs : 2≤s) (hd : d<s) :
    (s-1)*(2*s-1).choose (2*d+1) ≤ (added 0 (6*s-2*d-2) (2*d+6)).ncard := by
  rw [show s-1=s+1-2*1 by omega]
  apply lower_bound (p:=1) (a:=2*s) (r:=s+1) (by decide) (by omega) (by omega)
  unfold width
  omega

end WordBases.Pieces.WindowPoly.Path.Shift
