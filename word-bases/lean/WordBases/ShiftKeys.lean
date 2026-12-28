module
public import WordBases.ShiftNew

/-! A key consists of the ordered cut and endpoint lists. The map to
unordered words is injective on interlacing keys. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift
open SequenceProofs Finset Matrix
variable {n q k m s w a b : ℕ}

variable {e : Fin q → ℕ} {y t : Fin (k+1) → ℕ}

abbrev Pair (k : ℕ) := (Fin (k+1) → ℕ) × (Fin (k+1) → ℕ)

def keys (q k : ℕ) : Set (Pair k) :=
  {p | Chain 1 (q+(k+1)+1) p.1 p.2 ∧ (score (q+(k+1)) p.2 p.1).natAbs=1}

def encode (q : ℕ) (p : Pair k) :=
  (missing (q+(k+1)) p.1).image (nodeWord (q+k)) ∪
    (univ.image p.2).image (nodeWord (q+(k+1)))

theorem coding (h : Split e t) (y) : codes (liftWords 1 e y)=encode q (t,y) := by
  rw [lift_codes,encode,h.cover,show 1+(q+k)=q+(k+1) by omega]
  by_cases l : 0<q+k
  · rw [show 1+(q+k-1)=q+k by omega]
  rw [← h.cover]
  have hq : q=0 := by omega
  subst q
  simp

theorem info (h : Chain 1 (n+1) t y) :
    StrictMono t ∧ StrictMono y ∧ Bounded n t ∧ Bounded (n+1) y ∧ Full y t := by
  have mt : StrictMono t := fun i j ij => lt_of_lt_of_le (h.sep i) (h.next i j ij)
  have my : StrictMono y := fun i j ij => lt_of_le_of_lt (h.next i j ij) (h.sep j)
  refine ⟨mt,my,fun i => mem_Icc.mpr ⟨h.low i,?_⟩,fun i => mem_Icc.mpr ⟨?_,h.high i⟩,?_⟩
  · have := h.sep i;have := h.high i;omega
  · have := h.low i;have := h.sep i;omega
  intro i
  exact mem_Ico.mpr ⟨(prev_iff my).mpr (fun j e => h.next _ _ e),h.sep _⟩

theorem full_chain (h : Split e t) (hy : StrictMono y) (hi : Bounded (q+(k+1)+1) y)
    (f : Full y t) : Chain 1 (q+(k+1)+1) t y := by
  refine ⟨fun i => (mem_Icc.mp (h.cut i)).1,fun i => (mem_Ico.mp (f i)).2,
    fun i => (mem_Icc.mp (hi i)).2,?_⟩
  intro i j e
  exact (separated hy e).trans (mem_Ico.mp (f j)).1

theorem read {A B : Finset ℕ} (ha : A ⊆ Icc 1 (n+1)) (hb : B ⊆ Icc 1 (n+1+1)) :
    let S := A.image (nodeWord n) ∪ B.image (nodeWord (n+1))
    (∀ x ∈ Icc 1 (n+1), nodeWord n x ∈ S ↔ x ∈ A) ∧
    (∀ x ∈ Icc 1 (n+1+1), nodeWord (n+1) x ∈ S ↔ x ∈ B) := by
  constructor
  · intro x hx
    refine ⟨?_,fun v => mem_union_left _ (mem_image_of_mem _ v)⟩
    intro v
    rcases mem_union.mp v with v|v <;> obtain ⟨w,g,eq⟩ := mem_image.mp v
    · rwa [← Edge.read_inj (ha g) hx eq]
    have z := congrArg wt eq
    rw [Edge.weight (hb g),Edge.weight hx] at z
    omega
  intro x hx
  refine ⟨?_,fun v => mem_union_right _ (mem_image_of_mem _ v)⟩
  intro v
  rcases mem_union.mp v with v|v <;> obtain ⟨w,g,eq⟩ := mem_image.mp v
  · have z := congrArg wt eq
    rw [Edge.weight (ha g),Edge.weight hx] at z
    omega
  rwa [← Edge.read_inj (hb g) hx eq]

theorem encode_inj (q k : ℕ) : Set.InjOn (encode q) (keys q k) := by
  rintro ⟨t,y⟩ ⟨a,_⟩ ⟨u,z⟩ ⟨b,_⟩ eq
  obtain ⟨mt,my,ht,hy,_⟩ := info a
  obtain ⟨mu,mz,hu,hz,_⟩ := info b
  let N := q+(k+1)
  have sub (x : Fin (k+1) → ℕ) : missing N x ⊆ Icc 1 N := sdiff_subset
  obtain ⟨r,s⟩ := read (n:=q+k) (sub t) hy.sub
  obtain ⟨r',s'⟩ := read (n:=q+k) (sub u) hz.sub
  unfold encode at eq
  apply Prod.ext
  · apply mono_eq mt mu
    change univ.image t=univ.image u
    have em : missing N t=missing N u := by
      ext x
      by_cases p : x ∈ Icc 1 N
      · exact (r x p).symm.trans ((congrArg (fun S : Finset ℕ => nodeWord (q+k) x ∈ S) eq).to_iff.trans (r' x p))
      exact iff_of_false (fun v => p (sub t v)) (fun v => p (sub u v))
    exact (Finset.sdiff_sdiff_eq_self ht.sub).symm.trans
      ((congrArg (fun A => Icc 1 N \ A) em).trans (Finset.sdiff_sdiff_eq_self hu.sub))
  apply mono_eq my mz
  ext x
  by_cases p : x ∈ Icc 1 (N+1)
  · exact (s x p).symm.trans ((congrArg (fun S : Finset ℕ => nodeWord N x ∈ S) eq).to_iff.trans (s' x p))
  exact iff_of_false (fun v => p (hy.sub v)) (fun v => p (hz.sub v))

end WordBases.Pieces.WindowPoly.Path.Shift
