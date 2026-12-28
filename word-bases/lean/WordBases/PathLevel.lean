module
public import WordBases.PathData

/-! Equivalence of positive determinant levels and ordered gap data, including
empty light layers and the one-row boundary. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path
open SequenceProofs Finset Matrix
variable {n q k w t : ℕ}

variable {e : Fin q → ℕ} {t : Fin k → ℕ} {y : Fin (k+1) → ℕ} {a : ℕ}

theorem diag_inj {W : Fin n → ℕ} (p : 0<a) (d : (Tiles.diagonal 0 W).det.natAbs=a) :
    Function.Injective W := by
  intro i j eq
  by_contra ne
  have h : Tiles.diagonal 0 W i=Tiles.diagonal 0 W j := by
    funext l
    simp only [Tiles.diagonal,Matrix.of_apply,eq]
  rw [Matrix.det_zero_of_row_eq ne h,Int.natAbs_zero] at d
  omega

theorem diag_of_codes {W V : Fin n → ℕ} (h : Function.Injective W) (e : codes W=codes V) :
    (Tiles.diagonal 0 V).det.natAbs=(Tiles.diagonal 0 W).det.natAbs := by
  have hit (i) : ∃ j, V j=W i := by
    have mem : W i ∈ codes V := e ▸ mem_image_of_mem W (mem_univ i)
    obtain ⟨j,_,z⟩ := mem_image.mp mem
    exact ⟨j,z⟩
  choose f hf using hit
  have inj : Function.Injective f := fun i j eq =>
    h ((hf i).symm.trans ((congrArg V eq).trans (hf j)))
  let σ := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,rfl⟩)
  have same : (Tiles.diagonal 0 V).submatrix σ (Equiv.refl _) = Tiles.diagonal 0 W := by
    ext i j
    have p : V (σ i)=W i := hf i
    simp only [submatrix_apply,Tiles.diagonal,Matrix.of_apply,p,Equiv.refl_apply]
  have abs := Matrix.abs_det_submatrix_equiv_equiv σ (Equiv.refl _) (Tiles.diagonal 0 V)
  rw [same] at abs
  exact Nat.cast_injective (R:=ℤ) (by rw [Int.natCast_natAbs,Int.natCast_natAbs,abs])

def patterns (q k a : ℕ) : Set ((Fin (k+1) → ℕ) × (Fin k → ℕ)) :=
  {z | StrictMono z.1 ∧ Bounded (q+k+1) z.1 ∧ Bounded (q+k) z.2 ∧
    ∃ r, Fits z.1 z.2 r ∧ lengthAt z.1 r=a}

theorem pattern_sound (p : 0<a) (b : (y,t) ∈ patterns q k a) :
    make q y t ∈ level q k a := by
  obtain ⟨hy,hi,ht,r,f,l⟩ := b
  have mo := f.strict hy
  obtain ⟨e,s⟩ := split_of_cuts ht mo.injective
  exact ⟨words e y,(determinant_iff s hy hi mo p).mpr ⟨r,f,l⟩,word_weights s.edge hi,
    word_small _ _,(s.make_eq y).symm⟩

theorem pattern_inj {z : Fin (k+1) → ℕ} {u : Fin k → ℕ}
    (b : (y,t) ∈ patterns q k a) (c : (z,u) ∈ patterns q k a)
    (eq : make q y t=make q z u) : (y,t)=(z,u) := by
  obtain ⟨hy,hi,ht,r,f,_⟩ := b
  obtain ⟨hz,hj,hu,s,g,_⟩ := c
  obtain ⟨ey,et⟩ := recover_sets hi hj ht hu eq
  exact Prod.ext (mono_eq hy hz ey) (mono_eq (f.strict hy) (g.strict hz) et)

theorem sorted_copy {v : Fin k → ℕ} (h : Bounded n v) (inj : Function.Injective v) :
    ∃ u : Fin k → ℕ, StrictMono u ∧ Bounded n u ∧ univ.image u=univ.image v := by
  have size : #(univ.image v)=k := by
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin]
  exact ⟨(univ.image v).orderEmbOfFin size,((univ.image v).orderEmbOfFin size).strictMono,
    fun i => h.sub (orderEmbOfFin_mem _ size i),image_orderEmbOfFin_univ _ size⟩

theorem canonical {W : Fin (q+(k+1)) → ℕ} (inj : Function.Injective W)
    (w : ∀ i, wt (W i)=profile q k i) (b : ∀ i, W i<2^(wt (W i)+1)) :
    ∃ e, ∃ y : Fin (k+1) → ℕ, ∃ t, Split (q:=q) (k:=k) e t ∧ StrictMono t ∧ StrictMono y ∧
      Bounded (q+k+1) y ∧ codes W=codes (words e y) := by
  have light (i : Fin q) := Edge.extract (h:=q+k-1) (b (i.castAdd (k+1)))
    (by rw [w,profile,Fin.append_left])
  have heavy (i : Fin (k+1)) := Edge.extract (h:=q+k) (b (Fin.natAdd q i))
    (by rw [w,profile,Fin.append_right])
  choose e be he using light
  choose v bv hv using heavy
  have lo : Bounded (q+k) e := by
    intro i
    have pos := i.isLt
    have := mem_Icc.mp (be i)
    exact mem_Icc.mpr (by omega)
  have ei : Function.Injective e := by
    intro i j eq
    exact Fin.castAdd_injective _ _ (inj (by rw [he,he,eq]))
  have vi : Function.Injective v := by
    intro i j eq
    exact Fin.natAdd_injective _ _ (inj (by rw [hv,hv,eq]))
  obtain ⟨t,s,st⟩ := split_of_edges lo ei
  obtain ⟨y,hy,hi,im⟩ := sorted_copy bv vi
  have old : W=words e v := by
    funext i
    cases i using Fin.addCases
    · rw [words,Fin.append_left];exact he _
    rw [words,Fin.append_right];exact hv _
  have same : codes W=codes (words e y) := by rw [old,word_codes,word_codes,im]
  exact ⟨e,y,t,s,st,hy,hi,same⟩

theorem pattern_complete (p : 0<a) {S} (h : S ∈ level q k a) :
    ∃ y t, (y,t) ∈ patterns q k a ∧ make q y t=S := by
  obtain ⟨W,d,w,b,rfl⟩ := h
  have inj := diag_inj p d
  obtain ⟨e,y,t,s,st,hy,hi,same⟩ := canonical inj w b
  have det := (diag_of_codes inj same).trans d
  exact ⟨y,t,⟨hy,hi,s.cut,(determinant_iff s hy hi st p).mp det⟩,
    (s.make_eq y).trans same.symm⟩

theorem level_count (q k : ℕ) (p : 0<a) : (level q k a).ncard=(patterns q k a).ncard := by
  symm
  apply Set.ncard_congr (fun z _ => make q z.1 z.2)
  · exact fun _ b => pattern_sound p b
  · exact fun _ _ b c eq => pattern_inj b c eq
  intro S h
  obtain ⟨y,t,b,eq⟩ := pattern_complete p h
  exact ⟨(y,t),b,eq⟩

end WordBases.Pieces.WindowPoly.Path
