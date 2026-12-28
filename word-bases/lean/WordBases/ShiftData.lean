module
public import WordBases.ShiftArrival

/-! Canonical coordinates for unordered sets at every offset. Distinct
word rows can always be sorted within each layer. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift
open SequenceProofs Finset Matrix
variable {n q k m s w a b : ℕ}

variable {e : Fin q → ℕ} {t : Fin (k+m) → ℕ} {y : Fin (k+1) → ℕ}

theorem lift_codes (m) (e : Fin q → ℕ) (y : Fin (k+1) → ℕ) :
    codes (liftWords m e y) = (univ.image e).image (nodeWord (m+(q+k-1))) ∪
      (univ.image y).image (nodeWord (m+(q+k))) := by
  rw [liftWords,Multiplicity.append_codes,image_image,image_image]
  rfl

theorem diag_inj {W : Fin n → ℕ} (p : 0<a) (d : (Tiles.diagonal m W).det.natAbs=a) :
    Function.Injective W := by
  intro i j eq
  by_contra ne
  have h : Tiles.diagonal m W i=Tiles.diagonal m W j := by
    funext l
    simp only [Tiles.diagonal,Matrix.of_apply,eq]
  rw [Matrix.det_zero_of_row_eq ne h,Int.natAbs_zero] at d
  omega

theorem diag_of_codes {W V : Fin n → ℕ} (h : Function.Injective W) (e : codes W=codes V) :
    (Tiles.diagonal m V).det.natAbs=(Tiles.diagonal m W).det.natAbs := by
  have hit (i) : ∃ j, V j=W i := by
    have mem : W i ∈ codes V := e ▸ mem_image_of_mem W (mem_univ i)
    obtain ⟨j,_,z⟩ := mem_image.mp mem
    exact ⟨j,z⟩
  choose f hf using hit
  have inj : Function.Injective f := fun i j eq =>
    h ((hf i).symm.trans ((congrArg V eq).trans (hf j)))
  let σ := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,rfl⟩)
  have same : (Tiles.diagonal m V).submatrix σ (Equiv.refl _) = Tiles.diagonal m W := by
    ext i j
    have p : V (σ i)=W i := hf i
    simp only [submatrix_apply,Tiles.diagonal,Matrix.of_apply,p,Equiv.refl_apply]
  have abs := Matrix.abs_det_submatrix_equiv_equiv σ (Equiv.refl _) (Tiles.diagonal m V)
  rw [same] at abs
  exact Nat.cast_injective (R:=ℤ) (by rw [Int.natCast_natAbs,Int.natCast_natAbs,abs])

theorem canonical {W : Fin (q+(k+1)) → ℕ} (inj : Function.Injective W)
    (w : ∀ i, wt (W i)=m+profile q k i) (b : ∀ i, W i<2^(wt (W i)+1)) :
    ∃ e, ∃ y : Fin (k+1) → ℕ, ∃ t, Split (q:=q) (k:=k+m) e t ∧ StrictMono t ∧ StrictMono y ∧
      Bounded (q+(k+m)+1) y ∧ codes W=codes (liftWords m e y) := by
  have light (i : Fin q) := Edge.extract (h:=m+(q+k-1)) (b (i.castAdd (k+1)))
    (by rw [w,profile,Fin.append_left])
  have heavy (i : Fin (k+1)) := Edge.extract (h:=m+(q+k)) (b (Fin.natAdd q i))
    (by rw [w,profile,Fin.append_right])
  choose e be he using light
  choose v bv hv using heavy
  have lo : Bounded (q+(k+m)) e := by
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
  have old : W=liftWords m e v := by
    funext i
    cases i using Fin.addCases
    · rw [liftWords,Fin.append_left];exact he _
    rw [liftWords,Fin.append_right];exact hv _
  have same : codes W=codes (liftWords m e y) := by rw [old,lift_codes,lift_codes,im]
  exact ⟨e,y,t,s,st,hy,by rw [show q+(k+m)+1=m+(q+k)+1 by omega];exact hi,same⟩

theorem realizes (lo : Bounded (q+(k+m)) e) (hi : Bounded (q+(k+m)+1) y)
    (g : (Tiles.diagonal m (liftWords m e y)).det.natAbs=1) :
    codes (liftWords m e y) ∈ single m (profile q k) := by
  have d : (Tiles.diagonal m (liftWords m e y)).det^2=1 := by
    have z := Int.natAbs_eq_iff.mp g
    rcases z with h|h <;> rw [h] <;> decide
  refine ⟨⟨_,d,lift_weight lo hi,rfl⟩,?_⟩
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  exact lift_small _ _ _ _

theorem coordinates {S} (h : S ∈ single m (profile q k)) :
    ∃ e, ∃ y : Fin (k+1) → ℕ, ∃ t, Split (q:=q) (k:=k+m) e t ∧ StrictMono t ∧ StrictMono y ∧
      Bounded (q+(k+m)+1) y ∧ codes (liftWords m e y)=S ∧
      (Tiles.diagonal m (liftWords m e y)).det.natAbs=1 := by
  obtain ⟨⟨W,d,w,rfl⟩,b⟩ := h
  have inj := diag_inj (by decide) (abs_unit d)
  obtain ⟨e,y,t,s,st,hy,hi,same⟩ := canonical (m:=m) inj w (fun i =>
    b _ (mem_image_of_mem W (mem_univ i)))
  exact ⟨e,y,t,s,st,hy,hi,same.symm,(diag_of_codes (m:=m) inj same).trans (abs_unit d)⟩

end WordBases.Pieces.WindowPoly.Path.Shift
