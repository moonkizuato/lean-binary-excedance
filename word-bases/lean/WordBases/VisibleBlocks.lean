module
public import WordBases.Visible
public import WordBases.Chart

/-! Eight mixed choices and seven equal choices work at every positive
offset. Only the displayed witnesses are needed for these lower bounds. -/
@[expose] public section
namespace WordBases.Pieces
open SequenceProofs Multiplicity Finset Tail
variable {m L M : ℕ} {b c : Fin 3 → ℕ}

def same (m : ℕ) := fun _ : Fin 3 => m+2
def lower (m : ℕ) := fun i : Fin 3 => if i.val=0 then m+1 else m+2

theorem single_local (m : ℕ) (h : m≤L) :
    1 ≤ (bounded m (fun _ : Fin 1 => m) L).ncard := by
  apply (Set.ncard_pos (bounded_finite _ _ _)).mpr
  let x := 2^m-1
  have w : wt x=m := wt_mersenne _
  have e : (Tiles.diagonal m ![x]).det = last x := by
    rw [Matrix.det_fin_one,last,w]; rfl
  have d : (Tiles.diagonal m ![x]).det^2=1 := by rw [e,(pure_spec m).1,one_pow]
  refine ⟨codes ![x],⟨![x],d,?_,rfl⟩,?_⟩
  · intro i
    rw [Subsingleton.elim i 0]
    exact w
  · intro t ht
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    rw [Subsingleton.elim i 0]
    change x < 2^L
    have := Nat.two_pow_pos m
    exact lt_of_lt_of_le (by unfold x; omega : x<2^m) (Nat.pow_le_pow_right (by decide) (by omega))

theorem double_local (m : ℕ) (h : m+2≤L) :
    1 ≤ (bounded m (fun _ : Fin 2 => m+1) L).ncard := by
  apply (Set.ncard_pos (bounded_finite _ _ _)).mpr
  let x := 2^(m+1)-1
  have a : wt x=m+1 := wt_mersenne _
  have b := (bent_spec m).1
  have e : (Tiles.diagonal m ![x,bent m]).det = minor x (bent m) := by
    rw [Matrix.det_fin_two,minor,last,last,a,b]; rfl
  have d : (Tiles.diagonal m ![x,bent m]).det^2=1 := by rw [e,pure_bent,one_pow]
  refine ⟨codes ![x,bent m],⟨![x,bent m],d,?_,rfl⟩,?_⟩
  · intro i
    rcases (by decide : ∀ j : Fin 2, j=0 ∨ j=1) i with rfl|rfl
    · exact a
    · exact b
  · intro t ht
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide) h)
    have := Nat.two_pow_pos m
    rcases (by decide : ∀ j : Fin 2, j=0 ∨ j=1) i with rfl|rfl
    · change 2^(m+1)-1 < 2^(m+2)
      rw [pow_succ _ (m+1),pow_succ]; omega
    · change bent m < 2^(m+2)
      unfold bent
      rw [pow_succ _ (m+1),pow_succ]; omega

def up (S : Finset ℕ) := S.image fun x => 2*x+1

theorem up_injective : Function.Injective up := by
  have mem (S : Finset ℕ) (x : ℕ) : 2*x+1 ∈ up S ↔ x ∈ S := by
    constructor
    · intro h
      obtain ⟨y,hy,e⟩ := mem_image.mp h
      rw [show x=y by omega]
      exact hy
    · exact fun h => mem_image.mpr ⟨x,h,rfl⟩
  intro S T e
  ext x
  rw [← mem,← mem T,e]

theorem lift_block (top : ∀ i, b i ≤ m+2) (next : ∀ i, c i = b i+1) (L : ℕ) :
    up '' bounded m b L ⊆ bounded (m+1) c (L+1) := by
  rintro _ ⟨S,⟨⟨Y,d,w,rfl⟩,len⟩,rfl⟩
  have wtY (i) : wt (Y i) ≤ m+2 := (w i).trans_le (top i)
  refine ⟨⟨fun i => 2*Y i+1,?_,fun i => by rw [wt_odd,w,next],?_⟩,?_⟩
  · rw [Window.oriented] at d ⊢
    rw [Window.minor_append (wtY 0) (wtY 1) (wtY 2)]
    exact d
  · simp [up,codes,image_image,Function.comp_def]
  · intro t ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    rw [pow_succ]
    have := len x hx
    omega

theorem enlarge (top : ∀ i, b i ≤ m+2) (next : ∀ i, c i = b i+1) (L : ℕ) :
    (bounded m b L).ncard ≤ (bounded (m+1) c (L+1)).ncard := by
  rw [← up_injective.injOn.ncard_image (s:=bounded m b L)]
  exact Set.ncard_le_ncard (lift_block top next L) (bounded_finite _ _ _)

def eight : List (Fin 3 → ℕ) :=
  ![9,7,22] :: ![9,7,38] :: Window.lowRows.map (fun Y i => 2*Y i+1)

private theorem seed (ws : List (Fin 3 → ℕ)) (L t j : ℕ) (c : Fin 3 → ℕ)
    (sz : (Window.pool ws).card=t)
    (ok : ∀ Y ∈ ws, (Tiles.diagonal j Y).det^2=1 ∧
      (∀ i, wt (Y i)=c i) ∧ ∀ i, Y i<2^L) :
    t ≤ (bounded j c L).ncard := by
  have inc : (↑(Window.pool ws) : Set (Finset ℕ)) ⊆ bounded j c L := by
    intro S h
    obtain ⟨Y,p,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (show S ∈ Window.pool ws from h))
    obtain ⟨d,w,l⟩ := ok Y p
    refine ⟨⟨Y,d,w,rfl⟩,?_⟩
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact l i
  rw [← sz,← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard inc (bounded_finite _ _ _)

theorem seven_local (m : ℕ) :
    7 ≤ (bounded m (same m) (m+8)).ncard := by
  induction m with
  | zero =>
    exact seed Window.levelRows 8 7 0 (same 0) (by decide +kernel)
      (by simp only [Matrix.det_fin_three]; decide +kernel)
  | succ m ih =>
    exact le_trans ih (enlarge (b:=same m) (c:=same (m+1)) (fun _ => le_rfl)
      (fun _ => rfl) (m+8))

theorem eight_local {m : ℕ} (hm : 1≤m) :
    8 ≤ (bounded m (lower m) (m+5)).ncard := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hz : m=0
    · subst m
      exact seed eight 6 8 1 (lower 1) (by decide +kernel)
        (by simp only [Matrix.det_fin_three]; decide +kernel)
    exact le_trans (ih (by omega)) (enlarge (b:=lower m) (c:=lower (m+1))
      (fun i => by unfold lower; split <;> omega)
      (fun i => by unfold lower; split <;> rfl) (m+5))

theorem local_mono {b : Fin 3 → ℕ} (h : L≤M) :
    (bounded m b L).ncard ≤ (bounded m b M).ncard := by
  refine Set.ncard_le_ncard ?_ (bounded_finite _ _ _)
  exact fun _ e => ⟨e.1,fun x hx =>
    lt_of_lt_of_le (e.2 x hx) (Nat.pow_le_pow_right (by decide) h)⟩

end WordBases.Pieces
