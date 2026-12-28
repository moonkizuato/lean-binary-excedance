module
public import WordBases.ThinThird
public import WordBases.ThinLists

/-! An unordered terminal class. Two full rows suffice for descent
without imposing any size restriction on the remaining word. -/
@[expose] public section
namespace WordBases.Pieces
open SequenceProofs RisingRows Finset Window Multiplicity
variable {j x y z : ℕ}

def near (j x : ℕ) := wt x=j+2 ∧ x<2^(j+3)

/-- Every pair of distinct members contains a short full word.
On a triple, this means that at least two words are short and full. -/
def twoNear (j : ℕ) (S : Finset ℕ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x≠y → near j x ∨ near j y

def paired (mixed : Bool) (j : ℕ) : Set (Finset ℕ) :=
  {S ∈ block j (terminal mixed j) | twoNear j S}

theorem near_next (j x : ℕ) : near (j+1) (2*x+1) ↔ near j x := by
  unfold near
  rw [wt_odd,show j+1+3=j+3+1 by omega,pow_succ]
  omega

theorem twoNear_next (j : ℕ) (S : Finset ℕ) : twoNear (j+1) (up S) ↔ twoNear j S := by
  constructor
  · intro h x hx y hy n
    have v := h (2*x+1) (mem_image_of_mem _ hx) (2*y+1) (mem_image_of_mem _ hy) (by omega)
    rwa [near_next,near_next] at v
  intro h x hx y hy n
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
  rw [near_next,near_next]
  exact h _ ha _ hb (by omega)

private theorem cyclic (h x y z : ℕ) : minor h y z x=minor h x y z := by
  simp only [minor,vol,Window.pos,Window.neg]; push_cast
  ring

private theorem diff {h : ℕ} (d : minor h x y z ^2=1) : x≠y := by
  rintro rfl
  have p : minor h x x z=0 := by simp only [minor,vol,Window.pos,Window.neg]; push_cast; ring
  rw [p] at d
  contradiction

private theorem descend {x y z : ℕ} (hi : 3≤j+2)
    (wx : wt x=j+2 ∨ wt x+1=j+2) (wy : wt y=j+2) (wz : wt z=j+2)
    (a : near j x ∨ near j y) (b : near j y ∨ near j z) (c : near j z ∨ near j x)
    (d : minor (j+2) x y z ^2=1) : x%2=1 ∧ y%2=1 ∧ z%2=1 := by
  by_cases xl : near j x
  · rcases b with yl|zl
    · have dd : minor (j+2) z x y ^2=1 := by rw [cyclic,cyclic];exact d
      have r := Head.Thin.two_full hi (.inl wz) xl.1 yl.1 xl.2 yl.2 dd
      exact ⟨r.2.1,r.2.2,r.1⟩
    have dd : minor (j+2) y z x ^2=1 := by rw [cyclic];exact d
    have r := Head.Thin.two_full hi (.inl wy) zl.1 xl.1 zl.2 xl.2 dd
    exact ⟨r.2.2,r.1,r.2.1⟩
  exact Head.Thin.two_full hi wx wy wz (a.resolve_left xl).2 (c.resolve_right xl).2 d

theorem paired_step (mixed : Bool) (j : ℕ) : paired mixed (j+1) = up '' paired mixed j := by
  ext S
  constructor
  · rintro ⟨⟨W,d,w,rfl⟩,ok⟩
    rw [oriented,neg_sq] at d
    have first : wt (W 0)=j+3 ∨ wt (W 0)+1=j+3 := by
      rw [w]; cases mixed
      · exact .inl rfl
      · exact .inr rfl
    have mid : wt (W 1)=j+3 := by rw [w]; cases mixed <;> rfl
    have last : wt (W 2)=j+3 := by rw [w]; cases mixed <;> rfl
    have p (i : Fin 3) : W i ∈ codes W := mem_image_of_mem W (mem_univ i)
    have n := diff d
    have e : W 1 ≠ W 2 := diff (h:=j+3) (z:=W 0) (by rw [cyclic];exact d)
    have f : W 2 ≠ W 0 := diff (h:=j+3) (z:=W 1) (by rw [cyclic,cyclic];exact d)
    obtain ⟨a,b,c⟩ := descend (j:=j+1) (by omega) first mid last
      (ok _ (p 0) _ (p 1) n) (ok _ (p 1) _ (p 2) e) (ok _ (p 2) _ (p 0) f) d
    let V (i : Fin 3) := W i/2
    have bit (i : Fin 3) : W i=2*V i+1 := by
      unfold V
      rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> omega
    have wtV (i) : wt (V i)=terminal mixed j i := by
      have t := w i
      rw [bit,wt_odd,terminal_step] at t
      omega
    have top (i) : wt (V i)≤j+2 := (wtV i).trans_le (terminal_top ..)
    have eq : up (codes V)=codes W := by
      unfold up codes
      rw [image_image]
      exact congrArg (fun t : Fin 3 → ℕ => univ.image t) (funext (fun i => (bit i).symm))
    refine ⟨codes V,⟨⟨V,?_,wtV,rfl⟩,(twoNear_next _ _).mp (eq.symm ▸ ok)⟩,eq⟩
    rw [oriented,neg_sq]
    rw [bit 0,bit 1,bit 2,minor_append (top 0) (top 1) (top 2)] at d
    exact d
  rintro ⟨_,⟨⟨V,d,w,rfl⟩,ok⟩,rfl⟩
  have top (i) : wt (V i) ≤ j+2 := (w i).trans_le (terminal_top ..)
  refine ⟨⟨fun i => 2*V i+1,?_,fun i => by rw [wt_odd,w,terminal_step],?_⟩,
    (twoNear_next _ _).mpr ok⟩
  · rw [oriented] at d ⊢
    rw [minor_append (top 0) (top 1) (top 2)]
    exact d
  · simp [up,codes,image_image,Function.comp_def]

end WordBases.Pieces
