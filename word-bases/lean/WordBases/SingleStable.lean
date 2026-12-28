module
public import WordBases.FirstZero

/-! Arbitrary width at one zero per word. The eventual catalogue is an
iterated image under a common final one. The bound depends on the profile. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly
open SequenceProofs RisingRows Multiplicity Finset
variable {m n x : ℕ} {c : Fin n → ℕ}

def raised (m : ℕ) (c : Fin n → ℕ) (i : Fin n) := m+c i

def single (m : ℕ) (c : Fin n → ℕ) :=
  {S ∈ block m (raised m c) | ∀ x ∈ S, x<2^(wt x+1)}

def onset (c : Fin n → ℕ) := univ.sup (fun i => modulus (c i+1)-(c i+1))

theorem single_finite (h : ∀ i, c i<n) (m : ℕ) : (single m c).Finite := by
  apply (bounded_finite m (raised m c) (m+n)).subset
  rintro _ ⟨⟨W,d,w,rfl⟩,p⟩
  refine ⟨⟨W,d,w,rfl⟩,?_⟩
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  apply (p _ (mem_image_of_mem W (mem_univ i))).trans_le
  apply Nat.pow_le_pow_right (by decide)
  rw [w,raised]
  have := h i
  omega

private theorem small_next (x : ℕ) :
    2*x+1<2^(wt (2*x+1)+1) ↔ x<2^(wt x+1) := by
  rw [wt_odd,pow_succ]
  omega

theorem single_lift (h : ∀ i, c i<n) (m : ℕ) :
    up '' single m c ⊆ single (m+1) c := by
  rintro _ ⟨_,⟨⟨W,d,w,rfl⟩,p⟩,rfl⟩
  have top (i : Fin n) : wt (W i)<m+n := by rw [w,raised]; have := h i; omega
  refine ⟨⟨fun i => 2*W i+1,?_,?_,?_⟩,?_⟩
  · rw [lift_det _ _ top,d]
  · intro i
    rw [wt_odd,w,raised,raised]
    omega
  · simp [up,codes,image_image,Function.comp_def]
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact (small_next y).mpr (p y hy)

theorem even_first (cap : x<2^(wt x+1)) (pos : 0<wt x) (e : x%2=0) :
    First (wt x) x := by
  have bit : x=2*(x/2) := by omega
  have w := congrArg wt bit
  rw [wt_even] at w
  rw [pow_succ] at cap
  have t := (weight_ceiling (x:=x/2) (L:=wt x) (by omega)).2 w.symm
  have r : x=2*(2^(wt x)-1) := by omega
  exact (congrArg (First (wt x)) r).mpr (First.start pos)

/-- Any word ending in zero at positive offset certifies a possible jump. -/
theorem jump (h : ∀ i, c i<n) (W : Fin n → ℕ)
    (d : (Tiles.diagonal (m+1) W).det ^ 2=1) (w : ∀ i, wt (W i)=raised (m+1) c i)
    (p : ∀ x ∈ codes W, x<2^(wt x+1)) (i : Fin n) (e : W i%2=0) :
    m+1+(c i+1) ∣ modulus (c i+1) := by
  have top (j : Fin n) : wt (W j)<m+1+n := by rw [w,raised]; have := h j; omega
  have s : 0<wt (W i) := by rw [w,raised]; omega
  have a := even_first (p (W i) (mem_image_of_mem W (mem_univ _))) s e
  have u := first_divisor W top d i a (r:=c i+1) (by rw [w,raised]; omega)
  rwa [w,raised,Nat.add_assoc] at u

theorem single_step (h : ∀ i, c i<n) (m : ℕ)
    (skip : ∀ i, ¬ m+1+(c i+1) ∣ modulus (c i+1)) :
    single (m+1) c = up '' single m c := by
  apply Set.Subset.antisymm _ (single_lift h m)
  rintro _ ⟨⟨W,d,w,rfl⟩,p⟩
  let V (i : Fin n) := W i/2
  have bit (i : Fin n) : W i=2*V i+1 := by
    have a : W i%2≠0 := fun e => skip i (jump h W d w p i e)
    unfold V
    omega
  have wV (i : Fin n) : wt (V i)=raised m c i := by
    have a := w i
    rw [bit,wt_odd,raised] at a
    unfold raised
    omega
  have t (i : Fin n) : wt (V i)<m+n := by rw [wV,raised]; have := h i; omega
  have eq : W=fun i => 2*V i+1 := funext bit
  refine ⟨codes V,⟨⟨V,?_,wV,rfl⟩,?_⟩,?_⟩
  · rwa [eq,lift_det _ _ t] at d
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    have g := p (W i) (mem_image_of_mem W (mem_univ i))
    rwa [bit,small_next] at g
  · rw [eq]
    simp [up,codes,image_image,Function.comp_def]

theorem stable (h : ∀ i, c i<n) (ready : onset c ≤ m) (q : ℕ) :
    single (m+q) c = (up^[q]) '' single m c := by
  induction q with
  | zero => simp
  | succ q ih =>
    have skip (i : Fin n) : ¬m+q+1+(c i+1) ∣ modulus (c i+1) := by
      intro d
      have u := Nat.le_of_dvd (modulus_pos _) d
      have t : modulus (c i+1)-(c i+1)≤onset c :=
        le_sup (f:=fun j => modulus (c j+1)-(c j+1)) (mem_univ i)
      omega
    rw [← Nat.add_assoc,single_step h _ skip,ih,Set.image_image,Function.iterate_succ']
    rfl

theorem stable_count (h : ∀ i, c i<n) (ready : onset c ≤ m) (q : ℕ) :
    (single (m+q) c).ncard = (single m c).ncard := by
  rw [stable h ready,(up_injective.iterate q).injOn.ncard_image]

end WordBases.Pieces.WindowPoly
