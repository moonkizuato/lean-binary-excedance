module
public import WordBases.UniformRows

/-! A width-independent starting offset for each whole piece with
bounded initial multiplicity. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly
open SequenceProofs RisingRows Finset
variable {K n m q s : ℕ} {c : Fin n → ℕ}

private theorem short_no_jump (ready : delayLimit K ≤ m) {a : ℕ}
    (small : a ≤ K) (d : m+1+a ∣ modulus a) : False := by
  have sub : modulus a ∣ a.factorial := by
    apply Finset.lcm_dvd
    intro i hi
    exact Nat.dvd_factorial (Nat.succ_pos i) (mem_range.mp hi)
  have u := (Nat.le_of_dvd (Nat.factorial_pos _) (dvd_trans d sub)).trans
    (Nat.factorial_le small)
  unfold delayLimit at ready
  omega

theorem even_label {x t : ℕ} (e : x = letter t (wt x - t))
    (even : x%2=0) : wt x ≤ t := by
  by_contra hi
  obtain ⟨p,b⟩ : ∃ p, wt x - t = p+1 := ⟨wt x - t - 1, by omega⟩
  rw [b,letter,appendOnes,pow_succ',mul_assoc] at e
  have pos : 0 < 2^p*(2*(2^t-1)+1) := by positivity
  omega

theorem long_odd {c : Fin (s+q) → ℕ} (ok : c ∈ Profiles.allowed (s+q))
    (front : ∀ i, i.val<q → c i<K) (tail : ∀ i, q ≤ i.val → c i+1=s+q)
    (light : q≤K) (ready : delayLimit K ≤ m) {W : Fin (s+q) → ℕ}
    (unit : (Tiles.diagonal (m+1) W).det^2=1)
    (w : ∀ i, wt (W i) = raised (m+1) c i)
    (small : ∀ x ∈ codes W, x < 2^(wt x+1)) (i : Fin (s+q)) : W i % 2 ≠ 0 := by
  intro e
  have d := jump (fun j => (ok.2 j).2) W unit w small i e
  by_cases t : i.val<q
  · exact short_no_jump ready (by have := front i t;omega) d
  let j : Fin s := ⟨i.val-q,by omega⟩
  have eq : afterLight q j = i := Fin.ext (show i.val-q+q=i.val by omega)
  obtain ⟨k,inj,dvd,v⟩ := heavy_extraction ok front tail unit w small
  have hi := volume_limit light inj dvd j
  have val := v j
  rw [eq] at val
  have lo := even_label val e
  rw [w,raised] at lo
  have endp := tail i (by omega)
  omega

theorem whole_odd (ok : c ∈ Profiles.allowed n) (whole : Whole c)
    (few : (single 0 c).ncard ≤ K) (ready : delayLimit K ≤ m) {W : Fin n → ℕ}
    (unit : (Tiles.diagonal (m+1) W).det^2=1)
    (w : ∀ i, wt (W i) = raised (m+1) c i)
    (small : ∀ x ∈ codes W, x < 2^(wt x+1)) (i : Fin n) : W i % 2 ≠ 0 := by
  obtain ⟨q,light,hq,front,tail⟩ := light_prefix ok whole few
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le' hq
  exact long_odd ok front tail light ready unit w small i

theorem step_of_odd (ok : c ∈ Profiles.allowed n)
    (all : ∀ {W : Fin n → ℕ}, (Tiles.diagonal (m+1) W).det^2=1 →
      (∀ i, wt (W i)=raised (m+1) c i) →
      (∀ x ∈ codes W, x<2^(wt x+1)) → ∀ i, W i%2 ≠ 0) :
    single (m+1) c = up '' single m c := by
  have h := fun i => (ok.2 i).2
  apply Set.Subset.antisymm _ (single_lift h m)
  rintro _ ⟨⟨W,d,w,rfl⟩,p⟩
  let V (i : Fin n) := W i/2
  have bit (i : Fin n) : W i=2*V i+1 := by
    have := all d w p i
    unfold V
    omega
  have wV (i : Fin n) : wt (V i)=raised m c i := by
    have a := w i
    rw [bit,wt_odd,raised] at a
    unfold raised
    omega
  have t (i : Fin n) : wt (V i)<m+n := by rw [wV,raised];have := h i;omega
  have eq : W=fun i => 2*V i+1 := funext bit
  refine ⟨codes V,⟨⟨V,?_,wV,rfl⟩,?_⟩,?_⟩
  · rwa [eq,lift_det _ _ t] at d
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    have g := p (W i) (mem_image_of_mem W (mem_univ i))
    rw [bit,wt_odd,pow_succ] at g
    omega
  rw [eq]
  simp [up,codes,image_image,Function.comp_def]

theorem whole_step (ok : c ∈ Profiles.allowed n) (whole : Whole c)
    (few : (single 0 c).ncard ≤ K) (ready : delayLimit K ≤ m) :
    single (m+1) c = up '' single m c :=
  step_of_odd ok (fun {W} => whole_odd ok whole few ready (W:=W))

end WordBases.Pieces.WindowPoly
