module
public import WordBases.LightAtoms

/-! For each bounded number of terms, short relations must occupy a narrow band of folded indices. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Sparse
open Finset
variable {n m q k a b c d u v i j r s t w : ℕ}

variable {S T : Finset ℕ} {f : ℕ → ℤ}

theorem power_pos (b : ℕ) (hk : 0<k) : 0<power b k := by
  unfold power
  positivity

theorem leading (hk : 0<k) (size : update b k≤n) :
    (n+2)^power b k ≤ 2^(3*n) := by
  let a := power b k
  have h : 2≤n := le_trans (show 2≤2*k by omega) ((scale b hk).trans size)
  have ha : a≤n := (Nat.le_mul_of_pos_right a (show 0<bits a by unfold bits;omega)).trans size
  have e := near (power_pos b hk) (show n-1≤n by omega) (le_refl n)
    (by rw [show n-(n-1)=1 by omega,mul_one];exact size)
  rw [Nat.choose_symm (show 1≤n by omega),Nat.choose_one_right] at e
  calc
    _ ≤ (2*n)^a := Nat.pow_le_pow_left (by omega) _
    _ = 2^a*n^a := mul_pow _ _ _
    _ ≤ 2^n*2^(2*n) := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) ha) e
    _ = _ := by rw [← pow_add,show n+2*n=3*n by omega]

theorem product (hk : 0<k) (size : update b k≤n) (budget : w≤n+2)
    (small : #T<b) (lo : ∀ j ∈ T, u≤j) (hi : ∀ j ∈ T, j≤n)
    (close : ∀ j ∈ T, update b k*(j-u)≤n) :
    (w*boost u T)^power b k≤2^(n*(2*b+1)) := by
  have p : boost u T^power b k ≤ (2^(2*n))^#T := by
    unfold boost
    rw [← prod_pow,← prod_const]
    exact prod_le_prod fun j hj => near (power_pos b hk) (lo j hj) (hi j hj) (close j hj)
  rw [mul_pow]
  calc
    _ ≤ 2^(3*n)*(2^(2*n))^#T :=
      Nat.mul_le_mul ((Nat.pow_le_pow_left budget _).trans (leading hk size)) p
    _ = 2^(3*n+2*n*#T) := by rw [← pow_mul,← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide)
      (by nlinarith [Nat.mul_le_mul_left n (show #T+1≤b by omega)])

def radius (b : ℕ) : ℕ → ℕ → ℕ
  | 0,k => k
  | d+1,k => radius b d (update b k)

theorem grow (b d : ℕ) (hk : 0<k) : k≤radius b d k := by
  induction d generalizing k with
  | zero => exact le_rfl
  | succ d ih =>
    rw [radius]
    have u := scale b hk
    exact le_trans (by omega : k≤update b k) (ih (by omega))

theorem localize {S : Finset ℕ} (hi : ∀ j ∈ S, 2*j≤n) (hm : m∈S)
    (top : ∀ j ∈ S, j≤m) (cap : #S≤b)
    (jump : ∀ v ∈ S, ∀ u ∈ above S v, (∀ j ∈ above S v, u≤j) →
      n.choose u≤((n+2)*boost u (above S v))*n.choose v)
    (hk : 0<k) (wide : radius b d k≤n) (hv : v∈S) (left : #(above S v)≤d) :
    k*(m-v)≤n := by
  induction d generalizing v k with
  | zero =>
    have z : above S v=∅ := Finset.card_eq_zero.mp (by omega)
    have l : m≤v := le_of_not_gt (fun h => (Finset.notMem_empty m)
      (z ▸ (show m∈above S v from mem_filter.mpr ⟨hm,h⟩)))
    simp [Nat.sub_eq_zero_of_le l]
  | succ d ih =>
    by_cases l : m≤v
    · simp [Nat.sub_eq_zero_of_le l]
    have ne : (above S v).Nonempty := ⟨m,mem_filter.mpr ⟨hm,lt_of_not_ge l⟩⟩
    let u := (above S v).min' ne
    have hu : u∈above S v := min'_mem _ _
    have lo : ∀ j ∈ above S v, u≤j := fun j hj => min'_le _ j hj
    obtain ⟨us,vu⟩ := mem_filter.mp hu
    have sub : above S u ⊂ above S v := by
      constructor
      · intro j hj
        obtain ⟨g,h⟩ := mem_filter.mp hj
        exact mem_filter.mpr ⟨g,vu.trans h⟩
      exact fun z => (lt_irrefl u) (mem_filter.mp (z hu)).2
    have small : #(above S u)≤d := by have := card_lt_card sub;omega
    have pos : 0<update b k := lt_of_lt_of_le (by omega) (scale b hk)
    have close := ih pos wide us small
    have narrow : #(above S v)<b :=
      (card_lt_card (show above S v ⊂ S from filter_ssubset.mpr ⟨v,hv,by omega⟩)).trans_le cap
    apply shrink hk vu (top u us) (hi m hm) close (jump v hv u hu lo)
    apply product hk ((grow b d pos).trans wide) le_rfl narrow lo
    · intro j hj
      have := hi j (mem_filter.mp hj).1
      omega
    intro j hj
    exact (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (top j (mem_filter.mp hj).1) u)).trans close

end WordBases.Pieces.WindowPoly.Path.Shift.Sparse
