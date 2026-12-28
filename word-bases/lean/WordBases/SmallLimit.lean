module
public import WordBases.DegreeLower
public import WordBases.QuadraticCap

/-! A second, computable offset bound. For many heavy rows it uses
only a quadratic excess. Short profiles use a common multiple. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly
open SequenceProofs RisingRows Finset
variable {n m s q t K : ℕ} {c : Fin n → ℕ}

def smallLimit (K : ℕ) := min (delayLimit K) (max (modulus (2*K)) (2*K*K))

theorem degree_prefix (ok : c ∈ Profiles.allowed n) (g : Whole c)
    (few : (single 0 c).ncard ≤ K) :
    ∃ q t : ℕ, q+t≤K ∧ q+t≤n ∧ q*t<K ∧
      (∀ i, i.val<q → c i<q+t) ∧ (∀ i, q ≤ i.val → c i+1=n) := by
  let D := univ.filter (fun i => c i + 1 < n)
  by_cases nd : D.Nonempty
  · let j := D.max' nd
    have lo : c j+1<n := (mem_filter.mp (D.max'_mem nd)).2
    have lj := (light_bound 0 ok g j lo).trans_le few
    let q := j.val+1
    let t := c j+1-q
    have eq : q+t=c j+1 := Nat.add_sub_of_le (Nat.succ_le_succ (ok.2 j).1)
    have cut (i) : c i+1<n ↔ i.val<q := by
      constructor
      · intro u
        exact Nat.lt_succ_of_le (D.le_max' i (mem_filter.mpr ⟨mem_univ _,u⟩))
      intro u
      exact lt_of_le_of_lt (Nat.succ_le_succ (ok.1 (show i ≤ j from Nat.le_of_lt_succ u))) lo
    have last (i : Fin n) (h : i.val+1=q) : c i+1=q+t := by
      rw [eq,show i=j from Fin.ext (Nat.succ.inj h)]
    refine ⟨q,t,by omega,by omega,?_,?_,?_⟩
    · exact (degree_lower 0 (by omega) ok g last cut).trans few
    · intro i h
      have := ok.1 (show i ≤ j from Nat.le_of_lt_succ h)
      omega
    intro i h
    have := (cut i).not.mpr (not_lt_of_ge h)
    have := ok.2 i
    omega
  refine ⟨0,0,by omega,by omega,?_,fun i h => (Nat.not_lt_zero _ h).elim,?_⟩
  · exact (positive_count 0 ok).trans_le few
  intro i _
  have := ok.2 i
  by_contra ne
  exact nd ⟨i,mem_filter.mpr ⟨mem_univ _,by omega⟩⟩

private theorem limited (r : ℕ) (a : r≤2*K) (ready : modulus (2*K) ≤ m) :
    ¬m+1+r ∣ modulus r := by
  intro d
  have div : modulus r ∣ modulus (2*K) := by
    apply Finset.lcm_dvd
    intro i hi
    exact modulus_dvd (Nat.succ_pos _) ((mem_range.mp hi).trans_le a)
  have := (Nat.le_of_dvd (modulus_pos _) (dvd_trans d div)).trans ready
  omega

theorem reduced_odd {c : Fin (s+q) → ℕ} (ok : c ∈ Profiles.allowed (s+q))
    (size : q+t≤K) (deg : q*t<K)
    (front : ∀ i, i.val<q → c i<q+t) (tail : ∀ i, q ≤ i.val → c i+1=s+q)
    (ready : max (modulus (2*K)) (2*K*K) ≤ m) {W : Fin (s+q) → ℕ}
    (unit : (Tiles.diagonal (m+1) W).det^2=1)
    (w : ∀ i, wt (W i) = raised (m+1) c i)
    (small : ∀ x ∈ codes W, x < 2^(wt x+1)) (i : Fin (s+q)) : W i%2 ≠ 0 := by
  intro e
  have d := jump (fun j => (ok.2 j).2) W unit w small i e
  obtain ⟨lo,hi⟩ := max_le_iff.mp ready
  by_cases short : s<K
  · exact limited _ (by have := ok.2 i;omega) lo d
  by_cases early : i.val<q
  · exact limited _ (by have := front i early;omega) lo d
  let j : Fin s := ⟨i.val-q,by omega⟩
  have eq : afterLight q j = i := Fin.ext (show i.val-q+q=i.val by omega)
  obtain ⟨k,inj,dvd,v⟩ := heavy_extraction ok front tail unit w small
  rw [Nat.add_sub_cancel_left] at dvd
  have cap := quadratic_node (by omega) (by omega) (by omega) (by omega) deg.le inj dvd j
  have val := v j
  rw [eq] at val
  have b := even_label val e
  rw [w,raised] at b
  have endp := tail i (by omega)
  omega

theorem small_control (K : ℕ) : WholeControl K (smallLimit K) := by
  intro n c ok whole lt few m ready
  by_cases h : delayLimit K ≤ m
  · exact uniform_control K c ok whole lt few m h
  have bound : max (modulus (2*K)) (2*K*K) ≤ m := (min_le_iff.mp ready).resolve_left h
  obtain ⟨q,t,size,sz,deg,front,tail⟩ := degree_prefix ok whole few
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le' (show q≤n by omega)
  rw [step_of_odd ok (fun {W} => reduced_odd ok size deg front tail bound (W:=W)),
    up_injective.injOn.ncard_image]

theorem small_stability (ok : c ∈ Profiles.allowed n)
    (few : (single 0 c).ncard ≤ K) (ready : smallLimit K ≤ m) (r : ℕ) :
    single (m+r) c = (up^[r]) '' single m c :=
  control_sets (small_control K) ok few ready r

end WordBases.Pieces.WindowPoly
