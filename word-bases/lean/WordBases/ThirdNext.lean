module
public import WordBases.ThirdOdd

/-! If the second zero has height seven modulo eight, the third
and fourth zero heights are determined modulo four. -/
@[expose] public section
namespace WordBases.Window.Head
open SequenceProofs RisingRows
variable {k l j : ℕ} {u v : Row}

def defect (u v : Row) := diff (scaleRow 3 u) v

def Partial (d : ℤ) (u : Row) := 8∣u.1 ∧ 8∣u.2.1 ∧ d∣u.2.2

theorem defect_gap (k : ℕ) (u v : Row) :
    defect (gap k u) (gap k v)=gap k (defect u v) := by
  rw [defect,defect,diff_gap,scale_gap]

private theorem evolve {d e : ℤ} (h : Partial d u) (a : e∣(k-1:ℤ)*d) (b : e∣8) :
    Partial e (gap k u) := by
  refine ⟨dvd_mul_of_dvd_right h.1 _,dvd_add (dvd_mul_of_dvd_right h.1 _)
    (dvd_mul_of_dvd_right h.2.1 _),?_⟩
  refine dvd_add (dvd_trans b (dvd_add (dvd_mul_of_dvd_right h.1 _)
    (dvd_mul_of_dvd_right h.2.1 _))) ?_
  exact dvd_trans a (mul_dvd_mul (dvd_refl _) h.2.2)

private theorem start_seven (h : k%8=7) : Partial 2 (defect (lightAt k) (fullAt k)) := by
  have p : 8 ∣ (k+1:ℤ) := by omega
  have b := dvd_mul_of_dvd_right p (k:ℤ)
  rw [show (k:ℤ)*(k+1:ℤ)=2*tri (k+1) by
    have q := twice (k+1)
    push_cast at q
    linarith] at b
  simp only [Partial,defect,diff,scaleRow,lightAt,fullAt,gap,mul_one,mul_zero,zero_add]
  omega

private theorem impossible8 (a : Opposes u v) (h : Partial 8 (defect u v)) : False :=
  a.forbids 3 (d:=8) (by decide) h

theorem third_seven (h : k%8=7)
    (a : Opposes (gap l (lightAt k)) (gap l (fullAt k))) : l%4=3 := by
  have b := third_odd (by omega) a
  by_contra n
  apply impossible8 a
  rw [defect_gap]
  exact evolve (start_seven h) (by omega) (by decide)

private theorem parity (h : k%4=3) : 2∣tri k-1 := by
  have e := dvd_mul_of_dvd_left (show 4∣(k+1:ℤ) by omega) ((k:ℤ)-2)
  have c : 4∣2*tri k-2 := by rw [twice];convert e using 1;ring
  omega

private theorem even_row (e : j%4=2) (z : u.1=0) (p : 2∣u.2.1-1) (s : 2∣u.2.2-1) :
    Multiple 2 (gap j u) := by
  have b : 2∣(j:ℤ)-2 := by omega
  have r := dvd_mul_of_dvd_left (show 4∣(j:ℤ)-2 by omega) ((j:ℤ)+1)
  have t : 4∣2*tri j-2 := by rw [twice];convert r using 1;ring
  have c := dvd_mul_of_dvd_left (show 2∣(j:ℤ) by omega) u.2.1
  have d := dvd_mul_of_dvd_right p (tri j)
  have f := dvd_mul_of_dvd_right s ((j:ℤ)-1)
  rw [mul_sub,mul_one] at d f
  simp only [Multiple,gap,z,mul_zero,zero_add]
  omega

theorem fourth_seven (h : k%8=7)
    (a : Opposes (gap j (gap l (lightAt k))) (gap j (gap l (fullAt k)))) :
    j%4=0 := by
  have s := third_seven h a.back
  have odd : j%2=0 := by
    by_contra bad
    apply impossible8 a
    rw [defect_gap,defect_gap]
    have r : Partial 4 (gap l (defect (lightAt k) (fullAt k))) :=
      evolve (start_seven h) (by omega) (by decide)
    exact evolve r (by omega) (by decide)
  by_contra ne
  have t : Multiple 2 (gap j (gap l (lightAt k))) := by
    apply even_row (by omega)
    · simp [lightAt,gap]
    · have b := dvd_mul_of_dvd_left (show 2∣(l:ℤ)-1 by omega) (k:ℤ)
      rw [sub_mul,one_mul] at b
      simp only [gap,lightAt,mul_zero,mul_one,zero_add]
      omega
    · have b := dvd_mul_of_dvd_right (show 2∣(k:ℤ)-1 by omega) (tri l)
      have p := dvd_mul_of_dvd_left (show 2∣(l:ℤ)-1 by omega) (lightAt k).2.2
      have q := parity s
      rw [mul_sub,mul_one] at b
      have x : (lightAt k).1=0 := by simp [lightAt,gap]
      have y : (lightAt k).2.1=k := by simp [lightAt,gap]
      simp only [gap,x,y,mul_zero,zero_add]
      omega
  obtain ⟨v,e,_⟩ := a
  have := t.dot_dvd v
  rw [e] at this
  omega

end WordBases.Window.Head
