module
public import WordBases.Completion

/-! An obstruction at the third suffix zero. A covector for a completed
pair pulls back across any number of subsequent zero steps. -/
@[expose] public section
namespace WordBases.Window.Head
open SequenceProofs RisingRows
variable {k l : ℕ} {u v : Row} {d : ℤ}

def pull (k : ℕ) (t : Row) : Row :=
  ((k+1:ℤ)*t.1+tri (k+1)*t.2.1+tetra (k+1)*t.2.2,
   k*t.2.1+tri k*t.2.2,(k-1:ℤ)*t.2.2)

theorem pull_eq (k : ℕ) (u t : Row) : dot u (pull k t)=dot (gap k u) t := by
  simp only [dot,pull,gap]
  ring

theorem Opposes.back (a : Opposes (gap k u) (gap k v)) : Opposes u v := by
  obtain ⟨t,p,q⟩ := a
  exact ⟨pull k t,by rw [pull_eq,p],by rw [pull_eq,q]⟩

theorem Opposes.prefix (a : Opposes (gap k u) (gap k v)) (ne : plus u v ≠ (0,0,0)) :
    Completes u v := (completes_iff ne).mpr (a.back.divides (content_divides _))

theorem Multiple.dot_dvd (h : Multiple d u) (t : Row) : d ∣ dot u t :=
  dvd_add (dvd_add (dvd_mul_of_dvd_left h.1 _) (dvd_mul_of_dvd_left h.2.1 _))
    (dvd_mul_of_dvd_left h.2.2 _)

theorem Opposes.forbids (a : Opposes u v) (r : ℤ) (bad : ¬ d∣r+1)
    (e : Multiple d (diff (scaleRow r u) v)) : False := by
  obtain ⟨t,p,q⟩ := a
  have z : dot (diff (scaleRow r u) v) t=r+1 := by
    simp only [dot,diff,scaleRow] at p q ⊢
    linarith only [congrArg (fun n => r*n) p,q]
  exact bad (z ▸ e.dot_dvd t)

def lightAt (k : ℕ) := gap k (0,1,1)
def fullAt (k : ℕ) := gap k (2,3,2)

private theorem second_parity (h : k%4=3) :
    let x := lightAt k
    let y := fullAt k
    2∣x.2.2-1 ∧ 4∣y.1 ∧ 2∣x.2.1-y.2.1 ∧ 4∣x.2.2-y.2.2 := by
  have a : 4 ∣ (k+1:ℤ) := by omega
  have b : 4 ∣ 3*tetra (k+1) := by rw [common];exact dvd_mul_of_dvd_left a _
  have e := dvd_mul_of_dvd_left a ((k:ℤ)-2)
  have c : 4∣2*tri k-2 := by rw [twice];convert e using 1;ring
  simp only [lightAt,fullAt,gap,mul_zero,mul_one,zero_add]
  omega

theorem third_odd (h : k%4=3)
    (a : Opposes (gap l (lightAt k)) (gap l (fullAt k))) : l%2=1 := by
  by_contra ne
  have p : 2 ∣ (l:ℤ) := by omega
  obtain ⟨f,g,m,n⟩ := second_parity h
  have z : (lightAt k).1=0 := by simp [lightAt,gap]
  by_cases b : 2∣tri l
  · apply a.forbids (d:=4) 1 (by decide)
    have c := dvd_mul_of_dvd_right g ((l:ℤ)+1)
    have d := dvd_mul_of_dvd_right g (tri (l+1))
    have e := dvd_mul_of_dvd_right g (tetra (l+1))
    have s := dvd_mul_of_dvd_right n ((l:ℤ)-1)
    have t : 4∣(l:ℤ)*((lightAt k).2.1-(fullAt k).2.1) := mul_dvd_mul p m
    have r : 4∣tri l*((lightAt k).2.1-(fullAt k).2.1) := mul_dvd_mul b m
    rw [mul_sub] at s t r
    simp only [Multiple,diff,scaleRow,gap,z,mul_zero,zero_add,one_mul]
    omega
  · obtain ⟨t,y,_⟩ := a
    have d : Multiple 2 (gap l (lightAt k)) := by
      have x : (lightAt k).2.1=k := by simp [lightAt,gap]
      have e : 2∣(k:ℤ)-1 := by omega
      have r := dvd_mul_of_dvd_left p (k:ℤ)
      have s := dvd_mul_of_dvd_right e (tri l)
      have w := dvd_mul_of_dvd_right f ((l:ℤ)-1)
      rw [mul_sub,mul_one] at s w
      simp only [Multiple,gap,z,x,mul_zero,zero_add]
      omega
    have := d.dot_dvd t
    rw [y] at this
    omega

end WordBases.Window.Head
