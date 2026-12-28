module
public import WordBases.ThirdSingle

/-! A lone suffix zero after its second one gives the two normalized
rows (0,1,1), (2,3,2). No pair of words can complete them as required. -/
@[expose] public section
namespace WordBases.Window.Head
open SequenceProofs RisingRows
variable {x y z u v : Row} {t : ℤ} {m n : ℕ}

def scaleRow (d : ℤ) (x : Row) : Row := (d*x.1,d*x.2.1,d*x.2.2)

theorem scale_det (d : ℤ) (x y z : Row) : det (scaleRow d x) y z=d*det x y z := by
  simp only [det,scaleRow]
  ring

theorem scale_gap (d : ℤ) (k : ℕ) (x : Row) : gap k (scaleRow d x) = scaleRow d (gap k x) := by
  simp only [gap,scaleRow,Prod.mk.injEq]
  exact ⟨by ring,by ring,by ring⟩

theorem normalized (g : Double 2 (scaleRow 3 u) (scaleRow 2 v) y z) :
    det u y z=1 ∧ det v y z= -1 := by
  have p := g.light
  have q := g.full
  rw [scale_det] at p q
  omega

theorem cross_three (f : Fixed y) (g : Fixed z) (e : u.1=0)
    (p : det u y z=1) (q : det v y z= -1)
    (ny : y≠(1,0,0)) (nz : z≠(1,0,0)) : 3 ∣ y.1*z.2.1 - y.2.1*z.1 := by
  have t : Double 2 (scaleRow 3 u) (scaleRow 2 v) y z :=
    ⟨by decide,le_rfl,by rw [scale_det,p,mul_one],by rw [scale_det,q]; decide⟩
  rcases t.cases_fixed f g (by simp [scaleRow,e]) with a|a|a|a
  · contradiction
  · contradiction
  · exact dvd_sub (dvd_mul_of_dvd_left a.1 _) (dvd_mul_of_dvd_left a.2 _)
  · exact dvd_sub (dvd_mul_of_dvd_right a.2 _) (dvd_mul_of_dvd_right a.1 _)

private theorem normal (f : Fixed y) (g : Fixed z)
    (p : det (0,1,1) y z=1) (q : det (2,3,2) y z= -1) :
    ∃ t, OnLine t y ∧ OnLine t z := by
  have ny : y≠(1,0,0) := by
    rintro rfl
    simp [det] at p q
    rcases g.alternatives with h|h <;> omega
  have nz : z≠(1,0,0) := by
    rintro rfl
    simp [det] at p q
    linarith [f.bounds.middle]
  have c := cross_three f g rfl p q ny nz
  simp only [det,zero_mul,zero_add,one_mul] at p q
  have six : 6 ∣ y.1*z.2.1 - y.2.1*z.1 := by omega
  obtain ⟨s,e⟩ := six
  refine ⟨s,?_,?_⟩
  all_goals
    have a : y.2.1*z.2.2-y.2.2*z.2.1=3*s-2 := by linarith
    have b : y.2.2*z.1-y.1*z.2.2=1-6*s := by linarith
    unfold OnLine fan line
  · linarith only [congrArg (fun v : ℤ => v*y.1) a,congrArg (fun v : ℤ => v*y.2.1) b,
      congrArg (fun v : ℤ => v*y.2.2) e]
  · linarith only [congrArg (fun v : ℤ => v*z.1) a,congrArg (fun v : ℤ => v*z.2.1) b,
      congrArg (fun v : ℤ => v*z.2.2) e]

private theorem empty_ends (u : Ends t y) (v : Ends t z) (p : det (0,1,1) y z=1) :
    False := by
  rcases u with ⟨e,rfl⟩|⟨e,d⟩ <;> rcases v with ⟨h,rfl⟩|⟨h,r⟩
  · simp [det] at p
  · omega
  · omega
  rcases d with d|d
  · rcases r with r|r
    · have bad : 2 ∣ det (0,1,1) y z := by
        simp only [det,zero_mul,zero_add,one_mul]
        exact dvd_add (dvd_sub (dvd_mul_of_dvd_right r _) (dvd_mul_of_dvd_left d _))
          (dvd_sub (dvd_mul_of_dvd_left d _) (dvd_mul_of_dvd_right r _))
      rw [p] at bad
      omega
    · have bad := r.volume (0,1,1) y
      have eq : det z (0,1,1) y=1 := by simp only [det] at p ⊢; linarith
      rw [eq] at bad
      omega
  · have bad := d.volume z (0,1,1)
    have eq : det y z (0,1,1)=1 := by simp only [det] at p ⊢; linarith
    rw [eq] at bad
    omega

theorem lone_zero (p : det (0,1,1) (lead (wt m) m) (lead (wt n) n)=1)
    (q : det (2,3,2) (lead (wt m) m) (lead (wt n) n)= -1) : False := by
  obtain ⟨t,a,b⟩ := normal (fixed_lead m) (fixed_lead n) p q
  exact empty_ends (onLine_cases a) (onLine_cases b) p

end WordBases.Window.Head
