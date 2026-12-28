module
public import WordBases.ThirdResidues

/-! Exact obstruction to completing two integer rows by the same pair
with opposite prescribed signs. No word-realizability is asserted. -/
@[expose] public section
namespace WordBases.Window.Head
variable {x y u v t : Row} {d : ℤ}

def plus (u v : Row) : Row := (u.1+v.1,u.2.1+v.2.1,u.2.2+v.2.2)

def cross (u v : Row) : Row :=
  (u.2.1*v.2.2-u.2.2*v.2.1,u.2.2*v.1-u.1*v.2.2,u.1*v.2.1-u.2.1*v.1)

def dot (u v : Row) := u.1*v.1+u.2.1*v.2.1+u.2.2*v.2.2

def content (u : Row) : ℤ :=
  Int.gcd (Int.gcd u.1 u.2.1) u.2.2

theorem content_divides (u : Row) : Multiple (content u) u :=
  ⟨dvd_trans (Int.gcd_dvd_left _ _) (Int.gcd_dvd_left _ _),
    dvd_trans (Int.gcd_dvd_left _ _) (Int.gcd_dvd_right _ _),
    Int.gcd_dvd_right _ _⟩

theorem content_hit (u : Row) : ∃ t : Row, dot u t=content u := by
  let a : ℤ := Int.gcd u.1 u.2.1
  let b := Int.gcdA a u.2.2
  refine ⟨(Int.gcdA u.1 u.2.1*b,Int.gcdB u.1 u.2.1*b,Int.gcdB a u.2.2),?_⟩
  change _=((Int.gcd a u.2.2):ℤ)
  rw [Int.gcd_eq_gcd_ab]
  have h : a=u.1*Int.gcdA u.1 u.2.1+u.2.1*Int.gcdB u.1 u.2.1 :=
    Int.gcd_eq_gcd_ab _ _
  simp only [dot]
  unfold b
  linarith only [congrArg (fun c : ℤ => c*b) h]

def Opposes (u v : Row) : Prop := ∃ t, dot u t=1 ∧ dot v t= -1

def Completes (u v : Row) : Prop := ∃ x y, det u x y=1 ∧ det v x y= -1

theorem Completes.opposes (h : Completes u v) : Opposes u v := by
  obtain ⟨x,y,a,b⟩ := h
  exact ⟨cross x y,a,b⟩

theorem Opposes.divides (h : Opposes u v) (m : Multiple d (cross u v)) :
    Multiple d (plus u v) := by
  obtain ⟨t,p,q⟩ := h
  have e : plus u v=cross (cross u v) t := by
    have eq : cross (cross u v) t=diff (scaleRow (dot u t) v) (scaleRow (dot v t) u) := by
      simp only [cross,diff,scaleRow,dot,Prod.mk.injEq]
      exact ⟨by ring,by ring,by ring⟩
    rw [eq,p,q]
    simp [plus,diff,scaleRow,add_comm]
  rw [e]
  exact ⟨dvd_sub (dvd_mul_of_dvd_left m.2.1 _) (dvd_mul_of_dvd_left m.2.2 _),
    dvd_sub (dvd_mul_of_dvd_left m.2.2 _) (dvd_mul_of_dvd_left m.1 _),
    dvd_sub (dvd_mul_of_dvd_left m.1 _) (dvd_mul_of_dvd_left m.2.1 _)⟩

theorem completes_iff (ne : plus u v≠(0,0,0)) :
    Completes u v ↔ Multiple (content (cross u v)) (plus u v) := by
  refine ⟨fun h => h.opposes.divides (content_divides _),?_⟩
  intro h
  let g := content (cross u v)
  obtain ⟨a,ha⟩ := h.1
  obtain ⟨b,hb⟩ := h.2.1
  obtain ⟨c,hc⟩ := h.2.2
  let w : Row := (a,b,c)
  have e : plus u v=scaleRow g w := Prod.ext ha (Prod.ext hb hc)
  have nz : g≠0 := by
    intro z
    apply ne
    rw [e,z]
    simp [scaleRow]
  obtain ⟨s,ht⟩ := content_hit (cross u v)
  refine ⟨w,s,?_,?_⟩
  · apply mul_left_cancel₀ nz
    rw [mul_one,← scale_det]
    have eq : det (scaleRow g u) w s = det u (scaleRow g w) s := by
      unfold scaleRow det
      ring
    rw [eq,← e]
    change _=content (cross u v)
    rw [← ht]
    simp only [det,plus,cross,dot]
    ring
  · apply mul_left_cancel₀ nz
    rw [← scale_det]
    have eq : det (scaleRow g v) w s = det v (scaleRow g w) s := by
      unfold scaleRow det
      ring
    rw [eq,← e]
    change _=content (cross u v)*(-1)
    rw [← ht]
    simp only [det,plus,cross,dot]
    ring

end WordBases.Window.Head
