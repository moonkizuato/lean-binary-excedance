module
public import WordBases.GapPlanes

/-! Arithmetic of two units. Their common rows span a primitive plane. -/
@[expose] public section
namespace WordBases.Window.Head
open SequenceProofs RisingRows

variable {u v y z : Row} {a : ℤ} {m n : ℕ}

structure Double (a : ℤ) (u v y z : Row) : Prop where
  lo : 1≤a
  hi : a≤2
  light : det u y z=3
  full : det v y z= -a

theorem Double.primitive (t : Double a u v y z) :
    ∃ x : Row, det x y z=1 := by
  obtain ⟨lo,hi,p,q⟩ := t
  rcases (show a=1 ∨ a=2 by omega) with rfl|rfl
  · refine ⟨opposite v,?_⟩
    simp only [opposite,det] at q ⊢
    linarith
  · refine ⟨(u.1+v.1,u.2.1+v.2.1,u.2.2+v.2.2),?_⟩
    simp only [det] at p q ⊢
    linarith

theorem Double.cases_fixed (t : Double a u v y z) (f : Fixed y) (g : Fixed z)
    (zero : u.1=0) :
    y=(1,0,0) ∨ z=(1,0,0) ∨ Three y ∨ Three z := by
  obtain ⟨x,h⟩ := t.primitive
  rcases f.split with pure|e|d|b
  · exact .inl pure
  · rcases g.split with pure|e'|d|b
    · exact .inr (.inl pure)
    · have dh : 2 ∣ det u y z := by
        simp only [det,zero,zero_mul,zero_add]
        exact dvd_add
          (dvd_mul_of_dvd_right (dvd_sub (dvd_mul_of_dvd_right e' _) (dvd_mul_of_dvd_left e _)) _)
          (dvd_mul_of_dvd_right (dvd_sub (dvd_mul_of_dvd_left e _) (dvd_mul_of_dvd_right e' _)) _)
      rw [t.light] at dh
      omega
    · exact .inr (.inr (.inr d))
    · exact (b.impossible x y (by unfold det at h ⊢; linarith)).elim
  · exact .inr (.inr (.inl d))
  · exact (b.impossible z x (by unfold det at h ⊢; linarith)).elim

theorem Double.ne_three (t : Double a u v y z) : ¬ 3 ∣ det v y z := by
  have lo := t.lo
  have hi := t.hi
  rw [t.full]
  omega

theorem Double.one_pure (t : Double a u v y z) (f : Fixed y) (g : Fixed z)
    (zero : u.1=0) (r : Three v) : y=(1,0,0) ∨ z=(1,0,0) := by
  rcases t.cases_fixed f g zero with h|h|h|h
  · exact .inl h
  · exact .inr h
  · exfalso
    apply t.ne_three
    unfold det
    exact dvd_add (dvd_add (dvd_mul_of_dvd_left r.1 _) (dvd_mul_of_dvd_left r.2 _))
      (dvd_mul_of_dvd_right (dvd_sub (dvd_mul_of_dvd_left h.1 _) (dvd_mul_of_dvd_left h.2 _)) _)
  · exfalso
    apply t.ne_three
    unfold det
    exact dvd_add (dvd_add (dvd_mul_of_dvd_left r.1 _) (dvd_mul_of_dvd_left r.2 _))
      (dvd_mul_of_dvd_right (dvd_sub (dvd_mul_of_dvd_right h.2 _) (dvd_mul_of_dvd_right h.1 _)) _)

/-- The two fixed words in the order that makes the light determinant positive. -/
def Peers (m n : ℕ) : Prop :=
  ∃ j : ℕ, wt m=j+2 ∧ m=appendOnes 10 j ∧ n=appendOnes 6 j

private theorem recover (p : Early m) (q : Early n) (h : wt m=wt n)
    (e : det (0,1,0) (lead (wt m) m) (lead (wt n) n)=3) : Peers m n := by
  obtain ⟨a,i,ma,mi,la,ea,fa⟩ := p
  obtain ⟨b,j,nb,nj,lb,eb,fb⟩ := q
  rw [fa,fb] at e
  simp only [det,zero_mul,one_mul,zero_add,add_zero] at e
  have t : (a:ℤ)-b=1 := by linarith
  have i2 : i=j := by omega
  obtain ⟨rfl,rfl⟩ : a=2 ∧ b=1 := by omega
  exact ⟨i,mi,ma,by rw [i2]; exact nb⟩

private theorem planes (t : Double a (0,1,0) (1,0,0) y z) (f : Fixed y) (g : Fixed z) :
    ∃ d : ℤ, Plane a d y ∧ Plane a d z := by
  have p := t.light
  have q := t.full
  have lo := t.lo
  have h : 3 ∣ y.1*z.2.1 - y.2.1*z.1 := by
    rcases t.cases_fixed f g rfl with e|e|e|e
    · simp [e,det] at q
      omega
    · simp [e,det] at q
      omega
    · exact dvd_sub (dvd_mul_of_dvd_left e.1 _) (dvd_mul_of_dvd_left e.2 _)
    · exact dvd_sub (dvd_mul_of_dvd_right e.2 _) (dvd_mul_of_dvd_right e.1 _)
  obtain ⟨c,ec⟩ := h
  simp only [det,zero_mul,one_mul,zero_add,add_zero] at p q
  refine ⟨-c,?_,?_⟩ <;> unfold Plane
  · linarith only [congrArg (fun v : ℤ => v*y.2.1) p,
      congrArg (fun v : ℤ => v*y.1) q,congrArg (fun v : ℤ => v*y.2.2) ec]
  · linarith only [congrArg (fun v : ℤ => v*z.2.1) p,
      congrArg (fun v : ℤ => v*z.1) q,congrArg (fun v : ℤ => v*z.2.2) ec]

theorem bare_pair (t : Double a (0,1,0) (1,0,0) (lead (wt m) m) (lead (wt n) n))
    (w : wt m=wt n) : a=1 ∧ Peers m n := by
  obtain ⟨d,p,q⟩ := planes t (fixed_lead m) (fixed_lead n)
  rcases plane_options t.lo t.hi p with ⟨e,y⟩|⟨e,l,y⟩ <;>
    rcases plane_options t.lo t.hi q with ⟨e',z⟩|⟨e',_,z⟩
  · exfalso
    apply t.ne_three
    simp only [det,zero_mul,one_mul,add_zero]
    exact dvd_sub (dvd_mul_of_dvd_left y _) (dvd_mul_of_dvd_right z _)
  · omega
  · omega
  · exact ⟨l,recover y z w t.light⟩

end WordBases.Window.Head
