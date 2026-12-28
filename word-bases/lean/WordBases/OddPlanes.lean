module
public import WordBases.OddWalk

/-! An integer normal to the fixed rows determines a plane pencil.
The finite tests exclude its small parameters and all odd paths. -/
@[expose] public section
namespace WordBases.Window.Head
open SequenceProofs RisingRows

namespace FilterOdd
variable {m k : ℕ} {x w y z n : Row}

private theorem normal_eq (zero : x.1=0) (a : dot x n=1) (b : dot w n= -1) :
    (forms x w).1.1*n.2.2-(forms x w).2.1=x.2.1*w.1*n.1 ∧
    1-x.2.2*n.2.2=x.2.1*n.2.1 := by
  simp only [forms,dot,zero,zero_mul,zero_add] at a b ⊢
  constructor
  · linarith only [congrArg (fun t : ℤ => t*w.2.1) a,congrArg (fun t : ℤ => t*x.2.1) b]
  · linarith only [a]

theorem lower_sound (bound : lower m x w=true)
    (zero : x.1=0) (a : dot x n=1) (b : dot w n= -1) : |(m:ℤ)| ≤ |n.2.2| := by
  by_contra! lt
  rw [abs_of_nonneg (Int.natCast_nonneg m),abs_lt] at lt
  let i := (n.2.2+m).toNat
  have mem : i ∈ List.range (2*m+1) := List.mem_range.mpr (by unfold i; omega)
  have r := List.all_eq_true.mp bound i mem
  have e : (i:ℤ)-m=n.2.2 := by unfold i; omega
  simp only [e,Bool.or_eq_true,decide_eq_true_eq] at r
  obtain ⟨f,g⟩ := normal_eq zero a b
  exact r.elim (fun p => p (Int.emod_eq_zero_of_dvd ⟨_,g⟩))
    (fun p => p (Int.emod_eq_zero_of_dvd ⟨_,f⟩))

theorem test_sound (ok : test x w=true) (zero : x.1=0)
    (a : dot x n=1) (b : dot w n= -1) (path : OddPath k y) (plane : dot y n=0) :
    False := by
  simp only [test,Bool.and_eq_true] at ok
  have sz := lower_sound ok.1 zero a b
  apply strong_sound x w ok.2 path sz
  obtain ⟨f,g⟩ := normal_eq zero a b
  simp only [forms,dot] at f plane ⊢
  linarith only [congrArg (fun t : ℤ => t*y.1) f,
    congrArg (fun t : ℤ => t*w.1*y.2.1) g,
    congrArg (fun t : ℤ => t*x.2.1*w.1) plane]

theorem impossible {i j : ℕ} (ok : test x w=true) (adv : Ahead x w)
    (first : y=lead (wt i) i) (second : z=lead (wt j) j)
    (a : det x y z=1) (b : det w y z= -1) : False := by
  have f : Fixed y := first.symm ▸ fixed_lead i
  have g : Fixed z := second.symm ▸ fixed_lead j
  obtain ⟨imp,imp'⟩ := adv.impure f g a b
  have ny : PrimitiveRow y := ⟨cross z x,by
    change det y z x=1
    unfold det at a ⊢; linarith only [a]⟩
  have nz : PrimitiveRow z := ⟨cross x y,by
    change det z x y=1
    unfold det at a ⊢; linarith only [a]⟩
  have y0 : dot y (cross y z)=0 := by simp only [dot,cross]; ring
  have z0 : dot z (cross y z)=0 := by simp only [dot,cross]; ring
  by_cases ev : (2:ℤ) ∣ y.1
  · have odd : ¬ (2:ℤ) ∣ z.1 := by
      intro h
      have d : 2 ∣ det x y z := by
        simp only [det,adv.zero,zero_mul,zero_add]
        exact dvd_add (dvd_mul_of_dvd_right
          (dvd_sub (dvd_mul_of_dvd_right h _) (dvd_mul_of_dvd_left ev _)) _)
          (dvd_mul_of_dvd_right
          (dvd_sub (dvd_mul_of_dvd_left ev _) (dvd_mul_of_dvd_right h _)) _)
      rw [a] at d
      omega
    rw [second] at imp' nz odd z0
    exact test_sound ok adv.zero (n:=cross y z) a b ((odd_path j nz odd).resolve_left imp')
      (by rw [second]; exact z0)
  rw [first] at imp ny ev y0
  exact test_sound ok adv.zero (n:=cross y z) a b ((odd_path i ny ev).resolve_left imp)
    (by rw [first]; exact y0)

end FilterOdd

end WordBases.Window.Head
