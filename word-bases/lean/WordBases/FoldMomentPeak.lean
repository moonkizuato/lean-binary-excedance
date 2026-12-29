module
public import WordBases.FoldMomentBound

/-! The constant vector realizes the coefficient bound for every order. Sharpness leaves both smaller orders sharp on a suffix. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment
open Finset
variable {n m i j k x y a b r s t w p d : ℕ}

variable {v : List ℕ}

theorem paired (k i v) :
    count (k+1) i i i (2::2::v)=
     count (k+1) (i+1) (i+1) (i+1) (2::v) +
       2*count (k+1) (i+2) (i+2) (i+2) v+count k (i+1) (i+1) (i+1) (2::v) := by
  rw [two (le_refl i) (le_refl i) (by omega : 2=i-i+(i-i)+2)]
  have h : i+1 < i+2 := by omega
  have f : arm k i i i (2::v) 0 2=count (k+1) (i+2) (i+2) (i+2) v := by
    rw [arm,ite_eq_left (by unfold fits;omega),blocked_right h]
    simp [arm,fits]
  have g : arm k i i i (2::v) 2 0=count (k+1) (i+2) (i+2) (i+2) v := by
    rw [arm,ite_eq_left (by unfold fits;omega),blocked_left h]
    simp [arm,fits]
  rw [f,g]
  omega

theorem value (n k i) : count k i i i (List.replicate n 2)=coeff k n := by
  induction n using Nat.twoStepInduction generalizing k i with
  | zero =>
    cases k with
    | zero => rw [plain,base,const_two]
    | succ k => simp [stop,none]
  | one =>
    cases k with
    | zero => rw [plain,base,const_two]
    | succ k =>
      rw [List.replicate_succ,two (le_refl i) (le_refl i) (by omega : 2=i-i+(i-i)+2),first]
      simp [arm,stop]
      cases k <;> simp [plain,ways,stop,none,base,jac]
  | more n f g =>
    cases k with
    | zero => rw [plain,base,const_two]
    | succ k =>
      rw [List.replicate_succ,List.replicate_succ,paired,← List.replicate_succ,g,g,f,step]

theorem limit_all (k i v) :
    count k i i i v ≤ count k i i i (List.replicate v.length 2) := by
  rw [value];exact le ..

theorem head_two (l : k≤v.length) (e : v.length≠1 ∨ k≠0)
    (q : count (k+1) i i i (w::v)=coeff (k+1) (v.length+1)) : w=2 := by
  by_cases t : w≤1
  · have z := narrow (k:=k) (w:=w) (i:=i) (a:=i) (b:=i) (holds v) (by omega)
    have := twice_lt l e
    omega
  by_cases u : 3≤w
  · have s := wide (k:=k) (d:=w) (w:=w) (holds v) (le_refl i) (le_refl i) (by omega) (by omega)
    have := strict l e u
    omega
  omega

theorem tail (h : count (k+1) i i i (2::v)=coeff (k+1) (v.length+1)) :
    count (k+1) (i+1) (i+1) (i+1) v=coeff (k+1) v.length ∧
    count k (i+1) (i+1) (i+1) v=coeff k v.length := by
  have a := charge (k:=k) (x:=0) (y:=2) (a:=i) (b:=i) (i:=i) (j:=2)
    (holds v) (by omega) (by omega)
  have b := charge (k:=k) (x:=2) (y:=0) (a:=i) (b:=i) (i:=i) (j:=2)
    (holds v) (by omega) (by omega)
  have x := le (k+1) (i+1) (i+1) (i+1) v
  have y := le k (i+1) (i+1) (i+1) v
  rw [two (le_refl i) (le_refl i) (by omega : 2=i-i+(i-i)+2),coeff_next] at h
  omega

theorem unique (v : List ℕ) (l : k≤v.length) (e : v.length≠2 ∨ k≠1)
    (q : count k i i i v = coeff k v.length) : v=List.replicate v.length 2 := by
  induction v generalizing k i with
  | nil => rfl
  | cons w v ih =>
    cases k with
    | zero => rw [plain,base] at q;exact at_peak i _ q
    | succ k =>
      rw [List.length_cons] at l e q
      have w2 := head_two (by omega : k≤v.length) (by omega) q
      subst w
      rw [List.length_cons,List.replicate_succ]
      obtain ⟨a,b⟩ := tail q
      by_cases s : v.length=2 ∧ k=1
      · exact congrArg (List.cons 2) (ih (by omega) (by omega) a)
      exact congrArg (List.cons 2) (ih (by omega) (by omega) b)

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment
