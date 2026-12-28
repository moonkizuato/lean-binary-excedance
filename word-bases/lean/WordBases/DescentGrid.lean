module
public import WordBases.Mixed

/-! Simultaneous reduction through height eight. Gaps are in reverse
order, so the first list element is the final zero run of the word. -/
@[expose] public section
namespace WordBases.Window.Descent
open SequenceProofs RisingRows

/-- Least common multiple of the first ten moduli. -/
def screen : ℕ := 220717563218181944430616803502800

def clip (n : ℕ) := if n<5 then n else 5+(n-5)%2160

theorem clip_lt (n : ℕ) : clip n < 2165 := by unfold clip; split <;> omega

theorem clip_zero (n : ℕ) : clip n = 0 ↔ n = 0 := by unfold clip; split <;> omega

def reduce (x : Gaps) : Gaps := x.map clip
def boxed (x : Gaps) := ∀ g ∈ x, g < 2165

theorem reduce_boxed (x : Gaps) : boxed (reduce x) := by
  intro g hg
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hg
  exact clip_lt _

@[simp] theorem reduce_length (x : Gaps) : (reduce x).length=x.length := List.length_map _

def periods (q : ℕ) := ∀ k : Fin 10, k.val^2165 ≡ k.val^5 [MOD q]

instance (q : ℕ) : Decidable (periods q) := by unfold periods Nat.ModEq; infer_instance

set_option maxRecDepth 8000 in
theorem periods_screen : periods screen := by decide +kernel

set_option maxRecDepth 8000 in
theorem periods_end : periods 2592 := by decide +kernel

set_option maxRecDepth 8000 in
theorem periods_joint : periods 5601312 := by decide +kernel

variable {q h n : ℕ} {x y z : Gaps}

theorem power (ok : periods q) (low : n≤9) (a : ℕ) :
    n^(clip a) ≡ n^a [MOD q] := by
  have per : n^2165 ≡ n^5 [MOD q] := ok ⟨n,by omega⟩
  by_cases small : a<5
  · rw [clip,ite_eq_left small]
  have t : 5 ≤ clip a := by unfold clip; split <;> omega
  have loop (k : ℕ) : n^(clip a) ≡ n^(clip a+2160*k) [MOD q] := by
    induction k with
    | zero => simp [Nat.ModEq]
    | succ k ih =>
      apply ih.trans
      let b := clip a + 2160*k - 5
      have u : 5+b=clip a + 2160*k := by unfold b; omega
      have v : 2165+b=clip a + 2160*(k+1) := by unfold b; omega
      rw [← u,← v,pow_add _ 5 b,pow_add _ 2165 b]
      exact per.symm.mul (Nat.ModEq.refl _)
  have e : clip a+2160*((a-5)/2160) = a := by
    have := Nat.mod_add_div (a-5) 2160
    rw [clip,ite_eq_right small]; omega
  simpa only [e] using loop ((a-5)/2160)

theorem reduced_columns (ok : periods q) (x : Gaps) (small : x.length≤8) :
    congruent q (columns (reduce x)) (columns x) := by
  induction x with
  | nil => exact ⟨Nat.ModEq.refl _,Nat.ModEq.refl _,Nat.ModEq.refl _⟩
  | cons g gs ih =>
    rw [List.length_cons] at small
    obtain ⟨u,v,w⟩ := ih (by omega)
    change congruent q (columns (clip g::reduce gs)) _
    rw [columns,columns,reduce_length]
    refine ⟨(power ok (n:=gs.length+1+1) (by omega) g).mul u,
      (power ok (n:=gs.length+1) (by omega) g).mul (((Nat.ModEq.refl _).mul u).add v),?_⟩
    exact (power ok (n:=gs.length+1-1) (by omega) g).mul (((Nat.ModEq.refl _).mul v).add w)

def headRow (x y : Gaps) :=
  if x.length=y.length then columns x else lowerRow (columns x)

def test (q : ℕ) (x y z : Gaps) :=
  unit q (headRow x y) (columns y) (columns z)

theorem signed_test (ok : periods q) (tx : x.length≤8) (ty : y.length≤8) (tz : z.length≤8)
    (d : vol (headRow x y) (columns y) (columns z)=1) :
    test q (reduce x) (reduce y) (reduce z) = true := by
  have u : congruent q (headRow (reduce x) (reduce y)) (headRow x y) := by
    rw [headRow,headRow,reduce_length,reduce_length]
    have p := reduced_columns ok x tx
    split
    · exact p
    · exact ⟨Nat.ModEq.refl 0,p.1,p.2.1⟩
  obtain ⟨a,b,c⟩ := u
  obtain ⟨e,f,g⟩ := reduced_columns ok y ty
  obtain ⟨i,j,k⟩ := reduced_columns ok z tz
  have P := (((a.mul f).mul k).add ((b.mul g).mul i)).add ((c.mul e).mul j)
  have N := (((a.mul g).mul j).add ((b.mul e).mul k)).add ((c.mul f).mul i)
  have eq : pos (headRow x y) (columns y) (columns z)=
      1+neg (headRow x y) (columns y) (columns z) := by unfold vol at d; omega
  unfold pos neg at eq
  rw [eq] at P
  have same := P.trans ((Nat.ModEq.refl 1).add N.symm)
  rw [test,unit,beq_iff_eq]
  simpa only [Nat.ModEq,add_assoc] using same

end WordBases.Window.Descent
