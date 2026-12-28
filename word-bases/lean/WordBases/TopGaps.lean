module
public import WordBases.NoSlide
public import WordBases.Residue

/-! Exact reduction of triples on their top three columns. Gap lists are
written from the rightmost one back to the leftmost one. An entry is the
number of zeros following the corresponding one. -/
@[expose] public section
namespace WordBases
namespace Window
open SequenceProofs RisingRows Sieve

abbrev Gaps := List ℕ

def word : Gaps → ℕ
  | [] => 0
  | g::gs => 2^g * (2 * word gs + 1)

theorem word_wt (x : Gaps) : wt (word x) = x.length := by
  induction x with
  | nil => exact wt_zero
  | cons g gs ih => rw [word,wt_shift,wt_odd,ih,List.length_cons]

theorem word_exists (n : ℕ) : ∃ w, word w = n := by
  induction n using Nat.binaryRec with
  | zero => exact ⟨[],rfl⟩
  | bit b n ih =>
    obtain ⟨w,rfl⟩ := ih
    cases b with
    | true => exact ⟨0::w,by rw [Nat.bit_true,word,pow_zero,one_mul]⟩
    | false =>
      cases w with
      | nil => exact ⟨[],rfl⟩
      | cons g gs =>
        exact ⟨(g+1)::gs,by rw [Nat.bit_false,word,word,pow_succ',mul_assoc]⟩

/-- The exact row in decreasing column order after adding one and g zeros. -/
def attach (k g : ℕ) (v : V) : V :=
  ((k+1)^g*v.1,k^g*(k*v.1+v.2.1),(k-1)^g*((k-1)*v.2.1+v.2.2))

def columns : Gaps → V
  | [] => (1,0,0)
  | g::gs => attach (gs.length+1) g (columns gs)

private theorem zero_run (g x i : ℕ) : B (2^g*x) i = i^g*B x i := by
  induction g with
  | zero => simp
  | succ g ih =>
    rw [pow_succ',mul_assoc,B_even,ih,pow_succ',mul_assoc]

theorem columns_eq (w : Gaps) : columns w = rowAt w.length (word w) := by
  induction w with
  | nil => decide +kernel
  | cons g gs ih =>
    rw [columns,ih,word,List.length_cons]
    have h : wt (word gs)+1 < gs.length+1+1 := by rw [word_wt]; omega
    simp only [attach,rowAt,zero_run,B_odd,B_above h,Nat.add_sub_cancel,mul_zero,zero_add]

abbrev InBox (h l : ℕ) := List.Forall₂ (Covers h l)

def cycle (q h l : ℕ) : Prop :=
  ∀ j : Fin 7, j.val^(h+l) ≡ j.val^h [MOD q]

instance (q h l : ℕ) : Decidable (cycle q h l) := by
  unfold cycle Nat.ModEq
  infer_instance

variable {h l q i j a : ℕ} {x y z : Gaps}

private theorem powers (ok : cycle q h l) (hij : Covers h l i j) (low : a ≤ 6) :
    a^i ≡ a^j [MOD q] := by
  have per : a^(h+l) ≡ a^h [MOD q] := ok ⟨a,by omega⟩
  rcases hij with rfl|⟨hle,t,rfl⟩
  · exact Nat.ModEq.refl _
  induction t with
  | zero => simp [Nat.ModEq]
  | succ t ih =>
    apply ih.trans
    let b := i+l*t-h
    have hx : h+b = i+l*t := by unfold b; omega
    have hy : h+l+b = i+l*(t+1) := by rw [Nat.mul_succ]; omega
    rw [← hy,← hx,pow_add _ (h+l),pow_add _ h b]
    exact per.symm.mul (Nat.ModEq.refl _)

def congruent (q : ℕ) (x y : V) :=
  x.1 ≡ y.1 [MOD q] ∧ x.2.1 ≡ y.2.1 [MOD q] ∧ x.2.2 ≡ y.2.2 [MOD q]

theorem compatible (ok : cycle q h l) (box : InBox h l x y) (small : y.length ≤ 5) :
    congruent q (columns x) (columns y) := by
  induction box with
  | nil => exact ⟨Nat.ModEq.refl _,Nat.ModEq.refl _,Nat.ModEq.refl _⟩
  | @cons a b r s ab rs ih =>
    rw [List.length_cons] at small
    obtain ⟨u,v,w⟩ := ih (by omega)
    rw [columns,columns,rs.length_eq]
    have f := fun (t : ℕ) (le : t ≤ 6) => powers ok ab le
    refine ⟨(f (s.length+1+1) (by omega)).mul u,
      (f (s.length+1) (by omega)).mul (((Nat.ModEq.refl _).mul u).add v),?_⟩
    exact (f (s.length+1-1) (by omega)).mul (((Nat.ModEq.refl _).mul v).add w)

private theorem sample_ok (ok : cycle q h l) (box : InBox h l x y) (small : y.length = 5) :
    congruent q (red q (columns x)) (columns y) := by
  obtain ⟨u,v,w⟩ := compatible ok box small.le
  exact ⟨(Nat.mod_modEq _ _).trans u,(Nat.mod_modEq _ _).trans v,(Nat.mod_modEq _ _).trans w⟩

theorem safe_test {u v w : Gaps} (ok : cycle q h l) (X : InBox h l u x)
    (Y : InBox h l v y) (Z : InBox h l w z)
    (tx : x.length = 5) (ty : y.length = 5) (tz : z.length = 5)
    (det : vol (columns x) (columns y) (columns z) = 1) :
    unit q (red q (columns u)) (red q (columns v)) (red q (columns w)) = true := by
  obtain ⟨a,b,c⟩ := sample_ok ok X tx
  obtain ⟨d,e,f⟩ := sample_ok ok Y ty
  obtain ⟨g,i,j⟩ := sample_ok ok Z tz
  have eq : pos (columns x) (columns y) (columns z) =
      1 + neg (columns x) (columns y) (columns z) := by unfold vol at det; omega
  have P := (((a.mul e).mul j).add ((b.mul f).mul g)).add ((c.mul d).mul i)
  have N := (((a.mul f).mul i).add ((b.mul d).mul j)).add ((c.mul e).mul g)
  unfold pos neg at eq
  rw [eq] at P
  have same := P.trans ((Nat.ModEq.refl 1).add N.symm)
  rw [unit,beq_iff_eq]
  simpa only [Nat.ModEq,add_assoc] using same

end Window
end WordBases
