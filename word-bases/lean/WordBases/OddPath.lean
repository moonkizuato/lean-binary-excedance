module
public import WordBases.GapDichotomy

/-! The odd leading entry in a primitive, non-pure row forces an
initial zero at height two. Later zero heights are 0 or 2 modulo six. -/
@[expose] public section
namespace WordBases.Window.Head
open SequenceProofs RisingRows

variable {k l n : ℕ} {u v : Row}

def PrimitiveRow (v : Row) : Prop := ∃ t, dot v t=1

theorem PrimitiveRow.back (a : PrimitiveRow (gap k v)) : PrimitiveRow v := by
  obtain ⟨t,h⟩ := a
  exact ⟨pull k t,by rw [pull_eq,h]⟩

theorem PrimitiveRow.not_multiple (a : PrimitiveRow v) (b : Multiple 3 v) : False := by
  obtain ⟨t,h⟩ := a
  have d := b.dot_dvd t
  rw [h] at d
  omega

private theorem pure_height (a : PrimitiveRow (gap k (1,0,0)))
    (odd : ¬ (2:ℤ) ∣ (gap k (1,0,0)).1) (pos : 0<k) : k=2 := by
  obtain ⟨t,e⟩ := a
  have d : (k+1:ℤ) ∣ 6 := by
    refine ⟨6*t.1+3*(k:ℤ)*t.2.1+2*tri k*t.2.2,?_⟩
    simp only [gap,dot,mul_zero,mul_one,add_zero] at e
    have a := twice (k+1)
    push_cast at a
    linarith only [e,congrArg (fun c : ℤ => c*t.2.1) a,
      congrArg (fun c : ℤ => c*t.2.2) (common k)]
  have lim := Int.le_of_dvd (by decide : (0:ℤ)<6) d
  simp only [gap,mul_one] at odd
  by_contra bad
  have f : (k+1:ℤ)=5 := by omega
  rw [f] at d
  omega

inductive OddPath : ℕ → Row → Prop
  | start {l : ℕ} (le : 2≤l) : OddPath l (3,3,1)
  | step {l k : ℕ} {v : Row} (e : k%6=0 ∨ k%6=2) (le : k≤l)
      (old : OddPath k v) : OddPath l (gap k v)

theorem OddPath.three (h : OddPath k v) : Three v := by
  induction h with
  | start => unfold Three; decide
  | step _ _ _ ih => exact ih.gapped _

theorem OddPath.two (h : OddPath k v) : 2≤k := by
  induction h with
  | start le => exact le
  | step _ le _ ih => exact ih.trans le

theorem OddPath.raise (h : OddPath k v) (le : k≤l) : OddPath l v := by
  cases h with
  | start a => exact .start (a.trans le)
  | step e a old => exact .step e (a.trans le) old

private theorem usable (a : PrimitiveRow (gap k v))
    (odd : ¬ (2:ℤ) ∣ (gap k v).1) (t : Three v) : k%6=0 ∨ k%6=2 := by
  have even : ¬ (2:ℤ) ∣ (k+1:ℤ) := fun d => odd (dvd_mul_of_dvd_left d _)
  have good : ¬ (3:ℤ) ∣ (k-1:ℤ) := by
    intro d
    exact a.not_multiple ⟨(t.gapped k).1,(t.gapped k).2,
      dvd_add (dvd_add (dvd_mul_of_dvd_right t.1 _) (dvd_mul_of_dvd_right t.2 _))
        (dvd_mul_of_dvd_left d _)⟩
  omega

theorem odd_path (n : ℕ) (a : PrimitiveRow (lead (wt n) n))
    (odd : ¬ (2:ℤ) ∣ (lead (wt n) n).1) :
    lead (wt n) n=(1,0,0) ∨ OddPath (wt n) (lead (wt n) n) := by
  induction n using Nat.binaryRec with
  | zero => left; rfl
  | bit b n ih =>
    cases b with
    | true =>
      rw [Nat.bit_true,wt_odd,lead_one le_rfl] at a odd ⊢
      exact (ih a odd).imp_right fun p => p.raise (by omega)
    | false =>
      rw [Nat.bit_false,wt_even] at a odd ⊢
      by_cases z : n=0
      · subst n; left; rfl
      have p := wt_positive z
      rw [lead_zero _ p] at a odd ⊢
      right
      rcases ih a.back (fun d => odd (dvd_mul_of_dvd_right d _)) with eq|old
      · rw [eq] at a odd ⊢
        rw [pure_height a odd p]
        exact .start le_rfl
      exact .step (usable a odd old.three) le_rfl old

end WordBases.Window.Head
