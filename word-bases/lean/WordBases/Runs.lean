module
public import WordBases.Cap

/-! Bases whose lengths of the final runs of ones are all distinct. -/
@[expose] public section
namespace WordBases
namespace Runs
open SequenceProofs RisingRows Finset
variable {m : ℕ}

/-- Number of trailing ones, with value zero on the empty word. -/
def trail : ℕ → ℕ :=
  Nat.binaryRec (motive:=fun _ => ℕ) 0 (fun b _ t => if b then t+1 else 0)

@[simp] theorem trail_even (x : ℕ) : trail (2*x) = 0 := by
  rw [show 2*x = Nat.bit false x from rfl,trail,Nat.binaryRec_eq _ _ (.inl rfl)]
  rfl

@[simp] theorem trail_odd (x : ℕ) : trail (2*x+1) = trail x + 1 := by
  rw [show 2*x+1 = Nat.bit true x from rfl,trail,Nat.binaryRec_eq _ _ (.inl rfl)]
  rfl

private theorem append_more (x i : ℕ) :
    appendOnes x (i+1) = 2*appendOnes x i+1 := by
  have : 0 < 2^i*(x+1) := by positivity
  unfold appendOnes
  rw [pow_succ',mul_assoc]
  omega

theorem trail_at (x i : ℕ) : trail (appendOnes (2*x) i) = i := by
  induction i with
  | zero => simpa only [appendOnes,pow_zero,one_mul,Nat.add_sub_cancel] using trail_even x
  | succ i ih => rw [append_more,trail_odd,ih]

theorem unpack (x : ℕ) : ∃ a, x = appendOnes (2*a) (trail x) := by
  induction x using Nat.binaryRec with
  | zero => exact ⟨0,rfl⟩
  | bit b x ih =>
    cases b with
    | false => exact ⟨x,by rw [Nat.bit_false,trail_even]; simp [appendOnes]⟩
    | true =>
      obtain ⟨a,h⟩ := ih
      exact ⟨a,by rw [Nat.bit_true,trail_odd,append_more,← h]⟩

theorem trail_le (x : ℕ) : trail x ≤ wt x := by
  obtain ⟨a,h⟩ := unpack x
  have e := wt_append (2*a) (trail x)
  rw [← h] at e
  omega

theorem first_iff (a : ℕ) : row a 0 = 1 ↔ a=2^(wt a)-1 := by
  refine ⟨?_,fun h => (congrArg (fun x => row x 0) h).trans (first_ones _)⟩
  induction a using Nat.binaryRec with
  | zero => intro; rfl
  | bit b a ih =>
    cases b with
    | false =>
      by_cases h : a=0
      · rw [h]; intro; rfl
      have u := (RowShape.row_pos_iff a 1).mpr (Tags.wt_pos (Nat.pos_of_ne_zero h))
      rw [Nat.bit_false,row_even]
      norm_num
      omega
    | true =>
      rw [Nat.bit_true,wt_odd,row_odd_zero,pow_succ]
      intro h
      have := ih h
      have := Nat.two_pow_pos (wt a)
      change 2*a+1 = _
      omega

/-- Row i ends in exactly i ones. -/
def lay (g : Fin m → ℕ) (i : Fin m) := appendOnes (2*g i) i.val

theorem lay_weight (g : Fin m → ℕ) (i : Fin m) : wt (lay g i) = wt (g i) + i.val := by
  rw [lay,wt_append,wt_even]

private theorem peel (g : Fin (m+1) → ℕ) :
    lay g = prependEven (g 0) (lay (fun i : Fin m => g i.succ)) := by
  funext i
  cases i using Fin.cases with
  | zero => simp [lay,prependEven,appendOnes]
  | succ i => rw [prepend_succ,lay,Fin.val_succ,append_more]; rfl

/-- The exact signed determinant factors into first entries of the prefixes. -/
theorem lay_det (g : Fin m → ℕ) (h : ∀ i, wt (lay g i) < m) :
    (Sharp.prefixMatrix (lay g)).det = ((∏ i, row (g i) 0 : ℕ) : ℤ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    let f (i : Fin m) := g i.succ
    have a : wt (g 0) ≤ m := by
      have := h 0
      rw [lay_weight,Fin.val_zero] at this
      omega
    have u (i : Fin m) : wt (lay f i) < m := by
      have := h i.succ
      rw [lay_weight,Fin.val_succ] at this
      rw [lay_weight];unfold f;omega
    rw [peel,prepend_det _ _ a u,ih f u,Fin.prod_univ_succ,Nat.cast_mul]

theorem lay_iff (g : Fin m → ℕ) :
    Sharp.IsUnitFamily (lay g) ↔ (∀ i, wt (g i) + i.val < m) ∧
      ∀ i, g i = 2^(wt (g i))-1 := by
  constructor
  · intro h
    refine ⟨fun i => by rw [← lay_weight]; exact h.1 i,?_⟩
    have e := h.2
    rw [lay_det g h.1,sq,Int.mul_eq_one_iff_eq_one_or_neg_one,and_self,and_self] at e
    have top : ∏ i, row (g i) 0 = 1 := by omega
    intro i
    have d := dvd_prod_of_mem (fun i => row (g i) 0) (mem_univ i)
    rw [top] at d
    exact (first_iff _).mp (Nat.dvd_one.mp d)
  · rintro ⟨hw,hp⟩
    have w (i : Fin m) : wt (lay g i)<m := by rw [lay_weight]; exact hw i
    exact ⟨w,by rw [lay_det g w,prod_eq_one (fun i _ => (first_iff _).mpr (hp i)),
      Nat.cast_one,one_pow]⟩

end Runs
end WordBases
