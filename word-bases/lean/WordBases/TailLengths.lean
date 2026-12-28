module
public import WordBases.Schedules

/-! The length distribution of the fifteen local witnesses. Saturation
at the top cap determines all smaller caps by exact length reflection. -/
@[expose] public section
namespace WordBases.Pieces
open SequenceProofs Multiplicity Finset
variable {j L M : ℕ} {c : Fin 3 → ℕ}

theorem clip_block (h : L≤M) :
    upto (bounded j c M) L=bounded j c L := by
  ext S
  exact ⟨fun z => ⟨z.1.1,z.2⟩,fun z => ⟨upto_mono (block j c) h z,z.2⟩⟩

theorem up_clip (P : Set (Finset ℕ)) (L : ℕ) :
    upto (up '' P) (L+1) = up '' upto P L := by
  ext S
  constructor
  · rintro ⟨⟨T,h,rfl⟩,len⟩
    refine ⟨T,⟨h,fun x hx => ?_⟩,rfl⟩
    have z := len (2*x+1) (mem_image_of_mem _ hx)
    rw [pow_succ] at z
    omega
  · rintro ⟨T,⟨h,len⟩,rfl⟩
    refine ⟨⟨T,h,rfl⟩,fun x hx => ?_⟩
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    have z := len a ha
    rw [pow_succ]
    omega

theorem tight_up (start : 2≤j) (tight : choices (j+1) (j+9)≤15) (flag : Bool) :
    up '' bounded j (terminal flag j) (j+8) =
      bounded (j+1) (terminal flag (j+1)) (j+9) := by
  refine Set.eq_of_subset_of_ncard_le
    (lift_block (terminal_top flag j) (terminal_step flag j) (j+8)) ?_
    (bounded_finite _ _ _)
  rw [up_injective.injOn.ncard_image]
  have e := (choices_lower j (j+8) start le_rfl).trans (choices_lift j (j+8))
  have a := (choices_iff (j:=j+1) (by omega) (L:=j+9) le_rfl).mp (le_antisymm tight e)
  have b := (choices_iff start (L:=j+8) le_rfl).mp
    (le_antisymm ((choices_lift j (j+8)).trans tight) (choices_lower j _ start le_rfl))
  cases flag
  · exact a.1.trans_le b.1.ge
  · exact a.2.trans_le b.2.ge

theorem short_up (start : 2≤j) (tight : choices (j+1) (j+9)≤15) (low : L≤j+8) :
    choices (j+1) (L+1)=choices j L := by
  have eq (flag : Bool) :
      (bounded (j+1) (terminal flag (j+1)) (L+1)).ncard =
      (bounded j (terminal flag j) L).ncard := by
    rw [← clip_block (show L+1≤j+9 by omega),← tight_up start tight,
      up_clip,clip_block low,up_injective.injOn.ncard_image]
  exact congrArg₂ (·+·) (eq false) (eq true)

def samples (flag : Bool) : List (Fin 3 → ℕ) :=
  if flag then eight.map (fun Y i => 2*Y i+1)
  else Window.levelRows.map (fun Y i => 4*Y i+3)

def pocket (flag : Bool) := Window.pool (samples flag)

theorem samples_exact (tight : choices 2 10≤15) (flag : Bool) :
    (↑(pocket flag) : Set (Finset ℕ)) = bounded 2 (terminal flag 2) 10 := by
  have ok : ∀ Y ∈ samples flag, (Tiles.diagonal 2 Y).det^2=1 ∧
      (∀ i, wt (Y i)=terminal flag 2 i) ∧ ∀ i, Y i<2^10 := by
    cases flag <;> simp only [Matrix.det_fin_three] <;> decide +kernel
  refine Set.eq_of_subset_of_ncard_le ?_ ?_ (bounded_finite _ _ _)
  · intro S h
    obtain ⟨Y,p,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (show S ∈ pocket flag from h))
    obtain ⟨d,w,l⟩ := ok Y p
    refine ⟨⟨Y,d,w,rfl⟩,?_⟩
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact l i
  · have e := (choices_iff (j:=2) le_rfl (L:=10) le_rfl).mp
      (le_antisymm tight (choices_lower _ _ le_rfl le_rfl))
    rw [Set.ncard_coe_finset]
    cases flag
    · exact e.1.trans_le (by decide +kernel)
    · exact e.2.trans_le (by decide +kernel)

def profileAt (d : ℕ) (flag : Bool) :=
  ((pocket flag).filter fun S => ∀ x ∈ S, x<2^(5+d)).card

def levels : ℕ → ℕ
  | 0 => 6
  | 1 => 11
  | 2 => 13
  | 3 | 4 => 14
  | _ => 15

set_option maxHeartbeats 800000 in
theorem first_levels : ∀ i : Fin 6, profileAt i.val false+profileAt i.val true=levels i.val := by
  decide +kernel

theorem measured (start : 2≤j) (tight : choices j (j+8)≤15) {d : ℕ} (hd : d≤5) :
    choices j (j+3+d)=levels d := by
  induction j,start using Nat.le_induction with
  | base =>
    have e (flag : Bool) : (bounded 2 (terminal flag 2) (5+d)).ncard = profileAt d flag := by
      rw [← clip_block (show 5+d≤10 by omega),← samples_exact tight,profileAt,
        ← Set.ncard_coe_finset]
      congr 1
      ext S
      simp [upto]
    exact (congrArg₂ (·+·) (e false) (e true)).trans (first_levels ⟨d,by omega⟩)
  | succ k h ih =>
    rw [show k+1+3+d=k+3+d+1 by omega, short_up h tight (by omega)]
    exact ih ((choices_lift k (k+8)).trans tight)

end WordBases.Pieces
