module
public import WordBases.DescentWords
public import WordBases.VisibleSharp
public import WordBases.Eight

/-! The actual bounded local catalogues, including length shifts.
This works at any height with the common-one property. -/
@[expose] public section
namespace WordBases.Pieces
open SequenceProofs RisingRows Finset Window
variable {j L : ℕ}

def terminal (mixed : Bool) (j : ℕ) : Fin 3 → ℕ :=
  if mixed then lower j else same j

theorem terminal_step (mixed : Bool) (j : ℕ) (i : Fin 3) :
    terminal mixed (j+1) i = terminal mixed j i + 1 := by
  cases mixed
  · rfl
  · simp only [terminal,ite_true,lower]; split <;> rfl

theorem terminal_top (mixed : Bool) (j : ℕ) (i : Fin 3) : terminal mixed j i ≤ j+2 := by
  cases mixed
  · exact le_rfl
  · simp only [terminal,ite_true,lower]; split <;> omega

theorem terminal_of_safe (cert : Descent.safe (j+3))
    (mixed : Bool) (L : ℕ) :
    bounded (j+1) (terminal mixed (j+1)) (L+1) =
      up '' bounded j (terminal mixed j) L := by
  ext S
  constructor
  · rintro ⟨⟨W,d,w,rfl⟩,len⟩
    rw [oriented,neg_sq] at d
    have first : wt (W 0)=j+3 ∨ wt (W 0)+1=j+3 := by
      rw [w]; cases mixed
      · exact .inl rfl
      · exact .inr rfl
    have mid : wt (W 1)=j+3 := by rw [w]; cases mixed <;> rfl
    have last : wt (W 2)=j+3 := by rw [w]; cases mixed <;> rfl
    obtain ⟨a,b,c⟩ := Descent.common_of_safe cert (h:=j+3) (by omega) first mid last d
    let V (i : Fin 3) := W i/2
    have e (i : Fin 3) : W i=2*V i+1 := by
      unfold V
      rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> omega
    have wtV (i) : wt (V i) = terminal mixed j i := by
      have t := w i
      rw [e,wt_odd,terminal_step] at t
      omega
    have top (i) : wt (V i) ≤ j+2 := (wtV i).trans_le (terminal_top ..)
    refine ⟨codes V,⟨⟨V,?_,wtV,rfl⟩,?_⟩,?_⟩
    · rw [oriented,neg_sq]
      rw [e 0,e 1,e 2,minor_append (top 0) (top 1) (top 2)] at d
      exact d
    · intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      have t := len (W i) (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
      rw [e,pow_succ] at t
      omega
    · unfold up codes
      rw [image_image]
      exact congrArg (fun f : Fin 3 → ℕ => univ.image f) (funext (fun i => (e i).symm))
  · rintro ⟨_,⟨⟨V,d,w,rfl⟩,len⟩,rfl⟩
    have top (i) : wt (V i) ≤ j+2 := (w i).trans_le (terminal_top ..)
    refine ⟨⟨fun i => 2*V i+1,?_,fun i => by rw [wt_odd,w,terminal_step],?_⟩,?_⟩
    · rw [oriented] at d ⊢
      rw [minor_append (top 0) (top 1) (top 2)]
      exact d
    · simp [up,codes,image_image,Function.comp_def]
    · intro t ht
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
      rw [pow_succ]
      have := len x hx
      omega

theorem choices_of_safe (cert : Descent.safe (j+3)) (L : ℕ) :
    choices (j+1) (L+1) = choices j L := by
  have e (b : Bool) : (bounded (j+1) (terminal b (j+1)) (L+1)).ncard =
      (bounded j (terminal b j) L).ncard := by
    rw [terminal_of_safe cert b L,up_injective.injOn.ncard_image]
  exact congrArg₂ (·+·) (e false) (e true)

theorem terminal_sets (cert : Descent.Cover) (height : j=3 ∨ j=4)
    (mixed : Bool) (L : ℕ) :
    bounded (j+1) (terminal mixed (j+1)) (L+1) =
      up '' bounded j (terminal mixed j) L :=
  terminal_of_safe (Descent.safe_previous cert (by omega)) mixed L

theorem choices_step (cert : Descent.Cover) (height : j=3 ∨ j=4) (L : ℕ) :
    choices (j+1) (L+1) = choices j L :=
  choices_of_safe (Descent.safe_previous cert (by omega)) L

end WordBases.Pieces
