module
public import WordBases.FoldPairNumber

/-! Uniform weighted bounds for partial matchings, and uniqueness in each variable of a signed vector sum. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision
open Finset
variable {n m i j k x y a b r s t w p d : ℕ}

theorem projection {α β : Type} [DecidableEq β] (t : Finset α)
    (s : Finset β) (f : β → ℕ) (p : α → β)
    (sub : ∀ u ∈ t, p u ∈ s) (inj : Set.InjOn p t) :
    (∑ u ∈ t, f (p u)) ≤ ∑ z ∈ s, f z := by
  have le : t.image p ⊆ s := by
    intro x h
    obtain ⟨u,hu,rfl⟩ := mem_image.mp h
    exact sub u hu
  exact (sum_image inj (f:=f)).ge.trans (sum_le_sum_of_subset le)

theorem matching {α : Type} [DecidableEq α] (t : Finset (α × α))
    (s : Finset α) (f : α → ℕ) (sub : t ⊆ s ×ˢ s)
    (l : Set.InjOn Prod.fst (t : Set (α × α))) (r : Set.InjOn Prod.snd (t : Set (α × α))) :
    (∑ u ∈ t, f u.1 * f u.2) ≤ ∑ z ∈ s, f z ^ 2 := by
  have p := projection t s (fun a => f a^2) Prod.fst
    (fun _ h => (mem_product.mp (sub h)).1) l
  have q := projection t s (fun a => f a^2) Prod.snd
    (fun _ h => (mem_product.mp (sub h)).2) r
  have e : 2*(∑ u ∈ t, f u.1*f u.2) ≤
      (∑ u ∈ t, f u.1^2)+(∑ u ∈ t, f u.2^2) := by
    rw [mul_sum,← sum_add_distrib]
    refine sum_le_sum (fun u hu => ?_)
    nlinarith [sq_nonneg ((f u.1:ℤ)-f u.2)]
  omega

def mix (ε : ℤ) (u v : List ℕ) : List ℤ :=
  List.zipWith (fun (x y : ℕ) => (x:ℤ)+ε*y) u v

theorem mix_left (ε : ℤ) (u v t : List ℕ) (a : u.length=t.length)
    (b : v.length=t.length) (eq : mix ε u t=mix ε v t) : u=v := by
  induction t generalizing u v with
  | nil => simp_all
  | cons x t ih =>
    cases u <;> cases v <;> simp only [List.length_nil,List.length_cons,Nat.succ.injEq] at a b
    all_goals try omega
    rw [mix,mix,List.zipWith_cons_cons,List.zipWith_cons_cons] at eq
    exact congrArg₂ List.cons (by have := (List.cons.inj eq).1;omega)
      (ih _ _ a b (List.cons.inj eq).2)

theorem mix_right {ε : ℤ} (ne : ε≠0) (u v t : List ℕ) (a : u.length=t.length)
    (b : v.length=t.length) (eq : mix ε t u=mix ε t v) : u=v := by
  induction t generalizing u v with
  | nil => simp_all
  | cons x t ih =>
    cases u <;> cases v <;> simp only [List.length_nil,List.length_cons,Nat.succ.injEq] at a b
    all_goals try omega
    rw [mix,mix,List.zipWith_cons_cons,List.zipWith_cons_cons] at eq
    have e := mul_left_cancel₀ ne (add_left_cancel (List.cons.inj eq).1)
    exact congrArg₂ List.cons (by omega) (ih _ _ a b (List.cons.inj eq).2)

end WordBases.Pieces.WindowPoly.Path.Shift.Collision
