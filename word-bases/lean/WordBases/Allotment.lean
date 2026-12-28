module
public import WordBases.Multiplicity
public import Mathlib.Data.Fintype.Perm

/-! Count injective choices in nested initial intervals and the permutations
which preserve a prescribed weight function. -/
@[expose] public section
namespace WordBases
namespace Allotment
open Finset
variable {m k : ℕ}

/-- Row i needs a fresh slot in [0,b i]. -/
abbrev Placement (b : Fin k → Fin m) :=
  {f : Fin k → Fin m // Function.Injective f ∧ ∀ i, f i ≤ b i}

private def avail {b : Fin k → Fin m} (p : Placement b) (t : Fin m) :=
  Iic t \ univ.image p.val

private theorem available {b : Fin k → Fin m} (p : Placement b) (t : Fin m)
    (upper : ∀ i, b i ≤ t) : #(avail p t) = t.val+1-k := by
  have sub : univ.image p.val ⊆ Iic t := by
    intro x h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact mem_Iic.mpr ((p.property.2 i).trans (upper i))
  rw [avail,card_sdiff_of_subset sub,Fin.card_Iic,card_image_of_injective _ p.property.1,card_fin]

private abbrev front (b : Fin (k+1) → Fin m) (i : Fin k) := b i.castSucc

private abbrev Step (b : Fin (k+1) → Fin m) :=
  (p : Placement (front b)) × ↥(avail p (b (Fin.last k)))

private def push (b : Fin (k+1) → Fin m) (s : Step b) : Placement b := by
  let q : Fin (k+1) → Fin m := Fin.snoc (α:=fun _ => Fin m) s.1.val s.2.val
  have first (i : Fin k) : q i.castSucc = s.1.val i := Fin.snoc_castSucc ..
  have last : q (Fin.last k) = s.2.val := Fin.snoc_last ..
  obtain ⟨small,fresh⟩ := mem_sdiff.mp s.2.property
  have ne (i : Fin k) : s.1.val i ≠ s.2.val :=
    fun e => fresh (mem_image.mpr ⟨i,mem_univ _,e⟩)
  refine ⟨q,?_,?_⟩
  · intro i j eq
    cases i using Fin.lastCases <;> cases j using Fin.lastCases
    · rfl
    · rw [last,first] at eq; exact (ne _ eq.symm).elim
    · rw [first,last] at eq; exact (ne _ eq).elim
    · rw [first,first] at eq; exact congrArg Fin.castSucc (s.1.property.1 eq)
  · intro i
    cases i using Fin.lastCases with
    | last => rw [last]; exact mem_Iic.mp small
    | cast i => rw [first]; exact s.1.property.2 i

private theorem push_bijective (b : Fin (k+1) → Fin m) : Function.Bijective (push b) := by
  constructor
  · rintro ⟨p,x⟩ ⟨q,y⟩ e
    have h : Fin.snoc (α:=fun _ => Fin m) p.val x.val =
        Fin.snoc (α:=fun _ => Fin m) q.val y.val := congrArg Subtype.val e
    have same : p=q := by
      apply Subtype.ext
      funext i
      have t := congrFun h i.castSucc
      rwa [Fin.snoc_castSucc,Fin.snoc_castSucc] at t
    subst q
    have t := congrFun h (Fin.last k)
    rw [Fin.snoc_last,Fin.snoc_last] at t
    rw [show x=y from Subtype.ext t]
  · intro p
    let f (i : Fin k) := p.val i.castSucc
    let q : Placement (front b) := ⟨f,p.property.1.comp (Fin.castSucc_injective k),
      fun i => p.property.2 _⟩
    have ok : p.val (Fin.last k) ∈ avail q (b (Fin.last k)) := by
      refine mem_sdiff.mpr ⟨mem_Iic.mpr (p.property.2 _),?_⟩
      intro bad
      obtain ⟨i,_,e⟩ := mem_image.mp bad
      exact (Fin.castSucc_lt_last i).ne (p.property.1 e)
    refine ⟨⟨q,_,ok⟩,Subtype.ext ?_⟩
    exact Fin.snoc_init_self (α:=fun _ => Fin m) p.val

theorem placement_count (b : Fin k → Fin m) (h : Monotone b) :
    Nat.card (Placement b) = ∏ i, ((b i).val+1-i.val) := by
  classical
  induction k with
  | zero =>
    let _ : Unique (Placement b) := ⟨⟨⟨Fin.elim0,fun {i} => Fin.elim0 i,fun i => Fin.elim0 i⟩⟩,
      fun _ => Subtype.ext (Subsingleton.elim _ _)⟩
    simp
  | succ k ih =>
    have ord : Monotone (front b) :=
      fun {_ _} h' => h (Fin.castSucc_le_castSucc_iff.mpr h')
    have up (i : Fin k) : front b i ≤ b (Fin.last k) := h (Fin.castSucc_lt_last i).le
    let e := Equiv.ofBijective (push b) (push_bijective b)
    rw [← Nat.card_congr e,Fin.prod_univ_castSucc]
    have prev := ih (front b) ord
    change Nat.card (Step b) = (∏ i, ((front b i).val+1-i.val))*((b (Fin.last k)).val+1-k)
    rw [← prev,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
    unfold Step
    rw [Fintype.card_sigma]
    simp only [Fintype.card_coe,available _ _ up,sum_const,card_univ,smul_eq_mul]

/-- Reordering the rows of equal weight is invisible in an unordered basis. -/
abbrev Stabilizer (b : Fin m → Fin k) :=
  {s : Equiv.Perm (Fin m) // ∀ i, b (s i) = b i}

private abbrev Parts (b : Fin m → Fin k) :=
  (j : Fin k) → Equiv.Perm {i // b i = j}

private def assemble (b : Fin m → Fin k) (p : Parts b) : Stabilizer b :=
  let e := Equiv.sigmaFiberEquiv b
  ⟨(e.symm.trans (Equiv.Perm.sigmaCongrRight p)).trans e,
    fun i => (p (b i) ⟨i,rfl⟩).property⟩

private theorem assemble_apply {b : Fin m → Fin k} (p : Parts b) (j : Fin k) (x : {i // b i=j}) :
    (assemble b p).val x.val = (p j x).val := by
  rcases x with ⟨i,rfl⟩
  rfl

private theorem assemble_bijective (b : Fin m → Fin k) :
    Function.Bijective (assemble b) := by
  constructor
  · intro p q h
    funext j
    apply Equiv.ext
    intro i
    exact Subtype.ext ((assemble_apply p j i).symm.trans
      ((congrArg (fun z : Stabilizer b => z.val i.val) h).trans (assemble_apply q j i)))
  · intro s
    let part (j : Fin k) := s.val.subtypePerm (p:=fun i => b i=j)
      (fun i => by rw [s.property i])
    refine ⟨part,Subtype.ext ?_⟩
    apply Equiv.ext
    intro i
    rfl

theorem stabilizer_count (b : Fin m → Fin k) :
    Nat.card (Stabilizer b) = ∏ j, (#{i | b i=j}).factorial := by
  classical
  rw [← Nat.card_congr (Equiv.ofBijective (assemble b) (assemble_bijective b))]
  unfold Parts
  rw [Nat.card_eq_fintype_card,Fintype.card_pi]
  apply prod_congr rfl
  intro j _
  rw [Fintype.card_perm,Fintype.card_subtype]

end Allotment
end WordBases
