module
public import WordBases.SpareNewton

/-! Arbitrary integral data at N distinct integers extend to an integer-valued
rational polynomial of degree at most N exactly for diameter at most N. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Spare
open Finset Matrix
variable {N n M s u v a b : ℕ}

open Polynomial
variable {P : ℚ[X]} {y : Fin n → ℕ} {S : Finset ℤ}

def AtOrigin (y : Fin n → ℕ) (D : ℕ) : Prop :=
  ∀ (z : ℤ) (v : Fin n → ℤ), ∃ P : ℚ[X], P.natDegree ≤ D ∧ IntegerValued P ∧
    P.eval 0=(z:ℚ) ∧ ∀ i, P.eval (y i:ℚ)=(v i:ℚ)

def Interpolates (S : Finset ℤ) (D : ℕ) : Prop :=
  ∀ f : ℤ → ℤ, ∃ P : ℚ[X], P.natDegree ≤ D ∧ IntegerValued P ∧
    ∀ t ∈ S, P.eval (t:ℚ)=(f t:ℚ)

theorem origin_iff (pos : ∀ i, 0<y i) :
    AtOrigin y (n+1) ↔ Function.Injective y ∧ ∀ i, y i≤n+1 := by
  rw [← eval_iff y pos]
  constructor
  · intro a v
    obtain ⟨P,g,h,z,e⟩ := a 0 v
    obtain ⟨c,hc⟩ := h.coordinates g
    refine ⟨c,funext fun i => ?_⟩
    have t := hc (y i)
    rw [z,e,Int.cast_zero,zero_add] at t
    unfold evaluate
    exact_mod_cast t.symm
  intro onto z v
  obtain ⟨c,hc⟩ := onto (fun i => v i-z)
  refine ⟨buildPoly z c,build_degree _ _,build_integral _ _,build_origin _ _,fun i => ?_⟩
  rw [build_at,hc]
  push_cast
  ring

theorem IntegerValued.translate (h : IntegerValued P) (b : ℤ) :
    IntegerValued (P.comp (X-C (b:ℚ))) := by
  intro x
  obtain ⟨w,hw⟩ := h (x-b)
  exact ⟨w,by rw [eval_comp,eval_sub,eval_X,eval_C,← Int.cast_sub,hw]⟩

def placed (b : ℤ) (y : Fin n → ℕ) (i : Fin n) : ℤ := b+y i

theorem translate_iff (b : ℤ) (inj : Function.Injective y) (pos : ∀ i, 0<y i)
    (D : ℕ) : Interpolates (insert b (univ.image (placed b y))) D ↔ AtOrigin y D := by
  have ne (i) : placed b y i≠b := by unfold placed;have := pos i;omega
  have fi : Function.Injective (placed b y) := by
    intro i j e
    exact inj (by unfold placed at e;omega)
  constructor
  · intro h z v
    let f := fun a => if a=b then z else Function.extend (placed b y) v (fun _ => 0) a
    obtain ⟨P,g,t,e⟩ := h f
    refine ⟨P.comp (X-C ((-b:ℤ):ℚ)),by rwa [natDegree_comp,natDegree_X_sub_C,mul_one],
      t.translate (-b),?_,?_⟩
    · have u := e b (mem_insert_self _ _)
      simpa [eval_comp,f] using u
    intro i
    have u := e (placed b y i) (mem_insert_of_mem (mem_image_of_mem _ (mem_univ i)))
    have eq : f (placed b y i)=v i := by
      simp [f,ne i,fi.extend_apply]
    rw [eq,placed,Int.cast_add,Int.cast_natCast,add_comm] at u
    simpa [eval_comp,sub_eq_add_neg] using u
  intro h f
  obtain ⟨P,g,t,z,e⟩ := h (f b) (f ∘ placed b y)
  refine ⟨P.comp (X-C (b:ℚ)),by rwa [natDegree_comp,natDegree_X_sub_C,mul_one],
    t.translate b,?_⟩
  intro x hx
  rw [eval_comp,eval_sub,eval_X,eval_C]
  rcases mem_insert.mp hx with rfl|w
  · rwa [sub_self]
  obtain ⟨i,_,rfl⟩ := mem_image.mp w
  rw [show (placed b y i:ℚ)-(b:ℚ)=(y i:ℚ) by simp [placed]]
  exact e i

theorem normalize (S : Finset ℤ) (h : S.Nonempty) :
    ∃ y : Fin (#S-1) → ℕ, Function.Injective y ∧ (∀ i, 0<y i) ∧
      S=insert (S.min' h) (univ.image (placed (S.min' h) y)) := by
  let b := S.min' h
  have m : b ∈ S := S.min'_mem h
  have sz : #(S.erase b)=#S-1 := card_erase_of_mem m
  let v := (S.erase b).orderEmbOfFin sz
  let y := fun i => (v i-b).toNat
  have diff (i) : b<v i := by
    have e : v i ∈ S.erase b := orderEmbOfFin_mem _ sz _
    exact lt_of_le_of_ne (S.min'_le _ (mem_erase.mp e).2) (mem_erase.mp e).1.symm
  have eq : placed b y=v := by
    funext i
    have := diff i
    unfold placed y
    omega
  refine ⟨y,?_,fun i => by have := diff i;unfold y;omega,?_⟩
  · intro i j e
    apply v.injective
    change (v : Fin (#S-1) → ℤ) i=(v : Fin (#S-1) → ℤ) j
    rw [← eq,placed,placed,e]
  change S=insert b (univ.image (placed b y))
  rw [eq,show univ.image v=S.erase b from image_orderEmbOfFin_univ _ sz,insert_erase m]

theorem span_iff (S : Finset ℤ) (h : S.Nonempty) {D : ℕ}
    (form : S=insert (S.min' h) (univ.image (placed (S.min' h) y))) :
    (∀ i, y i≤D) ↔ S.max' h-S.min' h≤D := by
  constructor
  · intro e
    have a := (Finset.ext_iff.mp form _).mp (S.max'_mem h)
    rcases mem_insert.mp a with eq|u
    · omega
    obtain ⟨i,_,hi⟩ := mem_image.mp u
    have := e i
    unfold placed at hi
    omega
  intro hi i
  have b : placed (S.min' h) y i ∈ S := by
    exact (Finset.ext_iff.mp form _).mpr (mem_insert_of_mem (mem_image_of_mem _ (mem_univ _)))
  have := S.le_max' _ b
  unfold placed at this
  omega

theorem interpolation_iff (S : Finset ℤ) (h : S.Nonempty) :
    Interpolates S #S ↔ S.max' h-S.min' h≤(#S:ℤ) := by
  obtain ⟨y,inj,pos,form⟩ := normalize S h
  have size := card_pos.mpr h
  have e : #S-1+1=#S := by omega
  have a := translate_iff (S.min' h) inj pos #S
  rw [← form] at a
  have b := origin_iff pos
  have t := span_iff S h (D:=#S) form
  rw [a,← t]
  exact (show AtOrigin y #S ↔ Function.Injective y ∧ ∀ i, y i≤#S by
    simpa only [e] using b).trans (and_iff_right inj)

end WordBases.Pieces.WindowPoly.Spare
