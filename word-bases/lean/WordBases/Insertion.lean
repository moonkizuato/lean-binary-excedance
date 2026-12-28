module
public import WordBases.Rays

/-! An infinite family may occupy an interior interval of columns. Its weights
only need to occur with their prescribed multiplicities, with no cut condition. -/
@[expose] public section
namespace WordBases
namespace Rays
open SequenceProofs RisingRows Finset Multiplicity
variable {m n j k : ℕ} {b : Fin m → ℕ} {p : Fin k → ℕ} {c : Fin n → ℕ}

private theorem interval (room : j+k ≤ m) (ok : ∀ i, i.val ≤ b i ∧ b i < m)
    (same : ∀ i : Fin k, b ⟨j+i.val,by omega⟩ = p i+j)
    (inf : (fiber p).Infinite) : (fiber b).Infinite := by
  induction j generalizing m with
  | zero =>
    rw [Nat.zero_add] at room
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le room
    let t := fun i : Fin n => b (Fin.natAdd k i) - k
    have good : ∀ i, i.val ≤ t i ∧ t i < n := by
      intro i
      have h := ok (Fin.natAdd k i)
      simp only [Fin.val_natAdd] at h
      unfold t
      omega
    have ident : Fin.append p (fun i => t i+k) = b := by
      funext i
      cases i using Fin.addCases with
      | left i =>
        rw [Fin.append_left]
        have e : (⟨0+i.val,by omega⟩ : Fin (k+n)) = i.castAdd n := by
          apply Fin.ext
          simp
        simpa only [e, Nat.add_zero] using (same i).symm
      | right i =>
        rw [Fin.append_right]
        have h := (ok (Fin.natAdd k i)).1
        simp only [Fin.val_natAdd] at h
        exact Nat.sub_add_cancel (by omega)
    rw [← ident]
    exact addTail inf good
  | succ j ih =>
    cases m with
    | zero => omega
    | succ m =>
      apply addRow ok
      apply ih (by omega)
      · intro i
        have h := ok i.succ
        rw [Fin.val_succ] at h
        unfold drop
        omega
      · intro i
        have e : (⟨j+i.val,by omega⟩ : Fin m).succ =
            (⟨j+1+i.val,by omega⟩ : Fin (m+1)) := by
          apply Fin.ext
          rw [Fin.val_succ]
          dsimp only
          omega
        rw [drop,e,same]
        omega

private theorem embLower (f : Fin j ↪o Fin m) (i : Fin j) : i.val ≤ (f i).val := by
  cases j with
  | zero => exact Fin.elim0 i
  | succ j =>
    induction i using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have h := f.strictMono (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
      rw [Fin.lt_def] at h
      rw [Fin.val_castSucc] at ih
      rw [Fin.val_succ]
      omega

private theorem positions (room : j+k ≤ m) (e : Fin k ↪ Fin m)
    (fit : ∀ i, (e i).val < j+k) :
    ∃ σ : Equiv.Perm (Fin m), (∀ i : Fin k, σ ⟨j+i.val,by omega⟩ = e i) ∧
      (∀ i, i.val < j → i.val ≤ (σ i).val) ∧
      (∀ i, j+k ≤ i.val → σ i = i) := by
  let L : Finset (Fin m) := univ.map (Fin.castLEEmb room)
  let R := univ.map e
  have part : R ⊆ L := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    exact mem_map.mpr ⟨⟨(e i).val,fit i⟩,mem_univ _,rfl⟩
  let T := L \ R
  have size : T.card = j := by
    dsimp only [T]
    rw [card_sdiff_of_subset part]
    simp [L,R]
  let f := T.orderEmbOfFin size
  have fresh (i : Fin j) : (f i).val < j+k ∧ ∀ a, f i ≠ e a := by
    obtain ⟨left,right⟩ := mem_sdiff.mp (orderEmbOfFin_mem T size i)
    constructor
    · obtain ⟨u,_,hu⟩ := mem_map.mp left
      rw [show f i = _ from hu.symm]
      exact u.isLt
    · exact fun a h => right (mem_map.mpr ⟨a,mem_univ _,h.symm⟩)
  let g (i : Fin m) : Fin m :=
    if h : i.val < j then f ⟨i.val,h⟩
    else if r : i.val < j+k then e ⟨i.val-j,by omega⟩ else i
  have inj : Function.Injective g := by
    intro u v h
    unfold g at h
    split at h <;> split at h
    · have z := congrArg Fin.val (f.injective h)
      exact Fin.ext z
    · split at h
      · exact ((fresh _).2 _ h).elim
      · have := (fresh (⟨u.val,by omega⟩ : Fin j)).1
        omega
    · split at h
      · exact ((fresh _).2 _ h.symm).elim
      · split at h
        · have z := congrArg Fin.val (e.injective h)
          dsimp only at z
          exact Fin.ext (by omega)
        · have := fit ⟨u.val-j,by omega⟩
          omega
    · split at h
      · have := (fresh (⟨v.val,by omega⟩ : Fin j)).1
        omega
      split at h
      · have := fit ⟨v.val-j,by omega⟩
        omega
      · exact h
  refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp inj),?_,?_,?_⟩
  · intro i
    change g ⟨j+i.val,by omega⟩ = e i
    unfold g
    rw [dite_eq_right (by dsimp only; omega),dite_eq_left (by dsimp only; omega)]
    congr 1
    apply Fin.ext
    dsimp only
    omega
  · intro i hi
    change i.val ≤ (g i).val
    rw [show g i = f ⟨i.val,hi⟩ from dite_eq_left hi]
    exact embLower f ⟨i.val,hi⟩
  · intro i hi
    change g i = i
    unfold g
    rw [dite_eq_right (by omega),dite_eq_right (by omega)]

private theorem permuteBack (σ : Equiv.Perm (Fin m)) :
    fiber (b ∘ σ) ⊆ fiber b := by
  rintro S ⟨X,u,w,rfl⟩
  refine ⟨X ∘ σ.symm,?_,?_,(Large.codes_permuted X σ.symm).symm⟩
  · rw [unit_iff_blocks,Large.block_permuted]
    exact ⟨fun _ => u.1 _,((unit_iff_blocks _).mp u).2⟩
  · intro i
    simp only [Function.comp_apply,w,Equiv.apply_symm_apply]

/-- Any selection of k rows carrying a translated infinite profile suffices.
The selection need not be consecutive and need not end at a cut. -/
theorem interior (bounds : ∀ i, i.val ≤ b i ∧ b i < m)
    (room : j+k ≤ m) (low : ∀ i, i.val ≤ p i ∧ p i < k)
    (e : Fin k ↪ Fin m) (matched : ∀ i, b (e i) = p i + j)
    (inf : (fiber p).Infinite) : (fiber b).Infinite := by
  have fit (i : Fin k) : (e i).val < j+k := by
    have := low i
    have := (bounds (e i)).1
    have := matched i
    omega
  obtain ⟨σ,mid,left,right⟩ := positions room e fit
  have eq (i : Fin k) : (b ∘ σ) ⟨j+i.val,by omega⟩ = p i + j := by
    rw [Function.comp_apply,mid,matched]
  apply Set.Infinite.mono (permuteBack σ)
  refine interval room ?_ eq inf
  intro i
  refine ⟨?_,(bounds (σ i)).2⟩
  by_cases small : i.val < j
  · exact (left i small).trans (bounds (σ i)).1
  by_cases large : j+k ≤ i.val
  · rw [Function.comp_apply,right i large]
    exact (bounds i).1
  let x : Fin k := ⟨i.val-j,by omega⟩
  have h : (⟨j+x.val,by omega⟩ : Fin m) = i := by
    apply Fin.ext
    dsimp only [x]
    omega
  have a := eq x
  rw [h] at a
  rw [a]
  have l := (low x).1
  change i.val - j ≤ p x at l
  omega

/-- In particular, any weight of multiplicity at least five forces infinity. -/
theorem five (ok : b ∈ Profiles.allowed m) (h : ℕ)
    (rep : 5 ≤ (univ.filter (fun i => b i = h)).card) : (fiber b).Infinite := by
  let S := univ.filter (fun i => b i = h)
  let f := S.orderEmbOfFin rfl
  have read (i : Fin S.card) : b (f i) = h :=
    (mem_filter.mp (S.orderEmbOfFin_mem rfl i)).2
  let z : Fin S.card := ⟨4,by unfold S; omega⟩
  have size : 4 ≤ h := (embLower f z).trans ((ok.2 _).1.trans_eq (read z))
  have bound : h < m := (read z).symm.trans_lt (ok.2 _).2
  let e : Fin 5 ↪ Fin m := (Fin.castLEEmb rep).trans f.toEmbedding
  apply interior (p:=fun _ : Fin 5 => 4) (j:=h-4) ok.2 (by omega)
    (fun i => by omega) e
  · intro i
    exact (read (Fin.castLE rep i)).trans (by omega)
  · exact uniform_infinite (by decide : 5 ≤ 5)

end Rays
end WordBases
