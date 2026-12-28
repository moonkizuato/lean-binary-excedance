module
public import WordBases.PrimeSlices

/-! First-cut convolution for all positive multiplicities. The historic
names primeHeads and primeSlice are defined at arbitrary natural inputs. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly
open Finset
variable {p m r s : ℕ}

private abbrev ByPair (p m r s : ℕ) :=
  (ab : ↥p.divisorsAntidiagonal) × (↥(primeHeads ab.val.1 m (r+1)) ×
      ↥(exactLists ab.val.2 (m+(r+1)) s))

private def link (u : ByPair p m r s) : ↥(primeSlice p m (r+1+s) r) := by
  rcases u with ⟨ab,⟨A,⟨oa,x⟩,g⟩,⟨B,ob,y⟩⟩
  refine ⟨joinLists A B,⟨join_allowed oa ob,?_⟩,(first_join oa).mpr g⟩
  rw [single_product _ (fun i => (oa.2 i).2),x,y]
  exact (Nat.mem_divisorsAntidiagonal.mp ab.property).1

private theorem link_inj : Function.Injective (link (p:=p) (m:=m) (r:=r) (s:=s)) := by
  rintro ⟨ab,⟨A,oa⟩,⟨B,ob⟩⟩ ⟨uv,⟨C,oc⟩,⟨D,od⟩⟩ h
  have u : (A,B) = (C,D) := combine_injective (congrArg Subtype.val h)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj u
  have e : ab=uv := Subtype.ext (Prod.ext (oa.1.2.symm.trans oc.1.2) (ob.2.symm.trans od.2))
  subst uv
  rfl

private theorem link_onto (ne : p≠0) : Function.Surjective (link (p:=p) (m:=m) (r:=r) (s:=s)) := by
  rintro ⟨c,⟨ok,t⟩,h⟩
  have cut (i : Fin (r+1+s)) (le : i.val<r+1) : c i<r+1 := by
    let j : Fin (r+1+s) := ⟨r,by omega⟩
    have u := h.1 j rfl
    have w := ok.1 (show i ≤ j from Fin.le_def.mpr (by change i.val≤r;omega))
    omega
  obtain ⟨A,oa,B,ob,rfl⟩ := split_lists ok cut
  rw [single_product _ (fun i => (oa.2 i).2)] at t
  let ab : ↥p.divisorsAntidiagonal :=
    ⟨((single m A).ncard,(single (m+(r+1)) B).ncard),Nat.mem_divisorsAntidiagonal.mpr ⟨t,ne⟩⟩
  exact ⟨⟨ab,⟨A,⟨oa,rfl⟩,(first_join oa).mp h⟩,⟨B,ob,rfl⟩⟩,rfl⟩

theorem pair_count (ne : p≠0) (m n r s : ℕ) (size : r+1+s=n) :
    (primeSlice p m n r).ncard =
      ∑ ab ∈ p.divisorsAntidiagonal,
        (primeHeads ab.1 m (r+1)).ncard * (exactLists ab.2 (m+(r+1)) s).ncard := by
  subst n
  let e := Equiv.ofBijective (link (p:=p) (m:=m) (r:=r) (s:=s)) ⟨link_inj,link_onto ne⟩
  let fa (a : ℕ) : Finite ↥(primeHeads a m (r+1)) := Set.finite_coe_iff.mpr (primeHeads_finite _ _ _)
  let fb (a : ℕ) : Finite ↥(exactLists a (m+(r+1)) s) := Set.finite_coe_iff.mpr (exact_finite _ _ _)
  rw [← Nat.card_coe_set_eq,← Nat.card_congr e]
  unfold ByPair
  rw [Nat.card_sigma]
  simp only [Nat.card_prod,Nat.card_coe_set_eq]
  exact Finset.sum_coe_sort p.divisorsAntidiagonal (fun (ab : ℕ × ℕ) => (primeHeads ab.1 m (r+1)).ncard *
    (exactLists ab.2 (m+(r+1)) s).ncard)

/-- No bound on the number of rows or on the requested positive count. -/
theorem factor_sum (ne : p≠0) (m n : ℕ) :
    (exactLists p m (n+1)).ncard =
      ∑ k ∈ range (n+1), ∑ ab ∈ p.divisorsAntidiagonal,
        (primeHeads ab.1 m (k+1)).ncard * (exactLists ab.2 (m+(k+1)) (n-k)).ncard := by
  rw [exact_by_first]
  refine sum_congr rfl fun k hk => ?_
  have := mem_range.mp hk
  exact pair_count ne m (n+1) k (n-k) (by omega)

end WordBases.Pieces.WindowPoly
