module
public import WordBases.FoldSpaceOptimal
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! Positive real roots from order completeness and the density of positive powers. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing
open Finset
noncomputable section
variable {z B C : ℝ} {n k j : ℕ}

theorem root_exists (hn : 0<n) (hz : 0<z) : ∃ x : ℝ, 0<x ∧ x^n=z := by
  let S := {x : ℝ | 0<x ∧ x^n≤z}
  obtain ⟨q,p,_,u⟩ := exists_pow_btwn hn.ne' hz hz
  have mem : q ∈ S := ⟨p,u.le⟩
  have bounded : BddAbove S := by
    refine ⟨max 1 z,fun x hx => ?_⟩
    rcases le_total x 1 with h|h
    · exact h.trans (le_max_left ..)
    exact ((le_self_pow₀ h hn.ne').trans hx.2).trans (le_max_right ..)
  obtain ⟨x,h⟩ := Real.exists_isLUB ⟨q,mem⟩ bounded
  have xp : 0<x := p.trans_le (h.1 mem)
  refine ⟨x,xp,le_antisymm ?_ ?_⟩
  · by_contra! bad
    obtain ⟨a,ap,l,r⟩ := exists_pow_btwn hn.ne' bad (pow_pos xp n)
    have high : x≤a := by
      apply h.2
      intro b hb
      exact (pow_le_pow_iff_left₀ hb.1.le ap.le hn.ne').mp (hb.2.trans l.le)
    exact r.not_ge (pow_le_pow_left₀ xp.le high n)
  by_contra! bad
  obtain ⟨a,ap,l,r⟩ := exists_pow_btwn hn.ne' bad hz
  exact l.not_ge (pow_le_pow_left₀ ap.le (h.1 (show a ∈ S from ⟨ap,r.le⟩)) n)

def root (n : ℕ) (z : ℝ) : ℝ :=
  if h : 0<n ∧ 0<z then (root_exists h.1 h.2).choose else 0

theorem root_spec (hn : 0<n) (hz : 0<z) :
    0<root n z ∧ (root n z)^n=z := by
  rw [root,dite_eq_left ⟨hn,hz⟩]
  exact (root_exists hn hz).choose_spec

def lambda (z : ℝ) (k : ℕ) := ((k:ℝ)*z^2+root 2 (((k:ℝ)*z^2)^2+8*z^2))/2

def base (z : ℝ) (k : ℕ) := root k (lambda z k)

theorem lambda_spec (hz : 0<z) (k : ℕ) :
    0<lambda z k ∧ (lambda z k)^2=(k:ℝ)*z^2*lambda z k+2*z^2 := by
  obtain ⟨p,e⟩ := root_spec (by decide : 0<2) (by positivity : 0<((k:ℝ)*z^2)^2+8*z^2)
  unfold lambda
  exact ⟨by positivity,by linarith only [e]⟩

theorem base_spec (hz : 0<z) (hk : 0<k) :
    0<base z k ∧ score z (base z k) k = 0 := by
  obtain ⟨p,e⟩ := lambda_spec hz k
  obtain ⟨b,x⟩ := root_spec hk p
  refine ⟨b,(score_zero z b k).mpr ?_⟩
  rwa [x]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing
