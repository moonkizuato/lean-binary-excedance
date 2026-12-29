module
public import WordBases.FoldSpaceCertificate
public import WordBases.FoldSpaceRational

/-! Exact real bounds and unique spacings for the twenty entries in spacing-rates.csv. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing
open Finset
noncomputable section


structure Sample where
  a : ℕ
  b : ℕ
  gap : ℕ
  low : ℕ
  high : ℕ

def scale := 1000000000000

def samples : List Sample := [
  ⟨1, 10, 270, 1003695641867, 1003695641868⟩,
  ⟨1, 5, 66, 1014991021534, 1014991021535⟩,
  ⟨1, 4, 41, 1023678374051, 1023678374052⟩,
  ⟨3, 10, 28, 1034564991468, 1034564991469⟩,
  ⟨2, 5, 15, 1063742076360, 1063742076361⟩,
  ⟨9, 20, 11, 1082697128134, 1082697128135⟩,
  ⟨1, 2, 8, 1105121496558, 1105121496559⟩,
  ⟨11, 20, 6, 1131871136810, 1131871136811⟩,
  ⟨3, 5, 5, 1164013796467, 1164013796468⟩,
  ⟨13, 20, 3, 1205135380784, 1205135380785⟩,
  ⟨2, 3, 3, 1221234798589, 1221234798590⟩,
  ⟨69, 100, 2, 1249743316483, 1249743316484⟩,
  ⟨6978, 10000, 2, 1259902583388, 1259902583389⟩,
  ⟨6979, 10000, 1, 1260113119080, 1260113119081⟩,
  ⟨7, 10, 1, 1264816159903, 1264816159904⟩,
  ⟨4, 5, 1, 1495755076535, 1495755076536⟩,
  ⟨6, 7, 1, 1633969032586, 1633969032587⟩,
  ⟨1, 1, 1, 2000000000000, 2000000000001⟩,
  ⟨3, 2, 1, 3526171589037, 3526171589038⟩,
  ⟨2, 1, 1, 5464101615137, 5464101615138⟩]

def Sample.check (s : Sample) := passes s.a s.b s.gap s.low s.high scale

theorem table_checked : samples.all Sample.check = true := by
  decide +kernel

theorem table_rates (s : Sample) (h : s ∈ samples) : Bracket s.a s.b s.gap s.low s.high scale :=
  certify (List.all_eq_true.mp table_checked s h)

theorem half :
    1105121496558 / (10:ℝ)^12 ≤ rho (1/2) ∧ rho (1/2) < 1105121496559 / (10:ℝ)^12 ∧
    base (1/2) 8=rho (1/2) ∧ ∀ j : ℕ, 0<j → base (1/2) j=rho (1/2) → j=8 := by
  have h := table_rates ⟨1,2,8,1105121496558,1105121496559⟩ (by simp [samples])
  norm_num [Bracket,scale] at h ⊢
  exact h

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing
