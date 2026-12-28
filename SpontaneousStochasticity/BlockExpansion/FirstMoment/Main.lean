module

public import SpontaneousStochasticity.BlockExpansion.Interfaces.Groups
public import SpontaneousStochasticity.BlockExpansion.Interfaces.Estimates
import SpontaneousStochasticity.BlockExpansion.FirstMoment.Data
import SpontaneousStochasticity.BlockExpansion.FirstMoment.Integrate
import SpontaneousStochasticity.Dirmean.Bump
import SpontaneousStochasticity.ABKHomogenization.Size

/-! # The expected local pairing across a block of shells -/

public section

namespace SpontaneousStochasticity.BlockExpansion

open MeasureTheory Homogenization Pairing Interfaces.Contract FirstMoment
open scoped ENNReal

/-- Proposition 5.3, Step 4. The expected score above the block is controlled
by the sensitivity below it and the fourth norm of the old score. The constants
for the group fluctuations and Taylor error are uniform in the group scales. -/
theorem firstMoment (localize : localizationStmt) (matrix : matrixSumStmt)
    (affine : affineGroupStmt) (_shells : shellMomentsStmt)
    (_skew : smoothSkewStmt) (pair : pairingStmt) : firstMomentStmt := by
  unfold firstMomentStmt
  intro d cstar hcstar hd
  let : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
  intro R hR
  obtain ⟨B,hB,bump⟩ := Dirmean.exists_dirichlet_cell_bump d
  obtain ⟨A,γ₁,hA,hγ₁,hcells⟩ := cells matrix pair d cstar hcstar hd R hR B hB
  obtain ⟨C,γ₂,hC,hγ₂,h32,ha⟩ := affine d cstar hcstar hd R hR
  obtain ⟨_,_,_,_,_,hloc⟩ := localize d cstar hcstar hd R hR
  obtain ⟨γ₃,hγ₃,_,hsize⟩ := ABKHomogenization.effectiveDiffusivity_size d cstar hcstar
  have hT : 0 < freeze d B := by unfold freeze; positivity
  obtain ⟨U,hU,hsplit⟩ := split_cost hB hT (mul_pos hA hC) hC
  have hpad := padding_pos d
  refine ⟨1 + padding d * (C*C + C*C*A + U), min γ₁ (min γ₂ γ₃),
    le_add_of_nonneg_right (by positivity), lt_min hγ₁ (lt_min hγ₂ hγ₃),
    (min_le_of_right_le (min_le_of_left_le h32)), ?_⟩
  intro k l hk hl
  obtain ⟨E,hE,happrox⟩ := ha k l hk hl
  obtain ⟨V,hV,hs⟩ := hsplit E hE
  refine ⟨padding d * (C*C*A + V), by positivity, ?_⟩
  intro γ hg hg' P hP ν m h hh hwidth
  obtain ⟨hg₁,hg₂,hg₃⟩ := (show γ ≤ γ₁ ∧ γ ≤ γ₂ ∧ γ ≤ γ₃ by
    simpa only [le_min_iff] using hg')
  obtain ⟨I,S,G,hcover,hpart,_⟩ := hloc m h k l hk hl hh
  obtain ⟨χ,hχ⟩ := bump (m+0)
  have hχ' : Interfaces.Dirmean.isDirichletCellBump m B χ := by simpa using hχ
  obtain ⟨hρ,N,K,X,hK,hX,hdata,hmat⟩ := hcells γ hg hg₁ P hP ν m χ hχ
  have hratio := ((hsize γ hg hg₃ P hP (m+h) ν).2.1 m (by omega)).1
  have ht := sensitivity_nonneg hP ν m
  have hb : 0 ≤ gain d k := by unfold gain; positivity
  have hd' : 0 ≤ decay l := by unfold decay; positivity
  have hδ := small_nonneg γ h
  have hcost := hs (decay l) (small γ h) (localPairingFourthMoment hP R m ν).toReal
    hd' (decay_le hl) hδ (small_le (hg₂.trans h32) (by omega)) ENNReal.toReal_nonneg
  refine le_trans ?_ (price_ennreal (U := 1 + padding d * (C*C + C*C*A + U))
    (V := padding d * (C*C*A + V)) (by positivity) (by positivity) ht hb hd' hδ hρ).le
  apply integrate_cover hP hg hk (by omega) (by positivity) (by positivity)
    ht ENNReal.toReal_nonneg hcover (hpart B χ hχ') hratio
  intro x hx
  obtain ⟨hG,hn,hsub⟩ := hcover.2.1 x hx
  obtain ⟨e,M,he,he',hM,happ⟩ :=
    happrox γ hg hg₂ P hP ν m h hh hwidth x (G x) hG hsub
  have hm := hmat (G x) fun y hy => ((hG.2 y).mp hy).1
  exact group_majorant hk hl hh hB.le hC.le hA.le hE.le hU.le ht ENNReal.toReal_nonneg
    hχ hG hn hsub hK hX hdata hm hcost he he' hM happ

end SpontaneousStochasticity.BlockExpansion
