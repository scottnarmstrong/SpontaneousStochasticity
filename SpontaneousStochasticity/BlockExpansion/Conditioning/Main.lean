module

public import SpontaneousStochasticity.BlockExpansion.Interfaces.Expansion
public import SpontaneousStochasticity.BlockExpansion.Interfaces.Estimates
import SpontaneousStochasticity.BlockExpansion.Conditioning.Conclusion
import SpontaneousStochasticity.BlockExpansion.Conditioning.Load

/-! # The conditional equation in Proposition 5.1 -/

public section

namespace SpontaneousStochasticity.BlockExpansion

open MeasureTheory Homogenization Conditioning
open scoped ENNReal

/-- Proposition 5.1, Step 4. Averaging over the shells above the cutoff preserves
the weak equation at the lower coefficient. The frozen variation vanishes and
the mean load is of second order. -/
theorem conditionalEquation (hBelow : belowCutoffStmt) (hShell : shellMomentsStmt)
    (hSmooth : smoothSkewStmt) (hDiff : projectedDifferenceStmt)
    (hVar : firstVariationStmt) (hRem : remainderStmt) : conditionalEquationStmt := by
  intro d cstar hc hd R hR ζ hζ
  obtain ⟨B, δB, _, hB, _, _, below⟩ := hBelow d cstar hc hd R hR
  obtain ⟨S, δS, hS, hδS, _, shell⟩ := hShell d cstar hd hc
  obtain ⟨D, hD, smooth⟩ := hSmooth d hd ζ hζ
  obtain ⟨W, δW, hW, hδW, cap, hβ, diff⟩ := hDiff d cstar hc hd R hR ζ hζ
  obtain ⟨_, δV, _, hδV, _, _, variation⟩ := hVar d cstar hc hd R hR ζ hζ
  obtain ⟨T, δT, hT, hδT, _, _, rem⟩ := hRem d cstar hc hd R hR ζ hζ
  let δ := min δW (min δB (min δS (min δV δT)))
  have hδ : 0 < δ := by unfold δ; positivity
  have hw : δ ≤ δW := min_le_left _ _
  have hR1 : 1 ≤ R := by
    obtain ⟨_, _, _, _, _, h, _⟩ := hR
    exact h
  have hR0 : 0 ≤ R := zero_le_one.trans hR1
  have hb : R * Real.sqrt δ ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hw) hR0).trans hβ
  refine ⟨combined D S W T, δ, by unfold combined; positivity, hδ, hw.trans cap, hb, ?_⟩
  intro γ hγ hsmall P hP b
  have hw' := hsmall.trans hw
  obtain ⟨hbelow, hshell, hvar, hrem⟩ := (show γ ≤ δB ∧ γ ≤ δS ∧ γ ≤ δV ∧ γ ≤ δT by
    simpa only [le_min_iff] using (le_min_iff.mp hsmall).2)
  let β := R * Real.sqrt γ
  have hβ0 : 0 ≤ β := mul_nonneg hR0 (Real.sqrt_nonneg _)
  have hβ1 : β ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsmall) hR0).trans hb
  have ha : 0 < 1 - β := by linarith
  have hinit := below γ hγ hbelow P hP b.ν b.m
  have hlow := hinit b.m le_rfl (by simp) b.adj
  have high := hinit (b.m + b.h) (le_add_of_nonneg_right (by have := b.lower; omega))
    (by simpa only [add_sub_cancel_left] using b.upper) b.adj
  have hu := (hlow b.e b.unit).2 b.u b.old 0
  have hv := (high b.e b.unit).2 b.v b.top 0
  have hx (i) := (hlow (basisVec i) (axis_unit i)).2 (b.basis i) (b.axes i) 0
  have hG := shell γ hγ hshell P hP b.ν 48 (by norm_num) b.m b.h
  have hwidth := width_le b hγ (hw'.trans cap)
  have h5 := (hG (b.m + 5) b.lower hwidth le_rfl 0).1
  have h3 := (hG (b.m + 3) b.lower hwidth (by omega) 0).1
  obtain ⟨hs, hL, _, _, hy⟩ := diff γ hγ hw' P hP b
  obtain ⟨hq, hcenter, _⟩ := variation γ hγ hvar P hP b
  obtain ⟨hr, hr3⟩ := rem γ hγ hrem P hP b
  simp only [Moment, ENNReal.ofReal_ofNat] at hu hv hx h5 hL
  refine assemble b hγ ha hD hS hW hT
    ((memLp_iff.mpr (hu.trans_lt ENNReal.ofReal_lt_top)).mono_exponent (by norm_num))
    ((memLp_iff.mpr (hv.trans_lt ENNReal.ofReal_lt_top)).mono_exponent (by norm_num))
    (fun i => (memLp_iff.mpr ((hx i).trans_lt ENNReal.ofReal_lt_top)).mono_exponent (by norm_num))
    (memLp_iff.mpr (h5.trans_lt ENNReal.ofReal_lt_top)) h3 ?_ hs
    ((memLp_iff.mpr (hL.trans_lt ENNReal.ofReal_lt_top)).mono_exponent (by norm_num))
    hy ⟨hq, hcenter⟩ hr hr3
  intro k f ω hz hf
  rw [load_scale b _ _ _ _ hz]
  exact (smooth b.m k 0 β hβ0 hβ1 (b.H ω) (H_smooth b ω) (H_skew b ω)).1
    (f ω) hf 0 (subset_closure (cube_zero _))

end SpontaneousStochasticity.BlockExpansion
