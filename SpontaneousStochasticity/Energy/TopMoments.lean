module

public import SpontaneousStochasticity.Energy.StationaryMoment
public import SpontaneousStochasticity.Interfaces.Fixed
import SpontaneousStochasticity.Fixed.IntegratedEnergy
import SpontaneousStochasticity.Classical.CubeGeometry

/-! # Top-cube moments for the forward and adjoint block fields -/

public section

namespace SpontaneousStochasticity.Energy

open Algsuperdiff.Section3.Cutoff (shellIndexSigma shellIndexSigma_le_borel)
open Algsuperdiff.Section4.Support Homogenization Homogenization.Book.Ch02 MeasureTheory
open Interfaces.Energy Interfaces.Fixed SpontaneousStochasticity.Blocks
open scoped ENNReal

private theorem energy_block_fixed_class {d : ℕ} {γ c1 : ℝ} {m h0 : ℤ}
    (hc1 : 0 < c1) (hc1' : c1 ≤ 1) (hh : 4 ≤ blockWidth c1 γ)
    (hh0 : 1 ≤ h0) (hh0' : 4 * h0 ≤ blockWidth c1 γ)
    {κ : ShellSequence d → Vec d → Mat d} (hκ : κ ∈ blockSkewChoices d m (blockWidth c1 γ) h0) :
    ∃ G, isFixedCutoffField γ m (m + blockWidth c1 γ) κ G := by
  let r := m + blockWidth c1 γ
  let J : Set ℤ := {k | k ≤ m ∨ m + h0 < k ∧ k ≤ r}
  simp only [blockSkewChoices, Set.mem_insert_iff, Set.mem_singleton_iff] at hκ
  rcases hκ with hκ | hκ | hκ
  · exact ⟨⟨shellIndexSigma J, shellIndexSigma_le_borel J⟩,
      false, Or.inr ⟨c1, hc1, hc1', hh, rfl, h0, hh0, hh0', Or.inl
        ⟨rfl, by simpa only [Bool.false_eq_true, ite_false, one_smul] using hκ⟩⟩⟩
  · exact ⟨⟨shellIndexSigma (Set.Iic r), shellIndexSigma_le_borel _⟩,
      false, Or.inr ⟨c1, hc1, hc1', hh, rfl, h0, hh0, hh0', Or.inr
        ⟨rfl, Or.inl (by simpa only [Bool.false_eq_true, ite_false, one_smul] using hκ)⟩⟩⟩
  · exact ⟨⟨shellIndexSigma (Set.Iic r), shellIndexSigma_le_borel _⟩,
      false, Or.inr ⟨c1, hc1, hc1', hh, rfl, h0, hh0, hh0', Or.inr
        ⟨rfl, Or.inr (by simpa only [Bool.false_eq_true, ite_false, one_smul] using hκ)⟩⟩⟩

private theorem energy_sq_pair_eq_fixed {d : ℕ} {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    (ν σ : ℝ) (hνσ : 0 ≤ ν / σ) (z : Vec d) (r : ℤ) (e : Vec d)
    (F Ft : Grad.ShellGradientL2 P) :
    let Q := openCube z ((3 : ℝ) ^ r)
    let D (W : Grad.ShellGradientL2 P) (ω : ShellSequence d) :=
      blockNormalizedEnergy ν σ Q (blockGradientRealization e W ω)
    (fun ω => D F ω ^ 2 + D Ft ω ^ 2) =ᵐ[P.toMeasure]
      (fun ω => ν / σ * fixedCutoffEnergy F Ft e z r ω) := by
  intro Q D
  let η : Measure (Vec d) := volume.restrict Q
  have hQ : volume Q < ∞ := by
    change volume (openCube z ((3 : ℝ) ^ r)) < ∞
    rw [Classical.volume_openCube_side z (by positivity)]
    exact ENNReal.ofReal_lt_top
  let : IsFiniteMeasure η := isFiniteMeasure_restrict.mpr hQ.ne
  let g (W : Grad.ShellGradientL2 P) (ω : ShellSequence d) := HilbertVec.ofVec e + W ω
  have hgi (W : Grad.ShellGradientL2 P) :
      ∀ᵐ ω ∂P.toMeasure, Integrable (fun x => ‖Grad.shellRealization (g W) ω x‖ ^ 2) η := by
    have hg : MemLp (g W) 2 P.toMeasure := (memLp_const (HilbertVec.ofVec e)).add (Lp.memLp W)
    have hm : Measurable (g W) := measurable_const.add (Lp.stronglyMeasurable W).measurable
    filter_upwards [Grad.ae_memLp_two_shellRealization hP hm hg η] with ω hω
    exact (memLp_two_iff_integrable_sq_norm hω.aestronglyMeasurable).mp hω
  filter_upwards [hgi F, hgi Ft] with ω hF hFt
  dsimp only [D]
  rw [block_normalized_energy_sq hνσ, block_normalized_energy_sq hνσ, ← mul_add]
  congr 1
  unfold fixedCutoffEnergy
  exact (volumeAverage_add hF hFt).symm

/-- Uniform top-cube energy moments for all three fields and both orientations. -/
theorem block_top_energy
    (d : ℕ) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ γ₀ K : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧ 0 < K ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
        (ν : {v : ℝ // 0 < v}) (m : ℤ) (c1 : ℝ) (h0 : ℤ),
      IsActiveEnergyBlock γ cstar ν 1 m c1 h0 →
      let h := blockWidth c1 γ
      let σ := (effectiveDiffusivity P hP m ν : ℝ)
      ∀ κ ∈ blockSkewChoices d m h h0, ∀ e : Vec d, ‖HilbertVec.ofVec e‖ = 1 →
      ∀ (z : Vec d) (F Ft : Grad.ShellGradientL2 P),
        Grad.IsShellStationaryGradient P (fun ω => ν.1 • (1 : Mat d) + κ ω 0) e F →
        Grad.IsShellStationaryGradient P
          (fun ω => (ν.1 • (1 : Mat d) + κ ω 0).transpose) e Ft →
        let Q := openCube z ((3 : ℝ) ^ (m + h))
        let D (W : Grad.ShellGradientL2 P) (ω : ShellSequence d) :=
          blockNormalizedEnergy ν.1 σ Q (blockGradientRealization e W ω)
        (MemLp (D F) 256 P.toMeasure ∧ eLpNorm (D F) 256 P.toMeasure ≤ ENNReal.ofReal K) ∧
          (MemLp (D Ft) 256 P.toMeasure ∧ eLpNorm (D Ft) 256 P.toMeasure ≤ ENNReal.ofReal K) := by
  obtain ⟨γ₀, hg₀, hg32, H⟩ := Fixed.fixedCutoffEnergyStmt_holds d cstar hcstar
  obtain ⟨C, hC, HC⟩ := H 128 (by norm_num)
  refine ⟨γ₀, Real.sqrt C, hg₀, hg32, Real.sqrt_pos.2 hC, ?_⟩
  intro γ hγ hsmall P hP ν m c1 h0 hact h σ κ hκ e he z F Ft hF hFt Q D
  obtain ⟨_, hc1, hc1', hh, hh0, hh0'⟩ := hact
  obtain ⟨G, hG⟩ := energy_block_fixed_class hc1 hc1' hh hh0 hh0' hκ
  have he' : vecNormSq e = 1 := by
    rw [vecNormSq, ← HilbertVec.norm_sq_eq_vecDot (HilbertVec.ofVec e), he, one_pow]
  have hpair := HC γ hγ hsmall P hP ν m (m + h) κ G hG e z he' (m + h) le_rfl F Ft hF hFt
  have hνσ : 0 ≤ ν.1 / σ := div_nonneg ν.2.le (effectiveDiffusivity P hP m ν).2.le
  rw [show ENNReal.ofReal (128 : ℝ) = 128 by norm_num,
    ← eLpNorm_congr_ae (energy_sq_pair_eq_fixed hP ν.1 σ hνσ z (m + h) e F Ft)] at hpair
  have hQ : volume Q < ∞ := by
    change volume (openCube z ((3 : ℝ) ^ (m + h))) < ∞
    rw [Classical.volume_openCube_side z (by positivity)]
    exact ENNReal.ofReal_lt_top
  have hD (W : Grad.ShellGradientL2 P) := block_normalized_energy_aestronglyMeasurable hP ν.1 σ Q hQ e W
  exact ⟨block_top_energy_of_square_sum _ (D F) (D Ft) (hD F) hC.le hpair,
    block_top_energy_of_square_sum _ (D Ft) (D F) (hD Ft) hC.le (by
      simpa only [add_comm] using hpair)⟩

end SpontaneousStochasticity.Energy
