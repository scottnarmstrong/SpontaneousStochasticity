module

public import SpontaneousStochasticity.BlockExpansion.Interfaces.Expansion
public import Homogenization.Sobolev.Foundations.CoerciveH1
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.Dirmean.LocalPairing
import Algsuperdiff.Section4.Provider.ExcessDecay.EquationRestriction
import Homogenization.Sobolev.PotentialSolenoidalL2

/-! # Restriction and normalization on the pairing window -/

@[expose] public section

namespace SpontaneousStochasticity.BlockExpansion.PairingExpansion

open MeasureTheory Homogenization Grad Diffstat
open scoped ENNReal InnerProductSpace

variable {d : ℕ} {γ c : ℝ} {P : ProbabilityMeasure (ShellSequence d)} {hP : ShellLaw d γ c P}

open Pairing Algsuperdiff.Section4.Provider.ExcessDecay
open scoped Matrix.Norms.Elementwise

noncomputable abbrev box (d : ℕ) (m : ℤ) := cube (0 : Vec d) m
noncomputable abbrev vol (d : ℕ) (m : ℤ) := ((3 : ℝ) ^ m) ^ d

lemma box_open (d : ℕ) (m : ℤ) : IsOpen (box d m) :=
  isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)

lemma nested {i j : ℤ} (h : i ≤ j) : box d i ⊆ box d j :=
  Dirmean.dirichlet_openCube_mono 0 h

lemma box_vol (d : ℕ) (m : ℤ) : volume (box d m) = ENNReal.ofReal (vol d m) :=
  Classical.volume_openCube_side _ (by positivity)

lemma finite_box (d : ℕ) (m : ℤ) : IsFiniteMeasure (volumeMeasureOn (box d m)) := by
  constructor
  rw [volumeMeasureOn, Measure.restrict_apply_univ, box_vol]
  exact ENNReal.ofReal_lt_top

lemma at_box {a : CoeffField d} {f : Vec d → ℝ} {g F : Vec d → Vec d}
    (h : ∀ N : ℕ+, Solves a (triadicCube d N) f g F) (m : ℤ) :
    Solves a (box d m) f g F := by
  let N : ℕ+ := ⟨m.toNat + 1, by omega⟩
  have hs : box d m ⊆ (triadicCube d N : Set (Vec d)) := by
    change box d m ⊆ openCube 0 ((3 : ℝ) ^ (N : ℕ))
    rw [← zpow_natCast]
    exact nested (by change m ≤ ((m.toNat + 1 : ℕ) : ℤ); omega)
  obtain ⟨u,hf,hg,hw⟩ := h N
  exact ⟨u.restrict (box_open d m) hs, ae_mono (Measure.restrict_mono hs le_rfl) hf,
    ae_mono (Measure.restrict_mono hs le_rfl) hg,
    isDivFormWeakSolutionOn_restrict (box_open d m) hs hw⟩

private lemma holder_mono {U V : Set (Vec d)} (h : U ⊆ V) (m : ℤ) (β s : ℝ)
    (u : Vec d → ℝ) (F : Vec d → Vec d) :
    holderPairNorm m β s U u F ≤ holderPairNorm m β s V u F := by
  have H {E : Type} [NormedAddCommGroup E] (f : Vec d → E) :
      pairingHolderSeminormOn U (1-β) f ≤ pairingHolderSeminormOn V (1-β) f := by
    refine iSup_le fun x => iSup_le fun hx => iSup_le fun y => iSup_le fun hy => ?_
    exact le_iSup_of_le x (le_iSup_of_le (h hx) (le_iSup_of_le y (le_iSup_of_le (h hy) le_rfl)))
  exact add_le_add (mul_le_mul_right (H _) _) (mul_le_mul_right (H _) _)

private lemma raw_energy {m k : ℤ} (hk : k ≤ m+5) (hl : m+1 ≤ k)
    {ν s : ℝ} (u : H1Function (box d (m+1))) {g : Vec d → Vec d}
    (he : u.grad =ᵐ[volume.restrict (box d (m+1))] g) :
    ENNReal.ofReal (Real.sqrt (ν/s) * Real.sqrt (vol d (m+5))⁻¹ *
      ‖u.gradToHilbertVectorL2‖) ≤ energy ν s (box d k) g := by
  have hv : 0 < vol d (m+5) := by unfold vol; positivity
  have hmono : vol d k ≤ vol d (m+5) :=
    pow_le_pow_left₀ (by positivity) (zpow_le_zpow_right₀ (by norm_num) hk) _
  have hn : ENNReal.ofReal ‖u.gradToHilbertVectorL2‖ =
      eLpNorm (HilbertVec.ofVec ∘ g) 2 (volume.restrict (box d (m+1))) := by
    rw [ofReal_norm, Lp.enorm_def]
    apply eLpNorm_congr_ae
    exact u.coeFn_gradToHilbertVectorL2.trans (he.mono fun _ h => congrArg HilbertVec.ofVec h)
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), hn, mul_assoc,
    energy, spatialL2, eLpNorm_smul_measure_of_ne_zero_of_ne_top (by norm_num) (by norm_num),
    smul_eq_mul, box_vol, Real.sqrt_eq_rpow (vol d (m+5))⁻¹,
    ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ENNReal.ofReal_inv_of_pos hv, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  exact mul_le_mul_right (mul_le_mul' (ENNReal.rpow_le_rpow
    (ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal hmono)) (by norm_num))
      (eLpNorm_mono_measure _ (Measure.restrict_mono (nested hl) le_rfl))) _

/-- A representative on the enlarged cube with bounds for both the pairing
and the ordinary energy. The volume factor uses the largest initial cube. -/
def Local (m : ℤ) (β ν s : ℝ) (a : CoeffField d) (g : Vec d → Vec d) (Y : ℝ≥0∞) : Prop :=
  ∃ (u : H1Function (box d (m+1))) (F : Vec d → Vec d),
    u.grad =ᵐ[volume.restrict (box d m)] g ∧ PairAt a m β s u F ∧
    holderPairNorm m β s (box d (m+1)) u.toFun F ≤ Y ∧
    Real.sqrt (ν/s) * Real.sqrt (vol d (m+5))⁻¹ * ‖u.gradToHilbertVectorL2‖ ≤ Y.toReal

/-- Restrict the weak equation and install the continuous version of its potential. -/
lemma to_local {m k : ℤ} {β ν s : ℝ} {a : CoeffField d} {f : Vec d → ℝ} {g F : Vec d → Vec d}
    (hl : m+1 ≤ k) (hk : k ≤ m+5) (h : Solves a (box d (m+5)) f g F)
    (hc : ContinuousOn f (closure (box d (m+5)))) (hF : ContinuousOn F (closure (box d (m+5))))
    (hY : localSize m β ν s (box d k) f g F < ∞) :
    Local m β ν s a g (localSize m β ν s (box d k) f g F) := by
  obtain ⟨w, hw, hg, he⟩ := h
  have hs : box d (m+1) ⊆ box d (m+5) := nested (hl.trans hk)
  let v := w.restrict (box_open _ _) hs
  have hf : v.toFun =ᵐ[volume.restrict (box d (m+1))] f :=
    ae_mono (Measure.restrict_mono hs le_rfl) hw
  have hwk : HasWeakGradientOn (box d (m+1)) f v.grad := by
    intro i φ hφ ha hb
    refine Eq.trans ?_ (v.hasWeakGradient i φ hφ ha hb)
    exact integral_congr_ae (hf.mono fun x hx => by dsimp only; rw [hx])
  let u : H1Function (box d (m+1)) :=
    ⟨f, v.grad, (memLp_congr_ae hf).mp v.memL2, v.gradMemL2, hwk⟩
  have hu : u.grad =ᵐ[volume.restrict (box d (m+1))] g :=
    ae_mono (Measure.restrict_mono hs le_rfl) hg
  have hb : holderPairNorm m β s (box d (m+1)) f F ≤ localSize m β ν s (box d k) f g F :=
    (holder_mono (nested hl) _ _ _ _ _).trans (le_add_left le_rfl)
  refine ⟨u,F, ae_mono (Measure.restrict_mono (nested (by omega : m ≤ m+1)) le_rfl) hu,
    ⟨hc.mono (closure_mono hs), hF.mono (closure_mono hs), hb.trans_lt hY,
      isDivFormWeakSolutionOn_restrict (box_open _ _) hs he⟩, hb, ?_⟩
  exact (ENNReal.ofReal_le_iff_le_toReal hY.ne).mp
    ((raw_energy hk hl u hu).trans (le_add_right le_rfl))

lemma load_continuous (b : Expansion hP) (ω : ShellSequence d) (hv : Continuous (b.v ω)) :
    Continuous (b.load b.v ω) := by
  have hB : ContDiff ℝ 2 (b.H ω) := by
    unfold Expansion.H increment Blocks.normalizedUpperBlock
    apply ContDiff.const_smul
    apply contDiff_pi.mpr
    intro i
    apply contDiff_pi.mpr
    intro j
    simp only [Algsuperdiff.Section3.Cutoff.finiteShellIncrement_apply_entry]
    exact ContDiff.sum fun k _ => contDiff_pi.mp (contDiff_pi.mp ((ω k).contDiff_two) i) j
  apply Continuous.smul (continuous_const.mul hv)
  apply continuous_pi
  intro j
  apply continuous_finsetSum
  intro i _
  exact ((contDiff_pi.mp (contDiff_pi.mp hB i) j).continuous_fderiv (by norm_num)).clm_apply
    continuous_const

end SpontaneousStochasticity.BlockExpansion.PairingExpansion
