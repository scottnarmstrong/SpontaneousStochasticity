module

public import SpontaneousStochasticity.Rigidity.Order
public import SpontaneousStochasticity.Statements.Defs.DirichletTrial
public import SpontaneousStochasticity.CurrentResults.Interfaces.Cells
public import SpontaneousStochasticity.Deductions.Rigidity.CellTests
import SpontaneousStochasticity.Deductions.Rigidity.Limits
import SpontaneousStochasticity.Deductions.Rigidity.Interior
import SpontaneousStochasticity.Deductions.Rigidity.Boundary
import SpontaneousStochasticity.Rigidity.Interior
import SpontaneousStochasticity.Rigidity.Energy
import SpontaneousStochasticity.Cellprob.CellEvent
import SpontaneousStochasticity.Trace.Density

/-! # Rigidity under vanishing viscous dissipation -/

public section

namespace SpontaneousStochasticity.Deductions.Rigidity

open CurrentResults Homogenization MeasureTheory Filter Yaglom
open SpontaneousStochasticity.Rigidity (RigidityViscosity rigidity_currentEnergy_of_physical
  rigidity_ae_const_of_zero_gradient)
open scoped ENNReal Topology

private theorem gradient_ae_eq_of_same_value {d : ℕ} {U : Set (Vec d)}
    (hU : IsOpenBoundedConvexDomain U) (v w : H1Function U) (he : v.toFun = w.toFun) :
    v.grad =ᵐ[volume.restrict U] w.grad := by
  let : IsFiniteMeasure (volume.restrict U) := hU.isFiniteMeasure_restrict_volume
  have hh (i : Fin d) : (fun x => v.grad x i) =ᵐ[volume.restrict U] fun x => w.grad x i := by
    have hv := v.hasWeakGradient i
    rw [he] at hv
    exact hv.ae_eq hU.isOpen
      (IntegrableOn.locallyIntegrableOn
        ((v.gradMemL2 i).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)))
      (IntegrableOn.locallyIntegrableOn
        ((w.gradMemL2 i).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)))
      (w.hasWeakGradient i)
  filter_upwards [eventually_all.mpr hh] with x hx
  exact funext hx

private theorem dyadic_tendsto {I : ℕ → ℕ} (hI : StrictMono I) :
    Tendsto (fun n => (2 : ℝ) ^ (-(I n : ℤ))) atTop (𝓝 0) := by
  simpa only [zpow_neg, zpow_natCast, ← inv_pow, Function.comp_def] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : 0 ≤ (2 : ℝ)⁻¹) (by norm_num)).comp hI.tendsto_atTop

/-- Corollary 2.14. On one full-measure event, for every centered triadic cube and either
sign, the strong (L^2) limit of potentials with bounded sources and
vanishing viscous dissipation is constant. If every pair is a Dirichlet
trial, its limit is zero. -/
theorem rigidity (hgradient : localGradientStmt) (d : ℕ) [NeZero d] (hd : 2 ≤ d)
    (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ (gamma0 : ℝ) (_ : 0 < gamma0) (hs : gamma0 ≤ 1 / 32),
      ∀ (gamma : ℝ) (hg : 0 < gamma) (hsmall : gamma ≤ gamma0)
        (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d gamma cstar P →
        ∃ A : Set (ShellSequence d), MeasurableSet A ∧ P.toMeasure A = 1 ∧
          ∃ hA : A ⊆ OmegaReg d gamma,
          ∀ (omega : ShellSequence d) (homega : omega ∈ A) (M : ℕ+) (reverse : Bool),
            let Q := SpontaneousStochasticity.triadicCube d M
            let mu := volume.restrict (Q : Set (Vec d))
            let hγ := ⟨hg, hsmall.trans hs⟩
            let k : OmegaReg d gamma := ⟨omega, hA homega⟩
            let k' := if reverse then Gauge.negateOmegaReg k else k
            ∀ (v : RigidityViscosity → H1Function (Q : Set (Vec d)))
              (j : RigidityViscosity → CurrentWithDivergence Q) (u : Vec d → ℝ),
              MemL2On (Q : Set (Vec d)) u →
              (∀ t, ∀ᵐ x ∂mu, (j t).1.1 x =
                t.1 • WithLp.toLp 2 ((v t).grad x) +
                  WithLp.toLp 2 (matVecMul (anchoredStream hγ k' x) ((v t).grad x))) →
              (∃ C : ℝ, ∀ t, ‖(j t).1.2‖ ≤ C) →
              Tendsto (fun t => eLpNorm (fun x => (v t).toFun x - u x) 2 mu)
                (Filter.comap Subtype.val (𝓝 (0 : ℝ))) (𝓝 0) →
              Tendsto (fun t : RigidityViscosity => t.1 *
                (eLpNorm (fun x => WithLp.toLp 2 ((v t).grad x)) 2 mu).toReal ^ 2)
                (Filter.comap Subtype.val (𝓝 (0 : ℝ))) (𝓝 0) →
              (∃ c : ℝ, u =ᵐ[mu] fun _ => c) ∧
                ((∀ t, ∃ trial : DirichletTrial Q,
                    trial.1.toH1Function.toFun = (v t).toFun ∧ trial.2 = j t) →
                  u =ᵐ[mu] 0) := by
  obtain ⟨A, B, hA, _, hevent⟩ := hgradient d hd
  obtain ⟨g, hg⟩ := hevent cstar hcstar
  refine ⟨g.1, g.2.1, g.2.2, ?_⟩
  intro gamma hgamma hsmall P hP
  obtain ⟨E, hEm, hEp, hE, hcontrol⟩ := hg gamma ⟨hgamma, hsmall⟩ P hP
  refine ⟨E, hEm, hEp, hE, ?_⟩
  intro omega homega M reverse Q mu hγ k k'
  let a := 5 * gamma / 4
  have ha : gamma < a := by dsimp only [a]; linarith only [hgamma]
  have ha' : a ≤ 1 / 2 := by dsimp only [a]; linarith only [hγ.2]
  obtain ⟨K, _, hK, hb⟩ := hcontrol k homega a 1 ha ha' zero_lt_one
  obtain ⟨L, I, hL, hI, hbound⟩ := Cellprob.cellprob_bounded_dyadic_subsequence hK.2.1
  let t (i : ℕ) : RigidityViscosity := ⟨(2 : ℝ) ^ (-(I i : ℤ)),
    zpow_pos (by norm_num) _, zpow_le_one_of_nonpos₀ (by norm_num) (by omega)⟩
  let ν (i : ℕ) : PosReal := ⟨(t i).1, (t i).2.1⟩
  have ht : Tendsto t atTop (Filter.comap Subtype.val (𝓝 (0 : ℝ))) :=
    tendsto_comap_iff.mpr (dyadic_tendsto hI)
  let K' (i : ℕ) := (3 : ℝ) ^ (M.val : ℝ) * (K (I i)).toReal
  let L' := (3 : ℝ) ^ (M.val : ℝ) * L.toReal
  have hK' (i : ℕ) : 1 ≤ K' i :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by norm_num) (by positivity))
      (ENNReal.toReal_one.symm.trans_le
        (ENNReal.toReal_mono (hK.1 (I i)).2.ne (hK.1 (I i)).1))
  have hL' (i : ℕ) : K' i ≤ L' :=
    mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hL.ne (hbound i)) (by positivity)
  have hgrad (i : ℕ) : GradientBounds hγ k' (ν i) M (K' i) a (A a) (B a) := by
    have hlo : (2 : ℝ) ^ (-((I i : ℤ) + 1)) ≤ (ν i).1 :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    simpa only [one_mul, K'] using hb (I i) (ν i) hlo le_rfl reverse M
  intro v j u hu hj hC hconv hvan
  obtain ⟨W, hW⟩ := hC
  have he : Tendsto (fun i => Real.sqrt (currentEnergy hγ k' (ν i) (v (t i)) (j (t i))).toReal)
      atTop (𝓝 0) := by
    have h := (hvan.comp ht).const_mul (2 : ℝ)
    rw [mul_zero] at h
    have hs := Real.continuous_sqrt.continuousAt.tendsto.comp h
    rw [Real.sqrt_zero] at hs
    apply hs.congr
    intro i
    dsimp only [Function.comp_def]
    rw [(rigidity_currentEnergy_of_physical hγ k' (ν i) (v (t i)) (j (t i)) (hj (t i))).1,
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (ν i).2.le, ENNReal.toReal_ofNat]
    change Real.sqrt (2 * ((t i).1 * _)) = Real.sqrt (2 * (t i).1 * _)
    rw [mul_assoc]
  have htest := smooth_test_limit hd hγ (hgamma.trans ha) ha' k' M ν K' (A a) (B a)
    (hA a) hK' hgrad hL' (v ∘ t) (j ∘ t) (fun i => hW (t i)) he
  have hconv' := hconv.comp ht
  have hweak := weakGradient_zero_of_smooth_tests (v ∘ t) u hu hconv' htest
  let r : ℝ := 3 ^ (M : ℕ)
  have hc := rigidity_ae_const_of_zero_gradient (z := (0 : Vec d)) (r := r) u hu hweak
  refine ⟨hc, ?_⟩
  intro htrace
  choose w hw using htrace
  have hU := Trace.trace_openCube_domain (0 : Vec d) r
  have hag (i : ℕ) :
      (w (t i)).1.toH1Function.grad =ᵐ[mu] (v (t i)).grad :=
    gradient_ae_eq_of_same_value hU _ _ (hw (t i)).1
  apply dirichlet_limit_zero_of_identity (r := r) (by dsimp only [r]; positivity)
      (fun i => (w (t i)).1) u hu _ _ hc
  · have heq (i : ℕ) : (w (t i)).1.toH1Function.toFun = (v (t i)).toFun := (hw (t i)).1
    change Tendsto (fun i => eLpNorm (fun x => (w (t i)).1.toH1Function.toFun x - u x) 2 mu)
      atTop (𝓝 0)
    simpa only [heq, Function.comp_def] using hconv'
  · apply (htest id contDiff_id).congr
    intro i
    apply integral_congr_ae
    filter_upwards [hag i] with x hx
    simp only [Function.comp_apply, id_eq, hx]

end SpontaneousStochasticity.Deductions.Rigidity
