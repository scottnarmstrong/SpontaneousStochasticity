module

public import SpontaneousStochasticity.CurrentResults.Interfaces.Variational
import SpontaneousStochasticity.CurrentResults.Relaxation.Viscosity
import SpontaneousStochasticity.Current.TrialForm
import SpontaneousStochasticity.Twoform.Poisson
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! # Comparing the relaxed product with limits of trial costs -/

public section

namespace SpontaneousStochasticity.CurrentResults.Relaxation

open Current Filter Homogenization MeasureTheory TopologicalSpace Yaglom
open scoped ENNReal Topology

variable {d : ℕ} {γ : ℝ} {Q : Opens (Vec d)}
  {hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32} {k : OmegaReg d γ} {lam : PosReal}

local notation "H" => ScalarL2 (Q : Set (Vec d))
local notation "μ" => volume.restrict (Q : Set (Vec d))

private theorem mass_tendsto {t : ℕ → DirichletTrial Q} {u w : H}
    (hv : Tendsto (fun n => potential (t n)) atTop (𝓝 u))
    (hw : Tendsto (fun n => (t n).2.1.2) atTop (𝓝 w)) (lam : PosReal) :
    Tendsto (fun n => ENNReal.ofReal
      (lam.1 * ‖potential (t n)‖ ^ 2 + lam.1⁻¹ * ‖(t n).2.1.2‖ ^ 2)) atTop
      (𝓝 (ENNReal.ofReal (lam.1 * ‖u‖ ^ 2 + lam.1⁻¹ * ‖w‖ ^ 2))) :=
  ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (((hv.norm.pow 2).const_mul lam.1).add ((hw.norm.pow 2).const_mul lam.1⁻¹))

private theorem ofReal_zero_limit {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun n => ENNReal.ofReal (f n)) atTop (𝓝 0) := by
  simpa only [Function.comp_def, ENNReal.ofReal_zero] using
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp hf

private theorem cost_bound {t : ℕ → DirichletTrial Q} {u w : H}
    (hQ : IsOpenBoundedConvexDomain (Q : Set (Vec d)))
    (hv : Tendsto (fun n => potential (t n)) atTop (𝓝 u))
    (hw : Tendsto (fun n => (t n).2.1.2) atTop (𝓝 w))
    (hb : Tendsto (fun n => eLpNorm (currentResidual hg k (t n).1.toH1Function (t n).2)
      2 μ) atTop (𝓝 0)) (lam : PosReal) :
    ∃ ν : ℕ → PosReal, Tendsto (fun n => (ν n).1) atTop (𝓝 0) ∧
      liminf (fun n => trialCost hg k lam (ν n) (t n)) atTop ≤
        ENNReal.ofReal (lam.1 * ‖u‖ ^ 2 + lam.1⁻¹ * ‖w‖ ^ 2) +
        2 * liminf (fun n =>
          eLpNorm (fun x => WithLp.toLp 2 ((t n).1.toH1Function.grad x)) 2 μ *
          eLpNorm (currentResidual hg k (t n).1.toH1Function (t n).2) 2 μ) atTop := by
  let a n := eLpNorm (fun x => WithLp.toLp 2 ((t n).1.toH1Function.grad x)) 2 μ
  let b n := eLpNorm (currentResidual hg k (t n).1.toH1Function (t n).2) 2 μ
  let ν n := balanced (a n) (b n) (errorTerm n).2
  have ha n : a n ≠ ⊤ :=
    (memHilbertVectorL2_hilbertifyVecField (t n).1.toH1Function.grad_memVectorL2).eLpNorm_ne_top
  have hfin n : b n ≠ ⊤ := by
    unfold b
    rw [eLpNorm_congr_ae (Twoform.twoform_residual_ae hg k hQ (t n).1 (t n).2)]
    exact (Lp.memLp _).eLpNorm_ne_top
  refine ⟨ν, balanced_tendsto a b hb, ?_⟩
  let m n := ENNReal.ofReal (lam.1 * ‖potential (t n)‖ ^ 2 + lam.1⁻¹ * ‖(t n).2.1.2‖ ^ 2)
  let f n := m n + (2 * (a n * b n) + b n + ENNReal.ofReal (errorTerm n).1)
  have hc : ∀ n, trialCost hg k lam (ν n) (t n) ≤ f n :=
    fun n => add_le_add_right (balanced_bound (ha n) (hfin n) (errorTerm n).2) (m n)
  refine (liminf_le_liminf (Eventually.of_forall hc)).trans ?_
  obtain ⟨σ, hp, hσ⟩ := exists_seq_tendsto_liminf (f := atTop) (u := fun n => a n * b n)
  have h := ((mass_tendsto hv hw lam).comp hσ).add
    (((ENNReal.Tendsto.const_mul (a := 2) hp (Or.inr (by norm_num))).add
      (hb.comp hσ)).add ((ofReal_zero_limit errorTerm_tendsto).comp hσ))
  rw [add_zero, add_zero] at h
  exact (hσ.liminf_le_liminf_comp (u := f)).trans_eq h.liminf_eq

/-- Any common weak lower bound along vanishing viscosities is bounded
above by the mass plus twice the relaxed product, even for an empty infimum. -/
theorem le_relaxed_cost (hQ : IsOpenBoundedConvexDomain (Q : Set (Vec d)))
    {u w : H} {C : ℝ≥0∞}
    (lower : ∀ ν : ℕ → PosReal, Tendsto (fun n => (ν n).1) atTop (𝓝 0) →
      ∀ t : ℕ → DirichletTrial Q, WeakTrialLimit t u w →
        C ≤ liminf (fun n => trialCost hg k lam (ν n) (t n)) atTop) :
    C ≤ ENNReal.ofReal (lam.1 * ‖u‖ ^ 2 + lam.1⁻¹ * ‖w‖ ^ 2) +
      2 * currentRelaxation (Q := Q) hg k u w := by
  unfold currentRelaxation
  rw [sInf_eq_iInf, ENNReal.mul_iInf_of_ne (by norm_num) (by norm_num), ENNReal.add_iInf]
  apply le_iInf
  intro value
  rw [ENNReal.mul_iInf_of_ne (by norm_num) (by norm_num), ENNReal.add_iInf]
  apply le_iInf
  rintro ⟨t, hv, hw, hb, rfl⟩
  have hv' : Tendsto (fun n => potential (t n)) atTop (𝓝 u) :=
    tendsto_iff_edist_tendsto_0.mpr (hv.congr fun n =>
      (current_potential_edist (Q := Q) (t n).1.toH1Function u).symm)
  obtain ⟨ν, hν, hcost⟩ := cost_bound hQ hv' hw hb lam
  exact (lower ν hν t fun _ =>
    ⟨tendsto_const_nhds.inner hv', tendsto_const_nhds.inner hw⟩).trans hcost

/-- If the trial costs have a finite limit, subtracting the convergent
mass terms gives a finite energy limit. The unscaled residual then vanishes. -/
theorem relaxed_cost_le {t : ℕ → DirichletTrial Q} {u w : H} {C : ℝ≥0∞}
    {ν : ℕ → PosReal} (hν : Tendsto (fun n => (ν n).1) atTop (𝓝 0))
    (hv : Tendsto (fun n => potential (t n)) atTop (𝓝 u))
    (hw : Tendsto (fun n => (t n).2.1.2) atTop (𝓝 w))
    (hc : Tendsto (fun n => trialCost hg k lam (ν n) (t n)) atTop (𝓝 C))
    (hC : C < ⊤) :
    ENNReal.ofReal (lam.1 * ‖u‖ ^ 2 + lam.1⁻¹ * ‖w‖ ^ 2) +
      2 * currentRelaxation (Q := Q) hg k u w ≤ C := by
  let m := ENNReal.ofReal (lam.1 * ‖u‖ ^ 2 + lam.1⁻¹ * ‖w‖ ^ 2)
  let e n := currentEnergy hg k (ν n) (t n).1.toH1Function (t n).2
  let a n := eLpNorm (fun x => WithLp.toLp 2 ((t n).1.toH1Function.grad x)) 2 μ
  let b n := eLpNorm (currentResidual hg k (t n).1.toH1Function (t n).2) 2 μ
  have hm := mass_tendsto hv hw lam
  have hmC : m ≤ C := le_of_tendsto_of_tendsto hm hc
    (Eventually.of_forall fun n => show _ ≤ _ + e n from le_add_right le_rfl)
  have he : Tendsto e atTop (𝓝 (C - m)) := by
    refine (ENNReal.Tendsto.sub hc hm (Or.inl hC.ne)).congr fun n => ?_
    exact ENNReal.add_sub_cancel_left ENNReal.ofReal_ne_top
  have hb : Tendsto b atTop (𝓝 0) := by
    have hfin : C - m ≠ ⊤ := ((tsub_le_self ..).trans_lt hC).ne
    have hp := ENNReal.Tendsto.mul (ofReal_zero_limit hν) (Or.inr hfin) he
      (Or.inr ENNReal.zero_ne_top)
    rw [zero_mul] at hp
    refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
    filter_upwards [ENNReal.tendsto_nhds_zero.mp hp (ε ^ 2)
      (pos_iff_ne_zero.mpr (pow_ne_zero _ hε.ne'))] with n hn
    exact (ENNReal.pow_le_pow_left_iff (by decide : (2 : ℕ) ≠ 0)).mp
      ((current_trial_residual_sq_le hg k (ν n) (t n).1.toH1Function (t n).2).trans hn)
  have hΦ : currentRelaxation (Q := Q) hg k u w ≤ liminf (fun n => a n * b n) atTop := by
    apply sInf_le
    exact ⟨t, (tendsto_iff_edist_tendsto_0.mp hv).congr fun n =>
      current_potential_edist (Q := Q) (t n).1.toH1Function u, hw, hb, rfl⟩
  have hprod : 2 * liminf (fun n => a n * b n) atTop ≤ C - m := by
    rw [← ENNReal.liminf_const_mul_of_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ⊤), ← he.liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall fun n =>
      current_trial_product_le_energy hg k (ν n) (t n).1.toH1Function (t n).2)
  exact (add_le_add_right ((mul_le_mul_right hΦ 2).trans hprod) m).trans_eq
    (add_tsub_cancel_of_le hmC)

end SpontaneousStochasticity.CurrentResults.Relaxation
