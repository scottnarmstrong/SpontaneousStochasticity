module

public import SpontaneousStochasticity.Deductions.Approximation.Comparison
import all SpontaneousStochasticity.PathResults.UnitSource.Main
import SpontaneousStochasticity.Resolvent.MaxPrinciple
import all SpontaneousStochasticity.UniformRates.Interfaces.Continuity
import Algsuperdiff.Section5.Support.Representative

/-! # The common Hölder modulus for the discounted equations -/

public section

namespace SpontaneousStochasticity.Deductions.Approximation

open Filter Homogenization MarkovProcess MeasureTheory PathResults Set Yaglom
open scoped ENNReal NNReal Topology Matrix.Norms.Elementwise

variable {d : ℕ}
open DivergenceFormProcess.Form Pairing Resolvent ZeroTraceSobolev UniformRates
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped Matrix.Norms.Elementwise Distributions RealInnerProductSpace

variable {Q : Set (Vec d)} {ν b : ℝ} {k : CoeffField d} [NeZero d]

private theorem residual_data (hQ : IsOpenBoundedConvexDomain Q) (hν : 0 < ν)
    (hb : 0 < b) (hs : ∀ᵐ x ∂volume.restrict Q, matTranspose (k x) = -k x)
    {F : ScalarL2 Q} {M : ℝ} (hM : 0 ≤ M) (hF : ∀ᵐ x ∂volume.restrict Q, |F x| ≤ M)
    (u : H10Function Q)
    (hw : IsScalarForcedWeakSolution (fun x => ν • (1 : Mat d) + k x) Q
      (fun x => F x - b * u.toH1Function.toFun x) u.toH1Function) :
    let g := F - b • toL2 (ofH10Function u)
    solvesDirichlet ν k g 0 (ofH10Function u) ∧ MemLp g ∞ (volume.restrict Q) ∧
      eLpNorm g ∞ (volume.restrict Q) ≤ ENNReal.ofReal (2*M) := by
  intro g
  have he : ⇑g =ᵐ[volume.restrict Q] (fun x => F x - b * u.toH1Function.toFun x) := by
    unfold g
    rw [toL2_ofH10Function]
    filter_upwards [Lp.coeFn_sub F (b • u.toH1Function.toScalarL2),
      Lp.coeFn_smul b u.toH1Function.toScalarL2, u.toH1Function.coeFn_toScalarL2] with x hx hy hz
    simp only [hx, Pi.sub_apply, hy, Pi.smul_apply, hz, smul_eq_mul]
  have hbound : ∀ᵐ x ∂volume.restrict Q, ‖g x‖ ≤ 2*M := by
    filter_upwards [he, hF, killedWeak_abs_le hQ hν hb hs u hw hM hF] with x hx hfx hux
    rw [hx, Real.norm_eq_abs]
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_of_pos hb, two_mul]
    exact add_le_add hfx ((mul_le_mul_of_nonneg_left hux hb.le).trans_eq
      (by rw [← mul_assoc, mul_inv_cancel₀ hb.ne', one_mul]))
  refine ⟨?_, memLp_top_of_bound (Lp.aestronglyMeasurable _) _ hbound, ?_⟩
  · have hh := (killed_weak_lift_iff (a := fun x => ν • (1 : Mat d) + k x)
      (lam := b) hQ F u).mpr hw
    intro v
    rw [inner_zero_left, sub_zero]
    unfold g
    rw [inner_sub_left, real_inner_smul_left]
    have hv := hh v
    rw [add_comm] at hv
    exact eq_sub_of_add_eq hv
  rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
  exact eLpNormEssSup_le_of_ae_bound hbound

theorem cube_modulus (hd : 2 ≤ d) (hh : cubeHolderStmt) (z : Vec d) {r : ℝ} (hr : 0 < r)
    {H : ℕ → SmoothStream d} (hg : Controlled H k)
    {a : ℕ → Ioi (0 : ℝ)} {m : ℝ} (hm : 0 < m) (ha : ∀ n, m ≤ (a n).val)
    (hb : 0 < b) {F : ScalarL2 (openCube z r)} {M : ℝ} (hM : 0 < M)
    (hF : ∀ᵐ x ∂volume.restrict (openCube z r), |F x| ≤ M)
    (u : ℕ → H10Function (openCube z r))
    (hw : ∀ n, IsScalarForcedWeakSolution (fun x => (a n).val • (1 : Mat d) + (H n).1 x)
      (openCube z r) (fun x => F x - b * (u n).toH1Function.toFun x) (u n).toH1Function)
    {v : ℕ → Vec d → ℝ} (hv : ∀ n, Continuous (v n))
    (he : ∀ n, ⇑(u n).toH1Function.toScalarL2 =ᵐ[volume.restrict (openCube z r)] v n) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∀ n, ∃ w : C(closure (openCube z r), ℝ),
      (∀ x, w x = v n x.val) ∧ pairingHolderSeminormOn (closure (openCube z r)) α
        (pairingClosedMapExtension w) ≤ ENNReal.ofReal C := by
  let Q := openCube z r
  have hQ := killed_openCube_domain z r
  obtain ⟨S, hS, h⟩ := hg.2
  obtain ⟨B, hB⟩ := hQ.isBoundedDomain.isBounded.isCompact_closure.exists_bound_of_continuousOn
    (continuous_id.continuousOn)
  obtain ⟨α, C, ha', hC, hreg⟩ := (hh d hd).1 m (S * Real.sqrt (1+B)) r hm hr
  refine ⟨α, C * (2*M), ha'.1, by positivity, ?_⟩
  intro n
  have hs := Eventually.of_forall (f := ae (volume.restrict Q)) (H n).2.2.2
  have hzero : matTranspose (0 : Mat d) = -0 := by rw [neg_zero]; rfl
  have hz : MemLp (⇑(0 : HilbertVectorL2 Q)) ∞ (volume.restrict Q) :=
    MemLp.zero.ae_eq (Lp.coeFn_zero _ _ _).symm
  have hbound : ∀ᵐ x ∂volume.restrict Q, ‖(H n).1 x - 0‖ ≤ S * Real.sqrt (1+B) := by
    filter_upwards [ae_restrict_mem hQ.isOpen.measurableSet] with x hx
    rw [sub_zero]
    exact (h n x).trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (add_le_add le_rfl (hB x (subset_closure hx)))) hS.le)
  obtain ⟨hg', hgm, hgb⟩ := residual_data hQ (a n).property hb hs hM.le hF (u n) (hw n)
  obtain ⟨w, hzero', hae, hbound'⟩ := hreg z (a n) (ha n) (H n).1
    (cube_memLp (H n).2.1.continuous z hr) hs ⟨0,hzero,hbound⟩ _ 0 hgm hz _ hg'
  refine ⟨w, ?_, ?_⟩
  · rw [toL2_ofH10Function] at hae
    have heq := Algsuperdiff.Section5.Support.eqOn_of_ae_eq_of_continuousOn hQ.isOpen
      (hae.symm.trans (he n)) ((continuousOn_pairingClosedMapExtension w).mono subset_closure)
      (hv n).continuousOn
    intro x
    have hx := heq.closure (UnitSource.zero_extension hQ.isOpen w hzero').1 (hv n) x.property
    simpa only [pairingClosedMapExtension, dite_eq_left x.property] using hx
  rw [eLpNorm_congr_ae (Lp.coeFn_zero _ _ _), eLpNorm_zero, add_zero] at hbound'
  rw [ENNReal.ofReal_mul hC.le]
  exact (le_add_self).trans (hbound'.trans (mul_le_mul_right hgb _))

end SpontaneousStochasticity.Deductions.Approximation
