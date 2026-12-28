module

public import SpontaneousStochasticity.CurrentResults.Interfaces.Domain
public import SpontaneousStochasticity.Statements.Defs.CurrentWithDivergence
public import Homogenization.Book.Ch02.DoubledResponse
import SpontaneousStochasticity.Cellpair.AnchoredCoefficient
import SpontaneousStochasticity.Cellpair.ViscousDensity
import SpontaneousStochasticity.Resolvent.Killed.Stream
import SpontaneousStochasticity.Twoform.Flux
import SpontaneousStochasticity.Viscous.Data.Series
import Homogenization.Sobolev.H1.BasicLemmas

/-! # The physical viscous current on a bounded subdomain -/

public section

namespace SpontaneousStochasticity.Deductions.Graph

open Filter Homogenization Homogenization.Book.Ch02 MeasureTheory Resolvent Set TopologicalSpace
open Interfaces.Closed Interfaces.Domain Interfaces.Killedgraph
open scoped Distributions ENNReal Topology

/-- On a bounded subdomain, the physical flux of a weak solution has its negative divergence in L². -/
theorem unit_local_current {d : ℕ} {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (s : OmegaReg d gamma)
    (ν : Ioi (0 : ℝ)) {G : Opens (Vec d)} (W : Domain d)
    (hW : (W : Set (Vec d)) ⊆ (G : Set (Vec d)))
    (f v : ScalarL2 (G : Set (Vec d))) (w : H1Function (G : Set (Vec d)))
    (h : ∀ φ : 𝓓(G, ℝ),
      (∫ x in (G : Set (Vec d)), (v x - f x) * φ x) =
        -(∫ x in (G : Set (Vec d)),
          vecDot (matVecMul (ν.1 • (1 : Mat d) + anchoredStream hg s x) (w.grad x))
            (fun i => fderiv ℝ (⇑φ) x (basisVec i)))) :
    let U : Opens (Vec d) := ⟨W, W.isOpen⟩
    let a := fun x => ν.1 • (1 : Mat d) + anchoredStream hg s x
    ∃ J : CurrentWithDivergence U,
      (∀ᵐ x ∂volume.restrict (W : Set (Vec d)),
        J.1.1 x = HilbertVec.ofVec (matVecMul (a x) (w.grad x))) ∧
      (∀ᵐ x ∂volume.restrict (W : Set (Vec d)), J.1.2 x = f x - v x) ∧
      ‖J.1.2‖ ≤ ‖f‖ + ‖v‖ := by
  intro U a
  let μ := volume.restrict (W : Set (Vec d))
  have hμ : μ ≤ volume.restrict (G : Set (Vec d)) := Measure.restrict_mono hW le_rfl
  let V := w.restrict W.isOpen hW
  obtain ⟨_, hEll⟩ := killed_exists_viscous_ellipticity W.isDomain ν.2
    (killed_anchoredStream_skew hg s) (killed_anchoredStream_continuous hg s).continuousOn
  have hp : MemLp (fun x => HilbertVec.ofVec (matVecMul (a x) (w.grad x))) 2 μ :=
    (HilbertVec.ofVecL d).comp_memLp'
      (memVectorL2_matVecMul_of_isEllipticFieldOn hEll V.grad_memVectorL2)
  have hgmem := (Lp.memLp (f - v)).mono_measure hμ
  let p := hp.toLp _
  let g := hgmem.toLp _
  have hgae : ⇑g =ᵐ[μ] fun x => f x - v x :=
    hgmem.coeFn_toLp.trans ((Lp.coeFn_sub f v).filter_mono (ae_mono hμ))
  refine ⟨⟨(p, g), ?_⟩, hp.coeFn_toLp, hgae, ?_⟩
  · intro φ
    let ψ : 𝓓(G, ℝ) := ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hW⟩
    let E (x : Vec d) := vecDot (matVecMul (a x) (w.grad x))
      (fun i => fderiv ℝ (⇑φ) x (basisVec i))
    let F (x : Vec d) := (f x - v x) * φ x
    have hE (x : Vec d) (hx : x ∉ (W : Set (Vec d))) : E x = 0 := by
      have hnt : x ∉ tsupport (⇑φ : Vec d → ℝ) := fun hmem => hx (φ.tsupport_subset hmem)
      have hloc : (⇑φ : Vec d → ℝ) =ᶠ[𝓝 x] 0 :=
        (isClosed_tsupport (f := ⇑φ)).isOpen_compl.eventually_mem hnt |>.mono
          (fun _ hz => image_eq_zero_of_notMem_tsupport hz)
      dsimp only [E]
      simp [hloc.fderiv_eq, vecDot]
    have hF (x : Vec d) (hx : x ∉ (W : Set (Vec d))) : F x = 0 := by
      dsimp only [F]
      rw [image_eq_zero_of_notMem_tsupport (fun hmem => hx (φ.tsupport_subset hmem)), mul_zero]
    have heq : (∫ x in (G : Set (Vec d)), E x) = ∫ x in (G : Set (Vec d)), F x := by
      have hψ := h ψ
      change (∫ x in (G : Set (Vec d)), (v x - f x) * φ x) = -(∫ x in (G : Set (Vec d)), E x) at hψ
      calc
        _ = -(∫ x in (G : Set (Vec d)), (v x - f x) * φ x) := by rw [hψ, neg_neg]
        _ = _ := by
          rw [← integral_neg]
          apply integral_congr_ae
          exact .of_forall fun x => by dsimp only [F]; ring
    calc
      _ = ∫ x in (W : Set (Vec d)), E x := by
        apply integral_congr_ae
        filter_upwards [hp.coeFn_toLp] with x hx
        change p x = _ at hx
        change (∑ i, p x i * fderiv ℝ (⇑φ) x (basisVec i)) = E x
        rw [hx]
        rfl
      _ = ∫ x in (G : Set (Vec d)), E x := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero hE,
          setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => hE x (fun H => hx (hW H)))]
      _ = ∫ x in (G : Set (Vec d)), F x := heq
      _ = ∫ x in (W : Set (Vec d)), F x := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero hF,
          setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => hF x (fun H => hx (hW H)))]
      _ = _ := integral_congr_ae (hgae.mono fun _ hx => congrArg (· * _) hx.symm)
  · calc
      ‖g‖ ≤ ‖f - v‖ := by
        rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hgmem.coeFn_toLp]
        exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) (eLpNorm_mono_measure _ hμ)
      _ ≤ ‖f‖ + ‖v‖ := norm_sub_le _ _

end SpontaneousStochasticity.Deductions.Graph
