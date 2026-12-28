module

public import SpontaneousStochasticity.Pairing.CenteredCompactness
public import SpontaneousStochasticity.Pairing.CoefficientLimits
public import SpontaneousStochasticity.Pairing.StrongLimit
public import SpontaneousStochasticity.Pairing.WeakLimit
import SpontaneousStochasticity.Classical.CubeGeometry
import Homogenization.Sobolev.Foundations.MeanZero

/-! # Compactness of the normalized local weak solution classes -/

public section

namespace SpontaneousStochasticity.Pairing

open Algsuperdiff.Section4.Support Homogenization MeasureTheory Filter Set
open scoped ENNReal Topology

variable {d : ℕ} {U : Set (Vec d)}

private theorem pairing_closedMap_eqOn_extension {E : Type*} [NormedAddCommGroup E]
    {f : Vec d → E} {g : C(closure U, E)}
    (h : ∀ x : closure U, g x = f x.1) :
    EqOn (pairingClosedMapExtension g) f (closure U) := by
  classical
  intro x hx
  rw [pairingClosedMapExtension, dite_eq_left hx, h]

private theorem pairing_toScalarL2_eq [CompactSpace (closure U)]
    [IsFiniteMeasure (volume.restrict U)] (hU : MeasurableSet U)
    (u : H1Function U) (f : C(closure U, ℝ))
    (hf : ∀ x : closure U, f x = u.toFun x.1) :
    u.toScalarL2 = pairingClosedMapToL2 hU f := by
  apply Lp.ext
  filter_upwards [u.coeFn_toScalarL2, coeFn_pairingClosedMapToL2 hU f, ae_restrict_mem hU] with x hx hy hmem
  rw [hx, hy, pairing_closedMap_eqOn_extension hf (subset_closure hmem)]

private theorem pairing_memVectorL2_of_continuousMap [CompactSpace (closure U)]
    [IsFiniteMeasure (volume.restrict U)] (hU : MeasurableSet U)
    (f : Vec d → Vec d) (g : C(closure U, Vec d)) (h : ∀ x : closure U, g x = f x.1) :
    MemVectorL2 U f :=
  (memLp_pairingClosedMapExtension hU g).ae_eq
    ((ae_restrict_mem hU).mono fun _ hx => pairing_closedMap_eqOn_extension h (subset_closure hx))

private theorem pairing_load_tendsto [CompactSpace (closure U)] [IsFiniteMeasure (volume.restrict U)]
    (hU : MeasurableSet U)
    (g : ℕ → C(closure U, Vec d)) (g₀ : C(closure U, Vec d)) (hg : Tendsto g atTop (𝓝 g₀))
    (F : ℕ → Vec d → Vec d) (G : Vec d → Vec d)
    (hFn : ∀ n, MemVectorL2 U (F n)) (hG : MemVectorL2 U G)
    (hF : ∀ n (x : closure U), g n x = F n x.1) (hG₀ : ∀ x : closure U, g₀ x = G x.1) :
    Tendsto (fun n => toHilbertVectorL2OfVecField (hFn n)) atTop
      (𝓝 (toHilbertVectorL2OfVecField hG)) := by
  classical
  let T := (HilbertVec.continuousLinearEquivVec d).symm.toContinuousLinearMap.compLeftContinuous ℝ (closure U)
  let A : C(closure U, HilbertVec d) →L[ℝ] HilbertVectorL2 U := pairingClosedMapToL2 hU
  have he (f : Vec d → Vec d) (hf : MemVectorL2 U f) (p : C(closure U, Vec d))
      (hp : ∀ x : closure U, p x = f x.1) :
      A (T p) = toHilbertVectorL2OfVecField hf := by
    apply Lp.ext
    filter_upwards [coeFn_pairingClosedMapToL2 hU (T p), coeFn_toHilbertVectorL2OfVecField hf,
      ae_restrict_mem hU] with x hx hy hmem
    rw [hx, hy, pairingClosedMapExtension, dite_eq_left (subset_closure hmem)]
    change HilbertVec.ofVec (p ⟨x, subset_closure hmem⟩) = HilbertVec.ofVec (f x)
    rw [hp]
  have ht := ((A.comp T).continuous.tendsto g₀).comp hg
  change Tendsto (fun n => A (T (g n))) atTop (𝓝 (A (T g₀))) at ht
  rw [he G hG g₀ hG₀] at ht
  exact ht.congr fun n => he (F n) (hFn n) (g n) (hF n)

private theorem pairing_seminorm_congr {E : Type*} [NormedAddCommGroup E]
    {f g : Vec d → E} (h : EqOn f g U) (α : ℝ) :
    pairingHolderSeminormOn U α f = pairingHolderSeminormOn U α g := by
  refine iSup_congr fun x => iSup_congr fun hx => iSup_congr fun y =>
    iSup_congr fun hy => iSup_congr fun _ => ?_
  rw [h hx, h hy]

private theorem pairing_limit_norm {r : ℤ} {β s : ℝ} (f : ℕ → C(closure U, ℝ))
    (g : ℕ → C(closure U, Vec d)) (f₀ : C(closure U, ℝ)) (g₀ : C(closure U, Vec d))
    (hf : Tendsto f atTop (𝓝 f₀)) (hg : Tendsto g atTop (𝓝 g₀))
    (u : ℕ → H1Function U) (F : ℕ → Vec d → Vec d)
    (he : ∀ n (x : closure U), f n x = (u n).toFun x.1 ∧ g n x = F n x.1)
    (hn : ∀ n, holderPairNorm r β s U (u n).toFun (F n) ≤ 1) :
    holderPairNorm r β s U (pairingClosedMapExtension f₀) (pairingClosedMapExtension g₀) ≤ 1 := by
  apply (isClosed_pairing_holderPairNorm_le r β s).mem_of_tendsto (hf.prodMk_nhds hg)
  exact Eventually.of_forall fun n => by
    have h₁ := pairing_closedMap_eqOn_extension (fun x => (he n x).1)
    have h₂ := pairing_closedMap_eqOn_extension (fun x => (he n x).2)
    change holderPairNorm r β s U (pairingClosedMapExtension (f n)) (pairingClosedMapExtension (g n)) ≤ 1
    have h₂' : EqOn (HilbertVec.ofVec ∘ pairingClosedMapExtension (g n))
        (HilbertVec.ofVec ∘ F n) U := fun _ hx =>
      congrArg HilbertVec.ofVec (h₂ (subset_closure hx))
    unfold holderPairNorm
    rw [pairing_seminorm_congr (h₁.mono subset_closure), pairing_seminorm_congr h₂']
    exact hn n

/-- Admissible solutions have a subsequence whose inner gradients converge
strongly to those of an admissible solution for the limiting coefficient. -/
theorem exists_pairing_solution_gradient_subsequence (r : ℤ) (z : Vec d) {β ν s : ℝ}
    (hβ₀ : 0 ≤ β) (hβ : β < 1 / 2) (hν : 0 < ν) (hs : 0 < s) :
    let U := openCube z ((3 : ℝ) ^ (r + 1))
    let hQ := (Trace.trace_openCube_domain z ((3 : ℝ) ^ r)).isOpen
    ∀ (k : ℕ → PairingSkewField U) (K : PairingSkewField U), Tendsto k atTop (𝓝 K) →
      ∀ p : (n : ℕ) → LocalPairingSolution r β ν s (k n),
        ∃ (q : LocalPairingSolution r β ν s K) (σ : ℕ → ℕ), StrictMono σ ∧
          Tendsto (fun n => ((p (σ n)).1.1.restrict hQ (localPairing_inner_subset_outer r z)).gradToHilbertVectorL2)
            atTop (𝓝 ((q.1.1.restrict hQ (localPairing_inner_subset_outer r z)).gradToHilbertVectorL2)) := by
  classical
  intro U hQ k K hk p
  let R : ℝ := (3 : ℝ) ^ (r + 1)
  have hU := Trace.trace_openCube_domain z R
  let : IsFiniteMeasure (volume.restrict U) := hU.isFiniteMeasure_restrict_volume
  let : CompactSpace (closure U) := isCompact_iff_compactSpace.mp
    (by rw [Classical.closure_openCube_eq_supClosedBall z (by positivity)]; exact isCompact_closedBall _ _)
  let u := fun n => (p n).1.1.addConst (-(p n).1.1.toFun z)
  let F := fun n x => (p n).1.2 x - (p n).1.2 z
  have hp (n : ℕ) : IsLocalPairingSolution r β ν s (k n) (u n) (F n) :=
    localPairingSolution_center hU.isOpen.measurableSet z (p n).2
  have hc (n : ℕ) : (u n).toFun z = 0 ∧ F n z = 0 := by
    simp only [u, F, H1Function.addConst_apply, add_neg_cancel, sub_self, and_self]
  let f (n : ℕ) : C(closure U, ℝ) :=
    ⟨(u n).toFun ∘ Subtype.val, continuousOn_iff_continuous_domRestrict.1 (hp n).1⟩
  let g (n : ℕ) : C(closure U, Vec d) :=
    ⟨F n ∘ Subtype.val, continuousOn_iff_continuous_domRestrict.1 (hp n).2.1⟩
  obtain ⟨f₀, g₀, σ, hσ, hf, hg⟩ := exists_centeredPairing_uniform_subsequence r z
    (by linarith : β < 1) hs k u F hp hc f g (fun _ _ => ⟨rfl, rfl⟩)
  obtain ⟨B, δ, hB, hδ₀, hδ, hkB, _, haB, hAB, hd⟩ := exists_pairing_coefficient_bounds ν k K hk
  let b := ‖HilbertVec.applyMat (ν • (1 : Mat d))‖ + B
  have hb : 0 ≤ b := add_nonneg (norm_nonneg _) hB
  obtain ⟨C, _, hE⟩ := exists_localPairing_gradient_bound r hβ₀ hβ hν hs
  let M := C * (1 + B)
  have hM (n : ℕ) : ‖(u n).gradToHilbertVectorL2‖ ≤ M := hE z (k n) B hB (hkB n) (hp n)
  have hUf : ∀ n, (u n).toFun =ᵐ[volume.restrict U] pairingClosedMapExtension (f n) := by
    intro n
    filter_upwards [ae_restrict_mem hU.isOpen.measurableSet] with x hx
    rw [pairingClosedMapExtension, dite_eq_left (subset_closure hx)]
    rfl
  obtain ⟨v, τ, hτ, hv, hw⟩ := exists_pairing_h1_weakSubsequence hU.isOpen.measurableSet
    (u ∘ σ) (f ∘ σ) f₀ hf (fun n => hUf (σ n)) M (fun n => hM (σ n))
  let ρ := σ ∘ τ
  have hρ := hσ.comp hτ
  have hfρ : Tendsto (f ∘ ρ) atTop (𝓝 f₀) := hf.comp hτ.tendsto_atTop
  have hgρ : Tendsto (g ∘ ρ) atTop (𝓝 g₀) := hg.comp hτ.tendsto_atTop
  let G := pairingClosedMapExtension g₀
  have hFn (n : ℕ) : MemVectorL2 U (F n) :=
    pairing_memVectorL2_of_continuousMap hU.isOpen.measurableSet _ (g n) (fun _ => rfl)
  have hG : MemVectorL2 U G := memLp_pairingClosedMapExtension hU.isOpen.measurableSet g₀
  have heG (x : closure U) : g₀ x = G x.1 := by
    rw [show G = pairingClosedMapExtension g₀ from rfl, pairingClosedMapExtension, dite_eq_left x.2]
  have hload := pairing_load_tendsto hU.isOpen.measurableSet (g ∘ ρ) g₀ hgρ (F ∘ ρ) G
    (fun n => hFn (ρ n)) hG (fun _ _ => rfl) heG
  let a := fun n x => ν • (1 : Mat d) + pairingSkewExtension (k (ρ n)) x
  let A := fun x => ν • (1 : Mat d) + pairingSkewExtension K x
  have ha (n : ℕ) : AEStronglyMeasurable (a n) (volume.restrict U) :=
    pairing_coeff_aeStronglyMeasurable hU.isOpen.measurableSet ν (k (ρ n))
  have hA : AEStronglyMeasurable A (volume.restrict U) :=
    pairing_coeff_aeStronglyMeasurable hU.isOpen.measurableSet ν K
  have haA (n : ℕ) : ∀ᵐ x ∂volume.restrict U, ‖HilbertVec.applyMat (a n x - A x)‖ ≤ δ (ρ n) :=
    Eventually.of_forall (hd (ρ n))
  have hAT (w : H10Function U) : MemVectorL2 U (fun x => matVecMul (matTranspose (A x))
      (w.toH1Function.grad x)) := by
    have hT := pairing_coeff_aeStronglyMeasurable hU.isOpen.measurableSet ν (pairingAdjoint K)
    obtain ⟨B', _, _, _, _, _, _, _, hbb, _⟩ := exists_pairing_coefficient_bounds ν
      (fun _ => pairingAdjoint K) (pairingAdjoint K) tendsto_const_nhds
    have hTb : ∀ᵐ x ∂volume.restrict U,
        ‖HilbertVec.applyMat (ν • (1 : Mat d) + pairingSkewExtension (pairingAdjoint K) x)‖ ≤
          ‖HilbertVec.applyMat (ν • (1 : Mat d))‖ + B' := Eventually.of_forall hbb
    have h := memVectorL2_pairing_flux hT hTb w.toH1Function.grad_memVectorL2
    simpa only [A, pairing_viscous_transpose] using h
  have hweak : IsDivFormWeakSolutionOn A U v G :=
    isDivFormWeakSolutionOn_pairing_weakLimit (fun n => hFn (ρ n)) hG hload ha hA
      (Eventually.of_forall hAB) hAT (δ ∘ ρ) (hδ.comp hρ.tendsto_atTop)
      (fun n => hδ₀ (ρ n)) haA M (fun n => hM (ρ n)) hw (fun n => (hp (ρ n)).2.2.2)
  have hnorm := pairing_limit_norm (f ∘ ρ) (g ∘ ρ) f₀ g₀ hfρ hgρ (u ∘ ρ) (F ∘ ρ)
    (fun _ _ => ⟨rfl, rfl⟩) (fun n => (hp (ρ n)).2.2.1)
  have hsol : IsLocalPairingSolution r β ν s K v G :=
    ⟨hv.symm ▸ continuousOn_pairingClosedMapExtension f₀,
      continuousOn_pairingClosedMapExtension g₀, hv.symm ▸ hnorm, hweak⟩
  let Aq : C(closure U, ℝ) →L[ℝ] ScalarL2 U := pairingClosedMapToL2 hU.isOpen.measurableSet
  have hval : Tendsto (fun n => (u (ρ n)).toScalarL2) atTop (𝓝 v.toScalarL2) := by
    have h := (Aq.continuous.tendsto f₀).comp hfρ
    rw [pairing_toScalarL2_eq hU.isOpen.measurableSet v f₀ (fun x => by
      rw [hv, pairingClosedMapExtension, dite_eq_left x.2])]
    exact h.congr fun n => (pairing_toScalarL2_eq hU.isOpen.measurableSet (u (ρ n)) (f (ρ n))
      (fun _ => rfl)).symm
  have ht := tendsto_pairing_inner_gradient r z hν hb
    (fun n => pairingSkewExtension (k (ρ n))) (pairingSkewExtension K) (u ∘ ρ) v (F ∘ ρ) G
    (fun n => hFn (ρ n)) hG (δ ∘ ρ) (hδ.comp hρ.tendsto_atTop)
    (fun n => Eventually.of_forall (pairingSkewExtension_skew (k (ρ n)))) ha hA
    (fun n => Eventually.of_forall (haB (ρ n))) (Eventually.of_forall hAB)
    (fun n => by simpa only [a, A, add_sub_add_left_eq_sub, Function.comp_def] using haA n)
    (fun n => (hp (ρ n)).2.2.2) hweak hval hload
  refine ⟨⟨⟨v, G⟩, hsol⟩, ρ, hρ, ht.congr (fun n => ?_)⟩
  apply Lp.ext
  filter_upwards [((u (ρ n)).restrict hQ (localPairing_inner_subset_outer r z)).coeFn_gradToHilbertVectorL2,
    ((p (ρ n)).1.1.restrict hQ (localPairing_inner_subset_outer r z)).coeFn_gradToHilbertVectorL2]
    with x hx hy
  change ((u (ρ n)).restrict hQ (localPairing_inner_subset_outer r z)).gradToHilbertVectorL2 x =
    ((p (ρ n)).1.1.restrict hQ (localPairing_inner_subset_outer r z)).gradToHilbertVectorL2 x
  rw [hx, hy]
  change HilbertVec.ofVec ((u (ρ n)).grad x) = HilbertVec.ofVec ((p (ρ n)).1.1.grad x)
  dsimp only [u]
  rw [H1Function.grad_addConst]

end SpontaneousStochasticity.Pairing
