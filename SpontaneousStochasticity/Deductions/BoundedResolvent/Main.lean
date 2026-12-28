module

public import SpontaneousStochasticity.Deductions.InterfacesRemarks
public import SpontaneousStochasticity.Interfaces.Energyform
public import SpontaneousStochasticity.CutoffRegularity.Regularity
public import SpontaneousStochasticity.ABKHomogenization.Size
import SpontaneousStochasticity.Deductions.BoundedResolvent.Graph
import SpontaneousStochasticity.Deductions.BoundedResolvent.Event
import SpontaneousStochasticity.Deductions.BoundedResolvent.Limit
import SpontaneousStochasticity.Deductions.Graph.Events

/-! # Local Hölder regularity of resolvents with bounded sources -/

public section

namespace SpontaneousStochasticity.Deductions.BoundedResolvent

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Filter Set TopologicalSpace
open MarkovProcess.Semigroup CurrentResults Yaglom Cellprob
open Interfaces.Domain Interfaces.Energyform Interfaces.Invariance Interfaces.Killedgraph
open scoped ENNReal NNReal Topology

/-- The resolvents of bounded square-integrable loads have locally Hölder
representatives at the cutoff exponent in the remarks following Theorem 1.8.
The signed full event works for every positive discount and generator domain. -/
theorem boundedResolvent (hLocal : localDissipationStmt) (hKilled : killedSemigroupStmt)
    (hI : dissInvarianceIiStmt) (hR : dissResolventStmt)
    (hReg : type_of% (@CutoffRegularity.cutoff_regularity))
    (hSize : type_of% (@ABKHomogenization.effectiveDiffusivity_size)) : boundedResolventStmt := by
  intro d _ hd c hc C
  obtain ⟨hC, gE, hcap, hE⟩ := interior_event hReg d c hc
  obtain ⟨gD, hD⟩ := hLocal d hd c hc
  obtain ⟨gK, hK⟩ := hKilled d hd c hc
  obtain ⟨gS, hgS, hgS₁, hS⟩ := hSize d c hc
  let g : Ioc (0 : ℝ) (1 / 32) :=
    ⟨min gE.1 (min gD.1 (min gK.1 gS)), lt_min gE.2.1 (lt_min gD.2.1 (lt_min gK.2.1 hgS)),
      (min_le_left ..).trans gE.2.2⟩
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  refine ⟨g, (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (min_le_left ..)) hCpos.le).trans hcap, ?_⟩
  intro γ hγ P hP hg A hA L hL
  have hleE : γ ≤ gE.1 := hγ.2.trans (min_le_left ..)
  have hleD : γ ≤ gD.1 := hγ.2.trans ((min_le_right ..).trans (min_le_left ..))
  have hleK : γ ≤ gK.1 := hγ.2.trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..)))
  have hleS : γ ≤ gS := hγ.2.trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..)))
  obtain ⟨E, hEm, hEp, X, hE'⟩ := hE γ ⟨hγ.1, hleE⟩ P hP
  obtain ⟨BD, hBDA, hBDs, hBDm, hBDp, hBD⟩ := hD γ ⟨hγ.1, hleD⟩ P hP A hA L hL
  obtain ⟨BK, hBKA, hBKs, hBKm, hBKp, hBK⟩ := hK γ ⟨hγ.1, hleK⟩ P hP A hA L hL
  obtain ⟨hTs, hTm, hTp⟩ := Graph.signed_intersection hP hBDs hBDm hBDp hBKm hBKp
  let T := BD ∩ (BK ∩ ShellField.negateSequence ⁻¹' BK)
  obtain ⟨hBs, hBm, hBp⟩ := Graph.signed_intersection hP hTs hTm hTp hEm hEp
  refine ⟨T ∩ (E ∩ ShellField.negateSequence ⁻¹' E), fun j hj => hBDA hj.1.1, hBs, hBm, hBp, ?_⟩
  intro j hj G hG lam hlam f hf u hu
  let k : OmegaReg d γ := ⟨j.1, hA j.2⟩
  let α := 1 - C * Real.sqrt γ
  have hα : 0 < α := by
    have hb := (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hleE) hCpos.le).trans hcap
    dsimp [α]; linarith only [hb]
  have hα₁ : α ≤ 1 := by
    dsimp [α]; linarith only [mul_nonneg hCpos.le (Real.sqrt_nonneg γ)]
  let D := lpNorm (⇑f) ∞ (volume.restrict (G : Set (Vec d)))
  have hD₀ : 0 ≤ D := lpNorm_nonneg
  have hf₀ : ∀ᵐ x ∂volume.restrict (G : Set (Vec d)), |f x| ≤ D := by
    simpa only [Real.norm_eq_abs] using ae_le_lpNorm_exponent_top hf
  have hu₀ : ∀ᵐ x ∂volume.restrict (G : Set (Vec d)), |u x| ≤ lam⁻¹ * D := by
    rcases hG with rfl | ⟨M, rfl⟩
    · obtain ⟨S, hS', _⟩ := (hI.2 d hd γ hg).2 P A hA L hL j
      have he := (Killedgraph.killedgraph_resolvent_iff S (fun f' => (hS' f').1) ⟨lam, hlam⟩ f u).mp hu
      rw [he]
      exact whole_resolvent_bound S hS' ⟨lam, hlam⟩ f D hD₀ hf₀
    · obtain ⟨R, hR', _, hRf, _⟩ := (hBK j hj.1.2.1 M).2.2.1 ⟨lam, hlam⟩
      rw [(hRf f u).mp hu]
      exact cube_graph_bound hg k M ⟨lam, hlam⟩ R hR' f D hD₀ hf₀
  let F := f + (1 - lam) • u
  let D' := D + |1 - lam| * (lam⁻¹ * D)
  have hD' : 0 ≤ D' := by dsimp [D']; positivity
  have hsource : u - (lam • u - f) = F := by
    dsimp [F]; rw [sub_smul, one_smul]; abel
  have hF : ∀ᵐ x ∂volume.restrict (G : Set (Vec d)), |F x| ≤ D' := by
    filter_upwards [hf₀, hu₀, Lp.coeFn_add f ((1 - lam) • u), Lp.coeFn_smul (1 - lam) u] with x hx hy ha hs
    change |(f + (1 - lam) • u) x| ≤ D'
    rw [ha, Pi.add_apply, hs, Pi.smul_apply, smul_eq_mul]
    exact (abs_add_le _ _).trans (by rw [abs_mul]; exact add_le_add hx (mul_le_mul_of_nonneg_left hy (abs_nonneg _)))
  obtain ⟨w, hlim, hw⟩ := ((hBD j hj.1.1).1.1 G hG u (lam • u - f) hu).1
  simp only [hsource] at hw
  have hwb (ν : PosReal) : ∀ᵐ x ∂volume.restrict (G : Set (Vec d)), |(w ν).toFun x| ≤ D' := by
    rcases hG with rfl | ⟨M, rfl⟩
    · exact whole_unit_bound hI hR hd hg k ν F (w ν) (hw ν).1 D' hD' hF
    · exact cube_unit_bound hg k M ν F (w ν) (hw ν).2.2.2 D' hD' hF
  obtain ⟨hDepth, hEst⟩ := hE' k hj.2.1
  have hlow (m : ℤ) : ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ i,
      s₀ ≤ (effectiveDiffusivity P hP m (cellDyadicViscosity i)).1 := by
    refine ⟨(1 / 2 : ℝ) * Real.sqrt (c / γ) * (3 : ℝ) ^ (γ * (m : ℝ)),
      mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr (div_pos hc hγ.1))) (by positivity), ?_⟩
    intro i
    exact (hS γ hγ.1 hleS P hP m (cellDyadicViscosity i)).2.2.1
  exact bounded_unit_holder hd hg k C α hCpos.le hα hα₁ (fun q m i => X q m i k.1)
    (fun m i => (effectiveDiffusivity P hP m (cellDyadicViscosity i)).1) hDepth hEst hlow
    G u F D' hD' hF w (fun ν => (hw ν).1) hwb hlim

end SpontaneousStochasticity.Deductions.BoundedResolvent
