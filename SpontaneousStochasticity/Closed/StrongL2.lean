module

public import SpontaneousStochasticity.Interfaces.Closed
import SpontaneousStochasticity.Resolvent.Killed.Operator
import SpontaneousStochasticity.Resolvent.Killed.Stream
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Strong convergence of killed resolvents

Uniform convergence for continuous Dirichlet loads determines the strong limit
on all signed square-integrable loads by the uniform resolvent bound.
-/

public section

namespace SpontaneousStochasticity.Closed

open DivergenceFormProcess.Form Homogenization MeasureTheory Resolvent Filter Set
open ZeroTraceSobolev Interfaces.Closed
open scoped ENNReal Topology RealInnerProductSpace Matrix.Norms.Elementwise

private theorem closed_viscosity_neBot :
    (comap (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) (𝓝[>] (0 : ℝ))).NeBot := by
  apply comap_neBot
  intro t ht
  have he : t ∩ Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ) := inter_mem ht self_mem_nhdsWithin
  obtain ⟨x, hxt, hx⟩ := Filter.nonempty_of_mem he
  exact ⟨⟨x, hx⟩, hxt⟩

private theorem closed_dense_zeroBoundary {d : ℕ} (z : Vec d) (r : ℝ)
    [CompactSpace (closure (openCube z r))] :
    Dense {f : ScalarL2 (openCube z r) | ∃ v : C(closure (openCube z r), ℝ),
      (∀ x : closure (openCube z r), (x : Vec d) ∉ openCube z r → v x = 0) ∧
      MemLp f ∞ (volume.restrict (openCube z r)) ∧
      f =ᵐ[volume.restrict (openCube z r)] Pairing.pairingClosedMapExtension v} := by
  classical
  let Q := openCube z r
  let μ : Measure (Vec d) := volume.restrict Q
  have hQ : IsOpen Q := (killed_openCube_domain z r).isOpen
  let : IsFiniteMeasure μ := (killed_openCube_domain z r).isFiniteMeasure_restrict_volume
  let : LocallyCompactSpace Q := hQ.locallyCompactSpace
  let ν : Measure Q := volume.comap Subtype.val
  have hmap : ν.map Subtype.val = μ := map_comap_subtype_coe hQ.measurableSet volume
  have hemb := MeasurableEmbedding.subtype_coe hQ.measurableSet
  let : ν.Regular := Measure.Regular.comap' volume hQ.isOpenEmbedding_subtypeVal
  rw [Metric.dense_iff]
  intro f ε hε
  have hf : MemLp (fun x : Q => f x) 2 ν :=
    hemb.memLp_map_measure_iff.mp (hmap.symm ▸ Lp.memLp f)
  obtain ⟨g, hgK, hdist, hgc, _⟩ := hf.exists_hasCompactSupport_eLpNorm_sub_le
    (by norm_num) (ε := ENNReal.ofReal (ε / 2)) (by positivity)
  let G : Vec d → ℝ := Subtype.val.extend g 0
  have hG : Continuous G := hgK.continuous_extend_zero hQ hgc
  let v : C(closure Q, ℝ) := ⟨G ∘ Subtype.val, hG.comp continuous_subtype_val⟩
  have hv (x : closure Q) (hx : (x : Vec d) ∉ Q) : v x = 0 := by
    apply Function.extend_apply'
    rintro ⟨y, hy⟩
    exact hx (hy ▸ y.property)
  have hvμ : Pairing.pairingClosedMapExtension v =ᵐ[μ] G := by
    filter_upwards [ae_restrict_mem hQ.measurableSet] with x hx
    rw [Pairing.pairingClosedMapExtension, dite_eq_left (subset_closure hx)]
    rfl
  have hm : MemLp G 2 μ := (Pairing.memLp_pairingClosedMapExtension hQ.measurableSet v).ae_eq hvμ
  let f' := hm.toLp G
  have hcoe : f' =ᵐ[μ] G := hm.coeFn_toLp
  have hb : MemLp G ∞ μ := MemLp.of_bound hG.aestronglyMeasurable ‖v‖ (by
    filter_upwards [ae_restrict_mem hQ.measurableSet] with x hx
    exact v.norm_coe_le_norm ⟨x, subset_closure hx⟩)
  refine ⟨f', ?_, ⟨v, hv, hb.ae_eq hcoe.symm, hcoe.trans hvμ.symm⟩⟩
  rw [Metric.mem_ball, dist_comm]
  have hnorm : eLpNorm (fun x => f x - G x) 2 μ ≤ ENNReal.ofReal (ε / 2) := by
    rw [← hmap, hemb.eLpNorm_map_measure]
    convert hdist using 1
    congr 1
    funext x
    change f x - G x = f x - g x
    rw [show G x = g x from Subtype.val_injective.extend_apply g 0 x]
  rw [dist_eq_norm, Lp.norm_def]
  have hae : ((f - f' : ScalarL2 Q) : Vec d → ℝ) =ᵐ[μ] fun x => f x - G x := by
    filter_upwards [Lp.coeFn_sub f f', hcoe] with x hx hx'
    simpa only [Pi.sub_apply, hx'] using hx
  rw [eLpNorm_congr_ae hae]
  have hn := ENNReal.toReal_mono ENNReal.ofReal_ne_top hnorm
  rw [ENNReal.toReal_ofReal (by positivity)] at hn
  exact hn.trans_lt (half_lt_self hε)

private theorem closed_existsStrongLimit
    {ι X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {l : Filter ι} [l.NeBot] (T : ι → X →L[ℝ] X) (C : ℝ) (hC : 0 ≤ C)
    (hT : ∀ i, ‖T i‖ ≤ C) {s : Set X} (hs : Dense s)
    (hconv : ∀ x ∈ s, ∃ y, Tendsto (fun i => T i x) l (𝓝 y)) :
    ∃ R : X →L[ℝ] X, ‖R‖ ≤ C ∧ ∀ x, Tendsto (fun i => T i x) l (𝓝 (R x)) := by
  have hclose (i : ι) (x y : X) : dist (T i x) (T i y) ≤ C * dist x y := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact (T i).le_of_opNorm_le (hT i) _
  have hex (x : X) : ∃ y, Tendsto (fun i => T i x) l (𝓝 y) := by
    apply cauchy_map_iff_exists_tendsto.mp
    refine Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε => ?_⟩
    obtain ⟨a, hxa, ha⟩ := Metric.dense_iff.mp hs x (ε / (4 * (C + 1))) (by positivity)
    rw [Metric.mem_ball'] at hxa
    have hCa : C * dist x a < ε / 4 := by
      calc
        C * dist x a ≤ (C + 1) * dist x a :=
          mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
        _ < (C + 1) * (ε / (4 * (C + 1))) :=
          mul_lt_mul_of_pos_left hxa (by positivity)
        _ = ε / 4 := by field_simp
    obtain ⟨y, hy⟩ := hconv a ha
    have hh := Metric.tendsto_nhds.mp hy (ε / 4) (by positivity)
    refine ⟨(fun i => T i x) '' {i | dist (T i a) y < ε / 4}, ?_, ?_⟩
    · exact image_mem_map hh
    · rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
      change dist (T i a) y < ε / 4 at hi
      change dist (T j a) y < ε / 4 at hj
      have h₁ := dist_triangle (T i x) (T i a) (T j x)
      have h₂ := dist_triangle (T i a) y (T j x)
      have h₃ := dist_triangle (T j x) (T j a) y
      rw [dist_comm y (T j x)] at h₂
      linarith only [h₁, h₂, h₃, hi, hj, (hclose i x a).trans_lt hCa,
        (hclose j x a).trans_lt hCa]
  let L : X →ₗ[ℝ] X :=
    { toFun := fun x => limUnder l (fun i => T i x)
      map_add' := fun x y => tendsto_nhds_unique (tendsto_nhds_limUnder (hex (x + y)))
        (by simpa only [map_add] using
          (tendsto_nhds_limUnder (hex x)).add (tendsto_nhds_limUnder (hex y)))
      map_smul' := fun c x => tendsto_nhds_unique (tendsto_nhds_limUnder (hex (c • x)))
        (by simpa only [map_smul, RingHom.id_apply] using
          tendsto_const_nhds.smul (tendsto_nhds_limUnder (hex x))) }
  have hL (x : X) : ‖L x‖ ≤ C * ‖x‖ :=
    le_of_tendsto (tendsto_nhds_limUnder (hex x)).norm
      (Eventually.of_forall fun i => (T i).le_of_opNorm_le (hT i) x)
  exact ⟨L.mkContinuous C hL, L.mkContinuous_norm_le hC hL,
    fun x => tendsto_nhds_limUnder (hex x)⟩

private theorem closed_killed_apply {d : ℕ} [NeZero d] {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (z : Vec d) (r : ℝ) (nu lam : Set.Ioi (0 : ℝ)) {upper : ℝ}
    (hEll : IsEllipticFieldOn (nu : ℝ) upper (openCube z r)
      (fun x => (nu : ℝ) • (1 : Mat d) + anchoredStream hg j x))
    (f : ScalarL2 (openCube z r)) :
    killedResolventL2 (killed_openCube_domain z r) nu.property lam.property.le hEll f =
      toL2 (killedResolvent hg j z r nu.property lam.property.le f) := by
  change toL2 (killedResolventLinear (killed_openCube_domain z r) nu.property
     lam.property.le hEll f) = _
  congr 1
  apply (killedResolvent_weak_iff hg j z r nu.property lam.property.le f _).1
  exact (killedResolventLinear_weak_iff (killed_openCube_domain z r) nu.property
    lam.property.le hEll f _).2 rfl

private theorem closed_existsUnique_viscousOperator {d : ℕ} [NeZero d] {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (z : Vec d) (r : ℝ) (nu lam : Set.Ioi (0 : ℝ)) :
    ∃! T : ScalarL2 (openCube z r) →L[ℝ] ScalarL2 (openCube z r),
      ‖T‖ ≤ (lam : ℝ)⁻¹ ∧ ∀ f,
        T f = toL2 (killedResolvent hg j z r nu.property lam.property.le f) := by
  let hQ := killed_openCube_domain z r
  have hk := killed_anchoredStream_skew hg j
  obtain ⟨_, hEll⟩ := killed_exists_viscous_ellipticity hQ nu.property hk
    (killed_anchoredStream_continuous hg j).continuousOn
  refine ⟨killedResolventL2 hQ nu.property lam.property.le hEll, ⟨?_, ?_⟩, ?_⟩
  · exact killedResolventL2_opNorm hQ nu.property lam.property
      (Eventually.of_forall hk) hEll
  · exact closed_killed_apply hg j z r nu lam hEll
  · intro S hS
    ext f : 1
    exact (hS.2 f).trans (closed_killed_apply hg j z r nu lam hEll f).symm

private theorem closed_killedRep_L2 {d : ℕ} [NeZero d] {gamma : ℝ}
    (hd : 2 ≤ d) (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (z : Vec d) {r : ℝ} (hr : 0 < r) (nu lam : Set.Ioi (0 : ℝ))
    (f : KilledBoundedLoad (openCube z r)) :
    let Q := openCube z r
    let hQ := killed_openCube_domain z r
    let : IsFiniteMeasure (volume.restrict Q) := hQ.isFiniteMeasure_restrict_volume
    let : CompactSpace (closure Q) :=
      isCompact_iff_compactSpace.mp hQ.isBoundedDomain.isBounded.isCompact_closure
    Pairing.pairingClosedMapToL2 hQ.isOpen.measurableSet
        (killedIteratedResolventRep hd hg j z hr nu lam f []) =
      toL2 (killedResolvent hg j z r nu.property lam.property.le f.1) := by
  intro Q hQ
  let : IsFiniteMeasure (volume.restrict Q) := hQ.isFiniteMeasure_restrict_volume
  let : CompactSpace (closure Q) :=
    isCompact_iff_compactSpace.mp hQ.isBoundedDomain.isBounded.isCompact_closure
  have hrep := (killedIteratedResolventRep_spec hd hg j z hr nu lam f []).2
  apply Lp.ext
  filter_upwards [Pairing.coeFn_pairingClosedMapToL2 hQ.isOpen.measurableSet
      (killedIteratedResolventRep hd hg j z hr nu lam f []),
    hrep, ae_restrict_mem hQ.isOpen.measurableSet] with x hx hrep' hxQ
  rw [hx, Pairing.pairingClosedMapExtension, dite_eq_left (subset_closure hxQ)]
  exact (hrep' (subset_closure hxQ)).symm

/-- Uniform convergence for zero-boundary loads extends to strong L² convergence. -/
theorem closedCubeStrongL2Stmt_cond : closedCubeStrongL2Stmt := by
  intro d hd gamma hg j adjoint M lam j' z r Q hconv
  let : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
  let hQ := killed_openCube_domain z r
  let : IsFiniteMeasure (volume.restrict Q) := hQ.isFiniteMeasure_restrict_volume
  let : CompactSpace (closure Q) :=
    isCompact_iff_compactSpace.mp hQ.isBoundedDomain.isBounded.isCompact_closure
  let := closed_viscosity_neBot
  let T (nu : Set.Ioi (0 : ℝ)) :=
    Classical.choose (closed_existsUnique_viscousOperator hg j' z r nu lam)
  let B : C(closure Q, ℝ) →L[ℝ] ScalarL2 Q :=
    Pairing.pairingClosedMapToL2 hQ.isOpen.measurableSet
  have hT (nu) (f : ScalarL2 Q) :
      T nu f = toL2 (killedResolvent hg j' z r nu.property lam.property.le f) :=
    (Classical.choose_spec (closed_existsUnique_viscousOperator hg j' z r nu lam)).1.2 f
  have hnorm (nu) : ‖T nu‖ ≤ (lam : ℝ)⁻¹ :=
    (Classical.choose_spec (closed_existsUnique_viscousOperator hg j' z r nu lam)).1.1
  have hrep (f : KilledBoundedLoad Q) (u) (hu :
      isClosedCubeIterateLimit hd hg j adjoint z (pow_pos zero_lt_three (M : ℕ)) lam f [] u) :
      Tendsto (fun nu => T nu f.1) (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 (B u)) := by
    have ht := (B.continuous.tendsto u).comp hu.1
    refine ht.congr (fun nu => ?_)
    exact (closed_killedRep_L2 hd hg j' z _ nu lam f).trans (hT nu f.1).symm
  obtain ⟨R, hR, hlim⟩ := closed_existsStrongLimit T (lam : ℝ)⁻¹
    (inv_nonneg.mpr lam.property.le) hnorm (closed_dense_zeroBoundary z r) (by
      rintro f ⟨v, hv, hbf, hf⟩
      obtain ⟨u, hu⟩ := hconv ⟨f, hbf⟩ v hv hf
      exact ⟨B u, hrep ⟨f, hbf⟩ u hu⟩)
  refine ⟨R, ⟨hR, fun f => (hlim f).congr (fun nu => hT nu f), ?_⟩, ?_⟩
  · intro f _ u _ _ hu
    have he := tendsto_nhds_unique (hlim f.1) (hrep f u hu)
    rw [he]
    exact Pairing.coeFn_pairingClosedMapToL2 hQ.isOpen.measurableSet u
  · intro S hS
    ext f : 1
    exact tendsto_nhds_unique ((hS.2.1 f).congr (fun nu => (hT nu f).symm)) (hlim f)

private theorem closed_viscous_adjoint_pairing {d : ℕ} [NeZero d] {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (z : Vec d) (r : ℝ) (nu lam : Set.Ioi (0 : ℝ)) (f g : ScalarL2 (openCube z r)) :
    inner ℝ g (toL2 (killedResolvent hg j z r nu.property lam.property.le f)) =
      inner ℝ (toL2 (killedResolvent hg (killedNegateSample j)
        z r nu.property lam.property.le g)) f := by
  let hQ := killed_openCube_domain z r
  let k := anchoredStream hg j
  have hk := killed_anchoredStream_skew hg j
  have hneg : anchoredStream hg (killedNegateSample j) = -k :=
    funext (killed_anchoredStream_negate hg j)
  obtain ⟨_, hEll⟩ := killed_exists_viscous_ellipticity hQ nu.property hk
    (killed_anchoredStream_continuous hg j).continuousOn
  obtain ⟨upperNeg, hEllNeg⟩ := killed_exists_viscous_ellipticity hQ nu.property
    (killed_anchoredStream_skew hg (killedNegateSample j))
    (killed_anchoredStream_continuous hg (killedNegateSample j)).continuousOn
  have hEllT : IsEllipticFieldOn (nu : ℝ) upperNeg (openCube z r)
      (fun x => (nu : ℝ) • (1 : Mat d) - k x) := by
    simpa only [hneg, Pi.neg_apply, sub_eq_add_neg] using hEllNeg
  have ha := ContinuousLinearMap.adjoint_inner_left
    (killedResolventL2 hQ nu.property lam.property.le hEll) f g
  rw [killedResolventL2_adjoint hQ nu.property lam.property.le
    (Eventually.of_forall hk) hEll hEllT] at ha
  have hT : killedResolventL2 hQ nu.property lam.property.le hEllT g =
      killedResolventL2 hQ nu.property lam.property.le hEllNeg g := by
    clear ha
    revert hEllT
    have he : (fun x => (nu : ℝ) • (1 : Mat d) - k x) =
        (fun x => (nu : ℝ) • (1 : Mat d) + anchoredStream hg (killedNegateSample j) x) := by
      simp only [hneg, Pi.neg_apply, sub_eq_add_neg]
    rw [he]
    intro _
    rfl
  rw [hT, closed_killed_apply hg j z r nu lam hEll,
    closed_killed_apply hg (killedNegateSample j) z r nu lam hEllNeg] at ha
  exact ha.symm

/-- On the common closed-cube event the two strong limits are adjoints. -/
theorem closedCubeStrongOperatorStmt_cond : closedCubeStrongOperatorStmt := by
  intro d hd gamma cstar hg P _ E hE j hj M lam z r Q
  let : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
  let := closed_viscosity_neBot
  have hconv (adjoint : Bool) (f : KilledBoundedLoad Q) (v : C(closure Q, ℝ))
      (_ : ∀ x : closure Q, (x : Vec d) ∉ Q → v x = 0)
      (hf : f.1 =ᵐ[volume.restrict Q] Pairing.pairingClosedMapExtension v) :
      ∃ u, isClosedCubeIterateLimit hd hg j adjoint z (pow_pos zero_lt_three (M : ℕ))
        lam f [] u := by
    have he := hE.2.2.2 j hj ((M : ℕ) : ℤ) (fun _ => 0) 0
    have hz : (fun _ : Fin d => (3 : ℝ) ^ (((M : ℕ) : ℤ) - 2) * ((0 : ℤ) : ℝ)) = z := by
      funext i
      simp only [Int.cast_zero, mul_zero]
      rfl
    dsimp only at he
    rw [hz] at he
    simp only [zpow_natCast] at he
    obtain ⟨u, hu⟩ := (he lam Fin.elim0 f Fin.elim0 ⟨v, hf⟩ (fun i => nomatch i) adjoint).exists
    refine ⟨u, ?_⟩
    rw [List.ofFn_zero] at hu
    exact hu
  obtain ⟨R, ⟨hR, hRlim, _⟩, _⟩ :=
    closedCubeStrongL2Stmt_cond d hd gamma hg j false M lam (hconv false)
  obtain ⟨S, ⟨hS, hSlim, _⟩, _⟩ :=
    closedCubeStrongL2Stmt_cond d hd gamma hg j true M lam (hconv true)
  change isStrongKilledResolventLimit hg j z r lam R at hRlim
  change isStrongKilledResolventLimit hg (killedNegateSample j) z r lam S at hSlim
  refine ⟨R, S, hRlim, hSlim, hR, hS, ?_⟩
  ext g : 1
  apply ext_inner_right ℝ
  intro f
  rw [ContinuousLinearMap.adjoint_inner_left]
  exact tendsto_nhds_unique
    ((tendsto_const_nhds.inner (hRlim f)).congr (fun nu =>
      closed_viscous_adjoint_pairing hg j z r nu lam f g))
    ((hSlim g).inner tendsto_const_nhds)

end SpontaneousStochasticity.Closed
