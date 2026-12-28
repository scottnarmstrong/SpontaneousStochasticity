module

public import SpontaneousStochasticity.Interfaces.Scalar
public import SpontaneousStochasticity.Rigidity.Order
public import SpontaneousStochasticity.Statements.Defs.DirichletTrial
import SpontaneousStochasticity.DissipationTheorem.ViscousEnergy
public import SpontaneousStochasticity.Interfaces.Invariance
public import SpontaneousStochasticity.Statements.Defs.ShellLaw
import SpontaneousStochasticity.DissipationTheorem.CubeCurrent
import SpontaneousStochasticity.DissipationTheorem.LocalConstants
import SpontaneousStochasticity.DissipationTheorem.TimeGradient
import SpontaneousStochasticity.DissipationTheorem.TimeLimit
import SpontaneousStochasticity.Model.OmegaReg.Properties
import SpontaneousStochasticity.Scalar.Variance

/-! # Rigidity gives strict loss for every nonzero scalar datum -/

public section

namespace SpontaneousStochasticity.Deductions.Spreading

open Algsuperdiff.Frozen.Assumptions Filter Homogenization MarkovProcess MarkovProcess.Semigroup
  MeasureTheory Set
open Rigidity DissipationTheorem
open scoped ENNReal NNReal Topology

/-- The assertion of Corollary 2.14 for the physical currents of both signs. -/
@[expose] def rigidityInput : Prop :=
  ∀ (d : ℕ) [NeZero d] (_hd : 2 ≤ d) (cstar : ℝ) (_hcstar : 0 < cstar),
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
                  u =ᵐ[mu] 0)

private theorem dissipation_restrict_eLpNorm_sub_le {d : ℕ} (Q : Set (Vec d))
    (u v : Lp ℝ 2 (volume.restrict (univ : Set (Vec d)))) :
    eLpNorm (fun x => u x - v x) 2 (volume.restrict Q) ≤ ENNReal.ofReal ‖u - v‖ := by
  let μ : Measure (Vec d) := volume.restrict univ
  have hμ : volume.restrict Q ≤ μ := Measure.restrict_mono (subset_univ _) le_rfl
  calc
    _ ≤ eLpNorm (fun x => u x - v x) 2 μ := eLpNorm_mono_measure _ hμ
    _ = ‖u - v‖ₑ := (eLpNorm_congr_ae (Lp.coeFn_sub u v)).symm.trans (Lp.enorm_def _).symm
    _ = _ := (ofReal_norm _).symm

private theorem dissipation_restrict_gradient_norm_le {d : ℕ} (Q : Set (Vec d))
    (W : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))) :
    (eLpNorm (⇑W) 2 (volume.restrict Q)).toReal ≤ ‖W‖ := by
  rw [Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top W) (eLpNorm_mono_measure _ Measure.restrict_le_self)

private theorem dissipation_gradient_bound {d : ℕ} (nu : {r : ℝ // 0 < r})
    (s T : ℝ≥0) (hs : 0 < s) (hT : 0 < T) (hsT : s ≤ T) (D : ScalarGradient d) :
    nu.1 * ‖∫ t in (0 : ℝ)..(s : ℝ), D.1 t‖ ^ 2 ≤
      ((s : ℝ) / 2) * scalarDissipation nu T D := by
  let G := D.1
  have hG := dissipation_gradient_memLp D T hT
  have hGsq : IntegrableOn (fun t => ‖G t‖ ^ 2) (Ioc (0 : ℝ) (T : ℝ)) volume :=
    hG.norm.integrable_sq
  have hInt : IntervalIntegrable (fun t => ‖G t‖ ^ 2) volume 0 (T : ℝ) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (show (0 : ℝ) ≤ (T : ℝ) from T.property)).mpr hGsq
  have hmono : (∫ t in (0 : ℝ)..(s : ℝ), ‖G t‖ ^ 2) ≤ ∫ t in (0 : ℝ)..(T : ℝ), ‖G t‖ ^ 2 :=
    intervalIntegral.integral_mono_interval le_rfl s.property (show (s : ℝ) ≤ T from hsT)
      (Eventually.of_forall fun _ => sq_nonneg _) hInt
  calc
    _ ≤ nu.1 * ((s : ℝ) * (∫ t in (0 : ℝ)..(s : ℝ), ‖G t‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left (dissipation_timeGradient_sq_le D s hs) nu.2.le
    _ ≤ nu.1 * ((s : ℝ) * (∫ t in (0 : ℝ)..(T : ℝ), ‖G t‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmono s.property) nu.2.le
    _ = _ := by
      change nu.1 * ((s : ℝ) * (∫ t in (0 : ℝ)..(T : ℝ), ‖G t‖ ^ 2)) =
        ((s : ℝ) / 2) * (2 * nu.1 * (∫ t in (0 : ℝ)..(T : ℝ), ‖G t‖ ^ 2))
      ring

/-- On one full sign-invariant event inside the supplied inviscid domain,
loss at each positive time is strictly positive for every nonzero datum.
The vanishing loss forces each time-integrated orbit to have a constant
limit on every cube, by Corollary 2.14. -/
theorem positive_loss
    (h_rigidity : rigidityInput)
    (h_scalar : Interfaces.Scalar.scalarStmt)
    (h_energy : Interfaces.Scalar.dissipationIStmt)
    (h_limit : Interfaces.Scalar.dissipationIiStmt)
    (h_semigroups : Interfaces.Invariance.ideasCurrentsSemigroupsStmt)
    (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ gamma0 : {g : ℝ // 0 < g ∧ g ≤ (1 : ℝ) / 32},
      ∀ (gamma : ℝ) (hgamma : 0 < gamma ∧ gamma ≤ gamma0.1)
        (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d gamma cstar P →
      let hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32 :=
        ⟨hgamma.1, hgamma.2.trans gamma0.2.2⟩
      let viscous := Viscous.livePathLawFor hd hg
      let H := Lp ℝ 2 (volume.restrict (univ : Set (Vec d)))
      ∀ (A : Set (ShellSequence d)) (hAr : A ⊆ OmegaReg d gamma)
        (L : A → Vec d → PathLaw d), IsInviscidLimitFamily P viscous A hAr L →
      ∃ B : Set (ShellSequence d), ∃ _ : B ⊆ A,
        SignInvariant B ∧ MeasurableSet B ∧ P.toMeasure B = 1 ∧
        ∀ j ∈ B, ∀ (flow rev : A),
          (flow.1 = j ∨ flow.1 = ShellField.negateSequence j) →
          rev.1 = ShellField.negateSequence flow.1 →
          ∀ f : H, f ≠ 0 → ∀ T : ℝ≥0, 0 < T →
          ∀ θ : ℝ≥0 → H, IsL2PathOrbit (L rev) ⊤ f θ →
            0 < ‖f‖ ^ 2 - ‖θ T‖ ^ 2 := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨g₀, hg₀, hcap, hrigid⟩ := h_rigidity d hd cstar hcstar
  refine ⟨⟨g₀, hg₀, hcap⟩, ?_⟩
  intro gamma hgamma P hP hg viscous H A hAr L hL
  obtain ⟨R, hRm, hRfull, hRreg, hR⟩ := hrigid gamma hgamma.1 hgamma.2 P hP
  let neg := ShellField.negateSequence (d := d)
  let B := A ∩ (R ∩ neg ⁻¹' R)
  have hn (j : ShellSequence d) : neg (neg j) = j := by
    funext n
    apply ShellField.ext
    intro x
    simp only [neg, ShellField.negateSequence_apply, ShellField.negate_apply, neg_neg]
  have hBsign : SignInvariant B := by
    intro j
    change (neg j ∈ A ∧ neg j ∈ R ∧ neg (neg j) ∈ R) ↔
      (j ∈ A ∧ j ∈ R ∧ neg j ∈ R)
    rw [hn, hL.1 j, and_comm (a := neg j ∈ R)]
  have hnm : Measurable neg := ShellField.measurable_negateSequence
  have hnfull : P.toMeasure (neg ⁻¹' R) = 1 :=
    ((Shell.measurePreserving_negate hP).measure_preimage hRm.nullMeasurableSet).trans hRfull
  have hBm : MeasurableSet B := hL.2.1.inter (hRm.inter (hnm hRm))
  have hBfull : P.toMeasure B = 1 := by
    apply (prob_compl_eq_zero_iff hBm).mp
    change P.toMeasure (A ∩ (R ∩ neg ⁻¹' R))ᶜ = 0
    rw [compl_inter, compl_inter]
    apply measure_union_null ((prob_compl_eq_zero_iff hL.2.1).mpr hL.2.2.1)
    exact measure_union_null ((prob_compl_eq_zero_iff hRm).mpr hRfull)
      ((prob_compl_eq_zero_iff (hnm hRm)).mpr hnfull)
  refine ⟨B, inter_subset_left, hBsign, hBm, hBfull, ?_⟩
  intro j hj flow rev hsign hrev f hf T hT θ hθ
  let k : OmegaReg d gamma := ⟨flow.1, hAr flow.2⟩
  let kr : OmegaReg d gamma := ⟨rev.1, hAr rev.2⟩
  have hkr : kr = Gauge.negateOmegaReg k := Subtype.ext hrev
  have hflow : flow.1 ∈ R := hsign.elim (fun h => h ▸ hj.2.1) (fun h => h ▸ hj.2.2)
  obtain ⟨S, hS, _⟩ := (h_semigroups d hd gamma hg).2 P A hAr L hL rev
  have hθeq := Scalar.scalar_pathOrbit_unique hθ (hS f).1
  rw [hθeq]
  have hnonneg : 0 ≤ ‖f‖ ^ 2 - ‖S T f‖ ^ 2 :=
    sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (S.norm_apply_le T f) 2)
  by_contra! hnonpos
  have hzero := le_antisymm hnonpos hnonneg
  apply hf
  let ι := {r : ℝ // 0 < r}
  choose θν D hν using fun ν : ι => ((h_scalar d hd gamma hg).1 k kr hrev f ν).1
  have horbit (ν : ι) := ((h_scalar d hd gamma hg).1 k kr hrev f ν).2 (θν ν) (D ν) (hν ν)
  choose Sν hSν _ using fun ν : ι => (h_semigroups d hd gamma hg).1 kr ν
  have hθν (ν : ι) : θν ν = fun t => Sν ν t f :=
    Scalar.scalar_pathOrbit_unique (horbit ν) (hSν ν f).1
  let rightZero : Filter ι := comap Subtype.val (𝓝[Set.Ioi 0] (0 : ℝ))
  have hconv (t : ℝ≥0) (ht : 0 < t) :
      Tendsto (fun ν : ι => Sν ν t f) rightZero (𝓝 (S t f)) :=
    (h_limit d hd gamma hg P A hAr L hL rev f t ht _ (hS f).1).1 _ (fun ν => (hSν ν f).1)
  have hdis : Tendsto (fun ν : ι => scalarDissipation ν T (D ν)) rightZero (𝓝 0) := by
    have hc := (tendsto_const_nhds (x := ‖f‖ ^ 2)).sub ((hconv T hT).norm.pow 2)
    rw [hzero] at hc
    exact hc.congr fun ν => by
      rw [dissipation_scalar_energy_cond h_energy hd hg k kr hrev ν T (hν ν), hθν ν]
  apply dissipation_datum_eq_zero_of_timeIntegrals S f T hT
  intro s hs hsT
  let u := ∫ t in (0 : ℝ)..(s : ℝ), S t.toNNReal f
  apply dissipation_eq_zero_of_cube_constants (show 0 < d by omega) u
  intro M
  let k₀ : OmegaReg d gamma := ⟨flow.1, hRreg hflow⟩
  have hk : k₀ = k := Subtype.ext rfl
  let small (ν : Rigidity.RigidityViscosity) : ι := ⟨ν.1, ν.2.1⟩
  let F : Filter Rigidity.RigidityViscosity := comap Subtype.val (𝓝 (0 : ℝ))
  have hv : Tendsto small F rightZero :=
    tendsto_comap_iff.mpr (tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_comap, Eventually.of_forall fun ν => ν.2.1⟩)
  let Q : Set (Vec d) := SpontaneousStochasticity.triadicCube d M
  let μ := volume.restrict Q
  let v (ν : Rigidity.RigidityViscosity) := ∫ t in (0 : ℝ)..(s : ℝ), θν (small ν) t.toNNReal
  let W (ν : Rigidity.RigidityViscosity) := ∫ t in (0 : ℝ)..(s : ℝ), (D (small ν)).1 t
  choose V J hV hW hJ hload using fun ν : Rigidity.RigidityViscosity =>
    dissipation_integrated_cube_current hg k (small ν) s hs M (hν (small ν))
  have hu : MemL2On Q (⇑u) :=
    (Lp.memLp u).mono_measure (Measure.restrict_mono (subset_univ _) le_rfl)
  have hload' : ∃ C : ℝ, ∀ ν, ‖(J ν).1.2‖ ≤ C := by
    refine ⟨2 * ‖f‖, fun ν => (hload ν).trans ?_⟩
    rw [hθν (small ν), two_mul]
    exact (norm_sub_le _ _).trans (add_le_add_right ((Sν (small ν)).norm_apply_le s f) _)
  have ht : Tendsto v F (𝓝 u) := by
    refine ((dissipation_timeIntegral_tendsto Sν S f hconv s).comp hv).congr ?_
    intro ν
    change (∫ t in (0 : ℝ)..(s : ℝ), Sν (small ν) t.toNNReal f) = v ν
    simp only [v, hθν]
  have hev : Tendsto (fun ν => eLpNorm (fun x => (V ν).toFun x - u x) 2 μ) F (𝓝 0) := by
    have hn0 := (ht.sub (tendsto_const_nhds (x := u))).norm
    rw [sub_self, norm_zero] at hn0
    have he := ENNReal.tendsto_ofReal hn0
    rw [ENNReal.ofReal_zero] at he
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
      (fun _ => zero_le) (fun ν => ?_)
    rw [hV ν]
    exact dissipation_restrict_eLpNorm_sub_le Q (v ν) u
  have hvan : Tendsto (fun ν : Rigidity.RigidityViscosity => ν.1 *
      (eLpNorm (fun x => WithLp.toLp 2 ((V ν).grad x)) 2 μ).toReal ^ 2) F (𝓝 0) := by
    have hupper := ((hdis.comp hv).const_mul ((s : ℝ) / 2))
    rw [mul_zero] at hupper
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun ν => mul_nonneg ν.2.1.le (sq_nonneg _)) (fun ν => ?_)
    rw [hW ν]
    simp only [WithLp.toLp_ofLp]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ENNReal.toReal_nonneg
      (dissipation_restrict_gradient_norm_le Q (W ν)) 2) ν.2.1.le).trans ?_
    exact dissipation_gradient_bound (small ν) s T hs hT hsT (D (small ν))
  exact (hR flow.1 hflow M true V J (⇑u) hu (fun ν => by simpa only [hk, ite_true] using hJ ν)
    hload' hev hvan).1

end SpontaneousStochasticity.Deductions.Spreading
