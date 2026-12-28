module

public import SpontaneousStochasticity.Deductions.Mass.Window
public import SpontaneousStochasticity.Deductions.Mass.Pairing
public import SpontaneousStochasticity.Statements.Defs.ShellLaw
public import SpontaneousStochasticity.Statements.Defs.IsInviscidLimitFamily
public import SpontaneousStochasticity.Statements.Defs.IsViscousPathFamily
public import SpontaneousStochasticity.Modulus.ShellGrowth
public import SpontaneousStochasticity.CoarseObservables.LocalCutoff
import SpontaneousStochasticity.Yaglom.Surface.Basic
import SpontaneousStochasticity.DissipationTheorem.PathFamilies
import Algsuperdiff.Section5.Support.ShellPerturbation
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Total mass of the local dissipation -/

public section

namespace SpontaneousStochasticity.Deductions.Mass

open Algsuperdiff.Frozen.Assumptions Filter Homogenization Homogenization.Book.Ch02
  MarkovProcess MeasureTheory TopologicalSpace Set Yaglom CurrentResults Modulus
open scoped Distributions ENNReal NNReal Topology Matrix.Norms.Elementwise

private theorem mass_dilation_eq_one {d : ℕ} (chi : 𝓓((⊤ : Opens (Vec d)), ℝ))
    (hchi : ∀ᶠ x in 𝓝 0, chi x = 1) {Q : Set (Vec d)} (hQ : Bornology.IsBounded Q) :
    ∀ᶠ R : PosReal in Filter.comap Subtype.val atTop, ∀ x ∈ Q, dilatedWindow chi R x = 1 := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hchi
  obtain ⟨C, hC⟩ := hQ.subset_ball (0 : Vec d)
  filter_upwards [tendsto_posReal_val_atTop.eventually_ge_atTop (C / r)] with R hR x hx
  have hnorm : ‖x‖ < C := by simpa only [Metric.mem_ball, dist_zero_right] using hC hx
  have hCR := (div_le_iff₀ hr).mp hR
  apply hball
  rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr R.2), ← div_eq_inv_mul]
  exact (div_lt_iff₀ R.2).mpr (hnorm.trans_le ((mul_comm (R : ℝ) r) ▸ hCR))

private theorem mass_dilated_source {d : ℕ} (chi : 𝓓((⊤ : Opens (Vec d)), ℝ))
    (h₀ : ∀ x, 0 ≤ chi x) (h₁ : ∀ x, chi x ≤ 1) (hone : ∀ᶠ x in 𝓝 0, chi x = 1)
    (u v : WholeL2 d) :
    Tendsto (fun R : PosReal => ∫ x, dilatedWindow chi R x * u x * v x)
      (Filter.comap Subtype.val atTop) (𝓝 (∫ x, u x * v x)) := by
  have hi := (mass_window_memLp u).integrable_mul (mass_window_memLp v)
  simp only [mul_assoc]
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖u x * v x‖)
    (.of_forall fun R => (dilatedWindow chi R).continuous.aestronglyMeasurable.mul
      hi.aestronglyMeasurable) (.of_forall fun R => .of_forall fun x => ?_) hi.norm
    (.of_forall fun x => ?_)
  · change ‖dilatedWindow chi R x * (u x * v x)‖ ≤ _
    rw [norm_mul, Real.norm_eq_abs (dilatedWindow chi R x),
      abs_of_nonneg (show 0 ≤ dilatedWindow chi R x from h₀ (R.1⁻¹ • x))]
    exact mul_le_of_le_one_left (norm_nonneg _) (h₁ (R.1⁻¹ • x))
  · apply tendsto_const_nhds.congr'
    filter_upwards [mass_dilation_eq_one chi hone (Bornology.isBounded_singleton (x := x))] with R hR
    rw [hR x (mem_singleton x), one_mul]

/-- The local energy balance against dilated windows converges to the
whole-space dissipation as soon as its boundary current tends to zero. -/
theorem mass_recover {d : ℕ} {gamma : ℝ} (k : Vec d → Mat d)
    (u v : WholeL2 d) (chi : 𝓓((⊤ : Opens (Vec d)), ℝ))
    (h₀ : ∀ x, 0 ≤ chi x) (h₁ : ∀ x, chi x ≤ 1) (hone : ∀ᶠ x in 𝓝 0, chi x = 1)
    (hlocal : ∀ R : PosReal, ∃ D, IsLocalDissipation (G := ⊤) gamma k u v (dilatedWindow chi R) D)
    (C : ℝ) (hbound : ∀ R : PosReal, 1 ≤ R.1 → ∀ a,
      IsCurrentPair (G := ⊤) gamma k u (tsupport (⇑(dilatedWindow chi R)))
        (windowGrad (dilatedWindow chi R) (⇑u)) a →
      |a| ≤ C * R.1 ^ (-(1 / 4) : ℝ) * ‖u - v‖ ^ 2) :
    ∃ DR JR : PosReal → ℝ,
      (∀ R : PosReal,
        let chiR := dilatedWindow chi R
        IsLocalDissipation (G := ⊤) gamma k u v chiR (DR R) ∧
        IsCurrentPair (G := ⊤) gamma k u (tsupport (⇑chiR))
          (windowGrad chiR (⇑u)) (JR R)) ∧
      Tendsto DR (Filter.comap Subtype.val atTop) (𝓝 (totalDissipation u v)) ∧
      Tendsto JR (Filter.comap Subtype.val atTop) (𝓝 0) := by
  choose DR hDR using hlocal
  let JR (R : PosReal) := -(∫ x, dilatedWindow chi R x * u x * v x) - DR R
  have hJR (R : PosReal) :
      IsCurrentPair (G := ⊤) gamma k u (tsupport (⇑(dilatedWindow chi R)))
        (windowGrad (dilatedWindow chi R) (⇑u)) (JR R) := by
    obtain ⟨_, a, ha, he⟩ := hDR R
    simp only [Opens.coe_top, setIntegral_univ] at he
    have haj : a = JR R := by dsimp only [JR]; linarith only [he]
    exact haj ▸ ha
  have hJRlim : Tendsto JR (Filter.comap Subtype.val atTop) (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun R : PosReal => C * R.1 ^ (-(1 / 4) : ℝ) * ‖u - v‖ ^ 2)
    · filter_upwards [tendsto_posReal_val_atTop.eventually_ge_atTop (1 : ℝ)] with R hR
      rw [Real.norm_eq_abs]
      exact hbound R hR _ (hJR R)
    · have hp0 : Tendsto (fun x : ℝ => x ^ (-(1 / 4) : ℝ)) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop (by norm_num)
      have hp : Tendsto (fun R : PosReal => R.1 ^ (-(1 / 4) : ℝ))
          (Filter.comap Subtype.val atTop) (𝓝 0) := by
        exact hp0.comp (show Tendsto (Subtype.val : PosReal → ℝ)
          (Filter.comap Subtype.val atTop) atTop from tendsto_comap)
      simpa only [mul_zero, zero_mul] using ((tendsto_const_nhds (x := C)).mul hp).mul
        (tendsto_const_nhds (x := ‖u - v‖ ^ 2))
  refine ⟨DR, JR, fun R => ⟨hDR R, hJR R⟩, ?_, hJRlim⟩
  have hsrc := mass_dilated_source chi h₀ h₁ hone u v
  have hlim := hsrc.neg.sub hJRlim
  have hlim' := hlim.congr (fun R => show -(∫ x, dilatedWindow chi R x * u x * v x) - JR R = DR R
    by dsimp [JR]; ring)
  simpa only [totalDissipation, scalarProduct, sub_zero] using hlim'

/-- The total mass of the local dissipation (Proposition 12.5). -/
theorem yaglomMass
    (hlocal : localDissipationStmt) (hres : Interfaces.Energyform.dissResolventStmt)
    (hstream : ∀ {gamma : ℝ} (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32),
      ∃ C : ℝ, 0 < C ∧ ∀ {d : ℕ} (j : OmegaReg d gamma) (A : ℝ), omegaRegWitness j.1 gamma A →
        (∀ R : ℝ, 1 ≤ R → ∀ x y : Vec d, vecNorm x < R → vecNorm y < R →
          let r := vecNorm (x - y)
          0 < r → r ≤ 1 / 2 →
          matrixOperatorNorm (anchoredStream hg j x - anchoredStream hg j y) ≤
            C * A * Real.sqrt (Real.log (2 + R)) * r ^ gamma * Real.sqrt (Real.log (1 / r))) ∧
        (∀ x : Vec d, matrixOperatorNorm (anchoredStream hg j x) ≤
          C * A * Real.sqrt (1 + vecNorm x)) ∧
        (∀ (U : Set (Vec d)) [CompactSpace (closure U)] (m : ℤ) (R : ℝ), 1 ≤ R →
          ∀ x y : closure U, vecNorm x.1 < R → vecNorm y.1 < R →
          let r := vecNorm (x.1 - y.1)
          0 < r → r ≤ 1 / 2 →
          matrixOperatorNorm (CoarseObservables.localCutoff U m j.1 x -
            CoarseObservables.localCutoff U m j.1 y) ≤
            C * A * Real.sqrt (Real.log (2 + R)) * r ^ gamma * Real.sqrt (Real.log (1 / r))))
    (d : ℕ) (_hd : 2 ≤ d) (cstar : ℝ) (_hcstar : 0 < cstar) :
    ∃ gamma0 : {g : ℝ // 0 < g ∧ g ≤ (1 : ℝ) / 32},
      ∀ (gamma : ℝ) (hgamma : 0 < gamma ∧ gamma ≤ gamma0.1)
        (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d gamma cstar P →
      let hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32 := ⟨hgamma.1, hgamma.2.trans gamma0.2.2⟩
      ∀ (viscous : OmegaReg d gamma → PosReal → Vec d → PathLaw d),
        (∀ j nu, IsViscousPathFamily hg j nu (viscous j nu)) →
      ∀ (A : Set (ShellSequence d)) (hAreg : A ⊆ OmegaReg d gamma)
        (L : A → Vec d → PathLaw d), IsInviscidLimitFamily P viscous A hAreg L →
      ∃ (B : Set (ShellSequence d)), B ⊆ A ∧ SignInvariant B ∧ MeasurableSet B ∧ P.toMeasure B = 1 ∧
        ∀ j ∈ B, ∀ k : A, (k.1 = j ∨ k.1 = ShellField.negateSequence j) →
          let K := anchoredStream hg ⟨k.1, hAreg k.2⟩
          ∀ u v : WholeL2 d, HasPathGeneratorValue (L k) ⊤ u v →
          Integrable (fun x => u x * v x) ∧
          ∀ chi : 𝓓((⊤ : Opens (Vec d)), ℝ), (∀ x, 0 ≤ chi x) →
          ∃ D : ℝ, IsLocalDissipation (G := ⊤) gamma K u v chi D ∧
            0 ≤ D ∧ D ≤ windowSup chi * totalDissipation u v ∧
            ((∀ x, chi x ≤ 1) → (∀ᶠ x in 𝓝 0, chi x = 1) →
              ∃ DR JR : PosReal → ℝ,
                (∀ R : PosReal,
                  let chiR := dilatedWindow chi R
                  IsLocalDissipation (G := ⊤) gamma K u v chiR (DR R) ∧
                  IsCurrentPair (G := ⊤) gamma K u (tsupport (⇑chiR))
                    (windowGrad chiR (⇑u)) (JR R)) ∧
                Tendsto DR (Filter.comap Subtype.val atTop) (𝓝 (totalDissipation u v)) ∧
                Tendsto JR (Filter.comap Subtype.val atTop) (𝓝 0)) := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨g, hlocal⟩ := hlocal d _hd cstar _hcstar
  refine ⟨g, ?_⟩
  intro gamma hgamma P hP hg viscous hviscous A hAreg L hL
  have hLcanonical : IsInviscidLimitFamily P (Viscous.livePathLawFor _hd hg) A hAreg L :=
    DissipationTheorem.dissipation_viscousFamily_eq _hd hg hviscous ▸ hL
  obtain ⟨B, hBsub, hBsign, hBmeas, hBfull, hB⟩ :=
    hlocal gamma hgamma P hP A hAreg L hLcanonical
  refine ⟨B, hBsub, hBsign, hBmeas, hBfull, ?_⟩
  intro j hj k hk K u v hu
  have hkB : k.1 ∈ B := by
    rcases hk with h | h
    · exact h.symm ▸ hj
    · exact h.symm ▸ (hBsign j).2 hj
  obtain ⟨⟨hgraph, _⟩, hcut, hdefect⟩ := hB k hkB
  let sample : OmegaReg d gamma := ⟨k.1, hAreg k.2⟩
  have hw (chi : 𝓓((⊤ : Opens (Vec d)), ℝ)) (hchi : ∀ x, 0 ≤ chi x) :=
    graph_mass_window_bound _hd hg sample hres (L k) hgraph hdefect u v hu chi hchi
  refine ⟨(mass_window_memLp u).integrable_mul (mass_window_memLp v), fun chi hchi => ?_⟩
  obtain ⟨D, hD, hDpos, hDle⟩ := hw chi hchi
  refine ⟨D, hD, hDpos, hDle, fun h₁ hone => ?_⟩
  obtain ⟨Z, hZ, hs⟩ := hstream hg
  obtain ⟨a, ha⟩ := sample.2
  obtain ⟨hinc, hgrowth, _⟩ := hs sample a ha
  have hgrowth' (x : EVec d) (i j : Fin d) :
      ‖K (WithLp.ofLp x) j i‖ ≤ (Z * a) * Real.sqrt (1 + ‖x‖) :=
    ((Matrix.norm_entry_le_entrywise_sup_norm _).trans
      (Algsuperdiff.Section5.Support.norm_le_matrixOperatorNorm _)).trans (hgrowth _)
  have hinc' (T : ℝ) (hT : 1 ≤ T) (x y : EVec d) (i j : Fin d)
      (hx : ‖x‖ < T) (hy : ‖y‖ < T) (hxy : 0 < ‖x - y‖) (hxy' : ‖x - y‖ ≤ 1 / 2) :
      ‖K (WithLp.ofLp x) j i - K (WithLp.ofLp y) j i‖ ≤
        (Z * a) * Real.sqrt (Real.log (2 + T)) * ‖x - y‖ ^ gamma *
          Real.sqrt (Real.log (1 / ‖x - y‖)) :=
    ((Matrix.norm_entry_le_entrywise_sup_norm (K (WithLp.ofLp x) - K (WithLp.ofLp y)) (i := j) (j := i)).trans
      (Algsuperdiff.Section5.Support.norm_le_matrixOperatorNorm _)).trans
        (hinc T hT (WithLp.ofLp x) (WithLp.ofLp y) hx hy hxy hxy')
  obtain ⟨C, _, hbound⟩ := expanding_pairing_bound hg K (Z * a) (mul_nonneg hZ.le ha.1)
    hgrowth' hinc' hcut u v hu chi
  exact mass_recover K u v chi hchi h₁ hone (fun R => by
    obtain ⟨D, hD, _, _⟩ := hw (dilatedWindow chi R) (fun x => hchi (R.1⁻¹ • x))
    exact ⟨D, hD⟩) C hbound

end SpontaneousStochasticity.Deductions.Mass
