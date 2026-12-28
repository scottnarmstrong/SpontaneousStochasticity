module

public import SpontaneousStochasticity.Interfaces.Scalar
public import SpontaneousStochasticity.Statements.Defs.ScalarGradient
import SpontaneousStochasticity.Scalar.GlobalGradient
import SpontaneousStochasticity.Scalar.Scalar
import SpontaneousStochasticity.Scalar.Variance
import SpontaneousStochasticity.Gauge.Covariance

/-! # The reversed scalar from finite-horizon energy solutions -/

public section

namespace SpontaneousStochasticity.Deductions.Spreading

open Algsuperdiff.Frozen.Assumptions Homogenization MarkovProcess.Semigroup MeasureTheory Set
open Interfaces.Invariance Interfaces.Scalar
open scoped NNReal

/-- Finite-horizon solutions of Proposition 2.17 determine a single
locally square-integrable spatial gradient for the viscous orbit. -/
theorem global_gradient (h_energy : dissipationIStmt)
    {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ} (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (j : OmegaReg d gamma) (nu : {v : ℝ // 0 < v})
    (S : StronglyContinuousContractionSemigroup (Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d)))))
    (hS : isWholeSpacePathSemigroup (Viscous.livePathLawFor hd hg j nu) S)
    (f : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d)))) :
    ∃ D : ScalarGradient d,
      (∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)),
        HasWeakGradientOn Set.univ (⇑(S s.toNNReal f)) (fun x => WithLp.ofLp (D.1 s x))) ∧
      (∀ T : ℝ≥0, 0 < T → isViscousScalarOn hg j nu T f (fun t => S t f) D.1) := by
  classical
  let horizon (n : ℕ) : ℝ≥0 := n + 1
  have localExists (T : ℝ≥0) (hT : 0 < T) :
      ∃ D, isViscousScalarOn hg j nu T f (fun t => S t f) D := by
    obtain ⟨θ, D, horbit, hweak, _, _⟩ := h_energy d hd gamma hg j f T hT nu
    rw [Scalar.scalar_pathOrbit_unique horbit (hS f).1] at hweak
    exact ⟨D, hweak⟩
  choose localD hlocal using fun n => localExists (horizon n) (by dsimp [horizon]; positivity)
  let D (s : ℝ) := localD ⌈s⌉₊ s
  have hforall : ∀ᵐ s ∂(volume : Measure ℝ), ∀ n : ℕ, s ∈ Ioo (0 : ℝ) (horizon n : ℝ) →
      HasWeakGradientOn Set.univ (⇑(S s.toNNReal f)) (fun x => WithLp.ofLp (localD n s x)) := by
    apply ae_all_iff.mpr
    intro n
    exact (ae_restrict_iff' measurableSet_Ioo).mp (hlocal n).2.2.1.2
  have hlarge (s : ℝ) : s < (horizon ⌈s⌉₊ : ℝ) := by
    have h := Nat.le_ceil s
    simp only [horizon, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one]
    linarith only [h]
  have hDWeak : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)),
      HasWeakGradientOn Set.univ (⇑(S s.toNNReal f)) (fun x => WithLp.ofLp (D s x)) := by
    apply (ae_restrict_iff' measurableSet_Ioi).mpr
    exact hforall.mono fun s hs hpos => hs ⌈s⌉₊ ⟨hpos, hlarge s⟩
  have hcompare (T : ℝ≥0)
      (E : ℝ → Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d)))
      (hE : isScalarSpatialGradientOn T (fun t => S t f) E) :
      E =ᵐ[volume.restrict (Ioo (0 : ℝ) (T : ℝ))] D := by
    filter_upwards [hE.2, ae_mono (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl) hDWeak] with s h₁ h₂
    exact Scalar.scalar_weak_gradient_unique h₁ h₂
  have hmem (T : ℝ) (ht : 0 < T) : MemLp D 2 (volume.restrict (Ioo 0 T)) := by
    obtain ⟨E, hE⟩ := localExists T.toNNReal (Real.toNNReal_pos.mpr ht)
    have hgrad := hE.2.2.1
    have hm := (memLp_congr_ae (hcompare T.toNNReal E hgrad)).mp hgrad.1
    rwa [Real.coe_toNNReal T ht.le] at hm
  refine ⟨⟨D, hmem⟩, hDWeak, ?_⟩
  intro T hT
  obtain ⟨E, hE⟩ := localExists T hT
  exact Scalar.scalar_weakOn_congr_gradient hE (hcompare T E hE.2.2.1)

private theorem reverse_coeff {d : ℕ} {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j rev : OmegaReg d gamma)
    (hrev : rev.1 = ShellField.negateSequence j.1) (nu : {v : ℝ // 0 < v}) (x : Vec d) :
    nu.1 • (1 : Mat d) + anchoredStream hg rev x = nu.1 • (1 : Mat d) - anchoredStream hg j x := by
  have he : rev = Gauge.negateOmegaReg j := Subtype.ext hrev
  rw [he, Gauge.anchoredStream_negate_omegaReg, sub_eq_add_neg]

/-- Every reversed viscous scalar is the corresponding path orbit, by
finite-horizon existence and uniqueness and the semigroup identity. -/
theorem scalar_of_energy (h_energy : dissipationIStmt)
    (h_semigroups : ideasCurrentsSemigroupsStmt) : scalarStmt := by
  intro d hd gamma hg
  obtain ⟨hSV, hS⟩ := h_semigroups d hd gamma hg
  constructor
  · intro j rev hrev f nu
    obtain ⟨S, hSrev, _⟩ := hSV rev nu
    obtain ⟨D, hgrad, hlocal⟩ := global_gradient h_energy hd hg rev nu S hSrev f
    constructor
    · refine ⟨fun t => S t f, D, S.continuous f, S.zero_apply f, hgrad, ?_⟩
      intro t phi
      have hw := (hlocal (t + 1) (by positivity)).2.2.2 t le_self_add phi
      simpa only [reverse_coeff hg j rev hrev nu] using hw
    · intro theta E htheta
      have he : theta = fun t => S t f := by
        funext t
        let T : ℝ≥0 := t + 1
        have hT : 0 < T := by positivity
        obtain ⟨ψ, F, _, _, huniq, _⟩ := h_energy d hd gamma hg rev f T hT nu
        have ht : t ∈ Icc 0 T := ⟨zero_le, le_self_add⟩
        exact (huniq theta E.1 (Scalar.scalar_reverse_weakOn hrev htheta hT) ht).trans
          (huniq (fun t => S t f) D.1 (hlocal T hT) ht).symm
      rw [he]
      exact (hSrev f).1
  · intro P A hreg L hL _ rev _ f
    obtain ⟨S, hSrev, _⟩ := hS P A hreg L hL rev
    exact ⟨fun t => S t f, (hSrev f).1, fun _ h => Scalar.scalar_pathOrbit_unique h (hSrev f).1⟩

end SpontaneousStochasticity.Deductions.Spreading
