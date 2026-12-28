module

public import SpontaneousStochasticity.Deductions.Viscosity.Representative
import SpontaneousStochasticity.Markov.PathRestart
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-! # Selection and identification at positive viscosity -/

public section

namespace SpontaneousStochasticity.Deductions.Viscosity

open Filter Homogenization MarkovProcess MeasureTheory PathResults Resolvent Set TopologicalSpace
open scoped Distributions ENNReal NNReal Topology Matrix.Norms.Elementwise

variable {d : ℕ} {γ : ℝ} {hg : 0 < γ ∧ γ ≤ 1/32} {j : OmegaReg d γ}
  {ν : Ioi (0 : ℝ)}

theorem centered_mem (M : ℕ+) : triadicCube d M ∈ cubes d :=
  ⟨0, (3 : ℝ) ^ M.val, by positivity, rfl⟩

theorem cube_domain {Q : Opens (Vec d)} (hQ : Q ∈ cubes d) :
    IsOpenBoundedConvexDomain (Q : Set (Vec d)) := by
  obtain ⟨z, r, -, he⟩ := hQ
  rw [he]
  exact killed_openCube_domain z r

theorem test_memLp {Q : Opens (Vec d)} (f : 𝓓(Q, ℝ)) :
    MemLp (⇑f) ∞ (volume.restrict (Q : Set (Vec d))) := by
  obtain ⟨C, hC⟩ := f.hasCompactSupport.exists_bound_of_continuous f.continuous
  exact memLp_top_of_bound f.continuous.aestronglyMeasurable C (Eventually.of_forall hC)

theorem strong_markov {L : Family d} {K : SubMarkovKernelSemigroup (Vec d)}
    (h : IsStrongMarkovPathFamily L K) : markovFamily L :=
  ⟨h.1, h.2.2.1, Markov.deterministic_restart_of_isStrongMarkovPathFamily h⟩

/-- The selected family is identified by its centered stopped tests. -/
theorem centered_unique (hd : 2 ≤ d) (hm : occupationMartingaleStmt)
    (hu : stoppedUniquenessStmt) {U : Potentials d} {L R : Family d}
    (hU : ∀ M : ℕ+, ∀ a : ℝ, 0 < a → ∀ f : 𝓓(triadicCube d M, ℝ),
      represents (triadicCube d M) ν a (anchoredStream hg j) f (U (triadicCube d M) a f))
    (hL : ∀ x, solvesTests U x (L x)) (hR : markovFamily R)
    (hRep : ∀ M : ℕ+, ∀ a : ℝ, 0 < a → ∀ f : 𝓓(triadicCube d M, ℝ),
      let Q := triadicCube d M
      ∃ v, represents Q ν a (anchoredStream hg j) (⇑f) v ∧
        EqOn v (occupation R Q a f) (Q : Set (Vec d))) : R = L := by
  let : NeZero d := ⟨by omega⟩
  funext x
  apply hu d hd U x _ _ ?_ (hL x)
  refine ⟨hR.2.1 x, fun M _ a ha f => ?_⟩
  obtain ⟨v, hv, he⟩ := hRep M a ha f
  have heq := rep_unique (cube_domain (centered_mem (d := d) M)) hg j ha.le
    (test_memLp f) hv (hU M a ha f)
  refine ⟨⟨v, hv.1⟩, ?_, hv.2.1, ?_⟩
  · intro y _
    exact congrFun heq y
  · exact hm d hd R hR _ (centered_mem M) a ha f ⟨v, hv.1⟩ hv.2.1 he x

/-- The conclusions of selection for the approximating sequence, including
the characterization by centered tests. -/
@[expose] def Selected (ν : Ioi (0 : ℝ)) (V : ℕ → Family d) (L : Family d) : Prop :=
  (∃ K : SubMarkovKernelSemigroup (Vec d),
    IsStrongMarkovPathFamily L K ∧ K.IsFellerKernelSemigroup) ∧
  (∀ (y : ℕ → Vec d) (x : Vec d), Tendsto y atTop (𝓝 x) →
    Tendsto (fun n => V n (y n)) atTop (𝓝 (L x))) ∧
  (∀ Q ∈ cubes d, ∀ a : ℝ, 0 < a → ∀ f : 𝓓(Q, ℝ),
    ∃ v, represents Q ν a (anchoredStream hg j) f v ∧
      EqOn v (occupation L Q a f) (closure (Q : Set (Vec d)))) ∧
  ∀ R : Family d, markovFamily R →
    (∀ M : ℕ+, ∀ a : ℝ, 0 < a → ∀ f : 𝓓(triadicCube d M, ℝ),
      let Q := triadicCube d M
      ∃ v, represents Q ν a (anchoredStream hg j) (⇑f) v ∧
        EqOn v (occupation R Q a f) (Q : Set (Vec d))) → R = L

/-- Step 4 of Proposition 7.8. Selection gives the same centered
characterization at every positive limiting viscosity. -/
theorem select (hd : 2 ≤ d) (hs : smoothSelectionDataStmt)
    (hsel : PathResults.selectionStmt) (hm : occupationMartingaleStmt)
    (hu : stoppedUniquenessStmt) (H : ℕ → Yaglom.SmoothStream d)
    (hH : Controlled H (anchoredStream hg j))
    (a : ℕ → Ioi (0 : ℝ)) (ha : Tendsto a atTop (𝓝 ν))
    (V : ℕ → Family d)
    (hV : ∀ n, markovFamily (V n) ∧ SmoothOccupations (H n) (a n) (V n)) :
    ∃ L, Selected (hg := hg) (j := j) ν V L := by
  obtain ⟨hfar, U, hdata, hrep⟩ := hs d hd γ hg j H hH ν a ha V hV
  obtain ⟨L, K, hK, hconv, -, -, htests, hocc, hF⟩ :=
    hsel d hd (cubes d) V U hdata
  refine ⟨L, ⟨K, hK, hF hfar⟩, hconv, ?_, ?_⟩
  · intro Q hQ b hb f
    exact ⟨U Q b f, hrep Q hQ b hb f, hocc Q hQ b hb f⟩
  · intro R
    exact centered_unique (R := R) hd hm hu (fun M => hrep _ (centered_mem M))
      (fun x => (htests x).1)

theorem selected_unique {V W : ℕ → Family d} {L R : Family d}
    (hL : Selected (hg := hg) (j := j) ν V L)
    (hR : Selected (hg := hg) (j := j) ν W R) : R = L := by
  obtain ⟨K, hK, -⟩ := hR.1
  apply hL.2.2.2 R (strong_markov hK)
  intro M a ha f
  obtain ⟨v, hv, he⟩ := hR.2.2.1 _ (centered_mem M) a ha f
  exact ⟨v, hv, he.mono subset_closure⟩

end SpontaneousStochasticity.Deductions.Viscosity
