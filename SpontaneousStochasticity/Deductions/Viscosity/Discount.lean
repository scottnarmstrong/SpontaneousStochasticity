module

public import SpontaneousStochasticity.Deductions.Viscosity.Convergence

/-! # Convergence in the load and at discount zero -/

public section

namespace SpontaneousStochasticity.Deductions.Viscosity

open Filter Homogenization MeasureTheory Pairing PathResults Resolvent Set TopologicalSpace
open scoped ENNReal Topology Matrix.Norms.Elementwise

variable {d : ℕ} [NeZero d] {γ : ℝ} {hg : 0 < γ ∧ γ ≤ 1/32}
  {j : OmegaReg d γ} {ν : Ioi (0 : ℝ)} {z : Vec d} {r : ℝ}

/-- Passage from smooth tests at positive discount to bounded loads. -/
theorem positive_convergence (hd : 2 ≤ d) (hr : 0 < r) {a : ℝ} (ha : 0 < a)
    {F : ℕ → ScalarL2 (openCube z r)} {f : ScalarL2 (openCube z r)}
    {g : ℕ → Vec d → ℝ} {g₀ : Vec d → ℝ} {v : ℕ → Vec d → ℝ} {w : Vec d → ℝ}
    {B : ℝ≥0∞} (hB : B < ⊤)
    (hF : ∀ n, MemLp (F n) ∞ (volume.restrict (openCube z r)))
    (hb : ∀ n, eLpNorm (F n) ∞ (volume.restrict (openCube z r)) ≤ B)
    (hFg : ∀ n, ⇑(F n) =ᵐ[volume.restrict (openCube z r)] g n)
    (hfg : ⇑f =ᵐ[volume.restrict (openCube z r)] g₀)
    (hv : ∀ n, represents (openCube z r) ν a (anchoredStream hg j) (g n) (v n))
    (hw : represents (openCube z r) ν a (anchoredStream hg j) g₀ w)
    (ht : Tendsto F atTop (𝓝 f)) :
    TendstoUniformlyOn v w atTop (closure (openCube z r)) := by
  let Q := openCube z r
  let hQ := killed_openCube_domain z r
  let hk := streamBound hQ hg j
  let R := killedSkewResolventL2 hQ ν.2 ha.le hk
  let G (n : ℕ) := F n - a • R (F n)
  let G₀ := f - a • R f
  have hG (n : ℕ) := residual_bound (hg := hg) (j := j) (ν := ν) hQ ha (hF n) hB (hb n)
  refine zero_convergence (ν := ν) (hg := hg) (j := j) hd hr (ENNReal.add_lt_top.mpr ⟨hB,hB⟩)
    (F := G) (f := G₀) (fun n => (hG n).1) (fun n => (hG n).2)
    (fun n => (hv n).1) hw.1 ?_ ?_ ?_
  · intro n
    change ⇑(killedSkewResolventL2 hQ ν.2 (le_refl 0) hk (G n)) =ᵐ[_] v n
    rw [show G n = F n - a • R (F n) from rfl, residual_class (ν := ν) (hg := hg) (j := j) hQ ha.le]
    exact class_eq hQ hk (skew Q) ha.le (hFg n) (hv n)
  · change ⇑(killedSkewResolventL2 hQ ν.2 (le_refl 0) hk G₀) =ᵐ[_] w
    rw [show G₀ = f - a • R f from rfl, residual_class (ν := ν) (hg := hg) (j := j) hQ ha.le]
    exact class_eq hQ hk (skew Q) ha.le hfg hw
  · exact ht.sub ((R.continuous.tendsto f).comp ht |>.const_smul a)

/-- Passage to discount zero for a fixed bounded load. -/
theorem zero_discount (hd : 2 ≤ d) (hr : 0 < r)
    {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) (hat : Tendsto a atTop (𝓝 0))
    {f : ScalarL2 (openCube z r)} (hf : MemLp f ∞ (volume.restrict (openCube z r)))
    {g w : Vec d → ℝ} {v : ℕ → Vec d → ℝ}
    (hfg : ⇑f =ᵐ[volume.restrict (openCube z r)] g)
    (hv : ∀ n, represents (openCube z r) ν (a n) (anchoredStream hg j) g (v n))
    (hw : represents (openCube z r) ν 0 (anchoredStream hg j) g w) :
    TendstoUniformlyOn v w atTop (closure (openCube z r)) := by
  let Q := openCube z r
  let hQ := killed_openCube_domain z r
  let hk := streamBound hQ hg j
  let R (n : ℕ) := killedSkewResolventL2 hQ ν.2 (ha n).le hk
  let R₀ := killedSkewResolventL2 hQ ν.2 (le_refl 0) hk
  let G (n : ℕ) := f - a n • R n f
  let B := eLpNorm f ∞ (volume.restrict Q)
  have hB : B < ⊤ := hf.eLpNorm_lt_top
  have hG (n : ℕ) := residual_bound (hg := hg) (j := j) (ν := ν) hQ (ha n) hf hB (le_refl B)
  refine zero_convergence (ν := ν) (hg := hg) (j := j) hd hr (ENNReal.add_lt_top.mpr ⟨hB,hB⟩)
    (F := G) (f := f) (fun n => (hG n).1) (fun n => (hG n).2)
    (fun n => (hv n).1) hw.1 ?_ (class_eq hQ hk (skew Q) le_rfl hfg hw) ?_
  · intro n
    change ⇑(R₀ (G n)) =ᵐ[_] v n
    rw [show G n = f - a n • R n f from rfl,
      residual_class (ν := ν) (hg := hg) (j := j) hQ (ha n).le]
    exact class_eq hQ hk (skew Q) (ha n).le hfg (hv n)
  · have hb : ∀ n, ‖R n f‖ ≤ ‖R₀‖ * (2 * ‖f‖) :=
      fun n => class_bound (ν := ν) (hg := hg) (j := j) hQ (ha n) f
    have hs : Tendsto (fun n => a n • R n f) atTop (𝓝 0) := by
      apply hat.zero_smul_isBoundedUnder_le
      exact ⟨_, eventually_map.mpr (Eventually.of_forall hb)⟩
    simpa [G] using tendsto_const_nhds.sub hs

end SpontaneousStochasticity.Deductions.Viscosity
