module

public import SpontaneousStochasticity.Sharp.Interfaces

/-! Bounds on expectations up to the first exit. -/

open Set MeasureTheory MarkovProcess Homogenization

namespace SpontaneousStochasticity.Sharp.Green

variable {d : ℕ} {Q : Set (Vec d)} {L : Vec d → PathLaw d}

public section

/-- A bound on the open domain controls the killed expectation at any time. -/
theorem killed_bound {f : Vec d → ℝ} {C : ℝ} (hc : 0 ≤ C)
    (hf : ∀ y ∈ Q, |f y| ≤ C) (t : ℝ) (x : Vec d) :
    |killed Q L t f x| ≤ C := by
  let S := {w : ContinuousPath (Vec d) | ENNReal.ofReal t < ContinuousPath.exitTime Q w}
  rw [← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (μ := (L x).toMeasure)
    (C := C) (s := S) (f := fun w => f (w t.toNNReal)) (measure_lt_top _ _) ?_).trans ?_
  · intro w hw
    rw [Real.norm_eq_abs]
    exact hf _ (ContinuousPath.mem_of_lt_exitTime Q w t.toNNReal hw)
  · exact mul_le_of_le_one_right hc (by
      unfold Measure.real
      exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by rw [ENNReal.ofReal_one]; exact prob_le_one))

/-- The two endpoint errors and the integrated error control the comparison. -/
theorem comparison_bound {l a σ η M b h : ℝ} {F V : ℝ → Vec d → ℝ}
    (hm : 0 ≤ M) (hb : 0 ≤ b) (he : 0 ≤ η) (hp : heatPath Q l a M b F V)
    (hg : greenBound Q l L σ η) {x : Vec d} (hx : x ∈ Q)
    (hi : killed Q L h (F 0) x - F 1 x =
      defect Q L σ (F 1) x - killed Q L h (defect Q L σ (F 0)) x -
      ∫ s in Ioc (0 : ℝ) 1, killed Q L (s * h) (fun y =>
        defect Q L σ (V (1 - s)) y +
          (V (1 - s) y - a * euclideanCoordLaplacian (F (1 - s)) y)) x) :
    |killed Q L h (F 0) x - F 1 x| ≤ 3 * η * M + b := by
  have p := hp.2.2.2.2
  have p0 := p 0 (left_mem_Icc.mpr zero_le_one)
  have p1 := p 1 (right_mem_Icc.mpr zero_le_one)
  have hn := mul_nonneg he hm
  rw [hi]
  refine (abs_sub _ _).trans ?_
  refine (add_le_add ((abs_sub _ _).trans (add_le_add
    (hg _ M hm p1.1 p1.2.2.1 x hx)
    (killed_bound hn (hg _ M hm p0.1 p0.2.2.1) h x))) ?_).trans
      (show η * M + η * M + (η * M + b) ≤ 3 * η * M + b by linarith)
  rw [← Real.norm_eq_abs]
  apply le_trans (norm_setIntegral_le_of_norm_le_const (C := η * M + b)
    (measure_Ioc_lt_top (a := (0 : ℝ)) (b := 1)) _)
  · simp [Measure.real, Real.volume_Ioc]
  · intro s hs
    have ps := p (1 - s) ⟨sub_nonneg.mpr hs.2, sub_le_self _ hs.1.le⟩
    rw [Real.norm_eq_abs]
    apply killed_bound (add_nonneg hn hb)
    intro y hy
    exact (abs_add_le _ _).trans (add_le_add (hg _ M hm ps.2.1 ps.2.2.2.1 y hy)
      (ps.2.2.2.2 y).2.2)

end

end SpontaneousStochasticity.Sharp.Green
