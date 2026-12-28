module

public import SpontaneousStochasticity.PathResults.Interfaces.Response
import SpontaneousStochasticity.PathResults.LocalizedResponse.Scale
import SpontaneousStochasticity.PathResults.LocalizedResponse.Variation

/-! # Localized complex response to reversing a single shell -/

public section

open SpontaneousStochasticity
open Homogenization MarkovProcess MeasureTheory Set Gauss Viscous Sharp
open scoped ENNReal NNReal Topology
noncomputable section

namespace SpontaneousStochasticity.PathResults.LocalizedResponse

variable {d : ℕ}

private theorem join_errors {x y z : ℂ} {b c : ℝ} (h : ‖x - y‖ ≤ b) (h' : ‖y - z‖ ≤ c) :
    ‖x - z‖ ≤ b+c :=
  (norm_sub_le_norm_sub_add_norm_sub x y z).trans (add_le_add h h')

/-- Lemma 9.8, Steps 1 and 2. At both frequencies, the difference of the
Gaussian averages is approximated by the killed heat integral of the shell
velocity. One event controls every time slice, including the endpoints. -/
theorem localizedResponse (hop : greenOperatorStmt) (hh : dirichletHeatStmt)
    (hs : semigroupComparisonStmt) (hcube : diffusiveCubesStmt) (hv : greenVariationStmt) :
    localizedResponseStmt := by
  intro d hd c hc
  obtain ⟨g₁,A,D,hA,hD,controls⟩ := sample_controls hcube hd hc
  obtain ⟨g₂,V,hV,variation⟩ := hv d hd c hc A hA
  obtain ⟨K,hK,cutoff⟩ := tests d
  let C := K + (6+V) + totalCost d c A D K V
  have hcost : 0 < totalCost d c A D K V := totalCost_pos d hc hA hV
  have hC : 0 < C := by unfold C; positivity
  have hcK : K ≤ C := by unfold C; linarith
  have hcV : V ≤ C := by unfold C; linarith
  have hcE : 6+V ≤ C := by unfold C; linarith
  have hcT : totalCost d c A D K V ≤ C := by unfold C; linarith
  refine ⟨⟨min g₁.1 g₂.1, lt_min g₁.2.1 g₂.2.1, (min_le_left _ _).trans g₁.2.2⟩,
    A,C,hA,hC,?_⟩
  intro γ hγ P hP hg t ht R hR ν hν i n hn a L
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hγ.2
  obtain ⟨hr,hr',ht'⟩ := terminal_time hg hc hR
  have hr0 : 0 < R := zero_lt_one.trans_le hr
  have ht0 : 0 < (t : ℝ) := ht
  have ha : 0 < a := div_pos (sq_pos_of_pos hr0) ht0
  have hat : a*(t : ℝ) = R^2 := div_mul_cancel₀ _ ht0.ne'
  have hat' : a*(t : ℝ) ≤ 9 := by
    rw [hat]
    exact (pow_le_pow_left₀ hr0.le hr'.le 2).trans_eq (by norm_num)
  obtain ⟨M,hM,hl,hvol⟩ := terminal_cube γ hA hr hr' hat d
  obtain ⟨χ,hχ,h01,hone,hgrad,hf,hw⟩ := cutoff _ hl R hr i n hn
  obtain ⟨htail,hevent⟩ := controls γ ⟨hγ.1,h₁⟩ P hP t ht hR ν hν M hM
  obtain ⟨E,hm,he,good⟩ := hevent
  obtain ⟨F,hm',he',ins⟩ := variation γ ⟨hγ.1,h₂⟩ P hP t ht hR ν hν M hM
  refine ⟨M,χ,hM,?_⟩
  intro l Q f g
  have hl0 : 0 < l := zero_lt_one.trans_le hl
  refine ⟨hχ,h01,hone,fun x => (hgrad x).trans (div_le_div_of_nonneg_right hcK hl0.le),
    htail,E ∩ F,hm.inter hm',?_,?_⟩
  · rw [compl_inter]
    apply (measure_union_le _ _).trans
    apply (add_le_add he he').trans
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),← add_mul]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcE (by positivity))
  intro j hj B
  obtain ⟨hu,hv'⟩ := good j.1 hj.1 j.2
  obtain ⟨hvel,hvar⟩ := ins j hj.2
  obtain ⟨G,u⟩ := expand hop hs hl0 ha ht hat' hD hK hu hf hw
  obtain ⟨G',v⟩ := expand hop hs hl0 ha ht hat' hD hK hv' hf hw
  have htR := htail (R^2).toNNReal (Real.toNNReal_pos.mpr (sq_pos_of_pos hr0))
    (by rw [Real.coe_toNNReal _ (sq_nonneg _)]; linarith [sq_nonneg R])
  have hloc := localize hl0 hr0 htR hχ h01 hone i n j hu hv' u.space v.space
  obtain ⟨hspace,htime,hpair⟩ := paired_variation (j := j) hh hl0 ha ht hK hf hw u v
    (V := V * Real.sqrt γ * L ^ (((d : ℝ)+11)/2))
    (fun p q hp hq => (hvar G G' u.green v.green p q hp hq).2.2)
  refine ⟨response_integrable ..,fun x hx => (hvel x hx).trans
    (mul_le_mul_of_nonneg_right hcV (Real.sqrt_nonneg _)),hspace,htime,?_⟩
  apply (join_errors hloc hpair).trans
  apply (error_sum hg hV ht' hvol).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcT hγ.1.le)
    (Real.rpow_nonneg (gaussianLogScale_pos γ).le _)

end SpontaneousStochasticity.PathResults.LocalizedResponse

end
