module

public import SpontaneousStochasticity.BlockExpansion.PairingExpansion.Frozen

/-! # Local data of the stationary gradient expansion -/

@[expose] public section

namespace SpontaneousStochasticity.BlockExpansion.PairingExpansion

open MeasureTheory Homogenization Grad Diffstat
open scoped ENNReal InnerProductSpace

variable {d : ℕ} {γ c : ℝ} {P : ProbabilityMeasure (ShellSequence d)} {hP : ShellLaw d γ c P}

variable {m h : ℤ} {ν : Set.Ioi (0 : ℝ)} {a : Bool} {e : Vec d} {β s R L D E T : ℝ}

lemma sized_of_moment {k : ℤ} {f : ShellSequence d → Vec d → ℝ} {g F : Field d}
    {p A : ℝ} (hp : 4 ≤ p) (hl : m+1 ≤ k) (hk : k ≤ m+5)
    (hy : Moment P p A (fun ω => localSize m β ν.1 s (box d k) (f ω) (g ω) (F ω)))
    (hw : ∀ᵐ ω ∂P.toMeasure, Solves (coeff ν m a ω) (box d (m+5)) (f ω) (g ω) (F ω))
    (hc : ∀ᵐ ω ∂P.toMeasure, ContinuousOn (f ω) (closure (box d (m+5))) ∧
      ContinuousOn (F ω) (closure (box d (m+5)))) :
    Sized P ν m β s a g A := by
  let Y := fun ω => localSize m β ν.1 s (box d k) (f ω) (g ω) (F ω)
  have he : (4 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hp
  have H : eLpNorm Y 4 P.toMeasure ≤ ENNReal.ofReal A :=
    (eLpNorm_le_eLpNorm_of_exponent_le he).trans hy
  refine ⟨Y, H, ?_⟩
  filter_upwards [finite_four H,hw,hc] with ω y w c
  exact to_local hl hk w c.1 c.2 y

lemma sized_old {u : ShellSequence d → Vec d → ℝ} (hu : Pinned hP ν m a e u)
    (hy : Moment P 32 L (fun ω => localSize m β ν.1 s (box d (m+5)) (u ω)
      (gradient hP ν m a e ω) 0)) :
    Sized P ν m β s a (gradient hP ν m a e) L := by
  apply sized_of_moment (f := u) (F := 0) (k := m+5) (p := 32)
    (by norm_num) (by omega) le_rfl hy
  · exact hu.2.2.mono fun _ hw => at_box hw.2.2 _
  · exact hu.2.2.mono fun _ hw => ⟨hw.1.continuousOn, continuousOn_const⟩

noncomputable def slope (hP : ShellLaw d γ c P) (ν : Set.Ioi (0 : ℝ)) (m h : ℤ)
    (a : Bool) (e : Vec d) (he : Book.Ch02.vecNorm e = 1) : ShellGradientL2 P :=
  (-orientation a) • Compare.comparisonProjection P
    (Compare.comparisonUpperForcing hP ν m h 0 e he)

noncomputable def residual (hP : ShellLaw d γ c P) (ν : Set.Ioi (0 : ℝ)) (m h : ℤ)
    (a : Bool) (e : Vec d) (he : Book.Ch02.vecNorm e = 1) : Field d :=
  fun ω x => diff hP ν m h a e ω x -
    ∑ i, (slope hP ν m h a e he ω).toVec i • basisField hP ν m a i ω x

/-- The four local estimates used for a single orientation, together with the
slope law and the conditional identity against every old gradient. -/
structure Side (hP : ShellLaw d γ c P) (ν : Set.Ioi (0 : ℝ)) (m h : ℤ) (R : ℝ)
    (e : Vec d) (he : Book.Ch02.vecNorm e = 1) (a : Bool) (L D E T : ℝ) : Prop where
  old : Sized P ν m (R * Real.sqrt γ) (effectiveDiffusivity P hP m ν) a (gradient hP ν m a e) L
  axes : ∀ i, ∀ᵐ ω ∂P.toMeasure, MemVectorL2 (box d m) (basisField hP ν m a i ω)
  change : Sized P ν m (R * Real.sqrt γ) (effectiveDiffusivity P hP m ν) a
    (diff hP ν m h a e) (D * Real.sqrt (γ * h))
  error : Sized P ν m (R * Real.sqrt γ) (effectiveDiffusivity P hP m ν) a
    (residual hP ν m h a e he) (E * Real.sqrt γ)
  new : New m h (slope hP ν m h a e he)
  variance : ‖slope hP ν m h a e he‖ ^ 2 = Compare.comparisonVariance P hP ν m h 0
  mean : ∃ (g : Field d) (G : ShellGradientL2 P),
    Sized P ν m (R * Real.sqrt γ) (effectiveDiffusivity P hP m ν) a g (T * γ * Real.sqrt h) ∧
    Realizes G g ∧ ∀ U : ShellGradientL2 P,
      AEStronglyMeasurable[Shell.lowerSigma m Set.univ] (⇑U) P.toMeasure →
      ⟪G,U⟫_ℝ = ⟪delta hP ν m h a e,U⟫_ℝ

private lemma continuous_both (b : Expansion hP) :
    ∀ᵐ ω ∂P.toMeasure, Continuous (b.w ω) ∧ Continuous (b.remainder ω) ∧
      Continuous (b.load b.v ω) := by
  have H : ∀ᵐ ω ∂P.toMeasure, ∀ i, Continuous (b.basis i ω) :=
    ae_all_iff.mpr fun i => (b.axes i).2.2.mono fun _ h => h.1
  filter_upwards [b.old.2.2,b.top.2.2,H] with ω hu hv h
  have hw : Continuous (b.w ω) := hv.1.sub hu.1
  exact ⟨hw, hw.sub (continuous_finsetSum _ fun i _ => continuous_const.mul (h i)),
    load_continuous b ω hv.1⟩

/-- Convert the local moment estimates and the conditional equation to
the data needed for the pairing, retaining their original constants. -/
lemma side_of_expansion (b : Expansion hP) (R L D E T : ℝ)
    (ho : Moment P 32 L (b.Y (R * Real.sqrt γ) 5 b.u b.du 0))
    (ha : ∀ i, Moment P 32 L (b.Y (R * Real.sqrt γ) 5 (b.basis i)
      (basisField hP b.ν b.m b.adj i) 0))
    (hw : ∀ᵐ ω ∂P.toMeasure, Solves (b.a ω) (b.Q 5) (b.w ω) (b.dw ω) (b.load b.v ω))
    (hy : Moment P 16 (D * Real.sqrt (γ * b.h))
      (b.Y (R * Real.sqrt γ) 3 b.w b.dw (b.load b.v)))
    (hn : New b.m b.h b.q)
    (hq : ‖b.q‖ ^ 2 = Compare.comparisonVariance P hP b.ν b.m b.h 0)
    (hr : ∀ᵐ ω ∂P.toMeasure, Solves (b.a ω) (b.Q 5) (b.remainder ω) (b.remainderGrad ω)
      (b.load b.v ω))
    (hz : Moment P 8 (E * Real.sqrt γ) (b.Y (R * Real.sqrt γ) 3 b.remainder b.remainderGrad
      (b.load b.v)))
    {w : ShellSequence d → Vec d → ℝ} {g F : Field d} (hm : b.MeanPair w g F)
    (he : ∀ᵐ ω ∂P.toMeasure, Solves (b.a ω) (b.Q 5) (w ω) (g ω) (F ω))
    (ht : Moment P 4 (T * γ * Real.sqrt b.h) (b.Y (R * Real.sqrt γ) 1 w g F)) :
    Side hP b.ν b.m b.h R b.e b.unit b.adj L D E T := by
  refine ⟨sized_old b.old ho, fun i => (sized_old (b.axes i) (ha i)).mem, ?_, ?_, hn, hq, ?_⟩
  · exact sized_of_moment (f := b.w) (F := b.load b.v) (p := 16) (k := b.m+3)
      (by norm_num) (by omega) (by omega) hy hw ((continuous_both b).mono
        fun _ h => ⟨h.1.continuousOn, h.2.2.continuousOn⟩)
  · exact sized_of_moment (f := b.remainder) (F := b.load b.v) (p := 8) (k := b.m+3)
      (by norm_num) (by omega) (by omega) hz hr ((continuous_both b).mono
        fun _ h => ⟨h.2.1.continuousOn, h.2.2.continuousOn⟩)
  · obtain ⟨G, hG, H⟩ := conditional b hm
    exact ⟨g,G,sized_of_moment (f := w) (F := F) (p := 4) (k := b.m+1)
      le_rfl le_rfl (by omega) ht he hm.2.2.1, hG, H⟩

end SpontaneousStochasticity.BlockExpansion.PairingExpansion
