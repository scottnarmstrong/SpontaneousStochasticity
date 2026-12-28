module

public import SpontaneousStochasticity.PathResults.LocalizedResponse.Endpoint
public import SpontaneousStochasticity.PathResults.LocalizedResponse.Slices
import SpontaneousStochasticity.Resolvent.Killed.Stream

/-! # Green representatives and the quadratic error in the pairing -/

public section

open SpontaneousStochasticity
open Homogenization MarkovProcess MeasureTheory Set Gauss Viscous Sharp
open scoped ENNReal NNReal Topology
noncomputable section

namespace SpontaneousStochasticity.PathResults.LocalizedResponse

variable {d : ℕ}

variable {γ l a K D r : ℝ} {ν : Ioi (0 : ℝ)} {t : ℝ≥0}
  {f g : Wave d} {hd : 2 ≤ d} {hg : 0 < γ ∧ γ ≤ 1/32} {j : OmegaReg d γ}

/-- The linear term in the killed pairing before integration. -/
@[expose] def greenTerm (l a t : ℝ) (G : Wave d → Wave d) (f g : Wave d) (s : ℝ) : Wave d :=
  let H := dirichletHeat 0 l a
  fun x => lap (H g s) x * G (lap (H f (t-s))) x

/-- The factor left after the terminal time cancels the comparison diffusivity. -/
@[expose] def pairCost (D K : ℝ) := 8910 * D^2 * K^2

/-- The Green representative used by the semigroup satisfies the same
operator estimate as the representative supplied by the diffusive cube. -/
private theorem match_green (hop : greenOperatorStmt) (hd : 2 ≤ d) (hl : 0 < l)
    (ha : 0 < a) {k : CoeffField d} (hc : Continuous k)
    (hs : ∀ x, matTranspose (k x) = -k x)
    (h : Controlled (openCube 0 l) ν a r k) (hr : 0 ≤ r)
    {G : Wave d → Wave d} (hG : greenDifference (openCube 0 l) ν a k G) :
    let Q := openCube (0 : Vec d) l
    (greenNorm Q G).toReal ≤ r ∧
    ∀ F, MemLp F ∞ (volume.restrict Q) → ∀ c : ℂ, G (c • F) = c • G F := by
  intro Q
  obtain ⟨H,hH,hb⟩ := h
  have op := (hop d hd 0 l ν a hl ν.2 ha k hc.continuousOn (fun x _ => hs x)).2 G hG |>.2
  constructor
  · apply ENNReal.toReal_le_of_le_ofReal hr
    refine le_trans ?_ hb
    unfold greenNorm
    refine iSup_le fun F => iSup_le fun hF => iSup_le fun hn => ?_
    rw [(op F hF).2.2.2.1 H hH]
    exact le_iSup_of_le F (le_iSup_of_le hF (le_iSup_of_le hn le_rfl))
  · intro F hF c
    have h0 : MemLp (0 : Wave d) ∞ (volume.restrict Q) := MemLp.zero
    have lin := (op 0 h0).2.2.2.2 F hF
    have he := lin 1
    rw [one_smul,zero_add,one_smul] at he
    have hz : G 0 = 0 := add_right_cancel (he.symm.trans (zero_add _).symm)
    simpa only [zero_add,hz] using lin c

private theorem product_bound (hg : 0 < γ) (hl : 0 < l) (ha : 0 < a) (ht : 0 < t)
    (hat : a*(t : ℝ) ≤ 9) (hD : 0 < D) (hK : 0 < K)
    {p q b c e u : ℝ} (hq : 0 ≤ q)
    (hp' : p ≤ D * noise γ * t) (hq' : q ≤ D * noise γ * t)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ e) (hu : 0 ≤ u)
    (hb' : b ≤ K) (hc' : c ≤ K) (he' : e ≤ K) (hu' : u ≤ K) (d : ℕ) :
    l^d * p * q * (2*a*b + t*a^2*c) * (a*e + t*a^2*u) ≤
      l^d * pairCost D K * (γ * gaussianLogScale γ ^ 9) := by
  have hn := noise_nn γ
  have htr : 0 < (t : ℝ) := ht
  have h₁ : 2*a*b + t*a^2*c ≤ 11*a*K := by
    calc
      _ ≤ 2*a*K + t*a^2*K := by gcongr
      _ = (2+a*t)*a*K := by ring
      _ ≤ _ := by gcongr; linarith
  have h₂ : a*e + t*a^2*u ≤ 10*a*K := by
    calc
      _ ≤ a*K + t*a^2*K := by gcongr
      _ = (1+a*t)*a*K := by ring
      _ ≤ _ := by gcongr; linarith
  calc
    _ ≤ l^d * (D*noise γ*t) * (D*noise γ*t) * (11*a*K) * (10*a*K) := by gcongr
    _ = l^d * (110*D^2*K^2) * (a*(t : ℝ))^2 * noise γ^2 := by ring
    _ ≤ l^d * (110*D^2*K^2) * 9^2 * noise γ^2 := by gcongr
    _ = _ := by rw [noise_sq hg,pairCost]; ring

/-- A single semigroup expansion with its spatial and temporal integrability. -/
structure Expansion (hd : 2 ≤ d) (hg : 0 < γ ∧ γ ≤ 1/32) (ν : Ioi (0 : ℝ))
    (l a : ℝ) (t : ℝ≥0) (D K : ℝ) (j : OmegaReg d γ) (f g : Wave d)
    (G : Wave d → Wave d) : Prop where
  green : greenDifference (openCube 0 l) ν a (anchoredStream hg j) G
  scale : ∀ F, MemLp F ∞ (volume.restrict (openCube 0 l)) → ∀ c : ℂ, G (c • F) = c • G F
  space : IntegrableOn (pairing l a t (livePathLawFor hd hg j ν) f g) (openCube 0 l)
  slices : ∀ s ∈ Icc 0 (t : ℝ), IntegrableOn (greenTerm l a t G f g s) (openCube 0 l)
  time : IntegrableOn (fun s => ∫ x in openCube 0 l, greenTerm l a t G f g s x) (Ioc 0 (t : ℝ))
  error : ‖(∫ x in openCube 0 l, pairing l a t (livePathLawFor hd hg j ν) f g x) -
            (a : ℂ)^2 * ∫ s in Ioc 0 (t : ℝ), ∫ x in openCube 0 l, greenTerm l a t G f g s x‖ ≤
            l^d * pairCost D K * (γ * gaussianLogScale γ ^ 9)

/-- The quadratic contribution from one of the two laws in Lemma 9.8. -/
theorem expand (hop : greenOperatorStmt) (hs : semigroupComparisonStmt)
    (hl : 0 < l) (ha : 0 < a) (ht : 0 < t) (hat : a*(t : ℝ) ≤ 9) (hD : 0 < D)
    (hK : 0 < K) (hj : Good hd hg ν l a t D j)
    (hf : Test (openCube 0 l) K f) (hg' : Test (openCube 0 l) K g) :
    ∃ G, Expansion hd hg ν l a t D K j f g G := by
  obtain ⟨G,H,hG,hH,_,_,hp⟩ := hs d hd γ hg j ν 0 l a hl ha
  have hc := Resolvent.killed_anchoredStream_continuous hg j
  have hk := Resolvent.killed_anchoredStream_skew hg j
  have hr := mul_nonneg (mul_nonneg hD.le (noise_nn γ)) t.2
  obtain ⟨h₁,hlin⟩ := match_green hop hd hl ha hc hk hj.plus hr hG
  have h₀ : Continuous (-anchoredStream hg j) := hc.neg
  have hk' (x : Vec d) : matTranspose ((-anchoredStream hg j) x) = -(-anchoredStream hg j) x := by
    change Matrix.transpose (-(anchoredStream hg j x)) = -(-(anchoredStream hg j x))
    rw [Matrix.transpose_neg]
    exact congrArg Neg.neg (hk x)
  have h₂ := (match_green hop hd hl ha h₀ hk' hj.minus hr hH).1
  obtain ⟨hx,hz,ht',he⟩ := (hp t ht f hf.smooth).2 g hg'.smooth
  refine ⟨G,hG,hlin,hx,hz,ht',he.trans ?_⟩
  exact product_bound hg.1 hl ha ht hat hD hK ENNReal.toReal_nonneg
    h₁ h₂ ENNReal.toReal_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    (sup_bound hK.le hg'.first) (sup_bound hK.le hg'.second) (sup_bound hK.le hf.first)
    (sup_bound hK.le hf.second) d

end SpontaneousStochasticity.PathResults.LocalizedResponse

end
