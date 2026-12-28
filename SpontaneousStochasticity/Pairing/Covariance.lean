module

public import SpontaneousStochasticity.Pairing.Characterization
import SpontaneousStochasticity.Shell.Actions
import Homogenization.Sobolev.H1.Translation
import Mathlib.Analysis.Calculus.FDeriv.Add

/-! # Translation covariance of the local pairing -/

public section

namespace SpontaneousStochasticity.Pairing

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section4.Support
open Homogenization MeasureTheory Set
open scoped ENNReal

variable {d : ℕ}

private theorem pairing_translate_openCube (z v : Vec d) (L : ℝ) :
    translateSet v (openCube z L) = openCube (z + v) L := by
  rw [← CoarseObservables.localCutoff_translate_openCube z v L]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, rfl⟩

private theorem pairing_addRight_mem_cube {z v x : Vec d} {L : ℝ}
    (hx : x ∈ openCube z L) :
    x + v ∈ openCube (z + v) L :=
  pairing_translate_openCube z v L ▸ ⟨x, hx, rfl⟩

private theorem pairing_addRight_mem_closure_cube {z v x : Vec d} {L : ℝ}
    (hx : x ∈ closure (openCube z L)) :
    x + v ∈ closure (openCube (z + v) L) := by
  have hh : MapsTo (fun x : Vec d => x + v) (openCube z L) (openCube (z + v) L) :=
    fun _ hy => pairing_addRight_mem_cube hy
  exact hh.closure (continuous_id.add_const v) hx

private theorem pairing_pullback_holderSeminormOn_le {E : Type*} [NormedAddCommGroup E]
    (z v : Vec d) (L α : ℝ) (f : Vec d → E) :
    pairingHolderSeminormOn (openCube z L) α (fun x => f (x + v)) ≤
      pairingHolderSeminormOn (openCube (z + v) L) α f := by
  refine iSup_le fun x => iSup_le fun hx => iSup_le fun y => iSup_le fun hy => iSup_le fun hxy => ?_
  have hne : x + v ≠ y + v := fun h => hxy (add_right_cancel h)
  rw [← euclideanDist_add_right x y v]
  exact le_iSup_of_le (x + v) (le_iSup_of_le (pairing_addRight_mem_cube hx)
    (le_iSup_of_le (y + v) (le_iSup_of_le (pairing_addRight_mem_cube hy)
      (le_iSup_of_le hne le_rfl))))

private theorem pairing_pullback_test (r : ℤ) (z v : Vec d) {φ : Vec d → ℝ}
    (hφ : IsLocalPairingTest r (openCube (z + v) ((3 : ℝ) ^ r)) φ) :
    IsLocalPairingTest r (openCube z ((3 : ℝ) ^ r)) (fun x => φ (x + v)) := by
  let T := Homeomorph.addRight v
  refine ⟨hφ.1.comp (contDiff_id.add contDiff_const), hφ.2.1.comp_homeomorph T, ?_, ?_⟩
  · rw [show (fun x => φ (x + v)) = φ ∘ T from rfl, tsupport_comp_eq_preimage]
    intro x hx
    have hm := hφ.2.2.1 hx
    rw [← pairing_translate_openCube z v] at hm
    rw [mem_translateSet_iff_sub_mem] at hm
    change x + v - v ∈ openCube z ((3 : ℝ) ^ r) at hm
    rwa [add_sub_cancel_right] at hm
  · have hs : Function.Surjective (fun x : Vec d => x + v) := T.surjective
    simp_rw [fderiv_comp_add_right v]
    rw [hs.iSup_comp (fun y => ENNReal.ofReal |φ y|),
      hs.iSup_comp (fun y => ENNReal.ofReal (euclideanNorm (fun i => fderiv ℝ φ y (basisVec i))))]
    exact hφ.2.2.2

private noncomputable def pairing_pullback_h1 (r : ℤ) (z v : Vec d)
    (u : H1Function (openCube (z + v) ((3 : ℝ) ^ (r + 1)))) :
    H1Function (openCube z ((3 : ℝ) ^ (r + 1))) :=
  (u.castDomain (pairing_translate_openCube z v _).symm).untranslate v

private theorem pairing_pullback_h1_toFun (r : ℤ) (z v : Vec d)
    (u : H1Function (openCube (z + v) ((3 : ℝ) ^ (r + 1)))) :
    (pairing_pullback_h1 r z v u).toFun = fun x => u.toFun (x + v) := by
  funext x
  simp only [pairing_pullback_h1, H1Function.untranslate_toFun, H1Function.toFun_castDomain]

private theorem pairing_pullback_h1_grad (r : ℤ) (z v : Vec d)
    (u : H1Function (openCube (z + v) ((3 : ℝ) ^ (r + 1)))) :
    (pairing_pullback_h1 r z v u).grad = fun x => u.grad (x + v) := by
  funext x
  simp only [pairing_pullback_h1, H1Function.untranslate_grad, H1Function.grad_castDomain]

private theorem pairing_pullback_solution (r : ℤ) (β ν s : ℝ) (z v : Vec d)
    {k : PairingSkewField (openCube (z + v) ((3 : ℝ) ^ (r + 1)))}
    {k' : PairingSkewField (openCube z ((3 : ℝ) ^ (r + 1)))}
    (hk : ∀ x ∈ openCube z ((3 : ℝ) ^ (r + 1)),
      pairingSkewExtension k (x + v) = pairingSkewExtension k' x)
    {u : H1Function (openCube (z + v) ((3 : ℝ) ^ (r + 1)))} {F : Vec d → Vec d}
    (h : IsLocalPairingSolution r β ν s k u F) :
    IsLocalPairingSolution r β ν s k' (pairing_pullback_h1 r z v u) (fun x => F (x + v)) := by
  let U := openCube z ((3 : ℝ) ^ (r + 1))
  let V := openCube (z + v) ((3 : ℝ) ^ (r + 1))
  have hUV : translateSet v U = V := pairing_translate_openCube z v _
  have hm : MapsTo (fun x => x + v) (closure U) (closure V) :=
    fun _ hx => pairing_addRight_mem_closure_cube hx
  refine ⟨?_, h.2.1.comp (continuous_id.add_const v).continuousOn hm, ?_, ?_⟩
  · rw [pairing_pullback_h1_toFun]
    exact h.1.comp (continuous_id.add_const v).continuousOn hm
  · rw [pairing_pullback_h1_toFun]
    refine le_trans ?_ h.2.2.1
    unfold holderPairNorm
    have h₁ := pairing_pullback_holderSeminormOn_le z v ((3 : ℝ) ^ (r + 1)) (1 - β) u.toFun
    have h₂ := pairing_pullback_holderSeminormOn_le z v ((3 : ℝ) ^ (r + 1)) (1 - β)
      (HilbertVec.ofVec ∘ F)
    have h₂' : pairingHolderSeminormOn U (1 - β) (HilbertVec.ofVec ∘ fun x => F (x + v)) ≤
        pairingHolderSeminormOn V (1 - β) (HilbertVec.ofVec ∘ F) := h₂
    exact add_le_add (by gcongr) (by gcongr)
  · intro w
    let w' := (w.translate v).castDomain hUV
    have hw (x : Vec d) : w'.toH1Function.grad (x + v) = w.toH1Function.grad x := by
      simp only [w', H10Function.castDomain_toH1Function_grad, H10Function.translate_toH1Function,
        H1Function.translate_grad, add_sub_cancel_right]
    have hwsol : IsDivFormWeakSolutionOn (fun x => ν • (1 : Mat d) + pairingSkewExtension k x)
        V u F := h.2.2.2
    have he := hwsol w' 
    change (∫ x in V, _) = - (∫ x in V, _) at he
    rw [← congrArg volume.restrict hUV, ← setIntegral_comp_addRight_translateSet,
      ← setIntegral_comp_addRight_translateSet] at he
    simp_rw [hw] at he
    change (∫ x in U, _) = - (∫ x in U, _)
    rw [pairing_pullback_h1_grad]
    have hU : MeasurableSet U := MeasurableSet.pi (to_countable _) fun _ _ => measurableSet_Ioo
    refine (setIntegral_congr_fun hU fun x hx => ?_).trans he
    have hh := hk x hx
    change vecDot (matVecMul (ν • (1 : Mat d) + pairingSkewExtension k' x)
      (u.grad (x + v))) (w.toH1Function.grad x) =
      vecDot (matVecMul (ν • (1 : Mat d) + pairingSkewExtension k (x + v))
      (u.grad (x + v))) (w.toH1Function.grad x)
    rw [hh]

private theorem pairingSkewExtension_adjoint {U : Set (Vec d)} (k : PairingSkewField U) (x : Vec d) :
    pairingSkewExtension (pairingAdjoint k) x = -pairingSkewExtension k x := by
  classical
  by_cases hx : x ∈ closure U <;> simp [pairingSkewExtension, pairingAdjoint, hx]

/-- Pulling back both weak solutions, both loads and the test by the same
translation preserves each pairing value. -/
theorem localPairingScore_translate_le (r : ℤ) (β ν s : ℝ) (z v : Vec d)
    (k : PairingSkewField (openCube (z + v) ((3 : ℝ) ^ (r + 1))))
    (k' : PairingSkewField (openCube z ((3 : ℝ) ^ (r + 1))))
    (hk : ∀ x ∈ openCube z ((3 : ℝ) ^ (r + 1)),
      pairingSkewExtension k (x + v) = pairingSkewExtension k' x) :
    localPairingScore r β ν s (z + v) k ≤ localPairingScore r β ν s z k' := by
  rw [localPairingScore_eq_iSup_ambient, localPairingScore_eq_iSup_ambient]
  refine iSup_le fun φ => iSup_le fun u => iSup_le fun w => ?_
  let φ' : {f // IsLocalPairingTest r (openCube z ((3 : ℝ) ^ r)) f} :=
    ⟨fun x => φ.1 (x + v), pairing_pullback_test r z v φ.2⟩
  let u' : LocalPairingSolution r β ν s k' :=
    ⟨⟨pairing_pullback_h1 r z v u.1.1, fun x => u.1.2 (x + v)⟩,
      pairing_pullback_solution r β ν s z v hk u.2⟩
  have hkadj : ∀ x ∈ openCube z ((3 : ℝ) ^ (r + 1)),
      pairingSkewExtension (pairingAdjoint k) (x + v) =
        pairingSkewExtension (pairingAdjoint k') x := by
    intro x hx
    rw [pairingSkewExtension_adjoint, pairingSkewExtension_adjoint, hk x hx]
  let w' : LocalPairingSolution r β ν s (pairingAdjoint k') :=
    ⟨⟨pairing_pullback_h1 r z v w.1.1, fun x => w.1.2 (x + v)⟩,
      pairing_pullback_solution r β ν s z v hkadj w.2⟩
  refine le_iSup_of_le φ' (le_iSup_of_le u' (le_iSup_of_le w' ?_))
  change ENNReal.ofReal ((ν / s) * |(volume (openCube (z + v) ((3 : ℝ) ^ r))).toReal⁻¹ *
    (∫ x in openCube (z + v) ((3 : ℝ) ^ r), φ.1 x * vecDot (u.1.1.grad x) (w.1.1.grad x))|) ≤
    ENNReal.ofReal ((ν / s) * |(volume (openCube z ((3 : ℝ) ^ r))).toReal⁻¹ *
    (∫ x in openCube z ((3 : ℝ) ^ r),
      φ.1 (x + v) * vecDot ((pairing_pullback_h1 r z v u.1.1).grad x)
        ((pairing_pullback_h1 r z v w.1.1).grad x))|)
  simp only [pairing_pullback_h1_grad]
  have hi := setIntegral_comp_addRight_translateSet v (openCube z ((3 : ℝ) ^ r))
    (fun x => φ.1 x * vecDot (u.1.1.grad x) (w.1.1.grad x))
  rw [pairing_translate_openCube z v] at hi
  rw [hi]
  have hvol := volume_translateSet_eq v (openCube z ((3 : ℝ) ^ r))
  rw [pairing_translate_openCube z v] at hvol
  rw [hvol]

end SpontaneousStochasticity.Pairing
