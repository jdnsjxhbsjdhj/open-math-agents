import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1
import Mathlib
/-!
The broad fourth moment follows by grouping indices by their common divisor.
The following source fragments have been selected in dependency order, with local
scope and explicit hypotheses for the preceding estimates. Adapted in part from
Bombieri-Vinogradov in Lean 0.1.4 and goldbach-lean at 9d4c3a4 (Apache-2.0).
-/
namespace H1.ShortC2
end H1.ShortC2
namespace H1Head.BFI
end H1Head.BFI
namespace H1Head.Pascadi.Additive
end H1Head.Pascadi.Additive
namespace H1Spectrum
end H1Spectrum
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
/- H1AddThinWattReturn -/
section
section
noncomputable section
open Finset Real H1Spectrum H1.ShortC2 H1Head.BFI
open scoped InnerProductSpace ContDiff ComplexConjugate Topology
namespace H1Head.Pascadi.WattReturn
structure Marks where
  S : Finset ℕ
  H : Finset ℤ
  L : ℕ
  U : ℕ
  lower : ℤ
  width : ℕ
end H1Head.Pascadi.WattReturn
end
end
end
/- H1AddThinSmoothReturn -/
section
section
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5
open H1Head.Pascadi.Additive
def indices (n R : ℕ) := Icc (-((n*R:ℕ):ℤ)) ((n*R:ℕ):ℤ)
theorem indices_iff {n R : ℕ} {k : ℤ} : k ∈ indices n R ↔ k.natAbs ≤ n*R := by
  rw [indices,mem_Icc]
  omega
end H1Head.Pascadi.W5
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5
open H1Head.Pascadi.Additive
variable {c : ℕ} [NeZero c]
def reciprocal (a f b : ℤ) (S : Finset ℕ) (H : Finset ℤ) (w : ℕ → ℂ) (v : ℤ → ℂ)
    (c : ℕ) [NeZero c] :=
  ∑ s ∈ S, ∑ i ∈ H, if s.Coprime a.natAbs ∧ c.Coprime s then
    conj (w s)*v i*ZMod.stdAddChar ((a:ZMod c)*(i:ZMod c)*(f:ZMod c)*((b:ZMod c)*(s:ZMod c))⁻¹) else 0
def raw (a f : ℤ) (S : Finset ℕ) (H T : Finset ℤ) (w : ℕ → ℂ) (v : ℤ → ℂ)
    (c : ℕ) :=
  if hc : c = 0 then (0:ℝ) else
    letI : NeZero c := ⟨hc⟩
    ∑ b ∈ T, if IsUnit (b:ZMod c) ∧ IsUnit (f:ZMod c) then
      ‖reciprocal a f b S H w v c‖^2 else 0
end H1Head.Pascadi.W5
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5
open H1Head.Pascadi.Additive
def squares (a : ℤ) (S : Finset ℕ) (H T F : Finset ℤ) (Q : Finset ℕ)
    (w : ℕ → ℂ) (v : ℤ → ℂ) (u : ℤ → ℝ) (g : ℕ → ℝ) :=
  ∑ c ∈ Q, g c*∑ f ∈ F, u f*raw a f S H T w v c
end H1Head.Pascadi.W5
end
end
end
/- H1AddThinFourthReturn -/
section
section
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5
open H1Head.Pascadi.Additive
open WattReturn
def ModulusProfile (g : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ g ∧ (∀ x ∉ Set.Icc (1/2:ℝ) 4, g x = 0) ∧
    (∀ x : ℝ, 0 ≤ g x) ∧ (∀ x : ℝ, x*g x ≤ 1)
end H1Head.Pascadi.W5
end
end
section
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5
open H1Head.Pascadi.Additive
variable {c d : ℕ}
theorem reduce_unit {b : ℤ} (hb : IsUnit (b:ZMod (d*c))) : IsUnit (b:ZMod c) := by
  simpa only [map_intCast] using hb.map (ZMod.castHom (dvd_mul_left c d) (ZMod c))
variable [NeZero c] [NeZero (d*c)]
theorem reduce_char (x : ZMod (d*c)) :
    ZMod.stdAddChar ((d:ZMod (d*c))*x) =
      ZMod.stdAddChar (ZMod.castHom (dvd_mul_left c d) (ZMod c) x) := by
  have hd : d ≠ 0 := left_ne_zero_of_mul (NeZero.ne (d*c))
  obtain ⟨k,rfl⟩ := ZMod.intCast_surjective x
  rw [map_intCast,← Int.cast_natCast,← Int.cast_mul,ZMod.stdAddChar_coe,ZMod.stdAddChar_coe]
  apply congrArg Complex.exp
  have hc' : (c:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne c)
  have hd' : (d:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  push_cast
  field_simp
theorem reduce_phase {b : ℤ} (hb : IsUnit (b:ZMod (d*c)))
    {s : ℕ} (hs : (d*c).Coprime s) (a i f : ℤ) :
    ZMod.stdAddChar ((a:ZMod (d*c))*(i:ZMod (d*c))*((d*f:ℤ):ZMod (d*c))*
      ((b:ZMod (d*c))*(s:ZMod (d*c)))⁻¹) =
    ZMod.stdAddChar ((a:ZMod c)*(i:ZMod c)*(f:ZMod c)*((b:ZMod c)*(s:ZMod c))⁻¹) := by
  let φ := ZMod.castHom (dvd_mul_left c d) (ZMod c)
  have hu := hb.mul ((ZMod.isUnit_iff_coprime s (d*c)).mpr hs.symm)
  have he : φ (((b:ZMod (d*c))*(s:ZMod (d*c)))⁻¹) = ((b:ZMod c)*(s:ZMod c))⁻¹ := by
    symm
    apply ZMod.inv_eq_of_mul_eq_one
    simpa only [map_mul,map_intCast,map_natCast,map_one] using congrArg φ (ZMod.mul_inv_of_unit _ hu)
  rw [Int.cast_mul,Int.cast_natCast]
  rw [show (a:ZMod (d*c))*(i:ZMod (d*c))*((d:ZMod (d*c))*(f:ZMod (d*c)))*
      ((b:ZMod (d*c))*(s:ZMod (d*c)))⁻¹ =
      (d:ZMod (d*c))*((a:ZMod (d*c))*(i:ZMod (d*c))*(f:ZMod (d*c))*
      ((b:ZMod (d*c))*(s:ZMod (d*c)))⁻¹) by ring,reduce_char]
  change ZMod.stdAddChar (φ _) = _
  rw [map_mul φ,he,map_mul φ,map_mul φ,map_intCast,map_intCast,map_intCast]
def mask (d : ℕ) (w : ℕ → ℂ) (s : ℕ) := if d.Coprime s then w s else 0
theorem reduce_reciprocal {b : ℤ} (hb : IsUnit (b:ZMod (d*c)))
    (a f : ℤ) (S : Finset ℕ) (H : Finset ℤ) (w : ℕ → ℂ) (v : ℤ → ℂ) :
    reciprocal a (d*f) b S H w v (d*c) = reciprocal a f b S H (mask d w) v c := by
  unfold reciprocal
  refine sum_congr rfl fun s _ => sum_congr rfl fun i _ => ?_
  by_cases hu : d.Coprime s
  · by_cases ht : c.Coprime s
    · rw [reduce_phase hb (Nat.coprime_mul_iff_left.mpr ⟨hu,ht⟩),mask,if_pos hu]
      by_cases h₀ : s.Coprime a.natAbs
      · rw [if_pos ⟨h₀,Nat.coprime_mul_iff_left.mpr ⟨hu,ht⟩⟩,if_pos ⟨h₀,ht⟩]
      · rw [if_neg (fun h => h₀ h.1),if_neg (fun h => h₀ h.1)]
    · simp [Nat.coprime_mul_iff_left,ht]
  · simp [mask,Nat.coprime_mul_iff_left,hu]
end H1Head.Pascadi.W5
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5
open H1Head.Pascadi.Additive
def before (a f : ℤ) (S : Finset ℕ) (H T : Finset ℤ) (w : ℕ → ℂ) (v : ℤ → ℂ)
    (c : ℕ) :=
  if hc : c = 0 then (0:ℝ) else
    letI : NeZero c := ⟨hc⟩
    ∑ b ∈ T, if IsUnit (b:ZMod c) then ‖reciprocal a f b S H w v c‖^2 else 0
theorem before_pos (a f : ℤ) (S : Finset ℕ) (H T : Finset ℤ) (w : ℕ → ℂ) (v : ℤ → ℂ)
    (c : ℕ) : 0 ≤ before a f S H T w v c := by
  unfold before
  split
  · exact le_rfl
  · exact sum_nonneg (fun _ _ => by split <;> positivity)
theorem raw_pos (a f : ℤ) (S : Finset ℕ) (H T : Finset ℤ) (w : ℕ → ℂ) (v : ℤ → ℂ)
    (c : ℕ) : 0 ≤ raw a f S H T w v c := by
  unfold raw
  split
  · exact le_rfl
  · exact sum_nonneg (fun _ _ => by split <;> positivity)
theorem abs_unit {c : ℕ} {f : ℤ} (h : f.natAbs.Coprime c) : IsUnit (f:ZMod c) := by
  have h₀ := (ZMod.isUnit_iff_coprime f.natAbs c).mpr h
  have he : (f.natAbs:ZMod c) = ((|f|:ℤ):ZMod c) := by rw [← Int.natCast_natAbs,Int.cast_natCast]
  rw [he] at h₀
  rcases le_total 0 f with hf|hf
  · rwa [abs_of_nonneg hf] at h₀
  · rw [abs_of_nonpos hf,Int.cast_neg] at h₀
    simpa only [neg_neg] using h₀.neg
theorem before_le {c d : ℕ} (hc : 0 < c) (hd : 0 < d) {f : ℤ} (hf : f.natAbs.Coprime c)
    (a : ℤ) (S : Finset ℕ) (H T : Finset ℤ) (w : ℕ → ℂ) (v : ℤ → ℂ) :
    before a (d*f) S H T w v (d*c) ≤ raw a f S H T (mask d w) v c := by
  have hcd := Nat.mul_pos hd hc
  let : NeZero c := ⟨hc.ne'⟩
  let : NeZero (d*c) := ⟨hcd.ne'⟩
  rw [before,raw,dif_neg hcd.ne',dif_neg hc.ne']
  refine sum_le_sum fun b _ => ?_
  by_cases hb : IsUnit (b:ZMod (d*c))
  · rw [if_pos hb,if_pos ⟨reduce_unit hb,abs_unit hf⟩,reduce_reciprocal hb]
  · rw [if_neg hb]
    split <;> positivity
end H1Head.Pascadi.W5
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5
open H1Head.Pascadi.Additive
abbrev Index := ℕ × ℤ
abbrev Tag := ℕ × Index
def divisor (i : Index) := i.2.natAbs.gcd i.1
def reduce (i : Index) : Tag := (divisor i,i.1/divisor i,i.2/(divisor i:ℤ))
def restore (p : Tag) : Index := (p.1*p.2.1,p.1*p.2.2)
theorem restore_reduce (i : Index) : restore (reduce i) = i := by
  have hf : (divisor i:ℤ) ∣ i.2 := Int.natAbs_dvd_natAbs.mp
    (by rw [Int.natAbs_natCast];exact Nat.gcd_dvd_left _ _)
  exact Prod.ext (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)) (Int.mul_ediv_cancel' hf)
theorem reduce_inj : Function.Injective reduce := Function.LeftInverse.injective restore_reduce
theorem reduced_conditions (i : Index) (hc : 0 < i.1) :
    0 < (reduce i).1 ∧ 0 < (reduce i).2.1 ∧ (reduce i).2.2.natAbs.Coprime (reduce i).2.1 := by
  have hp : 0 < divisor i := Nat.gcd_pos_of_pos_right _ hc
  have he : (reduce i).1*(reduce i).2.1 = i.1 := congrArg Prod.fst (restore_reduce i)
  have hf : (divisor i:ℤ) ∣ i.2 := Int.natAbs_dvd_natAbs.mp
    (by rw [Int.natAbs_natCast];exact Nat.gcd_dvd_left _ _)
  refine ⟨hp,Nat.pos_of_ne_zero (fun h => hc.ne' (by rw [← he,h,mul_zero])),?_⟩
  change (i.2/(divisor i:ℤ)).natAbs.Coprime (i.1/divisor i)
  rw [Int.natAbs_ediv_of_dvd hf,Int.natAbs_natCast]
  exact Nat.coprime_div_gcd_div_gcd hp
theorem divisor_le (i : Index) (hf : i.2 ≠ 0) : divisor i ≤ i.2.natAbs :=
  Nat.le_of_dvd (Int.natAbs_pos.mpr hf) (Nat.gcd_dvd_left _ _)
theorem reduced_before (i : Index) (hc : 0 < i.1) (a : ℤ) (S : Finset ℕ)
    (H T : Finset ℤ) (w : ℕ → ℂ) (v : ℤ → ℂ) :
    before a i.2 S H T w v i.1 ≤
      raw a (reduce i).2.2 S H T (mask (reduce i).1 w) v (reduce i).2.1 := by
  obtain ⟨hd,hq,hf⟩ := reduced_conditions i hc
  have h := before_le hq hd hf a S H T w v
  have h₁ : (reduce i).1*(reduce i).2.1 = i.1 := congrArg Prod.fst (restore_reduce i)
  have h₂ : ((reduce i).1:ℤ)*(reduce i).2.2 = i.2 := congrArg Prod.snd (restore_reduce i)
  rwa [h₁,h₂] at h
end H1Head.Pascadi.W5
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5
open H1Head.Pascadi.Additive
def fourth (a : ℤ) (S : Finset ℕ) (H T F : Finset ℤ) (Q : Finset ℕ)
    (w : ℕ → ℂ) (v : ℤ → ℂ) (p : ℕ → ℤ → ℝ) :=
  ∑ c ∈ Q, ∑ f ∈ F, p c f*before a f S H T w v c
def tile (D : Finset ℕ) (Q : ℕ → Finset ℕ) (F : ℕ → Finset ℤ) :=
  D.biUnion fun d => (Q d ×ˢ F d).image (fun i => (d,i))
theorem mem_tile {D : Finset ℕ} {Q : ℕ → Finset ℕ} {F : ℕ → Finset ℤ} (y : Tag) :
    y ∈ tile D Q F ↔ y.1 ∈ D ∧ y.2.1 ∈ Q y.1 ∧ y.2.2 ∈ F y.1 := by
  obtain ⟨d,c,f⟩ := y
  simp [tile]
theorem tile_sum (D : Finset ℕ) (Q : ℕ → Finset ℕ) (F : ℕ → Finset ℤ) (A : Tag → ℝ) :
    (∑ x ∈ tile D Q F, A x) = ∑ d ∈ D, ∑ c ∈ Q d, ∑ f ∈ F d, A (d,c,f) := by
  unfold tile
  rw [sum_biUnion]
  · refine sum_congr rfl fun d _ => ?_
    rw [sum_image (show Set.InjOn (fun i : Index => (d,i)) ↑(Q d ×ˢ F d) from
      fun _ _ _ _ h => congrArg Prod.snd h),sum_product]
  · intro d _ e _ hde
    apply disjoint_left.mpr
    intro y hy hy'
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    obtain ⟨j,_,h⟩ := mem_image.mp hy'
    exact hde (congrArg Prod.fst h.symm)
structure Tiles (Q : Finset ℕ) (F : Finset ℤ) (p : ℕ → ℤ → ℝ) where
  D : Finset ℕ
  moduli : ℕ → Finset ℕ
  freq : ℕ → Finset ℤ
  u : ℕ → ℤ → ℝ
  g : ℕ → ℕ → ℝ
  pos : ∀ d ∈ D, 0 < d
  left : ∀ d ∈ D, ∀ c ∈ moduli d, 0 ≤ g d c
  right : ∀ d ∈ D, ∀ f ∈ freq d, 0 ≤ u d f
  cover : ∀ i ∈ Q ×ˢ F, reduce i ∈ tile D moduli freq
  weight : ∀ i ∈ Q ×ˢ F, p i.1 i.2 ≤ g (reduce i).1 (reduce i).2.1*u (reduce i).1 (reduce i).2.2
theorem fourth_le {Q : Finset ℕ} {F : Finset ℤ} {p : ℕ → ℤ → ℝ} (hQ : ∀ c ∈ Q, 0 < c)
    (t : Tiles Q F p) (a : ℤ) (S : Finset ℕ) (H T : Finset ℤ) (w : ℕ → ℂ) (v : ℤ → ℂ) :
    fourth a S H T F Q w v p ≤
      ∑ d ∈ t.D, squares a S H T (t.freq d) (t.moduli d) (mask d w) v (t.u d) (t.g d) := by
  let L (y : Tag) := t.g y.1 y.2.1*t.u y.1 y.2.2
  let A (y : Tag) := L y*raw a y.2.2 S H T (mask y.1 w) v y.2.1
  have hL (y : Tag) (hy : y ∈ tile t.D t.moduli t.freq) : 0 ≤ L y := by
    obtain ⟨hd,hc,hf⟩ := (mem_tile y).mp hy
    exact mul_nonneg (t.left _ hd _ hc) (t.right _ hd _ hf)
  have hsub : (Q ×ˢ F).image reduce ⊆ tile t.D t.moduli t.freq := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact t.cover i hi
  calc
    _ ≤ ∑ i ∈ Q ×ˢ F, A (reduce i) := by
      rw [fourth,sum_product]
      refine sum_le_sum fun c hc => sum_le_sum fun f hf => ?_
      have hi : (c,f) ∈ Q ×ˢ F := mem_product.mpr ⟨hc,hf⟩
      exact mul_le_mul (t.weight _ hi) (reduced_before (c,f) (hQ _ hc) a S H T w v)
        (before_pos _ _ _ _ _ _ _ _) (hL _ (t.cover _ hi))
    _ = ∑ y ∈ (Q ×ˢ F).image reduce, A y := (sum_image reduce_inj.injOn).symm
    _ ≤ ∑ y ∈ tile t.D t.moduli t.freq, A y := sum_le_sum_of_subset_of_nonneg hsub
      (fun y hy _ => mul_nonneg (hL _ hy) (raw_pos _ _ _ _ _ _ _ _))
    _ = _ := by
      rw [tile_sum]
      simp only [A,L,squares,mul_sum,mul_assoc]
end H1Head.Pascadi.W5
end
end
end
/- H1AddThinUniformReturn -/
section
section
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5
open H1Head.Pascadi.Additive
def pad (x : ℝ) := Real.smoothTransition (2*x-1)*Real.smoothTransition ((4-x)/2)/4
theorem pad_one {x : ℝ} (h : x ∈ Set.Icc (1:ℝ) 2) : 4*pad x = 1 := by
  have hl : 1 ≤ 2*x-1 := by linarith only [h.1]
  have hu : 1 ≤ (4-x)/2 := by linarith only [h.2]
  rw [pad,Real.smoothTransition.one_of_one_le hl,Real.smoothTransition.one_of_one_le hu]
  norm_num
theorem pad_profile : ModulusProfile pad := by
  have hs : ∀ x ∉ Set.Icc (1/2:ℝ) 4, pad x = 0 := by
    intro x h
    rcases lt_or_ge x (1/2) with h₁|h₁
    · rw [pad,Real.smoothTransition.zero_of_nonpos (show 2*x-1 ≤ 0 by linarith),zero_mul,zero_div]
    have h₂ : 4 < x := lt_of_not_ge (fun hx => h ⟨h₁,hx⟩)
    rw [pad,Real.smoothTransition.zero_of_nonpos (show (4-x)/2 ≤ 0 by linarith),mul_zero,zero_div]
  have hp (x : ℝ) : 0 ≤ pad x := div_nonneg
    (mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)) (by norm_num)
  refine ⟨?_,hs,hp,?_⟩
  · have h₁ : ContDiff ℝ ∞ (fun x : ℝ => Real.smoothTransition (2*x-1)) :=
      Real.smoothTransition.contDiff.comp (show ContDiff ℝ ∞ (fun x : ℝ => 2*x-1) by fun_prop)
    have h₂ : ContDiff ℝ ∞ (fun x : ℝ => Real.smoothTransition ((4-x)/2)) :=
      Real.smoothTransition.contDiff.comp (show ContDiff ℝ ∞ (fun x : ℝ => (4-x)/2) by fun_prop)
    exact (h₁.mul h₂).div_const _
  · intro x
    by_cases h : x ∈ Set.Icc (1/2:ℝ) 4
    · refine (mul_le_mul_of_nonneg_right h.2 (hp x)).trans ?_
      rw [pad,mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0)]
      exact mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.le_one _)
    · simp [hs _ h]
def low (C : ℝ) := ⌈C/2⌉₊
def top (C : ℝ) := ⌊4*C⌋₊
def mods (C : ℝ) := Icc (low C) (top C)
def band (W : ℝ) : Finset ℤ :=
  (indices 1 ⌊5/4*W⌋₊).filter fun f => W ≤ (f.natAbs:ℝ)
theorem mem_mods {C : ℝ} (hc : 0 < C) (c : ℕ) :
    c ∈ mods C ↔ (c:ℝ)/C ∈ Set.Icc (1/2:ℝ) 4 := by
  rw [mods,mem_Icc,low,top,Nat.ceil_le,Nat.le_floor_iff (by positivity),Set.mem_Icc,
    le_div_iff₀ hc,div_le_iff₀ hc,one_div,inv_mul_eq_div]
theorem mem_band {W : ℝ} (hw : 0 < W) (f : ℤ) :
    f ∈ band W ↔ (f.natAbs:ℝ) ∈ Set.Icc W (5/4*W) := by
  rw [band,mem_filter,indices_iff,one_mul,Nat.le_floor_iff (by positivity),Set.mem_Icc,and_comm]
theorem band_ne {W : ℝ} (hw : 0 < W) {f : ℤ} (hf : f ∈ band W) : f ≠ 0 := by
  have he := hw.trans_le ((mem_band hw f).mp hf).1
  rintro rfl
  norm_num at he
end H1Head.Pascadi.W5
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5
open H1Head.Pascadi.Additive
def divisors (W : ℝ) := Icc 1 ⌊5/4*W⌋₊
def OnBox (Q : Finset ℕ) (F : Finset ℤ) (C W : ℝ) : Prop :=
  (∀ c ∈ Q, (c:ℝ)/C ∈ Set.Icc (1:ℝ) 2) ∧ F ⊆ band W
variable {Q : Finset ℕ} {F : Finset ℤ} {C W : ℝ}
theorem OnBox.pos (h : OnBox Q F C W) (hc : 0 < C) (c : ℕ) (hu : c ∈ Q) : 0 < c := by
  have hh := (le_div_iff₀ hc).mp (h.1 c hu).1
  rw [one_mul] at hh
  exact Nat.cast_pos.mp (hc.trans_le hh)
theorem OnBox.reduce_data (h : OnBox Q F C W) (hc : 0 < C) (hw : 0 < W)
    (i : Index) (hi : i ∈ Q ×ˢ F) :
    (reduce i).1 ∈ divisors W ∧
    ((reduce i).2.1:ℝ)/(C/(reduce i).1) ∈ Set.Icc (1:ℝ) 2 ∧
    (reduce i).2.2 ∈ band (W/(reduce i).1) := by
  obtain ⟨hu,hf⟩ := mem_product.mp hi
  have hd := (reduced_conditions i (h.pos hc _ hu)).1
  have hd' : (0:ℝ) < (reduce i).1 := Nat.cast_pos.mpr hd
  have hf' := (mem_band hw _).mp (h.2 hf)
  have h₁ : (reduce i).1*(reduce i).2.1 = i.1 := congrArg Prod.fst (restore_reduce i)
  have h₂ : ((reduce i).1:ℤ)*(reduce i).2.2 = i.2 := congrArg Prod.snd (restore_reduce i)
  refine ⟨mem_Icc.mpr ⟨hd,(divisor_le i (band_ne hw (h.2 hf))).trans (Nat.le_floor hf'.2)⟩,?_,?_⟩
  · rw [div_div_eq_mul_div,mul_comm,← Nat.cast_mul,h₁]
    exact h.1 _ hu
  · have hh : ((reduce i).2.2.natAbs:ℝ)*(reduce i).1 = (i.2.natAbs:ℝ) := by
      rw [← h₂,Int.natAbs_mul,Int.natAbs_natCast,Nat.cast_mul,mul_comm]
    rw [mem_band (div_pos hw hd'),Set.mem_Icc]
    exact ⟨(div_le_iff₀ hd').mpr (by rw [hh];exact hf'.1),
      by rw [← mul_div_assoc,le_div_iff₀ hd',hh];exact hf'.2⟩
def OnBox.tiles (h : OnBox Q F C W) (hc : 0 < C) (hw : 0 < W)
    {p : ℕ → ℤ → ℝ} (hp : ∀ c ∈ Q, ∀ f ∈ F, p c f ≤ 1) : Tiles Q F p where
  D := divisors W
  moduli d := mods (C/d)
  freq d := band (W/d)
  u _ _ := 1
  g d c := 4*pad ((c:ℝ)/(C/d))
  pos _ hd := (mem_Icc.mp hd).1
  left _ _ _ _ := mul_nonneg (by norm_num) (pad_profile.2.2.1 _)
  right _ _ _ _ := zero_le_one
  cover i hi := by
    obtain ⟨hd,hh,hf⟩ := h.reduce_data hc hw i hi
    have hp : 0 < (reduce i).1 := (mem_Icc.mp hd).1
    exact (mem_tile _).mpr ⟨hd,(mem_mods (by positivity) _).mpr
      ⟨by linarith only [hh.1],by linarith only [hh.2]⟩,hf⟩
  weight i hi := by
    rw [pad_one (h.reduce_data hc hw i hi).2.1,mul_one]
    exact hp _ (mem_product.mp hi).1 _ (mem_product.mp hi).2
end H1Head.Pascadi.W5
end
end
section
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5
open H1Head.Pascadi.Additive
def fullBox (m : WattReturn.Marks) (a : ℤ) (T : Finset ℤ) (w : ℕ → ℂ) (v : ℤ → ℂ)
    (C W : ℝ) :=
  squares a m.S m.H T (band W) (mods C) w v (fun _ => 1) (fun c => pad ((c:ℝ)/C))
end H1Head.Pascadi.W5
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5
open H1Head.Pascadi.Additive
def divisorLog (W : ℝ) := 1+log (⌊5/4*W⌋₊:ℝ)
theorem divisor_sum {A : ℝ} (hA : 0 ≤ A) (W : ℝ) :
    ∑ d ∈ divisors W, A/d ≤ A*divisorLog W := by
  simp only [div_eq_mul_inv A,← mul_sum]
  apply mul_le_mul_of_nonneg_left _ hA
  simpa only [divisors,divisorLog,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
    using harmonic_le_one_add_log ⌊5/4*W⌋₊
theorem fourth_reduced {Q : Finset ℕ} {F : Finset ℤ} {C W : ℝ} {p : ℕ → ℤ → ℝ}
    (h : OnBox Q F C W) (hc : 0 < C) (hw : 0 < W) (hp : ∀ c ∈ Q, ∀ f ∈ F, p c f ≤ 1)
    (m : WattReturn.Marks) (a : ℤ) (T : Finset ℤ) (w : ℕ → ℂ) (v : ℤ → ℂ) :
    fourth a m.S m.H T F Q w v p ≤
      4*∑ d ∈ divisors W, fullBox m a T (mask d w) v (C/d) (W/d) := by
  refine (fourth_le (h.pos hc) (h.tiles hc hw hp) a m.S m.H T w v).trans_eq ?_
  simp only [OnBox.tiles,fullBox,squares,mul_sum,mul_assoc]
end H1Head.Pascadi.W5
end
end
end
open Filter Finset Real
open scoped ArithmeticFunction.zeta BigOperators Classical Topology FourierTransform ComplexConjugate
open scoped ContDiff
open H1Head.Pascadi H1Head.Pascadi.W5
noncomputable section
private theorem eventuallyLogScale {n : ℕ} (hn : 0 < n) :
    ∀ᶠ x : ℝ in atTop, let E := (x^(2/(n:ℝ)))^2
    2 ≤ x ∧ 64 ≤ E ∧ 1+log (x^12) ≤ E := by
  let η : ℝ := 2/(n:ℝ)
  have hη : 0 < η := by unfold η; positivity
  let bound : ℝ := max 64 (1+12*η⁻¹)
  filter_upwards [eventually_ge_atTop (2:ℝ),
    (tendsto_rpow_atTop hη).eventually_ge_atTop bound] with x hx hbound
  intro E
  have hx' : 1 ≤ x := (by norm_num : (1:ℝ)≤2).trans hx
  have hX : 1 ≤ x^η := one_le_rpow hx' hη.le
  refine ⟨hx,((le_max_left _ _).trans hbound).trans (le_self_pow₀ hX (by decide)),?_⟩
  rw [Real.log_pow]
  have hLog := mul_le_mul_of_nonneg_left (Real.log_le_rpow_div (zero_le_one.trans hx') hη)
    (by norm_num : (0:ℝ)≤12)
  simp only [div_eq_mul_inv] at hLog
  calc
    _ ≤ (1+12*η⁻¹)*x^η := by norm_num only [Nat.cast_ofNat]; linarith only [hLog,hX]
    _ ≤ E := (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hbound) (zero_le_one.trans hX)).trans_eq (sq _).symm

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4500000 in
theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1.H2 := by
  intro n hn ψ _ _ _ _
  filter_upwards [eventuallyLogScale hn] with x hg
  intro D E L Z A a S T N R q H θ C W J Y B r
  intro hL hZ hA hA' hS hS' ha hH hH' hY hθ hN hR hq hqN hB hNX hRX hE hLX h₁ h₂ h₃ h₄
  intro hC hW hT u hu U R₀ p D₀ M hM Q F hQ hF
  have hE₀ : 64 ≤ E := hg.2.1
  have he : 0 < E := (by norm_num : (0:ℝ)<64).trans_le hE₀
  have hw := zero_lt_one.trans_le hW.1
  have hr : 0 < R := by linarith only [hR]
  have hL₀ : 0 < (L:ℝ) := by exact_mod_cast (show 0<L by omega)
  have hc : 0 < C := (mul_pos (mul_pos hN hr) hL₀).trans_le hC.1
  have hBox : W5.OnBox Q F C W := ⟨hQ,fun f hf => (mem_band hw f).mpr (hF f hf)⟩
  have hb : 0 ≤ R₀ := by unfold R₀; positivity
  let m : WattReturn.Marks := ⟨S,J,0,0,0,0⟩
  let v (i : ℤ) : ℂ := Y i*fourierChar (θ*i)
  have hU (e : Bool) (w : ℕ→ℂ) (c : ℕ) (f : ℤ) :
      U e w c f = if e then raw a f S J T w v c else before a f S J T w v c := by
    cases e <;> rfl
  have heq (d : ℕ) : M d = fullBox m a T (mask d u) v (C/d) (W/d) := by
    simp only [M,pad,p,fullBox,squares,m,one_mul,band,indices,one_mul,mods,low,top,
      hU,if_true]
    rw [sum_comm]
    refine sum_congr rfl fun c _ => ?_
    rw [mul_sum]
    rfl
  have hsum := fourth_reduced hBox hc hw (p := fun _ _ => 1) (fun _ _ _ _ => le_rfl) m a T u v
  have hmain := hsum.trans (mul_le_mul_of_nonneg_left ((sum_le_sum fun d hd =>
    (heq d ▸ hM d hd)).trans (divisor_sum hb W)) (by norm_num : (0:ℝ) ≤ 4))
  have hWx := hW.2.trans ((div_le_self hN.le hq).trans hNX)
  have hWl : 5/4*W ≤ x^12 := by
    have hx : 1 ≤ x := (by norm_num : (1:ℝ)≤2).trans hg.1
    calc
      _ ≤ (5/4:ℝ)*x := mul_le_mul_of_nonneg_left hWx (by norm_num)
      _ ≤ x^2 := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right (by linarith only [hg.1]) (zero_le_one.trans hx)
      _ ≤ _ := pow_le_pow_right₀ hx (by decide)
  have hLog : divisorLog W ≤ E := by
    have hfloor : (0:ℝ) < ⌊5/4*W⌋₊ := Nat.cast_pos.mpr (Nat.floor_pos.mpr (by linarith only [hW.1]))
    unfold divisorLog
    exact (add_le_add le_rfl (log_le_log hfloor ((Nat.floor_le (by positivity)).trans hWl))).trans hg.2.2
  have hen : 64*E^29 ≤ E^30 :=
    (mul_le_mul_of_nonneg_right hE₀ (by positivity : (0:ℝ) ≤ E^29)).trans_eq (pow_succ' E 29).symm
  have hBound : 4*(R₀*divisorLog W) ≤ ((E^9)⁻¹)^2*(N^2*R^2*(L:ℝ)^3) := by
    calc
      _ ≤ 4*(R₀*E) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLog hb) (by norm_num)
      _ = (64*E^29)*((E^48)⁻¹*(N^2*R^2*(L:ℝ)^3)) := by dsimp only [R₀,B]; ring
      _ ≤ (E^30)*((E^48)⁻¹*(N^2*R^2*(L:ℝ)^3)) := mul_le_mul_of_nonneg_right hen (by positivity)
      _ = _ := by field_simp [he.ne'] <;> ring
  simpa only [fourth,one_mul,m,hU,Bool.false_eq_true,if_false] using hmain.trans hBound
end

/-
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/
