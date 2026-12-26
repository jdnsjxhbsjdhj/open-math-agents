import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1
import Mathlib
/-!
Sum the smooth partition and absorb its logarithmic length.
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
namespace H1Head.Pascadi.WattReturn
end H1Head.Pascadi.WattReturn
namespace H1Spectrum
end H1Spectrum
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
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
end
section
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5
open H1Head.Pascadi.Additive
def width (i : ℕ) := (5/4:ℝ)^i
def ramp (x : ℝ) := Real.smoothTransition (5*x-4)
def ridge (x : ℝ) := ramp x-ramp (x/(5/4))
def bump (x : ℝ) : ℂ := ridge x
theorem width_pos (i : ℕ) : 0 < width i := by unfold width; positivity
theorem width_succ (i : ℕ) : width (i+1) = width i*(5/4) := pow_succ _ _
theorem ramp_zero {x : ℝ} (hx : x ≤ 4/5) : ramp x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith only [hx])
theorem ramp_one {x : ℝ} (hx : 1 ≤ x) : ramp x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith only [hx])
theorem bump_sum {x : ℝ} {N : ℕ} (hx : 1 ≤ x) (hN : x ≤ 4/5*width N) :
    (∑ i ∈ range N, bump (x/width i)) = 1 := by
  have he (i : ℕ) : bump (x/width i) =
      (ramp (x/width i):ℂ)-(ramp (x/width (i+1)):ℂ) := by
    rw [bump,ridge,Complex.ofReal_sub,width_succ,div_mul_eq_div_div]
  simp_rw [he]
  rw [sum_range_sub' (fun i => (ramp (x/width i):ℂ)),ramp_zero ((div_le_iff₀ (width_pos N)).mpr hN)]
  simp [width,ramp_one hx]
end H1Head.Pascadi.W5
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5
open H1Head.Pascadi.Additive
structure Cover (X : ℝ) (N : ℕ) : Prop where
  low : 1 ≤ X
  high : X ≤ 4/5*width N
  before : ∀ i ∈ range N, 4/5*width i < X
theorem exists_cover {X : ℝ} (hx : 1 ≤ X) : ∃ N, Cover X N := by
  have h : ∃ i : ℕ, X ≤ 4/5*width i := by
    obtain ⟨i,hi⟩ := pow_unbounded_of_one_lt (5/4*X) (by norm_num : (1:ℝ) < 5/4)
    exact ⟨i,by unfold width; linarith only [hi]⟩
  classical
  exact ⟨Nat.find h,hx,Nat.find_spec h,fun i hi => lt_of_not_ge (Nat.find_min h (mem_range.mp hi))⟩
theorem Cover.count {X : ℝ} {N : ℕ} (c : Cover X N) :
    (N:ℝ) ≤ 1+log (5/4*X)/log (5/4) := by
  have hl : 0 < log (5/4:ℝ) := log_pos (by norm_num)
  cases N with
  | zero =>
    have hh := log_nonneg (show (1:ℝ) ≤ 5/4*X by linarith only [c.low])
    rw [Nat.cast_zero]
    positivity
  | succ N =>
    have hh : width N ≤ 5/4*X := by linarith only [c.before N (mem_range.mpr (Nat.lt_succ_self _))]
    have ht := Real.log_le_log (width_pos N) hh
    rw [width,Real.log_pow] at ht
    rw [Nat.cast_succ,add_comm (N:ℝ)]
    exact add_le_add le_rfl ((le_div_iff₀ hl).mpr ht)
end H1Head.Pascadi.W5
end
end
end
/- H1AddScalePriceReturn -/
section
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5.Third.Scale
open H1Head.Pascadi.Additive
open H1Head.Pascadi.WattReturn H1Head.BFI
open scoped Classical
variable {L I B C W R N X E : ℝ}
theorem log_fifth : (1:ℝ)/5 ≤ log (5/4) := by
  have ht := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (5/4:ℝ)⁻¹)
  rw [log_inv] at ht
  norm_num at ht
  linarith only [ht]
end H1Head.Pascadi.W5.Third.Scale
end
end
open Filter Finset Real
open scoped ArithmeticFunction.zeta BigOperators Classical Topology FourierTransform ComplexConjugate
open scoped ContDiff
open H1Head.Pascadi.W5 H1Head.Pascadi.W5.Third.Scale
noncomputable section
set_option maxHeartbeats 3200000 in
theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro n hn
  let η : ℝ := 2/(n:ℝ)
  have hη : 0 < η := by unfold η; positivity
  let e₀ : ℝ := max 6 (1+12*η⁻¹)
  filter_upwards [eventually_ge_atTop (2:ℝ),
    (tendsto_rpow_atTop hη).eventually_ge_atTop e₀] with x hx hX₀
  intro E P Q S T A M D K b hM hD hShelf
  have hX : 1 ≤ x := (by norm_num : (1:ℝ)≤2).trans hx
  have hX₁ : 1 ≤ x^η := one_le_rpow hX hη.le
  have he : 6 ≤ E := ((le_max_left _ _).trans hX₀).trans (le_self_pow₀ hX₁ (by decide))
  have hLogX : 1+log (x^12) ≤ E := by
    rw [Real.log_pow]
    have hh := mul_le_mul_of_nonneg_left (Real.log_le_rpow_div (zero_le_one.trans hX) hη)
      (by norm_num : (0:ℝ)≤12)
    simp only [div_eq_mul_inv] at hh
    calc
      _ ≤ (1+12*η⁻¹)*x^η := by norm_num only [Nat.cast_ofNat]; linarith only [hh,hX₁]
      _ ≤ _ := (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hX₀) (zero_le_one.trans hX₁)).trans_eq (sq _).symm
  by_cases h0 : M = 0
  · subst M
    have hK : K = ∅ := by simp [K]
    simp only [hK,sum_empty,sum_const_zero,norm_zero]
    positivity
  have h1 : (1:ℝ) ≤ M := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
  obtain ⟨N,hN⟩ := exists_cover h1
  have hcount : (N:ℝ) ≤ E^2 := by
    have h₂ : (5/4:ℝ)*M ≤ x^12 := by
      calc
        _ ≤ (5/4:ℝ)*x := mul_le_mul_of_nonneg_left hM (by norm_num)
        _ ≤ x^2 := by
          rw [pow_two]
          exact mul_le_mul_of_nonneg_right (by linarith only [hx]) (zero_le_one.trans hX)
        _ ≤ _ := pow_le_pow_right₀ hX (by decide)
    have hl := log_le_log (by positivity : 0 < (5/4:ℝ)*M) h₂
    have hlog : log ((5/4:ℝ)*M)/log (5/4) ≤ 5*E := by
      refine (div_le_iff₀ (log_pos (by norm_num : (1:ℝ)<5/4))).mpr ?_
      have h' : E ≤ (5*E)*log (5/4) := by
        calc
          _ = (5*E)*(1/5) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left log_fifth (by positivity)
      exact hl.trans ((by linarith only [hLogX] : log (x^12)≤E).trans h')
    calc
      _ ≤ 1+log ((5/4:ℝ)*M)/log (5/4) := hN.count
      _ ≤ 1+5*E := add_le_add le_rfl hlog
      _ ≤ 6*E := by linarith only [he]
      _ ≤ _ := (mul_le_mul_of_nonneg_right he (by positivity)).trans_eq (sq _).symm
  have hMass (h : ℤ) (hh : h ∈ K) : (∑ i∈range N,b i h) = 1 := by
    have hne : h ≠ 0 := (mem_erase.mp hh).1
    have hl : 1 ≤ (h.natAbs:ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hne
    have hh' : h ∈ indices 1 M := by
      simpa only [K,indices,one_mul] using (mem_erase.mp hh).2
    have hu : (h.natAbs:ℝ) ≤ (M:ℝ) := by
      exact_mod_cast (show h.natAbs ≤ M by simpa only [one_mul] using indices_iff.mp hh')
    exact bump_sum hl (hu.trans hN.high)
  have eq : (∑ f∈S,∑ p∈T,∑ h∈K,A f p h) =
      ∑ i∈range N,∑ f∈S,∑ p∈T,∑ h∈K,A f p h*b i h := by
    calc
      _ = ∑ f∈S,∑ p∈T,∑ h∈K,∑ i∈range N,A f p h*b i h := by
        refine sum_congr rfl fun f _ => sum_congr rfl fun p _ => sum_congr rfl fun h hh => ?_
        rw [← mul_sum,hMass h hh,mul_one]
      _ = _ := by simp_rw [sum_comm (t := range N)]
  rw [eq]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun i hi => hShelf i (hN.before i hi)).trans ?_)
  rw [sum_const,card_range,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hcount hD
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
