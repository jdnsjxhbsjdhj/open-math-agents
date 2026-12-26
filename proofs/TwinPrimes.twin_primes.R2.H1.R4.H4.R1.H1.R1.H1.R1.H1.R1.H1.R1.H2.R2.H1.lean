import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2
import Mathlib
/- Adapted from the four exact finite character identities of Bombieri-Vinogradov in Lean (Apache-2.0).
   New application: uniform unit residue, with exact local principal subtraction (no BV theorem). -/

section
/-!
# Finite weighted Dirichlet-character orthogonality

The exact Fourier expansion retains the totient coefficient and applies
to any finite natural index set, including non-coprime indices.
-/

namespace BombieriVinogradov.DirichletCharacter

theorem sum_characters_weighted_eq_totient_mul_residue
    {N : Nat} [NeZero N] (a : Units (ZMod N))
    (s : Finset Nat) (f : Nat -> Complex) :
    Finset.sum Finset.univ (fun chi : _root_.DirichletCharacter Complex N =>
      chi (Inv.inv (a : ZMod N)) *
        Finset.sum s (fun n => f n * chi (n : ZMod N))) =
      (N.totient : Complex) *
        Finset.sum s (fun n => if (a : ZMod N) = (n : ZMod N) then f n else 0) := by
  classical
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _hn
  calc
    Finset.sum Finset.univ (fun chi : _root_.DirichletCharacter Complex N =>
        chi (Inv.inv (a : ZMod N)) * (f n * chi (n : ZMod N))) =
        f n * Finset.sum Finset.univ (fun chi : _root_.DirichletCharacter Complex N =>
          chi (Inv.inv (a : ZMod N)) * chi (n : ZMod N)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro chi _hchi
      ring
    _ = f n * (if (a : ZMod N) = (n : ZMod N) then (N.totient : Complex) else 0) := by
      rw [_root_.DirichletCharacter.sum_char_inv_mul_char_eq (R := Complex) a.isUnit]
    _ = (N.totient : Complex) *
        (if (a : ZMod N) = (n : ZMod N) then f n else 0) := by
      by_cases h : (a : ZMod N) = (n : ZMod N)
      case pos => rw [if_pos h, if_pos h]; ring
      case neg => rw [if_neg h, if_neg h]; ring

end BombieriVinogradov.DirichletCharacter
end

section
/-!
# Exact principal-character separation

The principal character is removed from the finite Fourier expansion
before estimating the centered discrepancy.
-/
open scoped Classical

namespace BombieriVinogradov.DirichletCharacter

theorem totient_mul_residue_eq_nonprincipal_add_principal
    {N : Nat} [NeZero N] (a : Units (ZMod N))
    (s : Finset Nat) (f : Nat -> Complex) :
    (N.totient : Complex) *
        Finset.sum s (fun n => if (a : ZMod N) = (n : ZMod N) then f n else 0) =
      Finset.sum (Finset.univ.erase (1 : _root_.DirichletCharacter Complex N))
        (fun chi => chi (Inv.inv (a : ZMod N)) *
          Finset.sum s (fun n => f n * chi (n : ZMod N))) +
        Finset.sum s (fun n => f n *
          (1 : _root_.DirichletCharacter Complex N) (n : ZMod N)) := by
  have hOne : (1 : _root_.DirichletCharacter Complex N)
      (Inv.inv (a : ZMod N)) = 1 := by
    rw [ZMod.inv_coe_unit]
    exact MulChar.one_apply_coe (Inv.inv a)
  have hSplit := Finset.sum_erase_add
    (Finset.univ : Finset (_root_.DirichletCharacter Complex N))
    (fun chi => chi (Inv.inv (a : ZMod N)) *
      Finset.sum s (fun n => f n * chi (n : ZMod N)))
    (Finset.mem_univ (1 : _root_.DirichletCharacter Complex N))
  rw [hOne, one_mul, sum_characters_weighted_eq_totient_mul_residue] at hSplit
  exact hSplit.symm

end BombieriVinogradov.DirichletCharacter
end

section
/-!
# Principal character values at natural arguments

The principal character is exactly the coprimality indicator, including
the modulus-one convention.
-/

namespace BombieriVinogradov.DirichletCharacter

theorem principal_natCast_eq_indicator (N n : Nat) :
    (1 : _root_.DirichletCharacter Complex N) (n : ZMod N) =
      if Nat.Coprime n N then 1 else 0 := by
  by_cases h : Nat.Coprime n N
  case pos =>
    rw [if_pos h]
    exact MulChar.one_apply ((ZMod.isUnit_iff_coprime n N).mpr h)
  case neg =>
    rw [if_neg h]
    exact (1 : _root_.DirichletCharacter Complex N).map_nonunit
      (fun hUnit => h ((ZMod.isUnit_iff_coprime n N).mp hUnit))

end BombieriVinogradov.DirichletCharacter
end

section
/-!
# Exact number of nonprincipal complex characters

Removing the principal character leaves exactly one fewer than
the totient, including the single-character level-one case.
-/
open scoped Classical

namespace BombieriVinogradov.DirichletCharacter

theorem card_nonprincipal_add_one_eq_totient {N : Nat} [NeZero N] :
    (Finset.univ.erase (1 : _root_.DirichletCharacter Complex N)).card + 1 = N.totient := by
  have hCard := Finset.card_erase_add_one
    (Finset.mem_univ (1 : _root_.DirichletCharacter Complex N))
  rw [Finset.card_univ, <- Nat.card_eq_fintype_card,
    _root_.DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity Complex N] at hCard
  exact hCard

end BombieriVinogradov.DirichletCharacter
end

noncomputable section
open Finset Filter Real
open ArithmeticFunction (vonMangoldt)
open scoped Classical BigOperators Topology
theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.H1 := by
  classical
  intro input
  obtain ⟨t,ht,sw⟩ := input
  refine ⟨t,ht,?_⟩
  intro A hA
  obtain ⟨C,hC,hs⟩ := sw A hA
  refine ⟨C,hC,?_⟩
  intro q inst r y hy hq
  dsimp only
  let s := Icc 1 y
  let L := fun n : ℕ => (vonMangoldt n : ℂ)
  let D := univ.erase (1 : DirichletCharacter ℂ q)
  let b := C*((y:ℝ)*exp (-(t*sqrt (log y))))
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hex := BombieriVinogradov.DirichletCharacter.totient_mul_residue_eq_nonprincipal_add_principal r s L
  simp only [BombieriVinogradov.DirichletCharacter.principal_natCast_eq_indicator] at hex
  change ‖(q.totient:ℂ)*(∑ n∈s,if (r:ZMod q)=(n:ZMod q) then L n else 0)-
    (∑ n∈s,L n*(if n.Coprime q then 1 else 0))‖ ≤ (q.totient:ℝ)*b
  rw [hex,add_sub_cancel_right]
  change ‖∑ χ∈D,χ (Inv.inv (r:ZMod q))*(∑ n∈s,L n*χ (n:ZMod q))‖ ≤ _
  calc
    _ ≤ ∑ χ∈D, ‖χ (Inv.inv (r:ZMod q))*(∑ n∈s,L n*χ (n:ZMod q))‖ := norm_sum_le _ _
    _ ≤ ∑ _χ∈D,b := by
      apply sum_le_sum
      intro χ hχ
      rw [norm_mul]
      have hχ' : χ≠1 := (mem_erase.mp hχ).1
      exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans (hs χ hχ' hy hq)
    _ = (D.card:ℝ)*b := by simp only [sum_const,nsmul_eq_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hb
      have hc := BombieriVinogradov.DirichletCharacter.card_nonprincipal_add_one_eq_totient (N:=q)
      have hd : D.card ≤ q.totient := by dsimp [D]; omega
      exact_mod_cast hd
end

/-
# Licensing scope

The single repository-level licence for Bombieri-Vinogradov in Lean is the
[Apache License 2.0](LICENSE), as recorded by `project.license` in
`formalization.yaml`. Except where a file says otherwise, Apache-2.0 applies
to the copyrightable interests that project contributors are authorized to
license in original repository material, including Lean source, scripts,
configuration, project documentation, and project-authored data arrangements.

## Research paper

The original expression in `paper/research-paper.tex` and the PDF built from
it is available, at the recipient's choice, under either:

- Apache License 2.0; or
- [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/)
  (`CC-BY-4.0`).

The paper carries this notice in both its source and rendered PDF. This
additional option does not replace or make ambiguous the repository's
Apache-2.0 default.

## Mathematics, sources, and dependencies

Licensing and scholarly provenance are separate:

- This repository does not claim ownership of mathematical statements, facts,
  methods, or results. Attribution and the relationship between cited sources
  and Lean declarations are recorded in `formalization.yaml` and the research
  paper.
- Cited papers and supplied literature retain their own copyrights and terms
  of access. The repository licence does not relicense them.
- Git dependencies named in `lake-manifest.json` and the Lean toolchain retain
  their own licences and copyright notices.
- A file incorporating third-party copyrightable material remains subject to
  the third party's notice and licence as well as any licence applying to
  project-authored modifications.

## Generated distributions

The Linux Lean-build release archive contains compiled project build outputs
and a copy of this licensing information. It does not include checked-out
dependency source trees under `.lake/packages`.

The API-documentation archive is an aggregate: doc-gen4 emits pages for
Bombieri-Vinogradov in Lean and transitive imports so declaration links work
offline. CI therefore adds a `licensing/` directory containing this project
notice, the root Apache-2.0 text, Lean toolchain notices, and top-level licence
or notice files from every pinned package represented in the documentation.
Nothing in that archive changes the terms applying to third-party material.

## Contributions

Unless explicitly agreed and marked otherwise, contributions are accepted
under Apache-2.0. Contributors must preserve applicable third-party notices
and submit only material they are authorized to license.
-/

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
