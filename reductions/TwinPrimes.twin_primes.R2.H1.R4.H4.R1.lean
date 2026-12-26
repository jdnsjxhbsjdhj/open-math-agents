import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4
import Mathlib



/- Adapted from Bombieri-Vinogradov in Lean 0.1.4 and goldbach-lean at 9d4c3a4 (Apache-2.0). -/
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


open Real renaming eulerMascheroniConstant → γ
open _root_.Nat renaming Prime → P
open _root_.Nat renaming primeFactors → pf
open ArithmeticFunction (vonMangoldt)
open Finset Real
/-! The physical estimates on short interior intervals and two endpoint strips. -/
open Filter Finset Real
open scoped Classical BigOperators Topology Interval

open scoped Classical
open InversePhase renaming rowCost → ρ, taylorCost → σ
namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1
set_option maxHeartbeats 3500000 in
private theorem finite_on_support (h : let P(S:BoundingSieve):=S.prodPrimes.primeFactors
   let V S s:=∏ p∈(P S).filter (fun p:ℕ=>(p:ℝ)<s), (1-S.nu p)
   let dim S K:=∀ x y:ℝ,2≤x→x≤y→
     (∏ p∈(P S).filter (fun p:ℕ=>x≤(p:ℝ)∧(p:ℝ)<y),(1-S.nu p)⁻¹)≤log y/log x*(1+K/log x)
   let L:ℕ→ℝ→ℝ:=Nat.rec (fun _=>0) (fun n f s=>
     if n=0 then s⁻¹*(3-min s 3) else s⁻¹*∫ t in
       min (max s (2+(((n+1)%2:ℕ):ℝ))) (2+((n+1:ℕ):ℝ))..(2+((n+1:ℕ):ℝ)), f (t-1))
   let J N s:=∑ n∈Icc 1 N, if n%2=N%2 then L n s else 0
   let R(b:Bool) S D:=∑ t∈(P S).powerset,
     (if ((t.prod id:ℕ):ℝ)<D∧(∀ p∈t,let U:=t.filter (p≤·);
         U.card%2=(if b then 1 else 0)→((U.prod id:ℕ):ℝ)*(p:ℝ)^2<D)
       then (-1:ℝ)^t.card else 0)*∏ p∈t,S.nu p
   ∃ C>0,∀ S K,2≤K→dim S K→∀ D z:ℝ,1<D→1<z→z≤D→(∀ p∈P S,(p:ℝ)<z)→
     let r:=(⌈D⌉₊:ℝ)
     let s:=log r/log z
     2≤ s→s^13≤log r→exp 1≤log r→∀ b,
     let N:=2*(P S).card+(if b then 1 else 2)
     let E:=exp (sqrt K)*(log r)^(-(1/3:ℝ))
     |R b S D-V S z|≤V S z*min (J N s+C*exp (-s)*E) (C*exp (-s)*(1+E))) :
    (let L:ℕ→ℝ→ℝ:=Nat.rec (fun _=>0) (fun n f s=>
  let y:ℝ:=2+((n+1:ℕ):ℝ)
  if n=0 then s⁻¹*(3-min s 3) else s⁻¹*∫ t in
  min (max s (2+(((n+1)%2:ℕ):ℝ))) y..y,f (t-1))
  ∃ C>0,∀ S:BoundingSieve,
  let P:=S.prodPrimes.primeFactors
  ∀ K:ℝ,2≤K→(∀ x y:ℝ,2≤x→x≤y→
  (∏ p∈P.filter (fun p:ℕ=>x≤(p:ℝ)∧(p:ℝ)<y),(1-S.nu p)⁻¹)≤log y/log x*(1+K/log x))→
  ∀ D z:ℝ,1<D→1<z→z≤D→(∀ p∈P,(p:ℝ)<z)→
  let u:=log (⌈D⌉₊:ℝ)
  let s:=u/log z
  2≤ s→s^13≤u→exp 1≤u→∀ b:Bool,
  let V:=∏ p∈P,(1-S.nu p)
  let N:=2*P.card+(if b then 1 else 2)
  let E:=exp (sqrt K)*u^(-(1/3:ℝ))
  |(∑ t∈P.powerset,(if ((t.prod id:ℕ):ℝ)<D∧(∀ p∈t,let U:=t.filter (p≤·);
   U.card%2=(if b then 1 else 0)→((U.prod id:ℕ):ℝ)*(p:ℝ)^2<D)
    then (-1:ℝ)^t.card else 0)*∏ p∈t,S.nu p)-V|≤
  V*min ((∑ i∈Icc 1 N,if i%2=N%2 then L i s else 0)+C*exp (-s)*E) (C*exp (-s)*(1+E))) := by
  obtain ⟨C,hC,he⟩ := h
  refine ⟨C,hC,?_⟩
  intro S P K hk hd D z hD hz hdz hP u s hs hr hx b
  have ht := he S K hk hd D z hD hz hdz hP hs hr hx b
  dsimp only at ht ⊢
  rw [Finset.filter_eq_self.mpr hP] at ht
  exact ht

def H1 : Prop :=
  (∀e>(0:ℝ),∀k,∃N,∀b,Nat.find (ρ e k b)+Nat.find (σ e b)≤N)→
  (∃a>(0:ℝ),∀A>(0:ℝ),∃C>(0:ℝ),∀{d:ℕ} [NeZero d] (χ:DirichletCharacter ℂ d),χ≠1→∀{y:ℕ},2≤y→(d:ℝ)≤(log y)^A→‖∑n∈Icc 1 y,(vonMangoldt n:ℂ)*χ (n:ZMod d)‖≤C*((y:ℝ)*exp (-(a*sqrt (log y)))))→
 (∀t<(1/2:ℝ),∀A≥(1:ℝ),∃C>(0:ℝ),∀{X:ℝ},3≤X→(∑q∈Icc 1 ⌊X^t⌋₊,⨆a:(ZMod q)ˣ,⨆y:Fin (⌊X⌋₊+1),|(∑n∈Icc 1 y.val,if (a:ZMod q)=n then vonMangoldt n else 0)-(∑n∈Icc 1 y.val,vonMangoldt n)/(q.totient:ℝ)|)≤C*(X/(log X)^A))→
 (let A(b:Bool):ℝ:=if b then 0 else 2*exp γ;let U:ℕ→Bool→ℝ→ℝ:=Nat.rec (λ b _=>A b) (λ _ f b x=>A b+∫ t in (2:ℝ)..max 2 x,f (!b) (t-1)/max 1 (t-1));(let G(b:Bool)(s:ℝ):=if b then U ⌈s⌉₊ false s/s-1 else 1-U ⌈s⌉₊ true s/s
 (∀b s,1≤ s→0≤G b s)∧∃C>0,∀S:BoundingSieve,let W:=pf S.prodPrimes
 ∀K:ℝ,2≤K→(∀x y:ℝ,2≤x→x≤y→(∏p∈W.filter (λ p:ℕ=>x≤(p:ℝ)∧(p:ℝ)<y),(1-S.nu p)⁻¹)≤log y/log x*(1+K/log x))→∀D z:ℝ,1<D→1<z→z≤D→(∀p∈W,(p:ℝ)<z)→let t:=log (⌈D⌉₊:ℝ);let s:=t/log z
 2≤ s→s^13≤t→exp 1≤t→∀b:Bool,let V:=∏p∈W,(1-S.nu p);let E:=exp (√K)*t^(-(1/3:ℝ))
 |(∑u∈W.powerset,(if ↑(u.prod id)<D∧(∀p∈u,let v:=u.filter (p≤·);
 v.card%2=(if b then 1 else 0)→↑(v.prod id)*(p:ℝ)^2<D)
 then (-1:ℝ)^u.card else 0)*∏p∈u,S.nu p)-V|≤V*min (G b s+C*exp (-s)*E) (C*exp (-s)*(1+E))))→
 (Tendsto (λ x:ℝ=>(Nat.primeCounting ⌊x⌋₊:ℝ)*log x/x) atTop (𝓝 1))→
 (∃M K:ℝ,0<K∧∀n:ℕ,2≤n→
 let P:=(Ioc 0 n).filter Nat.Prime
 |(∑p∈P,(1:ℝ)/p)-(log (log n)+M)|≤K/log n∧
 ∃E:ℝ,|E|≤K/log n∧(∏p∈P,(1-(1:ℝ)/p))=exp (-eulerMascheroniConstant)*exp E/log n)→
 let Z:=(∏' p:ℕ,if P p∧2<p then (1:ℝ)-1/((p:ℝ)-1)^2 else 1);66015/100000≤Z→
 ∀a b:ℝ,1/3≤a→a<b→b≤2/5-1/100000000→b-a≤1/100000000→
 ∀ᶠ x:ℝ in atTop,
 let l:=(2-4*a)/3-1/1000000;let z:=x^(l/(9/4));let D:ℕ:=((range (⌊z⌋₊+1)).filter (λ p:ℕ=>P p∧2<p∧(p:ℝ)<z)).prod id
 let I:=(Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter P
 let S:=(Icc 0 ⌊2*x+2⌋₊).filter (λ q:ℕ=>let r:ℝ:=q;q.Prime∧x<r^3∧r^5≤(2*x)^2∧2*x<r^3∧r^5≤x^2∧a<log r/log x∧log r/log x≤b)
 (∑q∈S,∑p∈I with q∣p+2,if ((p+2)/q).Coprime D then (1:ℝ) else 0)≤
 97519/100000*((4*Z*(x/(log x)^2)/l)*(∑q∈S,1/(q:ℝ)))

def H2 : Prop :=
 (∀ t<(1/2:ℝ),∀ A≥(1:ℝ),∃ C>(0:ℝ),∀ {X:ℝ},3≤X→(∑ q∈Icc 1 ⌊X^t⌋₊,⨆ a:(ZMod q)ˣ,⨆ y:Fin (⌊X⌋₊+1),|(∑ n∈Icc 1 y.val,if (a:ZMod q)=n then vonMangoldt n else 0)-(∑ n∈Icc 1 y.val,vonMangoldt n)/(q.totient:ℝ)|)≤C*(X/(log X)^A))→(let A(b:Bool):ℝ:=if b then 0 else 2*exp γ;let U:ℕ→Bool→ℝ→ℝ:=Nat.rec (fun b _=>A b) (fun _ f b x=>A b+∫ t in (2:ℝ)..max 2 x,f (!b) (t-1)/max 1 (t-1));(let G(b:Bool)(s:ℝ):=if b then U ⌈s⌉₊ false s/s-1 else 1-U ⌈s⌉₊ true s/s
 (∀ b s,1≤ s→0≤G b s)∧∃ C>0,∀ S:BoundingSieve,let W:=pf S.prodPrimes
 ∀ K:ℝ,2≤K→(∀ x y:ℝ,2≤x→x≤y→(∏ p∈W.filter (fun p:ℕ=>x≤(p:ℝ)∧(p:ℝ)<y),(1-S.nu p)⁻¹)≤log y/log x*(1+K/log x))→∀ D z:ℝ,1<D→1<z→z≤D→(∀ p∈W,(p:ℝ)<z)→let t:=log (⌈D⌉₊:ℝ);let s:=t/log z
 2≤ s→s^13≤t→exp 1≤t→∀ b:Bool,let V:=∏ p∈W,(1-S.nu p);let E:=exp (sqrt K)*t^(-(1/3:ℝ))
 |(∑ u∈W.powerset,(if ↑(u.prod id)<D∧(∀ p∈u,let v:=u.filter (p≤·);
 v.card%2=(if b then 1 else 0)→↑(v.prod id)*(p:ℝ)^2<D)
 then (-1:ℝ)^u.card else 0)*∏ p∈u,S.nu p)-V|≤V*min (G b s+C*exp (-s)*E) (C*exp (-s)*(1+E))))→
 (Tendsto (fun x:ℝ=>(Nat.primeCounting ⌊x⌋₊:ℝ)*log x/x) atTop (𝓝 1))∧(∀ᶠ x:ℝ in atTop,let z:=x^(1/10:ℝ);let D:ℕ:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧2<p∧(p:ℝ)<z)).prod id;let P:=(Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter Nat.Prime
 (∑ q∈((Icc 0 ⌊2*x+2⌋₊).filter (fun q:ℕ=>q.Prime∧x<(q:ℝ)^3∧(q:ℝ)^5≤(2*x)^2∧(q:ℝ)^3≤2*x)),∑ p∈P.filter (fun p=>q∣p+2),if ((p+2)/q).Coprime D then (1:ℝ) else 0)≤
 20*(∏' p:ℕ,if p.Prime∧2<p then (1:ℝ)-1/((p:ℝ)-1)^2 else 1)*(1/1000000)*(x/(log x)^2)) ∧(∀ᶠ x:ℝ in atTop,let z:=x^(1/10:ℝ);let D:ℕ:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧2<p∧(p:ℝ)<z)).prod id;let P:=(Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter Nat.Prime
 (∑ q∈((Icc 0 ⌊2*x+2⌋₊).filter (fun q:ℕ=>q.Prime∧x<(q:ℝ)^3∧(q:ℝ)^5≤(2*x)^2∧x^(2/5-1/100000000:ℝ)<(q:ℝ))),∑ p∈P.filter (fun p=>q∣p+2),if ((p+2)/q).Coprime D then (1:ℝ) else 0)≤
 20*(∏' p:ℕ,if p.Prime∧2<p then (1:ℝ)-1/((p:ℝ)-1)^2 else 1)*(1/1000000)*(x/(log x)^2))

def H3 : Prop :=
 ((∀ η ε:ℝ,0<η→0<ε→∀ᶠ x:ℝ in atTop,∀ a b:ℝ,η≤a→a≤b→
 |(∑ p∈(Ico ⌈x^a⌉₊ ⌈x^b⌉₊).filter (fun p=>p.Prime∧2<p),1/(p:ℝ))-log (b/a)|≤ε) ∧
 ((66015/100000:ℝ)≤(∏' p:ℕ,if p.Prime∧2<p then (1:ℝ)-1/((p:ℝ)-1)^2 else 1)))∧((let L:ℕ→ℝ→ℝ:=Nat.rec (fun _=>0) (fun n f s=>let y:ℝ:=2+((n+1:ℕ):ℝ)
 if n=0 then s⁻¹*(3-min s 3) else s⁻¹*∫ t in
 min (max s (2+(((n+1)%2:ℕ):ℝ))) y..y,f (t-1))
 ∃ C>0,∀ S:BoundingSieve,let P:=S.prodPrimes.primeFactors
 ∀ K:ℝ,2≤K→(∀ x y:ℝ,2≤x→x≤y→(∏ p∈P.filter (fun p:ℕ=>x≤(p:ℝ)∧(p:ℝ)<y),(1-S.nu p)⁻¹)≤log y/log x*(1+K/log x))→∀ D z:ℝ,1<D→1<z→z≤D→(∀ p∈P,(p:ℝ)<z)→let u:=log (⌈D⌉₊:ℝ);let s:=u/log z
 2≤ s→s^13≤u→exp 1≤u→∀ b:Bool,let V:=∏ p∈P,(1-S.nu p);let N:=2*P.card+(if b then 1 else 2);let E:=exp (sqrt K)*u^(-(1/3:ℝ))
 |(∑ t∈P.powerset,(if ((t.prod id:ℕ):ℝ)<D∧(∀ p∈t,let U:=t.filter (p≤·);
 U.card%2=(if b then 1 else 0)→((U.prod id:ℕ):ℝ)*(p:ℝ)^2<D)
 then (-1:ℝ)^t.card else 0)*∏ p∈t,S.nu p)-V|≤
 V*min ((∑ i∈Icc 1 N,if i%2=N%2 then L i s else 0)+C*exp (-s)*E) (C*exp (-s)*(1+E)))→(let A(b:Bool):ℝ:=if b then 0 else 2*exp γ;let U:ℕ→Bool→ℝ→ℝ:=Nat.rec (fun b _=>A b) (fun _ f b x=>A b+∫ t in (2:ℝ)..max 2 x,f (!b) (t-1)/max 1 (t-1));(let G(b:Bool)(s:ℝ):=if b then U ⌈s⌉₊ false s/s-1 else 1-U ⌈s⌉₊ true s/s
 (∀ b s,1≤ s→0≤G b s)∧∃ C>0,∀ S:BoundingSieve,let W:=pf S.prodPrimes
 ∀ K:ℝ,2≤K→(∀ x y:ℝ,2≤x→x≤y→(∏ p∈W.filter (fun p:ℕ=>x≤(p:ℝ)∧(p:ℝ)<y),(1-S.nu p)⁻¹)≤log y/log x*(1+K/log x))→∀ D z:ℝ,1<D→1<z→z≤D→(∀ p∈W,(p:ℝ)<z)→let t:=log (⌈D⌉₊:ℝ);let s:=t/log z
 2≤ s→s^13≤t→exp 1≤t→∀ b:Bool,let V:=∏ p∈W,(1-S.nu p);let E:=exp (sqrt K)*t^(-(1/3:ℝ))
 |(∑ u∈W.powerset,(if ↑(u.prod id)<D∧(∀ p∈u,let v:=u.filter (p≤·);
 v.card%2=(if b then 1 else 0)→↑(v.prod id)*(p:ℝ)^2<D)
 then (-1:ℝ)^u.card else 0)*∏ p∈u,S.nu p)-V|≤V*min (G b s+C*exp (-s)*E) (C*exp (-s)*(1+E)))))

def H4 : Prop :=
  ((∀ η ε:ℝ,0<η→0<ε→∀ᶠ x:ℝ in atTop,∀ a b:ℝ,η≤a→a≤b→|(∑ p∈(Ico ⌈x^a⌉₊ ⌈x^b⌉₊).filter (fun p=>p.Prime∧2<p),1/(p:ℝ))-log (b/a)|≤ε) ∧((66015/100000:ℝ)≤(∏' p:ℕ,if p.Prime∧2<p then (1:ℝ)-1/((p:ℝ)-1)^2 else 1)))→(∀ a b:ℝ,1/3≤a→a<b→b≤2/5-1/100000000→b-a≤1/100000000→∀ᶠ x:ℝ in atTop,let l:=(2-4*a)/3-1/1000000;let z:=x^(l/(9/4));let D:ℕ:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧2<p∧(p:ℝ)<z)).prod id;let P:=(Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter Nat.Prime;let S:=(Icc 0 ⌊2*x+2⌋₊).filter (fun q:ℕ=>q.Prime∧x<(q:ℝ)^3∧(q:ℝ)^5≤(2*x)^2∧(2*x < (q:ℝ)^3)∧((q:ℝ)^5≤x^2)∧a<log (q:ℝ)/log x∧log (q:ℝ)/log x≤b)
  (∑ q∈S,∑ p∈P.filter (fun p=>q∣p+2),if ((p+2)/q).Coprime D then (1:ℝ) else 0)≤
  97519/100000*((4*(∏' p:ℕ,if p.Prime∧2<p then (1:ℝ)-1/((p:ℝ)-1)^2 else 1)*(x/(log x)^2)/l)*(∑ q∈S,1/(q:ℝ))))→(∀ᶠ x:ℝ in atTop,let z:=x^(1/10:ℝ);let D:ℕ:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧2<p∧(p:ℝ)<z)).prod id;let P:=(Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter Nat.Prime
  (∑ q∈((Icc 0 ⌊2*x+2⌋₊).filter (fun q:ℕ=>q.Prime∧x<(q:ℝ)^3∧(q:ℝ)^5≤(2*x)^2∧(q:ℝ)^3≤2*x)),∑ p∈P.filter (fun p=>q∣p+2),if ((p+2)/q).Coprime D then (1:ℝ) else 0)≤
  20*(∏' p:ℕ,if p.Prime∧2<p then (1:ℝ)-1/((p:ℝ)-1)^2 else 1)*(1/1000000)*(x/(log x)^2))→(∀ᶠ x:ℝ in atTop,let z:=x^(1/10:ℝ);let D:ℕ:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧2<p∧(p:ℝ)<z)).prod id;let P:=(Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter Nat.Prime
  (∑ q∈((Icc 0 ⌊2*x+2⌋₊).filter (fun q:ℕ=>q.Prime∧x<(q:ℝ)^3∧(q:ℝ)^5≤(2*x)^2∧x^(2/5-1/100000000:ℝ)<(q:ℝ))),∑ p∈P.filter (fun p=>q∣p+2),if ((p+2)/q).Coprime D then (1:ℝ) else 0)≤
  20*(∏' p:ℕ,if p.Prime∧2<p then (1:ℝ)-1/((p:ℝ)-1)^2 else 1)*(1/1000000)*(x/(log x)^2))→let C:=∏' p:ℕ,if p.Prime∧2<p then (1:ℝ)-1/((p:ℝ)-1)^2 else 1
  ∀ᶠ x:ℝ in atTop,(∑ p∈Ioc ⌊x⌋₊ ⌊2*x⌋₊,(if 32≤p∧p.Prime∧∀ q∈(p+2).primeFactorsList,p<q^10 then (1:ℝ) else 0)*
  (((p+2).primeFactorsList.filter (fun q=>decide (q^5≤p^2))).filter (fun q=> !(decide (q^3≤p)))).length)≤
  20*C*(202790/1000000)*(x/(log x)^2)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_TwinPrimes_twin_primes_R2_H1_R4.H4 := by
  intro interior endpoints data transfer hJoint
  specialize interior hJoint
  intro common
  obtain ⟨facts,convert⟩ := data
  have ros := convert (finite_on_support common.2.2.2)
  obtain ⟨pnt,s₁,s₂⟩ := endpoints common.2.1 ros
  exact transfer facts (interior common.1 common.2.1 ros pnt common.2.2.1 facts.2) s₁ s₂
end OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1
