import OMAStatements.S_pcp_three_pairs
import Mathlib

/-!
# Disproof of `pcp-three-pairs` (Undecidability of Post's Correspondence Problem with Three Pairs)

-- Source: Xu Cao and Wenxuan Xiao, "The Post Correspondence Problem Is Undecidable with Three Pairs" (Dec 2026), https://astrmira.org/en/research/25297734/
-/

namespace PCP3Disproof
inductive RegCmd : Type
 | inc (r : ℕ)
 | dec (r : ℕ)
 | nop
 | seq (p q : RegCmd)
 | loop (r : ℕ) (p : RegCmd)
abbrev Store:=ℕ → ℕ
inductive RegEval : RegCmd → Store → Store → Prop
 | inc (r : ℕ) (s : Store) :
     RegEval (.inc r) s (Function.update s r (s r+1))
 | dec (r : ℕ) (s : Store) :
     RegEval (.dec r) s (Function.update s r (s r - 1))
 | nop (s : Store) :
     RegEval .nop s s
 | seq {p q : RegCmd} {s s₁ s₂ : Store} :
     RegEval p s s₁ → RegEval q s₁ s₂ → RegEval (.seq p q) s s₂
 | loop_zero {r : ℕ} {p : RegCmd} {s : Store} :
     s r=0 → RegEval (.loop r p) s s
 | loop_succ {r : ℕ} {p : RegCmd} {s s₁ s₂ : Store} :
     s r ≠ 0 → RegEval p s s₁ → RegEval (.loop r p) s₁ s₂ → RegEval (.loop r p) s s₂
def RegCmd.maxReg : RegCmd → ℕ
 | .inc r => r+1
 | .dec r => r+1
 | .nop => 1
 | .seq p q => max p.maxReg q.maxReg
 | .loop r p => max (r+1) p.maxReg
def _j170 (r : ℕ) : RegCmd:=.loop r (.dec r)
theorem _j116 (r : ℕ) (s : Store) :
   RegEval (_j170 r) s (Function.update s r 0):=by
 generalize h : s r=k
 induction k generalizing s with
 | zero =>
   have hupd : Function.update s r 0=s:=by
     funext x;by_cases hx : x=r <;> simp [Function.update,hx,h]
   rw [hupd]
   exact RegEval.loop_zero h
 | succ k ih =>
   have hne : s r ≠ 0:=by omega
   have h1 : RegEval (.dec r) s (Function.update s r (s r - 1)):=RegEval.dec r s
   have h2 : (Function.update s r (s r - 1)) r=k:=by simp [h]
   have h3:=ih (Function.update s r (s r - 1)) h2
   have hupd : Function.update (Function.update s r (s r - 1)) r 0=Function.update s r 0:=by
     simp
   rw [hupd] at h3
   exact RegEval.loop_succ hne h1 h3
def _j219 (i j b : ℕ) : RegCmd :=
 if i=j then .nop
 else
   .seq (_j170 j)
     (.seq (_j170 b)
       (.seq (.loop i (.seq (.dec i) (.seq (.inc j) (.inc b))))
             (.loop b (.seq (.dec b) (.inc i)))))
private theorem _j253 {i j b : ℕ} (hij : i ≠ j) (hib : i ≠ b) (hjb : j ≠ b)
   (s : Store) :
   ∃ s',RegEval (.loop i (.seq (.dec i) (.seq (.inc j) (.inc b)))) s s' ∧
     s' i=0 ∧ s' j=s j+s i ∧ s' b=s b+s i ∧
     ∀ x,x ≠ i → x ≠ j → x ≠ b → s' x=s x:=by
 generalize h : s i=k
 induction k generalizing s with
 | zero =>
   exact ⟨s,RegEval.loop_zero h,h,by omega,by omega,fun _ _ _ _ => rfl⟩
 | succ k ih =>
   let s1:=Function.update s i (s i - 1)
   let s2:=Function.update s1 j (s1 j+1)
   let s3:=Function.update s2 b (s2 b+1)
   have hstep : RegEval (.seq (.dec i) (.seq (.inc j) (.inc b))) s s3 :=
     RegEval.seq (RegEval.dec i s) (RegEval.seq (RegEval.inc j s1) (RegEval.inc b s2))
   have hs3i : s3 i=k:=by
     simp [s3,s2,s1,Function.update,hij,hib,h]
   obtain ⟨s',hev,hsi,hsj,hsb,hrest⟩:=ih s3 hs3i
   refine ⟨s',RegEval.loop_succ (by omega) hstep hev,hsi,?_,?_,?_⟩
   · have : s3 j=s j+1:=by simp [s3,s2,s1,Function.update,hij.symm,hjb]
     omega
   · have : s3 b=s b+1:=by simp [s3,s2,s1,Function.update,hib.symm,hjb.symm]
     omega
   · intro x hxi hxj hxb
     rw [hrest x hxi hxj hxb]
     simp [s3,s2,s1,Function.update,hxi,hxj,hxb]
private theorem _j254 {b i : ℕ} (hbi : b ≠ i) (s : Store) :
   ∃ s',RegEval (.loop b (.seq (.dec b) (.inc i))) s s' ∧
     s' b=0 ∧ s' i=s i+s b ∧ ∀ x,x ≠ b → x ≠ i → s' x=s x:=by
 generalize h : s b=k
 induction k generalizing s with
 | zero =>
   exact ⟨s,RegEval.loop_zero h,h,by omega,fun _ _ _ => rfl⟩
 | succ k ih =>
   let s1:=Function.update s b (s b - 1)
   let s2:=Function.update s1 i (s1 i+1)
   have hstep : RegEval (.seq (.dec b) (.inc i)) s s2 :=
     RegEval.seq (RegEval.dec b s) (RegEval.inc i s1)
   have hs2b : s2 b=k:=by simp [s2,s1,Function.update,hbi,h]
   obtain ⟨s',hev,hsb,hsi,hrest⟩:=ih s2 hs2b
   refine ⟨s',RegEval.loop_succ (by omega) hstep hev,hsb,?_,?_⟩
   · have : s2 i=s i+1:=by simp [s2,s1,Function.update,hbi.symm]
     omega
   · intro x hxb hxi
     rw [hrest x hxb hxi]
     simp [s2,s1,Function.update,hxb,hxi]
theorem _j109 {i j b : ℕ} (hib : i ≠ b) (hjb : j ≠ b) (s : Store) :
   ∃ s',RegEval (_j219 i j b) s s' ∧
     s' j=s i ∧ ∀ x,x ≠ j → x ≠ b → s' x=s x:=by
 by_cases hij : i=j
 · subst hij
   exact ⟨s,by simp [_j219];exact RegEval.nop s,rfl,fun _ _ _ => rfl⟩
 · simp only [_j219,hij,↓reduceIte]
   let s1:=Function.update s j 0
   let s2:=Function.update s1 b 0
   have h1 : RegEval (_j170 j) s s1:=_j116 j s
   have h2 : RegEval (_j170 b) s1 s2:=_j116 b s1
   obtain ⟨s3,h3,hs3i,hs3j,hs3b,hs3r⟩:=_j253 hij hib hjb s2
   obtain ⟨s4,h4,hs4b,hs4i,hs4r⟩:=_j254 hib.symm s3
   refine ⟨s4,RegEval.seq h1 (RegEval.seq h2 (RegEval.seq h3 h4)),?_,?_⟩
   · rw [hs4r j hjb (Ne.symm hij),hs3j]
     simp [s2,s1,Function.update,hij,hib,hjb]
   · intro x hxj hxb
     by_cases hxi : x=i
     · subst hxi
       rw [hs4i,hs3i,hs3b]
       simp [s2,s1,Function.update,hij,hib,hjb]
     · rw [hs4r x hxb hxi,hs3r x hxi hxj hxb]
       simp [s2,s1,Function.update,hxj,hxb]
theorem _j143' {n : ℕ} {f : List.Vector ℕ n → ℕ} (hf : Nat.Primrec' f) :
   ∀ (out : ℕ) (inp : Fin n → ℕ),(∀ i,inp i < out) →
     ∃ p : RegCmd,∀ s : Store,∃ s' : Store,
       RegEval p s s' ∧
       (∀ r < out,s' r=s r) ∧
       s' out=f (List.Vector.ofFn (fun i => s (inp i))):=by
 induction hf with
 | zero =>
   intro out inp _
   refine ⟨_j170 out,fun s => ⟨Function.update s out 0,_j116 out s,?_,by simp⟩⟩
   intro r hr;simp [Function.update,Nat.ne_of_lt hr]
 | succ =>
   intro out inp hinp
   refine ⟨.seq (_j219 (inp 0) out (out+1)) (.inc out),fun s => ?_⟩
   have h0 : inp 0 < out:=hinp 0
   obtain ⟨s1,h1,hs1o,hs1r⟩:=_j109 (i:=inp 0) (j:=out) (b:=out+1) (by omega) (by omega) s
   refine ⟨Function.update s1 out (s1 out+1),RegEval.seq h1 (RegEval.inc out s1),?_,?_⟩
   · intro r hr
     rw [Function.update_of_ne (Nat.ne_of_lt hr)]
     exact hs1r r (by omega) (by omega)
   · simp [hs1o,List.Vector.head_ofFn]
 | get i =>
   intro out inp hinp
   refine ⟨_j219 (inp i) out (out+1),fun s => ?_⟩
   have hi : inp i < out:=hinp i
   obtain ⟨s1,h1,hs1o,hs1r⟩:=_j109 (i:=inp i) (j:=out) (b:=out+1) (by omega) (by omega) s
   refine ⟨s1,h1,fun r hr => hs1r r (by omega) (by omega),?_⟩
   simp [hs1o]
 | @comp m k f g _ _ ihf ihg =>
   intro out inp hinp
   have hbatch : ∀ (j : ℕ) (hj : j ≤ k),
       ∃ p : RegCmd,∀ s : Store,∃ s' : Store,
         RegEval p s s' ∧
         (∀ r < out,s' r=s r) ∧
         (∀ (i : Fin k),i.val < j → s' (out+i.val)=g i (List.Vector.ofFn (fun l => s (inp l)))):=by
     intro j
     induction j with
     | zero =>
       intro _
       exact ⟨.nop,fun s => ⟨s,RegEval.nop s,fun _ _ => rfl,fun i hi => by omega⟩⟩
     | succ j ihj =>
       intro hj
       obtain ⟨p1,hp1⟩:=ihj (by omega)
       let idx : Fin k:=⟨j,hj⟩
       obtain ⟨p2,hp2⟩:=ihg idx (out+j) inp (fun l => by have:=hinp l;omega)
       refine ⟨.seq p1 p2,fun s => ?_⟩
       obtain ⟨s1,hev1,hpres1,hvals1⟩:=hp1 s
       obtain ⟨s2,hev2,hpres2,hval2⟩:=hp2 s1
       refine ⟨s2,RegEval.seq hev1 hev2,?_,?_⟩
       · intro r hr
         rw [hpres2 r (by omega),hpres1 r hr]
       · intro i hi
         by_cases hij : i.val < j
         · rw [hpres2 (out+i.val) (by omega),hvals1 i hij]
         · have heq : i=idx:=Fin.ext (by dsimp [idx];omega)
           subst heq
           rw [hval2]
           congr 1
           apply List.Vector.ext
           intro l
           simp [hpres1 (inp l) (hinp l)]
   obtain ⟨pbatch,hpbatch⟩:=hbatch k le_rfl
   obtain ⟨pf,hpf⟩:=ihf (out+k) (fun i => out+i.val) (fun i => by omega)
   refine ⟨.seq pbatch (.seq pf (_j219 (out+k) out (out+k+1))),fun s => ?_⟩
   obtain ⟨s1,hev1,hpres1,hvals1⟩:=hpbatch s
   obtain ⟨s2,hev2,hpres2,hval2⟩:=hpf s1
   obtain ⟨s3,hev3,hs3o,hs3r⟩:=_j109 (i:=out+k) (j:=out) (b:=out+k+1)
     (by omega) (by omega) s2
   refine ⟨s3,RegEval.seq hev1 (RegEval.seq hev2 hev3),?_,?_⟩
   · intro r hr
     rw [hs3r r (by omega) (by omega),hpres2 r (by omega),hpres1 r hr]
   · rw [hs3o,hval2]
     congr 1
     apply List.Vector.ext
     intro i
     simp [hvals1 i i.isLt]
 | @prec m f g _ _ ihf ihg =>
   intro out inp hinp
   obtain ⟨pf,hpf⟩:=ihf out (fun i => inp i.succ) (fun i => hinp i.succ)
   let ginp : Fin (m+2) → ℕ:=fun i =>
     if i.val=0 then out+1
     else if i.val=1 then out
     else inp ⟨i.val - 1,by omega⟩
   have hginp : ∀ i,ginp i < out+3:=by
     intro i
     dsimp only [ginp]
     split_ifs
     · omega
     · omega
     · have:=hinp ⟨i.val - 1,by omega⟩;omega
   obtain ⟨pg,hpg⟩:=ihg (out+3) ginp hginp
   let body : RegCmd :=
     .seq pg (.seq (_j219 (out+3) out (out+4)) (.seq (.inc (out+1)) (.dec (out+2))))
   let prog : RegCmd :=
     .seq pf (.seq (_j170 (out+1)) (.seq (_j219 (inp 0) (out+2) (out+3)) (.loop (out+2) body)))
   refine ⟨prog,fun s => ?_⟩
   obtain ⟨s1,hev1,hpres1,hval1⟩:=hpf s
   let s2:=Function.update s1 (out+1) 0
   have hev2 : RegEval (_j170 (out+1)) s1 s2:=_j116 (out+1) s1
   obtain ⟨s3,hev3,hs3c,hs3r⟩:=_j109 (i:=inp 0) (j:=out+2) (b:=out+3)
     (by have:=hinp 0;omega) (by omega) s2
   have hloop : ∀ (c : ℕ) (st : Store),
       st (out+2)=c →
       (∀ r < out,st r=s r) →
       st out=(st (out+1)).rec
         (f (List.Vector.ofFn fun i => s (inp i.succ)))
         (fun y IH => g (y ::ᵥ IH ::ᵥ List.Vector.ofFn fun i => s (inp i.succ))) →
       ∃ st',RegEval (.loop (out+2) body) st st' ∧
         (∀ r < out,st' r=s r) ∧
         st' out=(st (out+1)+c).rec
           (f (List.Vector.ofFn fun i => s (inp i.succ)))
           (fun y IH => g (y ::ᵥ IH ::ᵥ List.Vector.ofFn fun i => s (inp i.succ))):=by
     intro c
     induction c with
     | zero =>
       intro st hst hpres hacc
       exact ⟨st,RegEval.loop_zero hst,hpres,by simpa using hacc⟩
     | succ c ihc =>
       intro st hst hpres hacc
       obtain ⟨st1,hevg,hpresg,hvalg⟩:=hpg st
       obtain ⟨st2,hevc,hst2o,hst2r⟩:=_j109 (i:=out+3) (j:=out) (b:=out+4)
         (by omega) (by omega) st1
       let st3:=Function.update st2 (out+1) (st2 (out+1)+1)
       let st4:=Function.update st3 (out+2) (st3 (out+2) - 1)
       have hbody : RegEval body st st4 :=
         RegEval.seq hevg (RegEval.seq hevc (RegEval.seq (RegEval.inc (out+1) st2) (RegEval.dec (out+2) st3)))
       have hst4_c : st4 (out+2)=c:=by
         have : st2 (out+2)=c+1:=by
           rw [hst2r (out+2) (by omega) (by omega),hpresg (out+2) (by omega),hst]
         simp [st4,st3,Function.update,this]
       have hst4_y : st4 (out+1)=st (out+1)+1:=by
         have : st2 (out+1)=st (out+1):=by
           rw [hst2r (out+1) (by omega) (by omega),hpresg (out+1) (by omega)]
         simp [st4,st3,Function.update,this]
       have hst4_pres : ∀ r < out,st4 r=s r:=by
         intro r hr
         simp only [st4,st3,Function.update,show r ≠ out+2 by omega,show r ≠ out+1 by omega,↓reduceDIte]
         rw [hst2r r (by omega) (by omega),hpresg r (by omega),hpres r hr]
       have hst4_out : st4 out=(st4 (out+1)).rec
           (f (List.Vector.ofFn fun i => s (inp i.succ)))
           (fun y IH => g (y ::ᵥ IH ::ᵥ List.Vector.ofFn fun i => s (inp i.succ))):=by
         rw [hst4_y]
         simp only [st4,st3,Function.update,show out ≠ out+2 by omega,show out ≠ out+1 by omega,↓reduceDIte]
         rw [hst2o,hvalg]
         change g (List.Vector.ofFn fun i => st (ginp i)) =
           g (st (out+1) ::ᵥ Nat.rec (f (List.Vector.ofFn fun i => s (inp i.succ)))
             (fun y IH => g (y ::ᵥ IH ::ᵥ List.Vector.ofFn fun i => s (inp i.succ)))
             (st (out+1)) ::ᵥ List.Vector.ofFn fun i => s (inp i.succ))
         rw [← hacc]
         congr 1
         apply List.Vector.ext
         intro idx
         rw [List.Vector.get_ofFn]
         rcases idx with ⟨_ | _ | j,hj⟩
         · simp [ginp,List.Vector.get_zero]
         · change st (ginp ⟨1,hj⟩)=(st (out+1) ::ᵥ st out ::ᵥ List.Vector.ofFn fun i => s (inp i.succ)).get (Fin.succ 0)
           rw [List.Vector.get_cons_succ,List.Vector.get_zero]
           simp [ginp]
         · change st (ginp ⟨j+2,hj⟩)=(st (out+1) ::ᵥ st out ::ᵥ List.Vector.ofFn fun i => s (inp i.succ)).get (Fin.succ (Fin.succ ⟨j,by omega⟩))
           rw [List.Vector.get_cons_succ,List.Vector.get_cons_succ,List.Vector.get_ofFn]
           simp only [ginp,show j+2 ≠ 0 by omega,show j+2 ≠ 1 by omega,↓reduceIte,
             show j+2 - 1=j+1 by omega]
           exact hpres (inp ⟨j+1,by omega⟩) (hinp ⟨j+1,by omega⟩)
       obtain ⟨st',hevl,hpres',hacc'⟩:=ihc st4 hst4_c hst4_pres hst4_out
       refine ⟨st',RegEval.loop_succ (by omega) hbody hevl,hpres',?_⟩
       rw [hacc',hst4_y]
       have hadd : st (out+1)+1+c=st (out+1)+(c+1):=by omega
       rw [hadd]
   have hs3_pres : ∀ r < out,s3 r=s r:=by
     intro r hr
     rw [hs3r r (by omega) (by omega)]
     simp only [s2,Function.update,show r ≠ out+1 by omega,↓reduceDIte]
     exact hpres1 r hr
   have hs3_y : s3 (out+1)=0:=by
     rw [hs3r (out+1) (by omega) (by omega)]
     simp [s2]
   have hs3_out : s3 out=f (List.Vector.ofFn fun i => s (inp i.succ)):=by
     rw [hs3r out (by omega) (by omega)]
     simp only [s2,Function.update,show out ≠ out+1 by omega,↓reduceDIte]
     exact hval1
   have hs3_cnt : s3 (out+2)=s (inp 0):=by
     rw [hs3c]
     simp only [s2,Function.update,show inp 0 ≠ out+1 by have:=hinp 0;omega,↓reduceDIte]
     exact hpres1 (inp 0) (hinp 0)
   obtain ⟨s4,hev4,hpres4,hacc4⟩:=hloop (s (inp 0)) s3 hs3_cnt hs3_pres (by rw [hs3_y,hs3_out];rfl)
   refine ⟨s4,RegEval.seq hev1 (RegEval.seq hev2 (RegEval.seq hev3 hev4)),hpres4,?_⟩
   rw [hacc4,hs3_y,zero_add]
   have hvec : (List.Vector.ofFn (fun i => s (inp i))).head=s (inp 0):=by
     simp [List.Vector.head_ofFn]
   have htail : (List.Vector.ofFn (fun i => s (inp i))).tail =
       List.Vector.ofFn (fun i => s (inp i.succ)):=by
     apply List.Vector.ext;intro i;simp
   change Nat.rec (motive:=fun _ => ℕ) (f (List.Vector.ofFn fun i => s (inp i.succ)))
       (fun y IH => g (y ::ᵥ IH ::ᵥ List.Vector.ofFn fun i => s (inp i.succ))) (s (inp 0)) =
     Nat.rec (motive:=fun _ => ℕ) (f (List.Vector.ofFn fun i => s (inp i)).tail)
       (fun y IH => g (y ::ᵥ IH ::ᵥ (List.Vector.ofFn fun i => s (inp i)).tail))
       (List.Vector.ofFn fun i => s (inp i)).head
   rw [hvec,htail]
inductive Instr : Type
 | inc (r next : ℕ)
 | dec (r next : ℕ)
 | jz (r znext nznext : ℕ)
 | halt
def RegCmd.width : RegCmd → ℕ
 | .inc _ => 1
 | .dec _ => 1
 | .nop => 1
 | .seq p q => p.width+q.width
 | .loop _ p => 1+p.width
theorem RegCmd.width_pos (p : RegCmd) : 0 < p.width:=by
 induction p <;> simp [width] <;> omega
def RegCmd.flatten : RegCmd → ℕ → ℕ → List Instr
 | .inc r,_,exit => [.inc r exit]
 | .dec r,_,exit => [.dec r exit]
 | .nop,_,exit => [.jz 0 exit exit]
 | .seq p q,base,exit => p.flatten base (base+p.width)++q.flatten (base+p.width) exit
 | .loop r p,base,exit => .jz r exit (base+1) :: p.flatten (base+1) base
theorem RegCmd.flatten_length (p : RegCmd) (base exit : ℕ) :
   (p.flatten base exit).length=p.width:=by
 induction p generalizing base exit with
 | inc _ => rfl
 | dec _ => rfl
 | nop => rfl
 | seq p q ihp ihq => simp [flatten,width,ihp,ihq]
 | loop r p ihp => simp [flatten,width,ihp];omega
def _j28 (prog : List Instr) (a : ℕ) (s : Store) : Option (ℕ × Store) :=
 match prog[a]? with
 | some (.inc r next) => some (next,Function.update s r (s r+1))
 | some (.dec r next) => some (next,Function.update s r (s r - 1))
 | some (.jz r znext nznext) => some (if s r=0 then znext else nznext,s)
 | _ => none
inductive AddrReach (prog : List Instr) : ℕ → ℕ × Store → ℕ × Store → Prop
 | zero (st : ℕ × Store) : AddrReach prog 0 st st
 | succ {n : ℕ} {st st₁ st₂ : ℕ × Store} :
     _j28 prog st.1 st.2=some st₁ →
     AddrReach prog n st₁ st₂ →
     AddrReach prog (n+1) st st₂
theorem AddrReach.trans {prog : List Instr} {n₁ n₂ : ℕ} {a b c : ℕ × Store}
   (h1 : AddrReach prog n₁ a b) (h2 : AddrReach prog n₂ b c) :
   AddrReach prog (n₁+n₂) a c:=by
 induction h1 with
 | zero => simpa using h2
 | succ hs _ ih =>
   rw [Nat.succ_add]
   exact AddrReach.succ hs (ih h2)
def SliceAt (prog sub : List Instr) (base : ℕ) : Prop :=
 ∀ i (hi : i < sub.length),prog[base+i]?=some sub[i]
theorem SliceAt.left {prog a b : List Instr} {base : ℕ} (h : SliceAt prog (a++b) base) :
   SliceAt prog a base:=by
 intro i hi
 have h1:=h i (by simp;omega)
 simpa [List.getElem_append_left hi] using h1
theorem SliceAt.right {prog a b : List Instr} {base : ℕ} (h : SliceAt prog (a++b) base) :
   SliceAt prog b (base+a.length):=by
 intro i hi
 have h1:=h (a.length+i) (by simp;omega)
 rw [← Nat.add_assoc] at h1
 simpa [List.getElem_append_right (Nat.le_add_right a.length i)] using h1
theorem SliceAt.tail {prog : List Instr} {hd : Instr} {tl : List Instr} {base : ℕ}
   (h : SliceAt prog (hd :: tl) base) :
   SliceAt prog tl (base+1):=by
 intro i hi
 have h1:=h (i+1) (by simp;omega)
 have h2 : base+(i+1)=base+1+i:=by omega
 rw [h2] at h1
 simpa using h1
theorem SliceAt.head {prog : List Instr} {hd : Instr} {tl : List Instr} {base : ℕ}
   (h : SliceAt prog (hd :: tl) base) :
   prog[base]?=some hd:=by
 have h0:=h 0 (by simp)
 simpa using h0
theorem _j153 {prog : List Instr} {p : RegCmd} {s s' : Store}
   (hev : RegEval p s s') :
   ∀ {base exit : ℕ},SliceAt prog (p.flatten base exit) base →
     ∃ n,0 < n ∧ AddrReach prog n (base,s) (exit,s'):=by
 induction hev with
 | inc r s =>
   intro base exit hsl
   have h0 : prog[base]?=some (.inc r exit):=hsl.head
   exact ⟨1,by omega,AddrReach.succ (by simp [_j28,h0]) (AddrReach.zero _)⟩
 | dec r s =>
   intro base exit hsl
   have h0 : prog[base]?=some (.dec r exit):=hsl.head
   exact ⟨1,by omega,AddrReach.succ (by simp [_j28,h0]) (AddrReach.zero _)⟩
 | nop s =>
   intro base exit hsl
   have h0 : prog[base]?=some (.jz 0 exit exit):=hsl.head
   refine ⟨1,by omega,AddrReach.succ ?_ (AddrReach.zero _)⟩
   simp [_j28,h0]
 | @seq p q s s₁ s₂ _ _ ihp ihq =>
   intro base exit hsl
   obtain ⟨n1,hn1,hr1⟩:=ihp hsl.left
   have hslq : SliceAt prog (q.flatten (base+p.width) exit) (base+p.width):=by
     have:=hsl.right
     rwa [p.flatten_length] at this
   obtain ⟨n2,hn2,hr2⟩:=ihq hslq
   exact ⟨n1+n2,by omega,hr1.trans hr2⟩
 | @loop_zero r p s hsr =>
   intro base exit hsl
   have h0 : prog[base]?=some (.jz r exit (base+1)):=hsl.head
   refine ⟨1,by omega,AddrReach.succ ?_ (AddrReach.zero _)⟩
   simp [_j28,h0,hsr]
 | @loop_succ r p s s₁ s₂ hsr _ _ ihp ihl =>
   intro base exit hsl
   have h0 : prog[base]?=some (.jz r exit (base+1)):=hsl.head
   obtain ⟨n1,hn1,hr1⟩:=ihp hsl.tail
   obtain ⟨n2,hn2,hr2⟩:=ihl hsl
   have hs0 : _j28 prog base s=some (base+1,s):=by simp [_j28,h0,hsr]
   exact ⟨(n1+n2)+1,by omega,AddrReach.succ (st:=(base,s)) hs0 (hr1.trans hr2)⟩
def sylvQ : ℕ → ℕ
 | 0 => 1
 | n+1 => sylvQ n*(sylvQ n+1)
def sylvq (i : ℕ) : ℕ:=sylvQ i+1
theorem _j250 (n : ℕ) : 0 < sylvQ n:=by
 induction n with
 | zero => simp [sylvQ]
 | succ n ih => unfold sylvQ;positivity
theorem _j188 (i : ℕ) : 2 ≤ sylvq i:=by
 have:=_j250 i;unfold sylvq;omega
theorem _j271 : sylvq 0=2:=rfl
theorem _j237 {i j : ℕ} (h : i ≤ j) : sylvQ i ∣ sylvQ j:=by
 induction h with
 | refl => exact dvd_refl _
 | @step m _ ih => exact dvd_trans ih (dvd_mul_right _ _)
theorem _j94 {i N : ℕ} (h : i < N) : sylvq i ∣ sylvQ N:=by
 have h1 : sylvq i ∣ sylvQ (i+1):=dvd_mul_left _ _
 exact dvd_trans h1 (_j237 h)
theorem _j258 {i j : ℕ} (h : i ≠ j) : Nat.Coprime (sylvq i) (sylvq j):=by
 rcases lt_or_gt_of_ne h with hij | hji
 · have hd : sylvq i ∣ sylvQ j:=_j94 hij
   obtain ⟨c,hc⟩:=hd
   change Nat.Coprime (sylvq i) (sylvQ j+1)
   rw [hc,add_comm]
   exact Nat.Coprime.symm (by
     rw [Nat.coprime_add_mul_left_left]
     exact Nat.coprime_one_left _)
 · have hd : sylvq j ∣ sylvQ i:=_j94 hji
   obtain ⟨c,hc⟩:=hd
   change Nat.Coprime (sylvQ i+1) (sylvq j)
   rw [hc,add_comm]
   rw [Nat.coprime_add_mul_left_left]
   exact Nat.coprime_one_left _
def _j27 (N : ℕ) (s : Store) : ℕ :=
 ∏ i ∈ Finset.range N,(sylvq i) ^ (s i)
theorem storeCode_pos (N : ℕ) (s : Store) : 0 < _j27 N s:=by
 unfold _j27
 apply Finset.prod_pos
 intro i _
 have:=_j188 i
 positivity
theorem _j218 {N r : ℕ} (hr : r < N) (s : Store) :
   _j27 N (Function.update s r (s r+1))=sylvq r*_j27 N s:=by
 unfold _j27
 have hmem : r ∈ Finset.range N:=Finset.mem_range.mpr hr
 rw [← Finset.mul_prod_erase _ _ hmem,← Finset.mul_prod_erase _ _ hmem]
 have heq : ∏ i ∈ (Finset.range N).erase r,sylvq i ^ Function.update s r (s r+1) i =
     ∏ i ∈ (Finset.range N).erase r,sylvq i ^ s i:=by
   apply Finset.prod_congr rfl
   intro i hi
   simp [Function.update,(Finset.mem_erase.mp hi).1]
 rw [heq]
 simp [Function.update,pow_succ',mul_assoc]
theorem _j189 {N r : ℕ} (hr : r < N) {s : Store} (hsr : 0 < s r) :
   sylvq r*_j27 N (Function.update s r (s r - 1))=_j27 N s:=by
 have h:=_j218 hr (Function.update s r (s r - 1))
 have hupd : Function.update (Function.update s r (s r - 1)) r
     (Function.update s r (s r - 1) r+1)=s:=by
   funext x
   by_cases hx : x=r
   · subst hx;simp;omega
   · simp [Function.update,hx]
 rw [hupd] at h
 exact h.symm
theorem _j155 {N r : ℕ} (hr : r < N) (s : Store) :
   sylvq r ∣ _j27 N s ↔ 0 < s r:=by
 unfold _j27
 have hmem : r ∈ Finset.range N:=Finset.mem_range.mpr hr
 rw [← Finset.mul_prod_erase _ _ hmem]
 constructor
 · intro hd
   by_contra h0
   have hsr : s r=0:=by omega
   rw [hsr,pow_zero,one_mul] at hd
   have hcop : Nat.Coprime (sylvq r) (∏ i ∈ (Finset.range N).erase r,sylvq i ^ s i):=by
     apply Nat.Coprime.prod_right
     intro i hi
     exact (_j258 (Ne.symm (Finset.mem_erase.mp hi).1)).pow_right _
   have h1 : sylvq r ∣ 1:=by
     have hd' : sylvq r ∣ (∏ i ∈ (Finset.range N).erase r,sylvq i ^ s i)*1:=by
       simpa using hd
     exact hcop.dvd_of_dvd_mul_left hd'
   have h2:=_j188 r
   have h3:=Nat.le_of_dvd (by omega) h1
   omega
 · intro hpos
   exact dvd_mul_of_dvd_left (dvd_pow_self (sylvq r) (by omega)) _
theorem _j70 {N r : ℕ} (hr : r < N) (s : Store) :
   sylvq r ∣ (_j27 N s % sylvQ N) ↔ 0 < s r:=by
 have hd : sylvq r ∣ sylvQ N:=_j94 hr
 have hmod : sylvq r ∣ (_j27 N s % sylvQ N) ↔ sylvq r ∣ _j27 N s:=by
   have hdiv:=Nat.div_add_mod (_j27 N s) (sylvQ N)
   constructor
   · intro h
     rw [← hdiv]
     exact dvd_add (dvd_mul_of_dvd_left hd _) h
   · intro h
     have h1 : sylvq r ∣ sylvQ N*(_j27 N s / sylvQ N):=dvd_mul_of_dvd_left hd _
     rw [← hdiv] at h
     exact (Nat.dvd_add_right h1).mp h
 exact hmod.trans (_j155 hr s)
structure AffineMap where
 m : ℕ
 hm : 0 < m
 a : Fin m → ℕ
 b : Fin m → ℕ
def AffineMap.step (M : AffineMap) (y : ℕ) : Option ℕ :=
 let j:=y % M.m
 if j=0 then none
 else some (M.a ⟨j,Nat.mod_lt y M.hm⟩*(y / M.m)+M.b ⟨j,Nat.mod_lt y M.hm⟩)
inductive AffineStops (M : AffineMap) : ℕ → Prop
 | stop {y : ℕ} : y % M.m=0 → AffineStops M y
 | step {y y' : ℕ} : M.step y=some y' → AffineStops M y' → AffineStops M y
def _v9 (prog : List Instr) (N : ℕ) : AffineMap :=
 let K:=prog.length+2
 let Q:=sylvQ N
 let m:=K*Q
 have hm : 0 < m:=Nat.mul_pos (by omega) (_j250 N)
 { m:=m
   hm:=hm
   a:=fun ⟨j,_⟩ =>
     if j % K=0 then 0
     else
       match prog[j % K - 1]? with
       | some (.inc r _) => K*(sylvq r*Q)
       | some (.dec r _) =>
           let z:=j / K
           if sylvq r ∣ z then K*(Q / sylvq r) else K*Q
       | some (.jz _ _ _) => K*Q
       | _ => 0
   b:=fun ⟨j,_⟩ =>
     if j % K=0 then 0
     else
       let z:=j / K
       match prog[j % K - 1]? with
       | some (.inc r next) => K*(sylvq r*z)+next+1
       | some (.dec r next) =>
           if sylvq r ∣ z then K*(z / sylvq r)+next+1
           else K*z+next+1
       | some (.jz r znext nznext) =>
           K*z+(if sylvq r ∣ z then nznext else znext)+1
       | _ => 0 }
def _v4 (prog : List Instr) (N : ℕ) (a : ℕ) (s : Store) : ℕ :=
 (prog.length+2)*_j27 N s+a+1
def _j256 (prog : List Instr) (N : ℕ) : Prop :=
 ∀ ins ∈ prog,match ins with
   | .inc r next => r < N ∧ next < prog.length
   | .dec r next => r < N ∧ next < prog.length
   | .jz r znext nznext => r < N ∧ znext < prog.length ∧ nznext < prog.length
   | .halt => True
theorem _j93 {prog : List Instr} {N a : ℕ} {s : Store}
   (hregs : _j256 prog N) (ha : a < prog.length) :
   let M:=_v9 prog N
   let y:=_v4 prog N a s
   y % M.m ≠ 0 ∧
   match prog[a]? with
   | some .halt => M.step y=some 0
   | some _ =>
       match _j28 prog a s with
       | some (a',s') => M.step y=some (_v4 prog N a' s')
       | none => True
   | none => True:=by
 dsimp only
 set K:=prog.length+2
 set Q:=sylvQ N
 set H:=_j27 N s
 set M:=_v9 prog N
 set y:=_v4 prog N a s
 have hy_def : y=K*H+a+1:=rfl
 have hK : 0 < K:=by omega
 have hQ : 0 < Q:=_j250 N
 have ha1 : a+1 < K:=by omega
 have hm : M.m=K*Q:=rfl
 have hy_eq : y=K*Q*(H / Q)+(K*(H % Q)+(a+1)):=by
   have hdm:=Nat.div_add_mod H Q
   rw [hy_def]
   calc K*H+a+1=K*(Q*(H / Q)+H % Q)+a+1:=by rw [hdm]
     _=K*Q*(H / Q)+(K*(H % Q)+(a+1)):=by ring
 have hj_lt : K*(H % Q)+(a+1) < K*Q:=by
   have hlt : H % Q < Q:=Nat.mod_lt H hQ
   have : K*(H % Q)+K ≤ K*Q:=by
     calc K*(H % Q)+K=K*(H % Q+1):=by ring
       _ ≤ K*Q:=Nat.mul_le_mul_left K hlt
   omega
 have hy_mod : y % M.m=K*(H % Q)+(a+1):=by
   rw [hm,hy_eq,Nat.mul_add_mod,Nat.mod_eq_of_lt hj_lt]
 have hy_div : y / M.m=H / Q:=by
   rw [hm,hy_eq,Nat.mul_add_div (Nat.mul_pos hK hQ),Nat.div_eq_of_lt hj_lt,add_zero]
 set j:=y % M.m
 have hj_modK : j % K=a+1:=by
   rw [show j=K*(H % Q)+(a+1) from hy_mod,Nat.mul_add_mod,Nat.mod_eq_of_lt ha1]
 have hj_divK : j / K=H % Q:=by
   rw [show j=K*(H % Q)+(a+1) from hy_mod,Nat.mul_add_div hK,Nat.div_eq_of_lt ha1,add_zero]
 have hj_ne0 : j ≠ 0:=by
   intro h0;rw [h0,Nat.zero_mod] at hj_modK;omega
 refine ⟨hj_ne0,?_⟩
 have hget : prog[a]?=some prog[a]:=List.getElem?_eq_getElem ha
 have hins:=hregs prog[a] (List.getElem_mem ha)
 rw [hget]
 have hstep_eq : M.step y=some (M.a ⟨j,Nat.mod_lt y M.hm⟩*(H / Q)+M.b ⟨j,Nat.mod_lt y M.hm⟩):=by
   simp only [AffineMap.step,show y % M.m=j from rfl,hj_ne0,↓reduceIte,hy_div]
 cases hpa : prog[a] with
 | halt =>
   dsimp only
   rw [hstep_eq]
   have ha0 : M.a ⟨j,Nat.mod_lt y M.hm⟩=0:=by
     simp [M,_v9,show j % (prog.length+2)=a+1 from hj_modK,hget,hpa]
   have hb0 : M.b ⟨j,Nat.mod_lt y M.hm⟩=0:=by
     simp [M,_v9,show j % (prog.length+2)=a+1 from hj_modK,hget,hpa]
   rw [ha0,hb0];simp
 | inc r next =>
   rw [hpa] at hins
   dsimp only
   simp only [_j28,hget,hpa,hstep_eq]
   congr 1
   have ha_val : M.a ⟨j,Nat.mod_lt y M.hm⟩=K*(sylvq r*Q):=by
     simp [M,_v9,K,Q,show j % (prog.length+2)=a+1 from hj_modK,hget,hpa]
   have hb_val : M.b ⟨j,Nat.mod_lt y M.hm⟩=K*(sylvq r*(H % Q))+next+1:=by
     simp [M,_v9,K,show j % (prog.length+2)=a+1 from hj_modK,
       show j / (prog.length+2)=H % Q from hj_divK,hget,hpa]
   rw [ha_val,hb_val]
   have hdivmod : Q*(H / Q)+H % Q=H:=Nat.div_add_mod H Q
   have hsc : _j27 N (Function.update s r (s r+1))=sylvq r*H:=_j218 hins.1 s
   unfold _v4
   rw [hsc]
   calc K*(sylvq r*Q)*(H / Q)+(K*(sylvq r*(H % Q))+next+1)
       = K*(sylvq r*(Q*(H / Q)+H % Q))+next+1:=by ring
     _=K*(sylvq r*H)+next+1:=by rw [hdivmod]
 | dec r next =>
   rw [hpa] at hins
   dsimp only
   simp only [_j28,hget,hpa,hstep_eq]
   congr 1
   have hdvd_iff:=_j70 hins.1 s
   by_cases hpos : 0 < s r
   · have hdz : sylvq r ∣ (H % Q):=hdvd_iff.mpr hpos
     have hdQ : sylvq r ∣ Q:=_j94 hins.1
     have ha_val : M.a ⟨j,Nat.mod_lt y M.hm⟩=K*(Q / sylvq r):=by
       simp [M,_v9,K,Q,show j % (prog.length+2)=a+1 from hj_modK,
         show j / (prog.length+2)=H % Q from hj_divK,hget,hpa,hdz]
     have hb_val : M.b ⟨j,Nat.mod_lt y M.hm⟩=K*(H % Q / sylvq r)+next+1:=by
       simp [M,_v9,K,show j % (prog.length+2)=a+1 from hj_modK,
         show j / (prog.length+2)=H % Q from hj_divK,hget,hpa,hdz]
     rw [ha_val,hb_val]
     have hsc:=_j189 hins.1 hpos
     have hqpos : 0 < sylvq r:=by have:=_j188 r;omega
     have hdiv_eq : Q / sylvq r*(H / Q)+H % Q / sylvq r =
         _j27 N (Function.update s r (s r - 1)):=by
       apply Nat.eq_of_mul_eq_mul_left hqpos
       rw [hsc]
       calc sylvq r*(Q / sylvq r*(H / Q)+H % Q / sylvq r)
           = (sylvq r*(Q / sylvq r))*(H / Q)+sylvq r*(H % Q / sylvq r):=by ring
         _=Q*(H / Q)+H % Q:=by rw [Nat.mul_div_cancel' hdQ,Nat.mul_div_cancel' hdz]
         _=H:=Nat.div_add_mod H Q
     unfold _v4
     calc K*(Q / sylvq r)*(H / Q)+(K*(H % Q / sylvq r)+next+1)
         = K*(Q / sylvq r*(H / Q)+H % Q / sylvq r)+next+1:=by ring
       _=K*_j27 N (Function.update s r (s r - 1))+next+1:=by rw [hdiv_eq]
   · have hndz : ¬ sylvq r ∣ (H % Q):=fun h => hpos (hdvd_iff.mp h)
     have ha_val : M.a ⟨j,Nat.mod_lt y M.hm⟩=K*Q:=by
       simp [M,_v9,K,Q,show j % (prog.length+2)=a+1 from hj_modK,
         show j / (prog.length+2)=H % Q from hj_divK,hget,hpa,hndz]
     have hb_val : M.b ⟨j,Nat.mod_lt y M.hm⟩=K*(H % Q)+next+1:=by
       simp [M,_v9,K,show j % (prog.length+2)=a+1 from hj_modK,
         show j / (prog.length+2)=H % Q from hj_divK,hget,hpa,hndz]
     rw [ha_val,hb_val]
     have hsr0 : s r=0:=by omega
     have hupd : Function.update s r (s r - 1)=s:=by
       funext x;by_cases hx : x=r <;> simp [Function.update,hx,hsr0]
     unfold _v4
     rw [hupd]
     have hdivmod : Q*(H / Q)+H % Q=H:=Nat.div_add_mod H Q
     calc K*Q*(H / Q)+(K*(H % Q)+next+1)
         = K*(Q*(H / Q)+H % Q)+next+1:=by ring
       _=K*H+next+1:=by rw [hdivmod]
 | jz r znext nznext =>
   rw [hpa] at hins
   dsimp only
   simp only [_j28,hget,hpa,hstep_eq]
   congr 1
   have hdvd_iff:=_j70 hins.1 s
   have hdivmod : Q*(H / Q)+H % Q=H:=Nat.div_add_mod H Q
   have ha_val : M.a ⟨j,Nat.mod_lt y M.hm⟩=K*Q:=by
     simp [M,_v9,K,Q,show j % (prog.length+2)=a+1 from hj_modK,hget,hpa]
   unfold _v4
   by_cases hsr : s r=0
   · have hndz : ¬ sylvq r ∣ (H % Q):=fun h => by have:=hdvd_iff.mp h;omega
     have hb_val : M.b ⟨j,Nat.mod_lt y M.hm⟩=K*(H % Q)+znext+1:=by
       simp [M,_v9,K,show j % (prog.length+2)=a+1 from hj_modK,
         show j / (prog.length+2)=H % Q from hj_divK,hget,hpa,hndz]
     rw [ha_val,hb_val]
     simp only [hsr,↓reduceIte]
     calc K*Q*(H / Q)+(K*(H % Q)+znext+1)
         = K*(Q*(H / Q)+H % Q)+znext+1:=by ring
       _=K*H+znext+1:=by rw [hdivmod]
   · have hdz : sylvq r ∣ (H % Q):=hdvd_iff.mpr (by omega)
     have hb_val : M.b ⟨j,Nat.mod_lt y M.hm⟩=K*(H % Q)+nznext+1:=by
       simp [M,_v9,K,show j % (prog.length+2)=a+1 from hj_modK,
         show j / (prog.length+2)=H % Q from hj_divK,hget,hpa,hdz]
     rw [ha_val,hb_val]
     simp only [hsr,↓reduceIte]
     calc K*Q*(H / Q)+(K*(H % Q)+nznext+1)
         = K*(Q*(H / Q)+H % Q)+nznext+1:=by ring
       _=K*H+nznext+1:=by rw [hdivmod]
private theorem _j226 (p : RegCmd) (base exit N L : ℕ)
   (hmax : p.maxReg ≤ N) (hbd : base+p.width ≤ L) (hexit : exit < L) :
   ∀ ins ∈ p.flatten base exit,match ins with
     | .inc r next => r < N ∧ next < L
     | .dec r next => r < N ∧ next < L
     | .jz r znext nznext => r < N ∧ znext < L ∧ nznext < L
     | .halt => True:=by
 induction p generalizing base exit with
 | inc r =>
   simp [RegCmd.flatten,RegCmd.maxReg] at hmax ⊢
   exact ⟨by omega,hexit⟩
 | dec r =>
   simp [RegCmd.flatten,RegCmd.maxReg] at hmax ⊢
   exact ⟨by omega,hexit⟩
 | nop =>
   simp only [RegCmd.flatten,RegCmd.maxReg,List.mem_singleton,forall_eq] at hmax ⊢
   exact ⟨by omega,hexit,hexit⟩
 | seq p q ihp ihq =>
   simp only [RegCmd.flatten,RegCmd.maxReg,RegCmd.width] at hmax hbd ⊢
   intro ins hmem
   rcases List.mem_append.mp hmem with h1 | h2
   · exact ihp base (base+p.width) (by omega) (by omega) (by have:=q.width_pos;omega) ins h1
   · exact ihq (base+p.width) exit (by omega) (by omega) hexit ins h2
 | loop r p ihp =>
   simp only [RegCmd.flatten,RegCmd.maxReg,RegCmd.width,List.mem_cons] at hmax hbd ⊢
   intro ins hmem
   rcases hmem with rfl | hmem
   · exact ⟨by omega,hexit,by have:=p.width_pos;omega⟩
   · exact ihp (base+1) base (by omega) (by omega) (by omega) ins hmem
private theorem _j139 {M : AffineMap} {y y' : ℕ}
   (hstep : M.step y=some y') (hy : y % M.m ≠ 0) :
   AffineStops M y ↔ AffineStops M y':=by
 constructor
 · intro h
   cases h with
   | stop h0 => exact absurd h0 hy
   | step hs hnext =>
     rw [hstep] at hs
     injection hs with heq
     rw [heq];exact hnext
 · exact AffineStops.step hstep
private theorem _j79 {prog : List Instr} {N : ℕ}
   (hregs : _j256 prog N) {n : ℕ} {a₁ a₂ : ℕ} {s₁ s₂ : Store}
   (hr : AddrReach prog n (a₁,s₁) (a₂,s₂))
   (hlt : ∀ a s a' s',_j28 prog a s=some (a',s') → a < prog.length) :
   AffineStops (_v9 prog N) (_v4 prog N a₁ s₁) ↔
    AffineStops (_v9 prog N) (_v4 prog N a₂ s₂):=by
 suffices ∀ {m st₁ st₂},AddrReach prog m st₁ st₂ →
     (AffineStops (_v9 prog N) (_v4 prog N st₁.1 st₁.2) ↔
      AffineStops (_v9 prog N) (_v4 prog N st₂.1 st₂.2)) from
   this hr
 intro m st₁ st₂ hreach
 induction hreach with
 | zero => rfl
 | @succ k st st1 st2 hs _ ih =>
   obtain ⟨a,s⟩:=st
   obtain ⟨a',s'⟩:=st1
   have ha : a < prog.length:=hlt a s a' s' hs
   have hc:=_j93 hregs ha (s:=s)
   obtain ⟨hmod,hmatch⟩:=hc
   have hget : prog[a]?=some prog[a]:=List.getElem?_eq_getElem ha
   rw [hget] at hmatch
   have hnot_halt : prog[a] ≠ .halt:=by
     intro hh
     simp [_j28,hget,hh] at hs
   have hstep_eq : (_v9 prog N).step (_v4 prog N a s) =
       some (_v4 prog N a' s'):=by
     cases hpa : prog[a] with
     | halt => exact absurd hpa hnot_halt
     | inc _ _ => simpa [hpa,hs] using hmatch
     | dec _ _ => simpa [hpa,hs] using hmatch
     | jz _ _ _ => simpa [hpa,hs] using hmatch
   exact (_j139 hstep_eq hmod).trans ih
theorem _j144 :
   ∃ (M : AffineMap) (K : ℕ),0 < K ∧
     ∀ c : Nat.Partrec.Code,
       AffineStops M (K*2 ^ (Encodable.encode c)+1) ↔ (c.eval 0).Dom:=by
 let g : ℕ → ℕ → ℕ:=fun x d =>
   if (Nat.Partrec.Code.evaln d (Nat.Partrec.Code.ofNatCode x) 0).isSome then 0 else 1
 have hg_prim : Primrec₂ g:=by
   have hof : Primrec Nat.Partrec.Code.ofNatCode:=by
     rw [← Nat.Partrec.Code.ofNatCode_eq]
     exact Primrec.ofNat Nat.Partrec.Code
   have hevaln : Primrec fun p : ℕ × ℕ =>
       Nat.Partrec.Code.evaln p.2 (Nat.Partrec.Code.ofNatCode p.1) 0:=by
     exact Nat.Partrec.Code.primrec_evaln.comp
       ((Primrec.snd.pair (hof.comp Primrec.fst)).pair (Primrec.const 0))
   have hisSome : Primrec (fun o : Option ℕ => o.isSome):=by
     have : (fun o : Option ℕ => o.isSome)=fun o => Option.casesOn o false (fun _ => true):=by
       funext o;cases o <;> rfl
     rw [this]
     exact Primrec.option_casesOn Primrec.id (Primrec.const false) (Primrec.const true)
   have hpred : PrimrecPred fun p : ℕ × ℕ =>
       (Nat.Partrec.Code.evaln p.2 (Nat.Partrec.Code.ofNatCode p.1) 0).isSome=true :=
     Primrec.eq.comp (hisSome.comp hevaln) (Primrec.const true)
   exact Primrec.ite hpred (Primrec.const 0) (Primrec.const 1)
 have hg_prim' : @Nat.Primrec' 2 fun v => g v.head v.tail.head :=
   Nat.Primrec'.prim_iff₂.mpr hg_prim
 obtain ⟨pg,hpg⟩:=_j143' hg_prim' 2 ![0,1] (fun i => by fin_cases i <;> decide)
 let w:=pg.width
 let prog : List Instr:=pg.flatten 0 w++[.jz 2 (w+2) (w+1),.inc 1 0,.halt]
 let N:=max 3 pg.maxReg
 have hlen : prog.length=w+3:=by simp [prog,w,RegCmd.flatten_length]
 have hregs : _j256 prog N:=by
   intro ins hmem
   rcases List.mem_append.mp hmem with h1 | h2
   · have hfl:=_j226 pg 0 w N (w+3) (by omega) (by omega) (by omega) ins h1
     rw [hlen];exact hfl
   · simp only [List.mem_cons,List.not_mem_nil,or_false] at h2
     rw [hlen]
     rcases h2 with rfl | rfl | rfl
     · exact ⟨by omega,by omega,by omega⟩
     · exact ⟨by omega,by omega⟩
     · trivial
 have hsl : SliceAt prog (pg.flatten 0 w) 0:=by
   intro i hi
   have hlt : i < prog.length:=by
     rw [hlen];rw [RegCmd.flatten_length] at hi;omega
   simp only [zero_add,List.getElem?_eq_getElem hlt]
   congr 1
   exact List.getElem_append_left hi
 let M:=_v9 prog N
 let K:=prog.length+2
 refine ⟨M,K,by omega,fun c => ?_⟩
 set x:=Encodable.encode c
 have hinit_code : _j27 N (fun r => if r=0 then x else 0)=2 ^ x:=by
   unfold _j27
   have hmem : 0 ∈ Finset.range N:=Finset.mem_range.mpr (by omega)
   rw [← Finset.mul_prod_erase _ _ hmem]
   have hrest : ∏ i ∈ (Finset.range N).erase 0,sylvq i ^ (if i=0 then x else 0)=1:=by
     apply Finset.prod_eq_one
     intro i hi
     simp [(Finset.mem_erase.mp hi).1]
   rw [hrest,mul_one]
   simp [_j271]
 have hinit_eq : K*2 ^ x+1=_v4 prog N 0 (fun r => if r=0 then x else 0):=by
   unfold _v4
   rw [hinit_code]
 rw [hinit_eq]
 have hdom_iff : (c.eval 0).Dom ↔ ∃ d,g x d=0:=by
   have hof : Nat.Partrec.Code.ofNatCode x=c:=by
     rw [← Nat.Partrec.Code.ofNatCode_eq]
     exact Denumerable.ofNat_encode c
   constructor
   · intro hdom
     obtain ⟨v,hv⟩:=Part.dom_iff_mem.mp hdom
     obtain ⟨d,hd⟩:=Nat.Partrec.Code.evaln_complete.mp hv
     refine ⟨d,?_⟩
     simp only [g,hof]
     have : (Nat.Partrec.Code.evaln d c 0).isSome=true:=by
       cases hopt : Nat.Partrec.Code.evaln d c 0 with
       | none => simp [hopt] at hd
       | some _ => rfl
     simp [this]
   · rintro ⟨d,hd⟩
     simp only [g,hof] at hd
     have his : (Nat.Partrec.Code.evaln d c 0).isSome=true:=by
       by_contra hf
       simp [hf] at hd
     cases hopt : Nat.Partrec.Code.evaln d c 0 with
     | none => simp [hopt] at his
     | some v =>
       exact Part.dom_iff_mem.mpr ⟨v,Nat.Partrec.Code.evaln_sound (Option.mem_def.mpr hopt)⟩
 rw [hdom_iff]
 have hlt_step : ∀ a s a' s',_j28 prog a s=some (a',s') → a < prog.length:=by
   intro a s a' s' hs
   by_contra hge
   have hnone : prog[a]?=none:=List.getElem?_eq_none (by omega)
   simp [_j28,hnone] at hs
 have hround : ∀ (s : Store),s 0=x →
     ∃ s' : Store,
       s' 0=x ∧ s' 1=s 1 ∧ s' 2=g x (s 1) ∧
       (AffineStops M (_v4 prog N 0 s) ↔
         AffineStops M (_v4 prog N w s')):=by
   intro s hs0
   obtain ⟨s',hev,hpres,hval⟩:=hpg s
   obtain ⟨n,_,hr⟩:=_j153 hev hsl
   refine ⟨s',by rw [hpres 0 (by omega),hs0],hpres 1 (by omega),?_,
     _j79 hregs hr hlt_step⟩
   rw [hval]
   simp [hs0]
 have hpw : prog[w]?=some (.jz 2 (w+2) (w+1)):=by
   show (pg.flatten 0 w++[.jz 2 (w+2) (w+1),.inc 1 0,.halt])[w]?=_
   rw [List.getElem?_append_right (by rw [RegCmd.flatten_length])]
   simp [RegCmd.flatten_length,w]
 have hpw1 : prog[w+1]?=some (.inc 1 0):=by
   show (pg.flatten 0 w++[.jz 2 (w+2) (w+1),.inc 1 0,.halt])[w+1]?=_
   rw [List.getElem?_append_right (by rw [RegCmd.flatten_length];omega)]
   simp [RegCmd.flatten_length,w]
 have hpw2 : prog[w+2]?=some .halt:=by
   show (pg.flatten 0 w++[.jz 2 (w+2) (w+1),.inc 1 0,.halt])[w+2]?=_
   rw [List.getElem?_append_right (by rw [RegCmd.flatten_length];omega)]
   simp [RegCmd.flatten_length,w]
 have hstep_w : ∀ (s : Store),
     (s 2=0 → AffineStops M (_v4 prog N w s)) ∧
     (s 2 ≠ 0 →
       (AffineStops M (_v4 prog N w s) ↔
        AffineStops M (_v4 prog N 0 (Function.update s 1 (s 1+1))))):=by
   intro s
   constructor
   · intro hs2
     have hr1 : AddrReach prog 1 (w,s) (w+2,s) :=
       AddrReach.succ (st:=(w,s)) (by simp [_j28,hpw,hs2]) (AddrReach.zero _)
     rw [_j79 hregs hr1 hlt_step]
     have hc:=_j93 hregs (a:=w+2) (by rw [hlen];omega) (s:=s)
     rw [hpw2] at hc
     exact AffineStops.step hc.2 (AffineStops.stop (Nat.zero_mod _))
   · intro hs2
     have hr2 : AddrReach prog 2 (w,s) (0,Function.update s 1 (s 1+1)) :=
       AddrReach.succ (st:=(w,s)) (by simp [_j28,hpw,hs2])
         (AddrReach.succ (st:=(w+1,s)) (by simp [_j28,hpw1]) (AddrReach.zero _))
     exact _j79 hregs hr2 hlt_step
 constructor
 ·
   suffices ∀ y,AffineStops M y →
       ∀ s : Store,s 0=x → y=_v4 prog N 0 s → ∃ d,g x d=0 by
     intro hst
     exact this _ hst (fun r => if r=0 then x else 0) rfl rfl
   intro y hst
   have hcount : ∀ {y},AffineStops M y → ∃ k,Nat.iterate (fun o => o.bind M.step) k (some y)=some 0 ∨
       ∃ z,Nat.iterate (fun o => o.bind M.step) k (some y)=some z ∧ z % M.m=0:=by
     intro y hy
     induction hy with
     | @stop y h0 => exact ⟨0,Or.inr ⟨y,rfl,h0⟩⟩
     | @step y y' hs _ ih =>
       obtain ⟨k,hk⟩:=ih
       refine ⟨k+1,?_⟩
       rw [Function.iterate_succ_apply]
       simpa [hs] using hk
   intro s hs0 heq
   obtain ⟨k,hk⟩:=hcount hst
   clear hst
   induction k using Nat.strong_induction_on generalizing y s with
   | h k ih =>
     obtain ⟨s',hs'0,hs'1,hs'2,_⟩:=hround s hs0
     by_cases hg0 : g x (s 1)=0
     · exact ⟨s 1,hg0⟩
     ·
       obtain ⟨s'',hev,hpres,hval⟩:=hpg s
       obtain ⟨n,hn,hr⟩:=_j153 hev hsl
       have hs''2 : s'' 2 ≠ 0:=by
         rw [hval];simpa [hs0] using hg0
       have hr_full : AddrReach prog (n+2) (0,s) (0,Function.update s'' 1 (s'' 1+1)) :=
         hr.trans (AddrReach.succ (st:=(w,s'')) (by simp [_j28,hpw,hs''2])
           (AddrReach.succ (st:=(w+1,s'')) (by simp [_j28,hpw1]) (AddrReach.zero _)))
       have hiter : ∀ {m st1 st2},AddrReach prog m st1 st2 →
           (∀ j < m,∀ z,Nat.iterate (fun o => o.bind M.step) j (some (_v4 prog N st1.1 st1.2))=some z → z % M.m ≠ 0) ∧
           Nat.iterate (fun o => o.bind M.step) m (some (_v4 prog N st1.1 st1.2)) =
             some (_v4 prog N st2.1 st2.2):=by
         intro m st1 st2 hreach
         induction hreach with
         | zero => exact ⟨fun j hj => by omega,rfl⟩
         | @succ m' st st1 st2 hs _ ih_r =>
           obtain ⟨a,sa⟩:=st
           obtain ⟨a',sa'⟩:=st1
           have ha:=hlt_step a sa a' sa' hs
           have hc:=_j93 hregs ha (s:=sa)
           have hget : prog[a]?=some prog[a]:=List.getElem?_eq_getElem ha
           have hnh : prog[a] ≠ .halt:=fun hh => by simp [_j28,hget,hh] at hs
           have hst_eq : M.step (_v4 prog N a sa)=some (_v4 prog N a' sa'):=by
             rw [hget] at hc
             cases hpa : prog[a] with
             | halt => exact absurd hpa hnh
             | inc _ _ => simpa [hpa,hs] using hc.2
             | dec _ _ => simpa [hpa,hs] using hc.2
             | jz _ _ _ => simpa [hpa,hs] using hc.2
           refine ⟨fun j hj z hz => ?_,?_⟩
           · cases j with
             | zero =>
               simp at hz;rw [← hz];exact hc.1
             | succ j' =>
               rw [Function.iterate_succ_apply] at hz
               simp only [Option.bind_some,hst_eq] at hz
               exact ih_r.1 j' (by omega) z hz
           · rw [Function.iterate_succ_apply]
             simp only [Option.bind_some,hst_eq]
             exact ih_r.2
       have hstep_full:=hiter hr_full
       have hk_ge : n+2 ≤ k:=by
         by_contra hlt_k
         rcases hk with hk0 | ⟨z,hz,hz0⟩
         · rw [heq] at hk0
           have hne:=hstep_full.1 k (by omega) 0 hk0
           exact hne (Nat.zero_mod _)
         · rw [heq] at hz
           exact hstep_full.1 k (by omega) z hz hz0
       let k':=k - (n+2)
       have hk_eq : k=k'+(n+2):=by omega
       have hk' : Nat.iterate (fun o => o.bind M.step) k'
             (some (_v4 prog N 0 (Function.update s'' 1 (s'' 1+1))))=some 0 ∨
           ∃ z,Nat.iterate (fun o => o.bind M.step) k'
             (some (_v4 prog N 0 (Function.update s'' 1 (s'' 1+1))))=some z ∧ z % M.m=0:=by
         rw [heq,hk_eq,Function.iterate_add_apply,hstep_full.2] at hk
         exact hk
       exact ih k' (by omega) (_v4 prog N 0 (Function.update s'' 1 (s'' 1+1)))
         (Function.update s'' 1 (s'' 1+1)) (by simp [Function.update,hpres 0 (by omega),hs0]) rfl hk'
 ·
   rintro ⟨d,hd⟩
   suffices ∀ (rem : ℕ) (s : Store),s 0=x → s 1+rem=d →
       AffineStops M (_v4 prog N 0 s) by
     exact this d (fun r => if r=0 then x else 0) rfl (by simp)
   intro rem
   induction rem with
   | zero =>
     intro s hs0 hs1
     obtain ⟨s',_,hs'1,hs'2,hiff⟩:=hround s hs0
     rw [hiff]
     apply (hstep_w s').1
     have hsd : s 1=d:=by omega
     rw [hs'2,hsd];exact hd
   | succ rem ih =>
     intro s hs0 hs1
     obtain ⟨s',hs'0,hs'1,hs'2,hiff⟩:=hround s hs0
     rw [hiff]
     by_cases h0 : s' 2=0
     · exact (hstep_w s').1 h0
     · rw [(hstep_w s').2 h0]
       apply ih (Function.update s' 1 (s' 1+1))
       · simp [Function.update,hs'0]
       · simp [Function.update,hs'1];omega
structure _j38 where
 period : ℕ
 hp : 0 < period
 table : ℕ → List Bool
 stopIdx : ℕ
 hstop : stopIdx < period
inductive TagFires (T : _j38) : ℕ → List Bool → Prop
 | hit {idx : ℕ} {rest : List Bool} :
     idx % T.period=T.stopIdx → TagFires T idx (true :: rest)
 | step {idx : ℕ} {b : Bool} {rest : List Bool} :
     (b=true → idx % T.period ≠ T.stopIdx) →
     TagFires T (idx+1) (rest++if b then T.table (idx % T.period) else []) →
     TagFires T idx (b :: rest)
def _k0 (T : _j38) : ℕ → List Bool → Bool × List Bool
 | _,[] => (false,[])
 | idx,b :: bs =>
   if b=true ∧ idx % T.period=T.stopIdx then (true,[])
   else
     let emitted:=if b then T.table (idx % T.period) else []
     let (fired,restOut):=_k0 T (idx+1) bs
     (fired,emitted++restOut)
theorem _j10 (T : _j38) (idx : ℕ) (pref rest : List Bool) :
   TagFires T idx (pref++rest) ↔
     (_k0 T idx pref).1=true ∨
     TagFires T (idx+pref.length) (rest++(_k0 T idx pref).2):=by
 induction pref generalizing idx rest with
 | nil => simp [_k0]
 | cons b bs ih =>
   simp only [List.cons_append,List.length_cons,_k0]
   by_cases hhit : b=true ∧ idx % T.period=T.stopIdx
   · rcases hhit with ⟨rfl,hmod⟩
     simp only [true_and,hmod,↓reduceIte,true_or,iff_true]
     exact TagFires.hit hmod
   · simp only [hhit,↓reduceIte]
     have hne : b=true → idx % T.period ≠ T.stopIdx:=fun hb hm => hhit ⟨hb,hm⟩
     have hstep_iff : TagFires T idx (b :: (bs++rest)) ↔
         TagFires T (idx+1) ((bs++rest)++if b then T.table (idx % T.period) else []):=by
       constructor
       · intro hf
         cases hf with
         | hit hm => exact absurd ⟨rfl,hm⟩ hhit
         | step _ hnext => exact hnext
       · exact TagFires.step hne
     rw [hstep_iff,List.append_assoc,ih (idx+1) (rest++if b then T.table (idx % T.period) else [])]
     have hidx : idx+1+bs.length=idx+(bs.length+1):=by omega
     rw [hidx,List.append_assoc]
def oneHot (s r : ℕ) : List Bool :=
 List.ofFn fun i : Fin s => decide (i.val=r)
theorem _j11 (s r : ℕ) : (oneHot s r).length=s:=by
 simp [oneHot]
def blockF : List Bool:=oneHot 5 0
def blockZ : List Bool:=oneHot 5 1
def blockQ (m : ℕ) : List Bool:=oneHot (5*m) 2
def _j117 (m : ℕ) : List Bool:=oneHot (5*m) 3
def blockI (m : ℕ) : List Bool:=oneHot (5*m) 4
def _j6 {α : Type} (n : ℕ) (w : List α) : List α :=
 (List.replicate n w).flatten
theorem _j191 {α : Type} (w : List α) : _j6 0 w=[]:=rfl
theorem _j90 {α : Type} (n : ℕ) (w : List α) :
   _j6 (n+1) w=w++_j6 n w:=rfl
theorem _x7 {α : Type} (n : ℕ) (w : List α) :
   (_j6 n w).length=n*w.length:=by
 induction n with
 | zero => simp [_j6]
 | succ n ih => simp [_j90,ih];ring
theorem _j81 {α : Type} (a b : ℕ) (w : List α) :
   _j6 (a+b) w=_j6 a w++_j6 b w:=by
 induction a with
 | zero => simp [_j6]
 | succ a ih =>
   rw [Nat.succ_add,_j90,_j90,ih,List.append_assoc]
def _j48 (M : AffineMap) (idx : ℕ) : List Bool :=
 let p0:=5*M.m
 let r:=idx % p0
 let j:=r / 5
 let rem:=r % 5
 if hj : j < M.m then
   if rem=0 then
     if j+1=M.m then blockQ M.m else []
   else if rem=1 then
     _j117 M.m++List.replicate (5*(M.m - j - 1)) false
   else if rem=2 then
     let prev:=if j=0 then M.m - 1 else j - 1
     have hprev : prev < M.m:=by have:=M.hm;dsimp [prev];split_ifs <;> omega
     _j6 (M.a ⟨prev,hprev⟩) blockF
   else if rem=3 then
     let prev:=if j=0 then M.m - 1 else j - 1
     have hprev : prev < M.m:=by have:=M.hm;dsimp [prev];split_ifs <;> omega
     _j6 (M.b ⟨prev,hprev⟩) blockF++blockZ
   else
     if j=0 then blockZ else []
 else []
def _v3 (M : AffineMap) : _j38 where
 period:=5*M.m
 hp:=by have:=M.hm;omega
 table:=_j48 M
 stopIdx:=1
 hstop:=by have:=M.hm;omega
private theorem _j43 (T : _j38) (idx n : ℕ) :
   _k0 T idx (List.replicate n false)=(false,[]):=by
 induction n generalizing idx with
 | zero => rfl
 | succ n ih =>
   simp [List.replicate_succ,_k0,ih]
private theorem _j83 (T : _j38) (idx : ℕ) (u v : List Bool)
   (hu : (_k0 T idx u).1=false) :
   _k0 T idx (u++v) =
     ((_k0 T (idx+u.length) v).1,
      (_k0 T idx u).2++(_k0 T (idx+u.length) v).2):=by
 induction u generalizing idx with
 | nil => simp [_k0]
 | cons b bs ih =>
   simp only [List.cons_append,List.length_cons,_k0] at hu ⊢
   by_cases hhit : b=true ∧ idx % T.period=T.stopIdx
   · simp [hhit] at hu
   · simp only [hhit,↓reduceIte] at hu ⊢
     have hih:=ih (idx+1) hu
     rw [hih]
     have hidx : idx+1+bs.length=idx+(bs.length+1):=by omega
     rw [hidx]
     simp [List.append_assoc]
private theorem _j267 {s r : ℕ} (hr : r < s) :
   oneHot s r=List.replicate r false++true :: List.replicate (s - r - 1) false:=by
 apply List.ext_getElem?
 intro i
 by_cases hi : i < s
 · rw [List.getElem?_eq_getElem (by rw [_j11];exact hi)]
   simp only [oneHot,List.getElem_ofFn]
   by_cases hlt : i < r
   · rw [List.getElem?_append_left (by simp;exact hlt),List.getElem?_replicate]
     simp [hlt,Nat.ne_of_lt hlt]
   · rw [List.getElem?_append_right (by simp;omega),List.length_replicate]
     by_cases heq : i=r
     · subst heq;simp
     · obtain ⟨k,hk⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : i - r ≠ 0)
       rw [hk,List.getElem?_cons_succ,List.getElem?_replicate]
       simp [show k < s - r - 1 by omega,heq]
 · rw [List.getElem?_eq_none (by rw [_j11];omega),
       List.getElem?_eq_none (by simp;omega)]
private theorem _j17 (T : _j38) (idx s r : ℕ) (hr : r < s)
   (hne : (idx+r) % T.period ≠ T.stopIdx) :
   _k0 T idx (oneHot s r)=(false,T.table ((idx+r) % T.period)):=by
 rw [_j267 hr]
 have h1:=_j43 T idx r
 rw [_j83 T idx _ _ (by rw [h1])]
 rw [h1,List.length_replicate,List.nil_append]
 simp only [_k0,true_and,hne,↓reduceIte,_j43,List.append_nil]
theorem _j182 (M : AffineMap) :
   _k0 (_v3 M) 0 (blockI M.m)=(false,blockZ):=by
 have hm:=M.hm
 have hne : (0+4) % (_v3 M).period ≠ (_v3 M).stopIdx:=by
   simp only [_v3,zero_add]
   have : 4 < 5*M.m:=by omega
   rw [Nat.mod_eq_of_lt this];omega
 rw [blockI,_j17 (_v3 M) 0 (5*M.m) 4 (by omega) hne]
 congr 1
 simp only [_v3,_j48,zero_add]
 have h4 : 4 % (5*M.m)=4:=Nat.mod_eq_of_lt (by omega)
 simp [h4,hm]
private theorem _j119 (M : AffineMap) (z : ℕ) :
   _k0 (_v3 M) 0 (_j6 z blockF)=(false,_j6 (z / M.m) (blockQ M.m)):=by
 have hm:=M.hm
 induction z with
 | zero => simp [_j6,_k0]
 | succ z ih =>
   have hrep : _j6 (z+1) blockF=_j6 z blockF++blockF:=by
     rw [_j81,_j90,_j191,List.append_nil]
   rw [hrep]
   rw [_j83 (_v3 M) 0 _ _ (by rw [ih])]
   rw [ih]
   have hlen : (_j6 z blockF).length=5*z:=by
     rw [_x7,blockF,_j11];ring
   rw [hlen,zero_add]
   have hmod_5z : (5*z+0) % (5*M.m)=5*(z % M.m):=by
     rw [add_zero,Nat.mul_mod_mul_left]
   have hne : (5*z+0) % (_v3 M).period ≠ (_v3 M).stopIdx:=by
     simp only [_v3,hmod_5z];omega
   rw [blockF,_j17 (_v3 M) (5*z) 5 0 (by omega) hne]
   simp only [_v3,_j48,hmod_5z]
   have hlt : z % M.m < M.m:=Nat.mod_lt z hm
   have hmod_id : (5*(z % M.m)) % (5*M.m)=5*(z % M.m):=Nat.mod_eq_of_lt (by omega)
   have hdiv5 : 5*(z % M.m) / 5=z % M.m:=Nat.mul_div_cancel_left _ (by omega)
   have hmod5 : 5*(z % M.m) % 5=0:=Nat.mul_mod_right 5 _
   simp only [hmod_id,hdiv5,hmod5,hlt,↓reduceDIte,↓reduceIte]
   by_cases hlast : z % M.m+1=M.m
   · simp only [hlast,↓reduceIte]
     have hdiv_succ : (z+1) / M.m=z / M.m+1:=by
       have hdm:=Nat.div_add_mod z M.m
       have : z+1=M.m*(z / M.m+1):=by linarith
       rw [this,Nat.mul_div_cancel_left _ hm]
     rw [hdiv_succ,_j81,_j90,_j191,List.append_nil]
   · simp only [hlast,↓reduceIte,List.append_nil]
     have hdiv_same : (z+1) / M.m=z / M.m:=by
       have hdm:=Nat.div_add_mod z M.m
       have h1 : z+1=M.m*(z / M.m)+(z % M.m+1):=by linarith
       have hlt1 : z % M.m+1 < M.m:=by omega
       rw [h1,Nat.mul_add_div hm,Nat.div_eq_of_lt hlt1,add_zero]
     rw [hdiv_same]
private theorem _j118 (M : AffineMap) (j k : ℕ) (hj : j < M.m) (hj0 : j ≠ 0) :
   _k0 (_v3 M) (5*((j+1) % M.m)) (_j6 k (blockQ M.m)) =
     (false,_j6 (M.a ⟨j,hj⟩*k) blockF):=by
 set u:=(j+1) % M.m
 have hm:=M.hm
 have hu : u < M.m:=Nat.mod_lt _ hm
 induction k with
 | zero => simp [_j6,_k0]
 | succ k ih =>
   have hrep : _j6 (k+1) (blockQ M.m)=_j6 k (blockQ M.m)++blockQ M.m:=by
     rw [_j81,_j90,_j191,List.append_nil]
   rw [hrep]
   rw [_j83 (_v3 M) (5*u) _ _ (by rw [ih])]
   rw [ih]
   have hlen : (_j6 k (blockQ M.m)).length=5*M.m*k:=by
     rw [_x7,blockQ,_j11];ring
   rw [hlen]
   have hmod : (5*u+5*M.m*k+2) % (5*M.m)=5*u+2:=by
     have : 5*u+5*M.m*k+2=(5*M.m)*k+(5*u+2):=by ring
     rw [this,Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)]
   have hne : (5*u+5*M.m*k+2) % (_v3 M).period ≠ (_v3 M).stopIdx:=by
     simp only [_v3,hmod];omega
   rw [blockQ,_j17 (_v3 M) _ (5*M.m) 2 (by omega) hne]
   simp only [_v3,_j48,hmod]
   have hmod_id : (5*u+2) % (5*M.m)=5*u+2:=Nat.mod_eq_of_lt (by omega)
   have hdiv5 : (5*u+2) / 5=u:=by omega
   have hmod5 : (5*u+2) % 5=2:=by omega
   simp only [hmod_id,hdiv5,hmod5,hu,↓reduceDIte,show (2 : ℕ) ≠ 0 by omega,show (2 : ℕ) ≠ 1 by omega,↓reduceIte]
   have hprev : (if u=0 then M.m - 1 else u - 1)=j:=by
     by_cases hlast : j+1=M.m
     · have hu0 : u=0:=by simp [u,hlast]
       simp [hu0];omega
     · have hult : j+1 < M.m:=by omega
       have hu_eq : u=j+1:=Nat.mod_eq_of_lt hult
       simp [hu_eq]
   have hfin : (⟨if u=0 then M.m - 1 else u - 1,by split_ifs <;> omega⟩ : Fin M.m)=⟨j,hj⟩ :=
     Fin.ext hprev
   rw [hfin]
   have hmul : M.a ⟨j,hj⟩*(k+1)=M.a ⟨j,hj⟩*k+M.a ⟨j,hj⟩:=by ring
   rw [hmul,_j81]
private theorem _j31 (T : _j38) {idx₁ idx₂ : ℕ} (q : List Bool)
   (h : idx₁ % T.period=idx₂ % T.period) :
   TagFires T idx₁ q ↔ TagFires T idx₂ q:=by
 suffices ∀ i₁ i₂ q,i₁ % T.period=i₂ % T.period → TagFires T i₁ q → TagFires T i₂ q from
   ⟨this idx₁ idx₂ q h,this idx₂ idx₁ q h.symm⟩
 intro i₁ i₂ q hm hf
 induction hf generalizing i₂ with
 | hit hstop =>
   rw [hm] at hstop
   exact TagFires.hit hstop
 | @step idx b rest hne _ ih =>
   have hne' : b=true → i₂ % T.period ≠ T.stopIdx:=by rw [← hm];exact hne
   apply TagFires.step hne'
   rw [← hm]
   apply ih (i₂+1)
   rw [Nat.add_mod,hm,← Nat.add_mod]
private theorem _j120 (M : AffineMap) (z : ℕ) :
   if z % M.m=0 then
     TagFires (_v3 M) 0 (_j6 z blockF++blockZ)
   else
     TagFires (_v3 M) 0 (_j6 z blockF++blockZ) ↔
       TagFires (_v3 M) 0 (_j6 (M.a ⟨z % M.m,Nat.mod_lt z M.hm⟩*(z / M.m) +
         M.b ⟨z % M.m,Nat.mod_lt z M.hm⟩) blockF++blockZ):=by
 set T:=_v3 M
 have hm:=M.hm
 set j:=z % M.m
 set k:=z / M.m
 have hj : j < M.m:=Nat.mod_lt z hm
 have hlenF : (_j6 z blockF).length=5*z:=by
   rw [_x7,blockF,_j11];ring
 have hp1:=_j119 M z
 have hiff1:=_j10 T 0 (_j6 z blockF) blockZ
 rw [hp1] at hiff1
 simp only [Bool.false_eq_true,false_or,zero_add,hlenF] at hiff1
 have hmod5z : (5*z) % T.period=5*j:=by
   change (5*z) % (5*M.m)=5*(z % M.m)
   rw [Nat.mul_mod_mul_left]
 have hmod5j : (5*j) % T.period=5*j:=Nat.mod_eq_of_lt (by change 5*j < 5*M.m;omega)
 rw [_j31 T _ (hmod5z.trans hmod5j.symm)] at hiff1
 by_cases hj0 : j=0
 · rw [if_pos hj0]
   rw [hiff1,hj0,mul_zero]
   have hZ : blockZ=[false,true,false,false,false]:=by decide
   rw [hZ]
   simp only [List.cons_append]
   apply TagFires.step (by simp)
   apply TagFires.hit
   change 1 % (5*M.m)=1
   exact Nat.mod_eq_of_lt (by omega)
 · rw [if_neg hj0]
   rw [hiff1]
   have hneZ : (5*j+1) % T.period ≠ T.stopIdx:=by
     change (5*j+1) % (5*M.m) ≠ 1
     rw [Nat.mod_eq_of_lt (by omega)];omega
   have hp2 : _k0 T (5*j) blockZ =
       (false,_j117 M.m++List.replicate (5*(M.m - j - 1)) false):=by
     rw [blockZ,_j17 T (5*j) 5 1 (by omega) hneZ]
     congr 1
     simp only [T,_v3,_j48]
     have hmodZ : (5*j+1) % (5*M.m)=5*j+1:=Nat.mod_eq_of_lt (by omega)
     have hd : (5*j+1) / 5=j:=by omega
     have hmo : (5*j+1) % 5=1:=by omega
     simp only [hmodZ,hd,hmo,hj,↓reduceDIte,show (1 : ℕ) ≠ 0 by omega,↓reduceIte]
   have hiff2:=_j10 T (5*j) blockZ (_j6 k (blockQ M.m))
   have hlenZ : blockZ.length=5:=_j11 5 1
   rw [hp2,hlenZ] at hiff2
   simp only [Bool.false_eq_true,false_or] at hiff2
   rw [hiff2]
   set u:=(j+1) % M.m
   have hu : u < M.m:=Nat.mod_lt _ hm
   have hmod_5u : (5*j+5) % T.period=(5*u) % T.period:=by
     change (5*j+5) % (5*M.m)=(5*((j+1) % M.m)) % (5*M.m)
     rw [show 5*j+5=5*(j+1) by ring,Nat.mul_mod_mul_left,
         Nat.mod_eq_of_lt (by omega : 5*((j+1) % M.m) < 5*M.m)]
   rw [_j31 T _ hmod_5u]
   have hp3:=_j118 M j k hj hj0
   have hiff3:=_j10 T (5*u) (_j6 k (blockQ M.m))
     (_j117 M.m++List.replicate (5*(M.m - j - 1)) false)
   rw [hp3] at hiff3
   simp only [Bool.false_eq_true,false_or] at hiff3
   rw [hiff3]
   have hlenQ : (_j6 k (blockQ M.m)).length=5*M.m*k:=by
     rw [_x7,blockQ,_j11];ring
   rw [hlenQ]
   have hmodQ : (5*u+5*M.m*k) % T.period=(5*u) % T.period:=by
     change (5*u+5*M.m*k) % (5*M.m)=(5*u) % (5*M.m)
     rw [show 5*u+5*M.m*k=(5*M.m)*k+5*u by ring,Nat.mul_add_mod]
   rw [_j31 T _ hmodQ]
   rw [List.append_assoc]
   have hmodR : (5*u+3) % (5*M.m)=5*u+3:=Nat.mod_eq_of_lt (by omega)
   have hneR : (5*u+3) % T.period ≠ T.stopIdx:=by
     change (5*u+3) % (5*M.m) ≠ 1
     rw [hmodR];omega
   have hp4 : _k0 T (5*u) (_j117 M.m) =
       (false,_j6 (M.b ⟨j,hj⟩) blockF++blockZ):=by
     rw [_j117,_j17 T (5*u) (5*M.m) 3 (by omega) hneR]
     congr 1
     simp only [T,_v3,_j48,hmodR]
     have hmodR2 : (5*u+3) % (5*M.m)=5*u+3:=Nat.mod_eq_of_lt (by omega)
     have hd : (5*u+3) / 5=u:=by omega
     have hmo : (5*u+3) % 5=3:=by omega
     simp only [hmodR2,hd,hmo,hu,↓reduceDIte,show (3 : ℕ) ≠ 0 by omega,show (3 : ℕ) ≠ 1 by omega,
       show (3 : ℕ) ≠ 2 by omega,↓reduceIte]
     have hprev : (if u=0 then M.m - 1 else u - 1)=j:=by
       by_cases hlast : j+1=M.m
       · have hu0 : u=0:=by simp [u,hlast]
         simp [hu0];omega
       · have hu_eq : u=j+1:=Nat.mod_eq_of_lt (by omega)
         simp [hu_eq]
     have hfin : (⟨if u=0 then M.m - 1 else u - 1,by split_ifs <;> omega⟩ : Fin M.m)=⟨j,hj⟩ :=
       Fin.ext hprev
     rw [hfin]
   have hiff4:=_j10 T (5*u) (_j117 M.m)
     (List.replicate (5*(M.m - j - 1)) false++_j6 (M.a ⟨j,hj⟩*k) blockF)
   rw [hp4] at hiff4
   simp only [Bool.false_eq_true,false_or,_j117,_j11] at hiff4
   rw [_j117,hiff4]
   rw [List.append_assoc]
   have hp5:=_j43 T (5*u+5*M.m) (5*(M.m - j - 1))
   have hiff5:=_j10 T (5*u+5*M.m) (List.replicate (5*(M.m - j - 1)) false)
     (_j6 (M.a ⟨j,hj⟩*k) blockF++(_j6 (M.b ⟨j,hj⟩) blockF++blockZ))
   rw [hp5] at hiff5
   simp only [Bool.false_eq_true,false_or,List.length_replicate,List.append_nil] at hiff5
   rw [hiff5]
   have hmod_end : (5*u+5*M.m+5*(M.m - j - 1)) % T.period=0 % T.period:=by
     change (5*u+5*M.m+5*(M.m - j - 1)) % (5*M.m)=0 % (5*M.m)
     by_cases hlast : j+1=M.m
     · have hu0 : u=0:=by simp [u,hlast]
       have hsub : M.m - j - 1=0:=by omega
       simp [hu0,hsub]
     · have hu_eq : u=j+1:=Nat.mod_eq_of_lt (by omega)
       have hsum : 5*u+5*M.m+5*(M.m - j - 1)=(5*M.m)*2:=by omega
       rw [hsum,Nat.mul_mod_right,Nat.zero_mod]
   rw [_j31 T _ hmod_end]
   rw [← List.append_assoc,← _j81]
theorem _j147 (M : AffineMap) (z : ℕ) :
   AffineStops M z ↔ TagFires (_v3 M) 0 (blockI M.m++_j6 z blockF):=by
 let T:=_v3 M
 have hinit : TagFires T 0 (blockI M.m++_j6 z blockF) ↔
     TagFires T 0 (_j6 z blockF++blockZ):=by
   have h1:=_j10 T 0 (blockI M.m) (_j6 z blockF)
   rw [_j182 M] at h1
   simp only [Bool.false_eq_true,false_or,zero_add] at h1
   have hlenI : (blockI M.m).length=5*M.m:=_j11 (5*M.m) 4
   rw [hlenI] at h1
   rw [h1]
   apply _j31 T
   change (5*M.m) % (5*M.m)=0 % (5*M.m)
   simp
 rw [hinit]
 clear hinit
 constructor
 · intro hst
   induction hst with
   | @stop y h0 =>
     have hr:=_j120 M y
     simpa [h0] using hr
   | @step y y' hs _ ih =>
     have hj0 : y % M.m ≠ 0:=by
       intro h0;simp [AffineMap.step,h0] at hs
     have hy' : y'=M.a ⟨y % M.m,Nat.mod_lt y M.hm⟩*(y / M.m) +
         M.b ⟨y % M.m,Nat.mod_lt y M.hm⟩:=by
       simp only [AffineMap.step,hj0,↓reduceIte,Option.some.injEq] at hs
       exact hs.symm
     have hr:=_j120 M y
     simp only [hj0,↓reduceIte] at hr
     rw [hr]
     simpa [hy'] using ih
 ·
   intro hf
   have hcnt : ∀ i q,TagFires T i q → ∃ n,∀ i' q',i'=i → q'=q → True:=fun _ _ _ => ⟨0,fun _ _ _ _ => trivial⟩
   clear hcnt
   have hfuel : ∀ {i q},TagFires T i q → ∃ n : ℕ,
       (Nat.rec (motive:=fun _ => ℕ → List Bool → Prop)
         (fun _ _ => False)
         (fun _ prev i q => match q with
           | [] => False
           | b :: rest =>
             (b=true ∧ i % T.period=T.stopIdx) ∨
             ((b=true → i % T.period ≠ T.stopIdx) ∧
               prev (i+1) (rest++if b then T.table (i % T.period) else [])))
         n i q):=by
     intro i q hf'
     induction hf' with
     | hit hm => exact ⟨1,Or.inl ⟨rfl,hm⟩⟩
     | step hne _ ih =>
       obtain ⟨n,hn⟩:=ih
       exact ⟨n+1,Or.inr ⟨hne,hn⟩⟩
   obtain ⟨n,hn⟩:=hfuel hf
   clear hf
   let P_fuel : ℕ → ℕ → List Bool → Prop :=
     Nat.rec (fun _ _ => False)
       (fun _ prev i q => match q with
         | [] => False
         | b :: rest =>
           (b=true ∧ i % T.period=T.stopIdx) ∨
           ((b=true → i % T.period ≠ T.stopIdx) ∧
             prev (i+1) (rest++if b then T.table (i % T.period) else [])))
   have hpf_mod : ∀ n i₁ i₂ q,i₁ % T.period=i₂ % T.period → P_fuel n i₁ q → P_fuel n i₂ q:=by
     intro n
     induction n with
     | zero => intro _ _ _ _ h;exact h
     | succ n ih =>
       intro i₁ i₂ q hm h
       cases q with
       | nil => exact h
       | cons b rest =>
         rcases h with ⟨hb,hst⟩ | ⟨hne,hnext⟩
         · exact Or.inl ⟨hb,by rw [← hm];exact hst⟩
         · refine Or.inr ⟨by rw [← hm];exact hne,?_⟩
           rw [← hm]
           exact ih (i₁+1) (i₂+1) _ (by rw [Nat.add_mod,hm,← Nat.add_mod]) hnext
   have hpf_pref : ∀ pref n i rest,
       (_k0 T i pref).1=false →
       P_fuel n i (pref++rest) →
       pref.length ≤ n ∧ P_fuel (n - pref.length) (i+pref.length) (rest++(_k0 T i pref).2):=by
     intro pref
     induction pref with
     | nil => intro n i rest _ h;simpa [_k0] using h
     | cons b bs ih =>
       intro n i rest hnf h
       cases n with
       | zero => exact False.elim h
       | succ n =>
         simp only [_k0] at hnf ⊢
         by_cases hhit : b=true ∧ i % T.period=T.stopIdx
         · simp [hhit] at hnf
         · simp only [hhit,↓reduceIte] at hnf ⊢
           rcases h with h1 | ⟨_,hnext⟩
           · exact absurd h1 hhit
           · have hnext' : P_fuel n (i+1) (bs++(rest++if b then T.table (i % T.period) else [])):=by
               simpa [List.append_assoc] using hnext
             have hres:=ih n (i+1) (rest++if b then T.table (i % T.period) else []) hnf hnext'
             refine ⟨by simp;omega,?_⟩
             have hsub : n+1 - (bs.length+1)=n - bs.length:=by omega
             have hadd : i+(bs.length+1)=i+1+bs.length:=by omega
             simp only [List.length_cons]
             rw [hsub,hadd,← List.append_assoc]
             exact hres.2
   induction n using Nat.strong_induction_on generalizing z with
   | h n ih =>
     by_cases hj0 : z % M.m=0
     · exact AffineStops.stop hj0
     · set j:=z % M.m
       set k:=z / M.m
       have hj : j < M.m:=Nat.mod_lt z M.hm
       have hlenF : (_j6 z blockF).length=5*z:=by
         rw [_x7,blockF,_j11];ring
       have hp1:=_j119 M z
       have h1:=hpf_pref (_j6 z blockF) n 0 blockZ (by rw [hp1]) hn
       rw [hp1,hlenF,zero_add] at h1
       have hmod5z : (5*z) % T.period=(5*j) % T.period:=by
         change (5*z) % (5*M.m)=(5*(z % M.m)) % (5*M.m)
         have hlt5 : 5*(z % M.m) < 5*M.m:=by omega
         rw [Nat.mul_mod_mul_left,Nat.mod_eq_of_lt hlt5]
       have h1':=hpf_mod _ _ _ _ hmod5z h1.2
       have hneZ : (5*j+1) % T.period ≠ T.stopIdx:=by
         change (5*j+1) % (5*M.m) ≠ 1
         rw [Nat.mod_eq_of_lt (by omega)];omega
       have hp2 : _k0 T (5*j) blockZ =
           (false,_j117 M.m++List.replicate (5*(M.m - j - 1)) false):=by
         rw [blockZ,_j17 T (5*j) 5 1 (by omega) hneZ]
         congr 1
         simp only [T,_v3,_j48]
         have hmodZ : (5*j+1) % (5*M.m)=5*j+1:=Nat.mod_eq_of_lt (by omega)
         have hd : (5*j+1) / 5=j:=by omega
         have hmo : (5*j+1) % 5=1:=by omega
         simp only [hmodZ,hd,hmo,hj,↓reduceDIte,show (1 : ℕ) ≠ 0 by omega,↓reduceIte]
       have h2:=hpf_pref blockZ _ (5*j) (_j6 k (blockQ M.m)) (by rw [hp2]) h1'
       have hlenZ : blockZ.length=5:=_j11 5 1
       rw [hp2,hlenZ] at h2
       set u:=(j+1) % M.m
       have hu : u < M.m:=Nat.mod_lt _ M.hm
       have hmod5u : (5*j+5) % T.period=(5*u) % T.period:=by
         change (5*j+5) % (5*M.m)=(5*((j+1) % M.m)) % (5*M.m)
         have hlt5u : 5*((j+1) % M.m) < 5*M.m:=by omega
         rw [show 5*j+5=5*(j+1) by ring,Nat.mul_mod_mul_left,Nat.mod_eq_of_lt hlt5u]
       have h2':=hpf_mod _ _ _ _ hmod5u h2.2
       have hp3:=_j118 M j k hj hj0
       have h3:=hpf_pref (_j6 k (blockQ M.m)) _ (5*u)
         (_j117 M.m++List.replicate (5*(M.m - j - 1)) false) (by rw [hp3]) h2'
       rw [hp3] at h3
       have hlenQ : (_j6 k (blockQ M.m)).length=5*M.m*k:=by
         rw [_x7,blockQ,_j11];ring
       rw [hlenQ] at h3
       have hmodQ : (5*u+5*M.m*k) % T.period=(5*u) % T.period:=by
         change (5*u+5*M.m*k) % (5*M.m)=(5*u) % (5*M.m)
         rw [show 5*u+5*M.m*k=(5*M.m)*k+5*u by ring,Nat.mul_add_mod]
       have h3':=hpf_mod _ _ _ _ hmodQ h3.2
       rw [List.append_assoc] at h3'
       have hmodR : (5*u+3) % (5*M.m)=5*u+3:=Nat.mod_eq_of_lt (by omega)
       have hneR : (5*u+3) % T.period ≠ T.stopIdx:=by
         change (5*u+3) % (5*M.m) ≠ 1
         rw [hmodR];omega
       have hp4 : _k0 T (5*u) (_j117 M.m) =
           (false,_j6 (M.b ⟨j,hj⟩) blockF++blockZ):=by
         rw [_j117,_j17 T (5*u) (5*M.m) 3 (by omega) hneR]
         congr 1
         simp only [T,_v3,_j48,hmodR]
         have hmodR2 : (5*u+3) % (5*M.m)=5*u+3:=Nat.mod_eq_of_lt (by omega)
         have hd : (5*u+3) / 5=u:=by omega
         have hmo : (5*u+3) % 5=3:=by omega
         simp only [hmodR2,hd,hmo,hu,↓reduceDIte,show (3 : ℕ) ≠ 0 by omega,show (3 : ℕ) ≠ 1 by omega,
           show (3 : ℕ) ≠ 2 by omega,↓reduceIte]
         have hprev : (if u=0 then M.m - 1 else u - 1)=j:=by
           by_cases hlast : j+1=M.m
           · have hu0 : u=0:=by simp [u,hlast]
             simp [hu0];omega
           · have hu_eq : u=j+1:=Nat.mod_eq_of_lt (by omega);simp [hu_eq]
         rw [show (⟨if u=0 then M.m - 1 else u - 1,by split_ifs <;> omega⟩ : Fin M.m)=⟨j,hj⟩ from Fin.ext hprev]
       have h4:=hpf_pref (_j117 M.m) _ (5*u)
         (List.replicate (5*(M.m - j - 1)) false++_j6 (M.a ⟨j,hj⟩*k) blockF) (by rw [hp4]) h3'
       have hlenR0 : (_j117 M.m).length=5*M.m:=_j11 (5*M.m) 3
       rw [hp4,hlenR0] at h4
       rw [List.append_assoc] at h4
       have hp5:=_j43 T (5*u+5*M.m) (5*(M.m - j - 1))
       have h5:=hpf_pref (List.replicate (5*(M.m - j - 1)) false) _ (5*u+5*M.m)
         (_j6 (M.a ⟨j,hj⟩*k) blockF++(_j6 (M.b ⟨j,hj⟩) blockF++blockZ)) (by rw [hp5]) h4.2
       rw [hp5,List.length_replicate,List.append_nil] at h5
       have hmod_end : (5*u+5*M.m+5*(M.m - j - 1)) % T.period=0 % T.period:=by
         change (5*u+5*M.m+5*(M.m - j - 1)) % (5*M.m)=0 % (5*M.m)
         by_cases hlast : j+1=M.m
         · have hu0 : u=0:=by simp [u,hlast]
           have hsub : M.m - j - 1=0:=by omega
           simp [hu0,hsub]
         · have hu_eq : u=j+1:=Nat.mod_eq_of_lt (by omega)
           have hsum : 5*u+5*M.m+5*(M.m - j - 1)=(5*M.m)*2:=by omega
           rw [hsum,Nat.mul_mod_right,Nat.zero_mod]
       have h5':=hpf_mod _ _ _ _ hmod_end h5.2
       rw [← List.append_assoc,← _j81] at h5'
       set n':=n - 5*z - 5 - 5*M.m*k - 5*M.m - 5*(M.m - j - 1)
       have hn'_lt : n' < n:=by have h1_le:=h1.1;have h2_le:=h2.1;omega
       have hstep : M.step z=some (M.a ⟨j,hj⟩*k+M.b ⟨j,hj⟩):=by
         simp [AffineMap.step,j,k,hj0]
       exact AffineStops.step hstep (ih n' hn'_lt (M.a ⟨j,hj⟩*k+M.b ⟨j,hj⟩) h5')
structure _j80 where
 P : ℕ
 hP : 0 < P
 table : ℕ → List ℕ
 target : ℕ
 htarget : target < P
 hbound : ∀ v x,x ∈ table v → x < P
inductive LabelHits (L : _j80) : ℕ → List ℕ → Prop
 | hit {clk v : ℕ} {rest : List ℕ} :
     v % L.P=L.target → LabelHits L clk (v :: rest)
 | step {clk v : ℕ} {rest : List ℕ} :
     v % L.P ≠ L.target →
     LabelHits L (clk+1) (rest++(L.table (v % L.P)).map (fun x => (x+clk) % L.P)) →
     LabelHits L clk (v :: rest)
def _q4 : List Bool → List ℕ
 | [] => []
 | b :: bs => (if b then 1 else 0) :: 0 :: 0 :: _q4 bs
theorem _j227 (u v : List Bool) :
   _q4 (u++v)=_q4 u++_q4 v:=by
 induction u with
 | nil => rfl
 | cons b bs ih => simp [_q4,ih]
theorem encodeBits_length (bs : List Bool) : (_q4 bs).length=3*bs.length:=by
 induction bs with
 | nil => rfl
 | cons b bs ih => simp [_q4,ih];omega
def _x1 (T : _j38) : _j80 where
 P:=3*T.period
 hP:=by have:=T.hp;omega
 table:=fun v =>
   let r:=v % (3*T.period)
   if r % 3=0 then []
   else if r % 3=1 then 2 :: List.replicate (3*T.period - 1) 0
   else _q4 (T.table (r / 3))
 target:=3*T.stopIdx+2
 htarget:=by have:=T.hstop;omega
 hbound:=by
   intro v x hx
   dsimp only at hx
   split_ifs at hx
   · simp at hx
   · simp only [List.mem_cons,List.mem_replicate] at hx
     rcases hx with rfl | ⟨_,rfl⟩ <;> have:=T.hp <;> omega
   · have : ∀ bs y,y ∈ _q4 bs → y < 2:=by
       intro bs;induction bs with
       | nil => intro _ h;simp [_q4] at h
       | cons b bs ih =>
         intro y hy
         simp only [_q4,List.mem_cons] at hy
         rcases hy with rfl | rfl | rfl | h
         · cases b <;> simp
         · omega
         · omega
         · exact ih y h
     have:=this _ x hx
     have:=T.hp
     omega
def _j24 (P d : ℕ) (xs : List ℕ) : List ℕ :=
 xs.map fun x => (x+d) % P
private theorem labelHits_clk_mod (L : _j80) {c₁ c₂ : ℕ} (q : List ℕ)
   (h : c₁ % L.P=c₂ % L.P) :
   LabelHits L c₁ q ↔ LabelHits L c₂ q:=by
 suffices ∀ a b q,a % L.P=b % L.P → LabelHits L a q → LabelHits L b q from
   ⟨this c₁ c₂ q h,this c₂ c₁ q h.symm⟩
 intro a b q hm hl
 induction hl generalizing b with
 | hit ht => exact LabelHits.hit ht
 | @step clk v rest hne _ ih =>
   apply LabelHits.step hne
   have hmap : (L.table (v % L.P)).map (fun x => (x+clk) % L.P) =
       (L.table (v % L.P)).map (fun x => (x+b) % L.P):=by
     apply List.map_congr_left
     intro x _
     rw [Nat.add_mod,hm,← Nat.add_mod]
   rw [← hmap]
   exact ih (b+1) (by rw [Nat.add_mod,hm,← Nat.add_mod])
def _j37 (T : _j38) (idx : ℕ) : List ℕ :=
 let P:=3*T.period
 let c:=(3*idx) % P
 ((2+c) % P) :: List.replicate (P - 1) c
def _k6 (L : _j80) : ℕ → ℕ → List ℕ → Prop
 | 0,_,_ => False
 | _+1,_,[] => False
 | n+1,clk,v :: rest =>
   v % L.P=L.target ∨
   (v % L.P ≠ L.target ∧
     _k6 L n (clk+1) (rest++(L.table (v % L.P)).map (fun x => (x+clk) % L.P)))
theorem _j40 (L : _j80) (clk : ℕ) (q : List ℕ) :
   LabelHits L clk q ↔ ∃ n,_k6 L n clk q:=by
 constructor
 · intro h
   induction h with
   | hit ht => exact ⟨1,Or.inl ht⟩
   | step hne _ ih =>
     obtain ⟨n,hn⟩:=ih
     exact ⟨n+1,Or.inr ⟨hne,hn⟩⟩
 · rintro ⟨n,hn⟩
   induction n generalizing clk q with
   | zero => exact False.elim hn
   | succ n ih =>
     cases q with
     | nil => exact False.elim hn
     | cons v rest =>
       rcases hn with ht | ⟨hne,hnext⟩
       · exact LabelHits.hit ht
       · exact LabelHits.step hne (ih _ _ hnext)
private theorem _j206 (L : _j80) {n c₁ c₂ : ℕ} (q : List ℕ)
   (h : c₁ % L.P=c₂ % L.P) :
   _k6 L n c₁ q ↔ _k6 L n c₂ q:=by
 induction n generalizing c₁ c₂ q with
 | zero => simp [_k6]
 | succ n ih =>
   cases q with
   | nil => simp [_k6]
   | cons v rest =>
     have hmap : (L.table (v % L.P)).map (fun x => (x+c₁) % L.P) =
         (L.table (v % L.P)).map (fun x => (x+c₂) % L.P):=by
       apply List.map_congr_left;intro x _
       rw [Nat.add_mod,h,← Nat.add_mod]
     simp only [_k6,hmap]
     rw [ih (c₁:=c₁+1) (c₂:=c₂+1) _ (by rw [Nat.add_mod,h,← Nat.add_mod])]
def _j125 (T : _j38) : ℕ → ℕ → List Bool → Prop
 | 0,_,_ => False
 | _+1,_,[] => False
 | n+1,idx,b :: rest =>
   (b=true ∧ idx % T.period=T.stopIdx) ∨
   ((b=true → idx % T.period ≠ T.stopIdx) ∧
     _j125 T n (idx+1) (rest++if b then T.table (idx % T.period) else []))
theorem _j163 (T : _j38) (idx : ℕ) (q : List Bool) :
   TagFires T idx q ↔ ∃ n,_j125 T n idx q:=by
 constructor
 · intro h
   induction h with
   | hit hm => exact ⟨1,Or.inl ⟨rfl,hm⟩⟩
   | step hne _ ih =>
     obtain ⟨n,hn⟩:=ih
     exact ⟨n+1,Or.inr ⟨hne,hn⟩⟩
 · rintro ⟨n,hn⟩
   induction n generalizing idx q with
   | zero => exact False.elim hn
   | succ n ih =>
     cases q with
     | nil => exact False.elim hn
     | cons b rest =>
       rcases hn with ⟨rfl,hm⟩ | ⟨hne,hnext⟩
       · exact TagFires.hit hm
       · exact TagFires.step hne (ih _ _ hnext)
private theorem _j168 (T : _j38) (b : Bool) (sh i n : ℕ) (rest : List ℕ) :
   _k6 (_x1 T) (n+3) (3*i)
     (_j24 (_x1 T).P (3*sh) (_q4 [b])++rest) ↔
   _k6 (_x1 T) n (3*(i+1)) (rest++if b then _j37 T i else []):=by
 set L:=_x1 T
 have hP : L.P=3*T.period:=rfl
 have hp:=T.hp
 set P:=3*T.period
 have hne_of_mod3 : ∀ x,x % 3 ≠ 2 → x % L.P ≠ L.target:=by
   intro x hx heq
   have hm : (x % L.P) % 3=x % 3:=Nat.mod_mod_of_dvd x ⟨T.period,rfl⟩
   have ht : L.target % 3=2:=by change (3*T.stopIdx+2) % 3=2;omega
   rw [heq,ht] at hm;exact hx hm.symm
 have hzero_step : ∀ m clk tail,
     _k6 L (m+1) clk (((0+3*sh) % P) :: tail) ↔ _k6 L m (clk+1) tail:=by
   intro m clk tail
   have hne0 : (3*sh) % P ≠ L.target:=hne_of_mod3 (3*sh) (by omega)
   have ht0 : L.table ((3*sh) % P)=[]:=by
     change (if ((3*sh) % P % P) % 3=0 then [] else _)=[]
     rw [Nat.mod_mod,Nat.mod_mod_of_dvd _ ⟨T.period,rfl⟩]
     simp
   simp [_k6,hP,Nat.mod_mod,hne0,ht0]
 simp only [_q4,_j24,List.map_cons,List.map_nil,List.cons_append,List.nil_append]
 cases b with
 | false =>
   simp only [Bool.false_eq_true,↓reduceIte,List.append_nil]
   change _k6 L ((n+2)+1) (3*i)
       (((0+3*sh) % P) :: ((0+3*sh) % P) :: ((0+3*sh) % P) :: rest) ↔ _
   rw [hzero_step,show n+2=(n+1)+1 by omega,hzero_step,hzero_step]
   rw [show 3*i+1+1+1=3*(i+1) by omega]
 | true =>
   simp only [↓reduceIte]
   have hne1 : (1+3*sh) % P ≠ L.target:=hne_of_mod3 (1+3*sh) (by omega)
   have ht1 : L.table ((1+3*sh) % P)=2 :: List.replicate (P - 1) 0:=by
     change (if ((1+3*sh) % P % P) % 3=0 then [] else
       if ((1+3*sh) % P % P) % 3=1 then 2 :: List.replicate (P - 1) 0 else _)=_
     rw [Nat.mod_mod,Nat.mod_mod_of_dvd _ ⟨T.period,rfl⟩]
     have hm3 : (1+3*sh) % 3=1:=by omega
     simp [hm3]
   have hmap_pkt : (2 :: List.replicate (P - 1) 0).map (fun x => (x+3*i) % P) =
       _j37 T i:=by
     simp only [_j37,List.map_cons,List.map_replicate,zero_add]
     congr 1
     rw [Nat.add_mod 2 (3*i) P,Nat.add_mod 2 ((3*i) % P) P,Nat.mod_mod]
   change _k6 L ((n+2)+1) (3*i)
       (((1+3*sh) % P) :: ((0+3*sh) % P) :: ((0+3*sh) % P) :: rest) ↔ _
   have hstep1 : _k6 L ((n+2)+1) (3*i)
         (((1+3*sh) % P) :: ((0+3*sh) % P) :: ((0+3*sh) % P) :: rest) ↔
       _k6 L (n+2) (3*i+1)
         ((((0+3*sh) % P) :: ((0+3*sh) % P) :: rest)++_j37 T i):=by
     simp [_k6,hP,hne1,ht1,hmap_pkt]
   rw [hstep1,List.cons_append,List.cons_append,
       show n+2=(n+1)+1 by omega,hzero_step,hzero_step]
   rw [show 3*i+1+1+1=3*(i+1) by omega]
private theorem _j123 (T : _j38) (b : Bool) (sh i m : ℕ) (rest : List ℕ)
   (hm : m < 3) :
   ¬ _k6 (_x1 T) m (3*i)
       (_j24 (_x1 T).P (3*sh) (_q4 [b])++rest):=by
 set L:=_x1 T
 have hP : L.P=3*T.period:=rfl
 set P:=3*T.period
 have hne_of_mod3 : ∀ x,x % 3 ≠ 2 → x % L.P ≠ L.target:=by
   intro x hx heq
   have h1 : (x % L.P) % 3=x % 3:=Nat.mod_mod_of_dvd x ⟨T.period,rfl⟩
   have ht : L.target % 3=2:=by change (3*T.stopIdx+2) % 3=2;omega
   rw [heq,ht] at h1;exact hx h1.symm
 have hne0 : (3*sh) % P ≠ L.target:=hne_of_mod3 (3*sh) (by omega)
 have hne1 : (1+3*sh) % P ≠ L.target:=hne_of_mod3 (1+3*sh) (by omega)
 cases m with
 | zero => simp [_k6]
 | succ m =>
   cases m with
   | zero =>
     simp only [_q4,_j24,List.map_cons,List.map_nil,List.cons_append,List.nil_append]
     cases b
     · simp [_k6,hP,Nat.mod_mod,hne0]
     · simp [_k6,hP,Nat.mod_mod,hne1]
   | succ m =>
     cases m with
     | zero =>
       simp only [_q4,_j24,List.map_cons,List.map_nil,List.cons_append,List.nil_append]
       cases b
       · simp [_k6,hP,Nat.mod_mod,hne0]
       · simp [_k6,hP,Nat.mod_mod,hne0,hne1]
     | succ _ => omega
def _j85 (T : _j38) : ℕ → List Bool → List ℕ
 | _,[] => []
 | i,b :: bs => (if b then _j37 T i else [])++_j85 T (i+1) bs
private theorem _j78 (T : _j38) (bs : List Bool) (sh i n : ℕ) (rest : List ℕ) :
   _k6 (_x1 T) n (3*i)
     (_j24 (_x1 T).P (3*sh) (_q4 bs)++rest) ↔
   3*bs.length ≤ n ∧
   _k6 (_x1 T) (n - 3*bs.length) (3*(i+bs.length)) (rest++_j85 T i bs):=by
 set L:=_x1 T
 induction bs generalizing i n rest with
 | nil => simp [_q4,_j24,_j85]
 | cons b bs ih =>
   have hsplit : _j24 L.P (3*sh) (_q4 (b :: bs))++rest =
       _j24 L.P (3*sh) (_q4 [b])++(_j24 L.P (3*sh) (_q4 bs)++rest):=by
     simp [_q4,_j24]
   rw [hsplit]
   by_cases hn3 : n < 3
   · constructor
     · intro h;exact False.elim (_j123 T b sh i n _ hn3 h)
     · intro h;simp at h;omega
   · obtain ⟨m,rfl⟩ : ∃ m,n=m+3:=⟨n - 3,by omega⟩
     rw [_j168 T b sh i m _]
     rw [List.append_assoc,ih (i+1) m (rest++if b then _j37 T i else [])]
     simp only [List.length_cons,_j85,List.append_assoc]
     have h1 : 3*(bs.length+1) ≤ m+3 ↔ 3*bs.length ≤ m:=by omega
     have h2 : m+3 - 3*(bs.length+1)=m - 3*bs.length:=by omega
     have h3 : i+1+bs.length=i+(bs.length+1):=by omega
     rw [h1,h2,h3]
private theorem _j57 (T : _j38) (idx c n : ℕ) (rest : List ℕ)
   (hne : idx % T.period ≠ T.stopIdx) :
   _k6 (_x1 T) n (3*c) (_j37 T idx++rest) ↔
   (_x1 T).P ≤ n ∧
   _k6 (_x1 T) (n - (_x1 T).P) (3*c)
     (rest++_j24 (_x1 T).P (3*c) (_q4 (T.table (idx % T.period)))):=by
 set L:=_x1 T
 have hP : L.P=3*T.period:=rfl
 have hp:=T.hp
 set P:=3*T.period
 have hhead_mod : ((2+(3*idx) % P) % P) % P=3*(idx % T.period)+2:=by
   rw [Nat.mod_mod,Nat.mul_mod_mul_left]
   rw [Nat.mod_eq_of_lt (by have:=Nat.mod_lt idx hp;omega)];omega
 have hne_t : ((2+(3*idx) % P) % P) % L.P ≠ L.target:=by
   rw [hP,hhead_mod]
   change 3*(idx % T.period)+2 ≠ 3*T.stopIdx+2;omega
 have htab : L.table (((2+(3*idx) % P) % P) % L.P)=_q4 (T.table (idx % T.period)):=by
   rw [hP,hhead_mod]
   change (let r:=(3*(idx % T.period)+2) % (3*T.period);if r % 3=0 then [] else if r % 3=1 then _ else _q4 (T.table (r / 3)))=_
   rw [Nat.mod_eq_of_lt (by have:=Nat.mod_lt idx hp;omega)]
   have hm3 : (3*(idx % T.period)+2) % 3=2:=by omega
   have hd3 : (3*(idx % T.period)+2) / 3=idx % T.period:=by omega
   simp [hm3,hd3]
 have hdrain : ∀ k m clk tail,
     _k6 L m clk (List.replicate k ((3*idx) % P)++tail) ↔
     k ≤ m ∧ _k6 L (m - k) (clk+k) tail:=by
   intro k
   induction k with
   | zero => intro m clk tail;simp
   | succ k ih =>
     intro m clk tail
     simp only [List.replicate_succ,List.cons_append]
     have hm0 : ((3*idx) % P) % L.P % 3=0:=by
       rw [hP,Nat.mod_mod,Nat.mul_mod_mul_left];omega
     have hne0 : ((3*idx) % P) % L.P ≠ L.target:=by
       intro heq
       have h2 : L.target % 3=2:=by change (3*T.stopIdx+2) % 3=2;omega
       rw [heq] at hm0;omega
     have ht0 : L.table (((3*idx) % P) % L.P)=[]:=by
       change (if ((((3*idx) % P) % P) % P) % 3=0 then [] else _)=[]
       rw [Nat.mod_mod,Nat.mod_mod]
       have h3 : ((3*idx) % P) % 3=0:=by
         have hdiv : 3 ∣ P:=⟨T.period,rfl⟩
         rw [Nat.mod_mod_of_dvd _ hdiv];omega
       rw [h3];rfl
     cases m with
     | zero => simp [_k6]
     | succ m =>
       simp only [_k6,hne0,ne_eq,not_false_eq_true,false_or,true_and,ht0,
         List.map_nil,List.append_nil]
       rw [ih m (clk+1) tail]
       have h1 : k+1 ≤ m+1 ↔ k ≤ m:=by omega
       have h2 : m+1 - (k+1)=m - k:=by omega
       have h3 : clk+1+k=clk+(k+1):=by omega
       rw [h1,h2,h3]
 simp only [_j37,List.cons_append]
 cases n with
 | zero =>
   simp [_k6,show ¬ L.P ≤ 0 by have:=L.hP;omega]
 | succ n =>
   change (((2+(3*idx) % P) % P) % L.P=L.target ∨
     (((2+(3*idx) % P) % P) % L.P ≠ L.target ∧
       _k6 L n (3*c+1)
         ((List.replicate (P - 1) ((3*idx) % P)++rest) ++
           (L.table (((2+(3*idx) % P) % P) % L.P)).map (fun x => (x+3*c) % L.P)))) ↔ _
   simp only [hne_t,ne_eq,not_false_eq_true,false_or,true_and,htab,List.append_assoc]
   rw [hdrain (P - 1) n (3*c+1) _]
   have h1 : P - 1 ≤ n ↔ L.P ≤ n+1:=by rw [hP];omega
   have h2 : n - (P - 1)=n+1 - L.P:=by rw [hP];omega
   have hclk : (3*c+1+(P - 1)) % L.P=(3*c) % L.P:=by
     rw [hP,show 3*c+1+(P - 1)=3*c+3*T.period by omega,Nat.add_mod_right]
   rw [h1,h2,_j206 L _ hclk]
   rfl
private theorem _j56 (T : _j38) (bs : List Bool) (i c n : ℕ) (rest : List ℕ) :
   ((_k0 T i bs).1=true →
     ∃ k,_k6 (_x1 T) k (3*c) (_j85 T i bs++rest)) ∧
   ((_k0 T i bs).1=false →
     (_k6 (_x1 T) n (3*c) (_j85 T i bs++rest) →
       ∃ m ≤ n,_k6 (_x1 T) m (3*c)
         (rest++_j24 (_x1 T).P (3*c) (_q4 (_k0 T i bs).2))) ∧
     (_k6 (_x1 T) n (3*c)
         (rest++_j24 (_x1 T).P (3*c) (_q4 (_k0 T i bs).2)) →
       ∃ m,_k6 (_x1 T) m (3*c) (_j85 T i bs++rest))):=by
 set L:=_x1 T
 induction bs generalizing i n rest with
 | nil =>
   simp only [_k0,_j85,_q4,_j24,List.nil_append,List.map_nil,
     List.append_nil,Bool.false_eq_true,IsEmpty.forall_iff,true_and,forall_const]
   exact ⟨fun h => ⟨n,le_rfl,h⟩,fun h => ⟨n,h⟩⟩
 | cons b bs ih =>
   simp only [_k0,_j85,List.append_assoc]
   by_cases hhit : b=true ∧ i % T.period=T.stopIdx
   · rcases hhit with ⟨rfl,hstop⟩
     simp only [true_and,hstop,↓reduceIte,Bool.true_eq_false,IsEmpty.forall_iff,and_true,forall_const]
     refine ⟨1,?_⟩
     simp only [_j37,List.cons_append,_k6]
     left
     change ((2+(3*i) % (3*T.period)) % (3*T.period)) % (3*T.period)=3*T.stopIdx+2
     rw [Nat.mod_mod,Nat.mul_mod_mul_left,Nat.mod_eq_of_lt (by have:=Nat.mod_lt i T.hp;omega),hstop]
     omega
   · simp only [hhit,↓reduceIte]
     cases b with
     | false =>
       simp only [Bool.false_eq_true,↓reduceIte,List.nil_append]
       exact ih (i+1) n rest
     | true =>
       have hne : i % T.period ≠ T.stopIdx:=fun hm => hhit ⟨rfl,hm⟩
       simp only [↓reduceIte,_j227,_j24,List.map_append]
       constructor
       · intro hr1
         obtain ⟨k,hk⟩:=(ih (i+1) 0 (rest++_j24 L.P (3*c) (_q4 (T.table (i % T.period))))).1 hr1
         refine ⟨k+L.P,?_⟩
         rw [_j57 T i c (k+L.P) _ hne]
         refine ⟨Nat.le_add_left L.P k,?_⟩
         rw [Nat.add_sub_cancel,List.append_assoc]
         exact hk
       · intro hr0
         constructor
         · intro hl
           rw [_j57 T i c n _ hne] at hl
           rw [List.append_assoc] at hl
           obtain ⟨m,hm,hlm⟩ :=
             ((ih (i+1) (n - L.P) (rest++_j24 L.P (3*c) (_q4 (T.table (i % T.period))))).2 hr0).1 hl.2
           refine ⟨m,by omega,?_⟩
           simpa [_j24,List.append_assoc] using hlm
         · intro hl
           have hl' : _k6 L n (3*c)
               ((rest++_j24 L.P (3*c) (_q4 (T.table (i % T.period)))) ++
                 _j24 L.P (3*c) (_q4 (_k0 T (i+1) bs).2)):=by
             simpa [_j24,List.append_assoc] using hl
           obtain ⟨m,hm⟩ :=
             ((ih (i+1) n (rest++_j24 L.P (3*c) (_q4 (T.table (i % T.period))))).2 hr0).2 hl'
           refine ⟨m+L.P,?_⟩
           rw [_j57 T i c (m+L.P) _ hne]
           refine ⟨Nat.le_add_left L.P m,?_⟩
           rw [Nat.add_sub_cancel,List.append_assoc]
           exact hm
theorem _j162 (T : _j38) (q : List Bool) :
   TagFires T 0 q ↔ LabelHits (_x1 T) 0 (_q4 q):=by
 set L:=_x1 T
 have hshift0 : ∀ bs,_j24 L.P (3*0) (_q4 bs)=_q4 bs:=by
   intro bs
   induction bs with
   | nil => rfl
   | cons b bs ih =>
     have hp:=T.hp
     simp only [_q4,_j24,mul_zero,add_zero,List.map_cons]
     have h0 : 0 % L.P=0:=Nat.zero_mod _
     have h1 : (if b then 1 else 0) % L.P=if b then 1 else 0:=by
       cases b
       · exact Nat.mod_eq_of_lt (by change 0 < 3*T.period;omega)
       · exact Nat.mod_eq_of_lt (by change 1 < 3*T.period;omega)
     rw [h0,h1];congr 3
 rw [← hshift0 q,show (0 : ℕ)=3*0 by rfl]
 constructor
 · suffices ∀ n idx q sh,_j125 T n idx q →
       LabelHits L (3*idx) (_j24 L.P (3*sh) (_q4 q)) by
     intro hf
     obtain ⟨n,hn⟩:=(_j163 T 0 q).mp hf
     exact this n 0 q 0 hn
   intro n
   induction n using Nat.strong_induction_on with
   | h n ih =>
     intro idx q sh hfq
     cases q with
     | nil =>
       cases n with
       | zero => exact False.elim hfq
       | succ _ => exact False.elim hfq
     | cons b bs =>
       by_cases hrf : (_k0 T idx (b :: bs)).1=true
       · obtain ⟨k,hk⟩:=(_j56 T (b :: bs) idx (idx+(b :: bs).length) 0 []).1 hrf
         rw [_j40]
         refine ⟨k+3*(b :: bs).length,?_⟩
         have hgen:=_j78 T (b :: bs) sh idx (k+3*(b :: bs).length) []
         rw [List.append_nil,List.nil_append] at hgen
         rw [hgen]
         refine ⟨by omega,?_⟩
         rw [Nat.add_sub_cancel]
         simpa using hk
       · have hrf0 : (_k0 T idx (b :: bs)).1=false:=by
           cases h : (_k0 T idx (b :: bs)).1 <;> simp_all
         have hdrop : ∀ pref m i rest,
             (_k0 T i pref).1=false →
             _j125 T m i (pref++rest) →
             pref.length ≤ m ∧
             _j125 T (m - pref.length) (i+pref.length) (rest++(_k0 T i pref).2):=by
           intro pref
           induction pref with
           | nil => intro m i rest _ h;simpa [_k0] using h
           | cons x xs ihp =>
             intro m i rest h0 h
             cases m with
             | zero => exact False.elim h
             | succ m =>
               simp only [_k0] at h0 ⊢
               by_cases hh : x=true ∧ i % T.period=T.stopIdx
               · simp [hh] at h0
               · simp only [hh,↓reduceIte] at h0 ⊢
                 rcases h with h1 | ⟨_,hnext⟩
                 · exact absurd h1 hh
                 · have hnext' : _j125 T m (i+1) (xs++(rest++if x then T.table (i % T.period) else [])):=by
                     simpa [List.append_assoc] using hnext
                   have res:=ihp m (i+1) (rest++if x then T.table (i % T.period) else []) h0 hnext'
                   refine ⟨by simp;omega,?_⟩
                   simp only [List.length_cons]
                   rw [show m+1 - (xs.length+1)=m - xs.length by omega,
                       show i+(xs.length+1)=i+1+xs.length by omega,
                       ← List.append_assoc]
                   exact res.2
         have hd:=hdrop (b :: bs) n idx [] hrf0 (by simpa using hfq)
         rw [List.nil_append] at hd
         have hlt : n - (b :: bs).length < n:=by have h1:=hd.1;simp at h1 ⊢;omega
         have hnext_hit:=ih (n - (b :: bs).length) hlt (idx+(b :: bs).length)
           (_k0 T idx (b :: bs)).2 (idx+(b :: bs).length) hd.2
         obtain ⟨m,hm⟩:=(_j40 L _ _).mp hnext_hit
         obtain ⟨m',hm'⟩:=((_j56 T (b :: bs) idx (idx+(b :: bs).length) m []).2 hrf0).2
           (by simpa using hm)
         rw [_j40]
         refine ⟨m'+3*(b :: bs).length,?_⟩
         have hgen:=_j78 T (b :: bs) sh idx (m'+3*(b :: bs).length) []
         rw [List.append_nil,List.nil_append] at hgen
         rw [hgen]
         refine ⟨by omega,?_⟩
         rw [Nat.add_sub_cancel]
         simpa using hm'
 · suffices ∀ n idx q sh,_k6 L n (3*idx) (_j24 L.P (3*sh) (_q4 q)) →
       TagFires T idx q by
     intro hl
     obtain ⟨n,hn⟩:=(_j40 L _ _).mp hl
     exact this n 0 q 0 hn
   intro n
   induction n using Nat.strong_induction_on with
   | h n ih =>
     intro idx q sh hl
     cases q with
     | nil =>
       cases n with
       | zero => exact False.elim hl
       | succ _ => simp [_q4,_j24,_k6] at hl
     | cons b bs =>
       have hgen:=_j78 T (b :: bs) sh idx n []
       rw [List.append_nil,List.nil_append] at hgen
       obtain ⟨hn_ge,hdisp⟩:=hgen.mp hl
       have hiff:=_j10 T idx (b :: bs) []
       rw [List.append_nil,List.nil_append] at hiff
       rw [hiff]
       by_cases hrf : (_k0 T idx (b :: bs)).1=true
       · exact Or.inl hrf
       · have hrf0 : (_k0 T idx (b :: bs)).1=false:=by
           cases h : (_k0 T idx (b :: bs)).1 <;> simp_all
         right
         obtain ⟨m,hm_le,hlm⟩ :=
           ((_j56 T (b :: bs) idx (idx+(b :: bs).length)
             (n - 3*(b :: bs).length) []).2 hrf0).1 (by simpa using hdisp)
         have hm_lt : m < n:=by simp only [List.length_cons] at hn_ge hm_le;omega
         exact ih m hm_lt (idx+(b :: bs).length) (_k0 T idx (b :: bs)).2
           (idx+(b :: bs).length) (by simpa using hlm)
def _j269 (I : (List Bool × List Bool) × (List Bool × List Bool) × (List Bool × List Bool)) :
   Prop :=
 let pair : Fin 3 → List Bool × List Bool:=![I.1,I.2.1,I.2.2]
 ∃ s : List (Fin 3),s ≠ [] ∧
   (s.map fun i => (pair i).1).flatten=(s.map fun i => (pair i).2).flatten
def wordB (d : ℕ) : List Bool:=List.replicate (d - 1) false++[true]
def _j186 (d : ℕ) : List Bool:=true :: List.replicate (d - 1) false
def wordJ (d t : ℕ) : List Bool :=
 List.replicate ((t+1)*d - 1) false++[true]++_j6 (t - 1) (wordB d)
def _j209 (d t : ℕ) : List Bool :=
 true :: List.replicate ((t+1)*d - 1) false++[true] ++
   _j6 (t - 2) (wordB d)++List.replicate (d - 1) false
def _z3 (d t : ℕ) (b : Bool) : List Bool :=
 if b then wordB d else wordJ d t
def _j8 (d t : ℕ) (w : List Bool) : List Bool :=
 (w.map (_z3 d t)).flatten
theorem _j41 (d t : ℕ) (u v : List Bool) :
   _j8 d t (u++v)=_j8 d t u++_j8 d t v:=by
 simp [_j8]
theorem _j32 (d t n : ℕ) :
   _j8 d t (List.replicate n true)=_j6 n (wordB d):=by
 induction n with
 | zero => rfl
 | succ n ih =>
   simp [List.replicate_succ,_j8,_z3,_j6,ih]
theorem _j217 (d : ℕ) : _j186 d++[true]=true :: wordB d:=by
 simp [_j186,wordB]
theorem _j257 (d t : ℕ) (ht : 2 ≤ t) :
   _j209 d t++[true]=true :: wordJ d t:=by
 have h1 : t - 1=(t - 2)+1:=by omega
 simp only [_j209,wordJ,h1,_j81,List.cons_append,List.append_assoc]
 congr 4
 simp [_j6,wordB]
def _j33 (d t : ℕ) (W : List Bool) :
   (List Bool × List Bool) × (List Bool × List Bool) × (List Bool × List Bool) :=
 ((_j186 d,[false]),
  (_j209 d t,[false]),
  (_j186 d,true :: _j6 (t - 1) (wordB d)++_j8 d t W))
inductive Move : Type
 | r
 | s
 deriving DecidableEq
def _q6 (t : ℕ) (W : List Bool) : Move → List Bool
 | .r => List.replicate t true++W
 | .s => false :: W
def _k1 (t : ℕ) : Move → ℕ
 | .r => 1
 | .s => t+1
def T_out (t : ℕ) (W : List Bool) (v : List Move) : List Bool :=
 (v.map (_q6 t W)).flatten
def K_dist (t : ℕ) (v : List Move) : ℕ :=
 (v.map (_k1 t)).sum
theorem _v7 (t : ℕ) (W : List Bool) (u v : List Move) :
   T_out t W (u++v)=T_out t W u++T_out t W v:=by
 simp [T_out]
theorem _k5 (t : ℕ) (u v : List Move) :
   K_dist t (u++v)=K_dist t u+K_dist t v:=by
 simp [K_dist]
def _j14 (d t : ℕ) (W : List Bool) (v : List Move) : Prop :=
 v.head?=some .r ∧
 (T_out t W v).length=d*K_dist t v ∧
 ∀ p q : List Move,v=p++q → p ≠ [] →
   (T_out t W v)[1+(K_dist t p - 1)*d]?=some true
private theorem _v0 {d t : ℕ} (hd : 1 ≤ d) (ht : 2 ≤ t)
   {k : ℕ} {tail w : List Bool}
   (heq : List.replicate k false++true :: tail=_j8 d t w) :
   (∃ w',w=true :: w' ∧ k=d - 1 ∧ tail=_j8 d t w') ∨
   (∃ w',w=false :: w' ∧ k=(t+1)*d - 1 ∧ tail=_j6 (t - 1) (wordB d)++_j8 d t w'):=by
 cases w with
 | nil =>
   simp [_j8] at heq
 | cons b w' =>
   have hsplit : ∀ {a₁ a₂ : ℕ} {u₁ u₂ : List Bool},
       List.replicate a₁ false++true :: u₁=List.replicate a₂ false++true :: u₂ →
       a₁=a₂ ∧ u₁=u₂:=by
     intro a₁
     induction a₁ with
     | zero =>
       intro a₂ u₁ u₂ h
       cases a₂ with
       | zero => simpa using h
       | succ a₂ => simp [List.replicate_succ] at h
     | succ a₁ ih =>
       intro a₂ u₁ u₂ h
       cases a₂ with
       | zero => simp [List.replicate_succ] at h
       | succ a₂ =>
         simp only [List.replicate_succ,List.cons_append,List.cons.injEq,true_and] at h
         obtain ⟨ha,hu⟩:=ih h
         exact ⟨by omega,hu⟩
   cases b with
   | true =>
     left
     simp only [_j8,List.map_cons,_z3,↓reduceIte,List.flatten_cons,
       wordB,List.append_assoc,List.cons_append,List.nil_append] at heq
     obtain ⟨hk,htail⟩:=hsplit heq
     exact ⟨w',rfl,hk,htail⟩
   | false =>
     right
     simp only [_j8,List.map_cons,_z3,Bool.false_eq_true,↓reduceIte,
       List.flatten_cons,wordJ,List.append_assoc,List.cons_append,List.nil_append] at heq
     obtain ⟨hk,htail⟩:=hsplit heq
     exact ⟨w',rfl,hk,htail⟩
theorem encodeWord_injective {d t : ℕ} (hd : 1 ≤ d) (ht : 2 ≤ t) :
   Function.Injective (_j8 d t):=by
 intro u v h
 induction u generalizing v with
 | nil =>
   cases v with
   | nil => rfl
   | cons b v' =>
     cases b <;> simp [_j8,_z3,wordB,wordJ] at h
 | cons b u' ih =>
   cases b with
   | true =>
     simp only [_j8,List.map_cons,_z3,↓reduceIte,List.flatten_cons,
       wordB,List.append_assoc,List.cons_append,List.nil_append] at h
     rcases _v0 hd ht h with ⟨v',rfl,_,htail⟩ | ⟨v',rfl,hk,_⟩
     · exact congrArg (true :: ·) (ih htail)
     · have : (t+1)*d - 1 ≠ d - 1:=by
         have : 3*d ≤ (t+1)*d:=Nat.mul_le_mul_right d (by omega)
         omega
       exact absurd hk.symm this
   | false =>
     simp only [_j8,List.map_cons,_z3,Bool.false_eq_true,↓reduceIte,
       List.flatten_cons,wordJ,List.append_assoc,List.cons_append,List.nil_append] at h
     rcases _v0 hd ht h with ⟨v',rfl,hk,_⟩ | ⟨v',rfl,_,htail⟩
     · have : (t+1)*d - 1 ≠ d - 1:=by
         have : 3*d ≤ (t+1)*d:=Nat.mul_le_mul_right d (by omega)
         omega
       exact absurd hk this
     · exact congrArg (false :: ·) (ih (List.append_cancel_left htail))
def _j39 (s : List (Fin 3)) : List Bool :=
 s.map fun i => decide (i ≠ 1)
private theorem _j161 {d t : ℕ} (ht : 2 ≤ t) (W : List Bool) (s : List (Fin 3)) :
   (s.map fun i => (![(_j33 d t W).1,(_j33 d t W).2.1,(_j33 d t W).2.2] i).1).flatten++[true] =
     true :: _j8 d t (_j39 s):=by
 induction s with
 | nil => simp [_j39,_j8]
 | cons i s ih =>
   rw [List.map_cons,List.flatten_cons,List.append_assoc,ih]
   fin_cases i
   · change _j186 d++true :: _j8 d t (_j39 s) =
       true :: (wordB d++_j8 d t (_j39 s))
     simpa [List.append_assoc] using congrArg (· ++ _j8 d t (_j39 s)) (_j217 d)
   · change _j209 d t++true :: _j8 d t (_j39 s) =
       true :: (wordJ d t++_j8 d t (_j39 s))
     simpa [List.append_assoc] using congrArg (· ++ _j8 d t (_j39 s)) (_j257 d t ht)
   · change _j186 d++true :: _j8 d t (_j39 s) =
       true :: (wordB d++_j8 d t (_j39 s))
     simpa [List.append_assoc] using congrArg (· ++ _j8 d t (_j39 s)) (_j217 d)
private def _j77 : List (Fin 3) → List ℕ × ℕ
 | [] => ([],0)
 | i :: rest =>
   if i=2 then
     let (gs,last):=_j77 rest
     (0 :: gs,last)
   else
     let (gs,last):=_j77 rest
     match gs with
     | [] => ([],last+1)
     | g :: gs' => ((g+1) :: gs',last)
private theorem _j176 {d t : ℕ} (W : List Bool) (rest : List (Fin 3)) :
   (rest.map fun i => (![(_j33 d t W).1,(_j33 d t W).2.1,(_j33 d t W).2.2] i).2).flatten++[true] =
     ((_j77 rest).1.map fun k => List.replicate k false++true :: _j6 (t - 1) (wordB d)++_j8 d t W).flatten ++
     List.replicate (_j77 rest).2 false++[true]:=by
 induction rest with
 | nil => simp [_j77]
 | cons i rest ih =>
   rw [List.map_cons,List.flatten_cons,List.append_assoc,ih]
   rcases hsp : _j77 rest with ⟨gs,last⟩
   fin_cases i
   · simp only [_j77,Fin.reduceEq,↓reduceIte,hsp]
     change [false]++((gs.map fun k => List.replicate k false++true :: _j6 (t - 1) (wordB d)++_j8 d t W).flatten ++
       List.replicate last false++[true])=_
     cases gs with
     | nil => simp [List.replicate_succ]
     | cons g gs' => simp [List.replicate_succ,List.append_assoc]
   · simp only [_j77,Fin.reduceEq,↓reduceIte,hsp]
     change [false]++((gs.map fun k => List.replicate k false++true :: _j6 (t - 1) (wordB d)++_j8 d t W).flatten ++
       List.replicate last false++[true])=_
     cases gs with
     | nil => simp [List.replicate_succ]
     | cons g gs' => simp [List.replicate_succ,List.append_assoc]
   · simp only [_j77,↓reduceIte,hsp]
     change (true :: _j6 (t - 1) (wordB d)++_j8 d t W)++_=_
     simp [List.append_assoc]
private theorem _j200 (rest : List (Fin 3)) :
   let (gs,last):=_j77 rest
   rest.length=(gs.map (· + 1)).sum+last ∧
   ∀ p q : List ℕ,gs=p++q → q ≠ [] →
     rest[(p.map (· + 1)).sum+q.head!]?=some 2:=by
 induction rest with
 | nil =>
   simp only [_j77,List.length_nil,List.map_nil,List.sum_nil,add_zero,true_and]
   intro p q h hq
   cases p with
   | nil => exact absurd (by simpa using h.symm) hq
   | cons _ _ => simp at h
 | cons i rest ih =>
   rcases hsp : _j77 rest with ⟨gs,last⟩
   rw [hsp] at ih
   by_cases hi : i=2
   · subst hi
     simp only [_j77,↓reduceIte,hsp,List.length_cons]
     refine ⟨by simp [ih.1];omega,?_⟩
     intro p q hpq hq
     cases p with
     | nil =>
       cases q with
       | nil => exact absurd rfl hq
       | cons q0 qs =>
         simp only [List.nil_append,List.cons.injEq] at hpq
         rcases hpq with ⟨rfl,_⟩
         simp
     | cons p0 ps =>
       simp only [List.cons_append,List.cons.injEq] at hpq
       rcases hpq with ⟨rfl,htail⟩
       have hrec:=ih.2 ps q htail hq
       simp only [List.map_cons,List.sum_cons,zero_add]
       rw [show 1+(ps.map (· + 1)).sum+q.head!=((ps.map (· + 1)).sum+q.head!)+1 by omega]
       simpa using hrec
   · simp only [_j77,hi,↓reduceIte,hsp,List.length_cons]
     cases gs with
     | nil =>
       simp only [List.map_nil,List.sum_nil,zero_add] at ih ⊢
       refine ⟨by omega,?_⟩
       intro p q hpq hq
       cases p with
       | nil => exact absurd (by simpa using hpq.symm) hq
       | cons _ _ => simp at hpq
     | cons g gs' =>
       simp only [List.map_cons,List.sum_cons] at ih ⊢
       refine ⟨by omega,?_⟩
       intro p q hpq hq
       cases p with
       | nil =>
         cases q with
         | nil => exact absurd rfl hq
         | cons q0 qs =>
           simp only [List.nil_append,List.cons.injEq] at hpq
           rcases hpq with ⟨rfl,rfl⟩
           have hrec:=ih.2 [] (g :: gs') rfl (by simp)
           simp only [List.map_nil,List.sum_nil,zero_add,List.head!_cons] at hrec ⊢
           simpa using hrec
       | cons p0 ps =>
         simp only [List.cons_append,List.cons.injEq] at hpq
         rcases hpq with ⟨rfl,htail⟩
         have hrec:=ih.2 (g :: ps) q (by rw [htail];rfl) hq
         simp only [List.map_cons,List.sum_cons] at hrec ⊢
         rw [show g+1+1+(ps.map (· + 1)).sum+q.head! =
             (g+1+(ps.map (· + 1)).sum+q.head!)+1 by omega]
         simpa using hrec
private theorem _j264 {d t : ℕ} (hd : 1 ≤ d) (ht : 2 ≤ t) (W : List Bool)
   (gs : List ℕ) (last : ℕ) (w : List Bool)
   (heq : _j8 d t w =
     (gs.map fun k => List.replicate k false++true :: _j6 (t - 1) (wordB d)++_j8 d t W).flatten ++
     List.replicate last false++[true]) :
   last=d - 1 ∧
   ∃ v' : List Move,
     gs=v'.map (fun m => _k1 t m*d - 1) ∧
     w=T_out t W v'++[true]:=by
 induction gs generalizing w with
 | nil =>
   simp only [List.map_nil,List.flatten_nil,List.nil_append] at heq
   have h1 : List.replicate last false++true :: ([] : List Bool)=_j8 d t w:=by
     simpa using heq.symm
   rcases _v0 hd ht h1 with ⟨w',rfl,hlast,htail⟩ | ⟨w',rfl,_,htail⟩
   · cases w' with
     | nil => exact ⟨hlast,[],rfl,rfl⟩
     | cons b w'' =>
       cases b <;> simp [_j8,_z3,wordB,wordJ] at htail
   · have hne : _j6 (t - 1) (wordB d) ≠ []:=by
       have hlen:=_x7 (t - 1) (wordB d)
       have hblen : (wordB d).length=d:=by simp [wordB];omega
       intro h0;rw [h0] at hlen;simp [hblen] at hlen;omega
     have : ([] : List Bool)=_j6 (t - 1) (wordB d)++_j8 d t w':=htail
     cases hrep : _j6 (t - 1) (wordB d) with
     | nil => exact absurd hrep hne
     | cons _ _ => rw [hrep] at this;simp at this
 | cons k gs ih =>
   simp only [List.map_cons,List.flatten_cons,List.append_assoc,List.cons_append] at heq
   rcases _v0 hd ht heq.symm with ⟨w',rfl,hk,htail⟩ | ⟨w',rfl,hk,htail⟩
   ·
     have hprefix : _j6 (t - 1) (wordB d)++_j8 d t W =
         _j8 d t (List.replicate (t - 1) true++W):=by
       rw [_j41,_j32]
     have hstrip : ∀ (p : List Bool) (w1 : List Bool) (rhs : List Bool),
         _j8 d t p++rhs=_j8 d t w1 →
         ∃ w2,w1=p++w2 ∧ _j8 d t w2=rhs:=by
       intro p
       induction p with
       | nil => intro w1 rhs h;exact ⟨w1,rfl,h.symm⟩
       | cons b ps ihp =>
         intro w1 rhs h
         cases b with
         | true =>
           simp only [_j8,List.map_cons,_z3,↓reduceIte,List.flatten_cons,
             wordB,List.append_assoc,List.cons_append,List.nil_append] at h
           rcases _v0 hd ht h with ⟨w1',rfl,_,ht1⟩ | ⟨w1',rfl,hk1,_⟩
           · obtain ⟨w2,rfl,hw2⟩:=ihp w1' rhs ht1
             exact ⟨w2,rfl,hw2⟩
           · have : (t+1)*d - 1 ≠ d - 1:=by
               have : 3*d ≤ (t+1)*d:=Nat.mul_le_mul_right d (by omega)
               omega
             exact absurd hk1.symm this
         | false =>
           simp only [_j8,List.map_cons,_z3,Bool.false_eq_true,↓reduceIte,
             List.flatten_cons,wordJ,List.append_assoc,List.cons_append,List.nil_append] at h
           rcases _v0 hd ht h with ⟨w1',rfl,hk1,_⟩ | ⟨w1',rfl,_,ht1⟩
           · have : (t+1)*d - 1 ≠ d - 1:=by
               have : 3*d ≤ (t+1)*d:=Nat.mul_le_mul_right d (by omega)
               omega
             exact absurd hk1 this
           · obtain ⟨w2,rfl,hw2⟩:=ihp w1' rhs (List.append_cancel_left ht1)
             exact ⟨w2,rfl,hw2⟩
     have htail' : _j8 d t (List.replicate (t - 1) true++W) ++
         ((gs.map fun k => List.replicate k false++true :: _j6 (t - 1) (wordB d)++_j8 d t W).flatten ++
           List.replicate last false++[true])=_j8 d t w':=by
       rw [← hprefix];simpa [List.append_assoc] using htail
     obtain ⟨w2,rfl,hw2⟩:=hstrip (List.replicate (t - 1) true++W) w' _ htail'
     obtain ⟨hlast,v',hgs,hw2_eq⟩:=ih w2 hw2
     refine ⟨hlast,.r :: v',?_,?_⟩
     · simp [_k1,hk,hgs]
     · simp only [T_out,List.map_cons,_q6,List.flatten_cons,hw2_eq,List.append_assoc]
       have hrep : true :: List.replicate (t - 1) true=List.replicate t true:=by
         cases t with
         | zero => omega
         | succ t' => rfl
       rw [← hrep]
       simp [List.append_assoc]
   ·
     have htail1 : _j8 d t W ++
         ((gs.map fun k => List.replicate k false++true :: _j6 (t - 1) (wordB d)++_j8 d t W).flatten ++
           List.replicate last false++[true])=_j8 d t w':=by
       have h1 : _j6 (t - 1) (wordB d)++(_j8 d t W ++
           ((gs.map fun k => List.replicate k false++true :: _j6 (t - 1) (wordB d)++_j8 d t W).flatten ++
             List.replicate last false++[true])) =
           _j6 (t - 1) (wordB d)++_j8 d t w':=by
         simpa [List.append_assoc] using htail
       exact List.append_cancel_left h1
     have hstrip : ∀ (p : List Bool) (w1 : List Bool) (rhs : List Bool),
         _j8 d t p++rhs=_j8 d t w1 →
         ∃ w2,w1=p++w2 ∧ _j8 d t w2=rhs:=by
       intro p
       induction p with
       | nil => intro w1 rhs h;exact ⟨w1,rfl,h.symm⟩
       | cons b ps ihp =>
         intro w1 rhs h
         cases b with
         | true =>
           simp only [_j8,List.map_cons,_z3,↓reduceIte,List.flatten_cons,
             wordB,List.append_assoc,List.cons_append,List.nil_append] at h
           rcases _v0 hd ht h with ⟨w1',rfl,_,ht1⟩ | ⟨w1',rfl,hk1,_⟩
           · obtain ⟨w2,rfl,hw2⟩:=ihp w1' rhs ht1;exact ⟨w2,rfl,hw2⟩
           · have : (t+1)*d - 1 ≠ d - 1:=by
               have : 3*d ≤ (t+1)*d:=Nat.mul_le_mul_right d (by omega)
               omega
             exact absurd hk1.symm this
         | false =>
           simp only [_j8,List.map_cons,_z3,Bool.false_eq_true,↓reduceIte,
             List.flatten_cons,wordJ,List.append_assoc,List.cons_append,List.nil_append] at h
           rcases _v0 hd ht h with ⟨w1',rfl,hk1,_⟩ | ⟨w1',rfl,_,ht1⟩
           · have : (t+1)*d - 1 ≠ d - 1:=by
               have : 3*d ≤ (t+1)*d:=Nat.mul_le_mul_right d (by omega)
               omega
             exact absurd hk1 this
           · obtain ⟨w2,rfl,hw2⟩:=ihp w1' rhs (List.append_cancel_left ht1);exact ⟨w2,rfl,hw2⟩
     obtain ⟨w2,rfl,hw2⟩:=hstrip W w' _ htail1
     obtain ⟨hlast,v',hgs,hw2_eq⟩:=ih w2 hw2
     refine ⟨hlast,.s :: v',?_,?_⟩
     · simp [_k1,hk,hgs]
     · simp [T_out,_q6,hw2_eq,List.append_assoc]
theorem _j212 {d t : ℕ} (hd : 2 ≤ d) (ht : 2 ≤ t) (W : List Bool) :
   _j269 (_j33 d t W) ↔ ∃ v : List Move,_j14 d t W v:=by
 have hd1 : 1 ≤ d:=by omega
 let pair : Fin 3 → List Bool × List Bool:=![(_j33 d t W).1,(_j33 d t W).2.1,(_j33 d t W).2.2]
 constructor
 · rintro ⟨s,hsne,heq⟩
   cases s with
   | nil => exact absurd rfl hsne
   | cons i0 rest =>
     have hi0 : i0=2:=by
       have hsnoc:=congrArg (· ++ [true]) heq
       rw [_j161 ht W (i0 :: rest)] at hsnoc
       fin_cases i0
       · simp [pair,_j33] at hsnoc
       · simp [pair,_j33] at hsnoc
       · rfl
     subst hi0
     have hsnoc:=congrArg (· ++ [true]) heq
     rw [_j161 ht W (2 :: rest)] at hsnoc
     simp only [List.map_cons,List.flatten_cons,List.append_assoc,pair,_j33,
       Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons,List.cons_append] at hsnoc
     have hbody:=List.cons.inj hsnoc |>.2
     have hlow:=_j176 (d:=d) (t:=t) W rest
     rcases hsp : _j77 rest with ⟨gs,last⟩
     rw [hsp] at hlow
     change _j8 d t (_j39 (2 :: rest)) =
       _j6 (t - 1) (wordB d)++(_j8 d t W ++
         ((rest.map fun i => (![(_j33 d t W).1,(_j33 d t W).2.1,(_j33 d t W).2.2] i).2).flatten++[true])) at hbody
     rw [hlow] at hbody
     have hprefix : _j6 (t - 1) (wordB d)++_j8 d t W =
         _j8 d t (List.replicate (t - 1) true++W):=by
       rw [_j41,_j32]
     have hstrip : ∀ (p : List Bool) (w1 : List Bool) (rhs : List Bool),
         _j8 d t w1=_j8 d t p++rhs →
         ∃ w2,w1=p++w2 ∧ _j8 d t w2=rhs:=by
       intro p
       induction p with
       | nil => intro w1 rhs h;exact ⟨w1,rfl,h⟩
       | cons b ps ihp =>
         intro w1 rhs h
         cases b with
         | true =>
           simp only [_j8,List.map_cons,_z3,↓reduceIte,List.flatten_cons,
             wordB,List.append_assoc,List.cons_append,List.nil_append] at h
           rcases _v0 hd1 ht h.symm with ⟨w1',rfl,_,ht1⟩ | ⟨w1',rfl,hk1,_⟩
           · obtain ⟨w2,rfl,hw2⟩:=ihp w1' rhs ht1.symm;exact ⟨w2,rfl,hw2⟩
           · have : (t+1)*d - 1 ≠ d - 1:=by
               have : 3*d ≤ (t+1)*d:=Nat.mul_le_mul_right d (by omega)
               omega
             exact absurd hk1.symm this
         | false =>
           simp only [_j8,List.map_cons,_z3,Bool.false_eq_true,↓reduceIte,
             List.flatten_cons,wordJ,List.append_assoc,List.cons_append,List.nil_append] at h
           rcases _v0 hd1 ht h.symm with ⟨w1',rfl,hk1,_⟩ | ⟨w1',rfl,_,ht1⟩
           · have : (t+1)*d - 1 ≠ d - 1:=by
               have : 3*d ≤ (t+1)*d:=Nat.mul_le_mul_right d (by omega)
               omega
             exact absurd hk1 this
           · obtain ⟨w2,rfl,hw2⟩:=ihp w1' rhs (List.append_cancel_left ht1).symm;exact ⟨w2,rfl,hw2⟩
     have hbody' : _j8 d t (_j39 (2 :: rest)) =
         _j8 d t (List.replicate (t - 1) true++W) ++
         ((gs.map fun k => List.replicate k false++true :: _j6 (t - 1) (wordB d)++_j8 d t W).flatten ++
           List.replicate last false++[true]):=by
       rw [← hprefix];simpa [List.append_assoc] using hbody
     obtain ⟨w2,hw_top,hw2_eq⟩:=hstrip _ _ _ hbody'
     obtain ⟨hlast,v',hgs,hw2_val⟩:=_j264 hd1 ht W gs last w2 hw2_eq
     refine ⟨.r :: v',rfl,?_,?_⟩
     ·
       have hlen_top : (_j39 (2 :: rest)).length=1+rest.length:=by simp [_j39];omega
       have hsp_props:=_j200 rest
       rw [hsp] at hsp_props
       have hsum_gs : (gs.map (· + 1)).sum=d*K_dist t v':=by
         rw [hgs]
         clear hgs hsp_props hlen_top hw_top hw2_val hlast
         induction v' with
         | nil => simp [K_dist]
         | cons m ms ihm =>
           simp only [List.map_cons,List.sum_cons,K_dist] at ihm ⊢
           have hstep_pos : 1 ≤ _k1 t m:=by cases m <;> simp [_k1]
           have hmul_pos : 1 ≤ _k1 t m*d:=Nat.mul_pos hstep_pos hd1
           rw [Nat.sub_add_cancel hmul_pos,ihm]
           ring
       have hlen_T : (T_out t W (.r :: v')).length=(_j39 (2 :: rest)).length:=by
         rw [hw_top,hw2_val]
         simp only [T_out,List.map_cons,_q6,List.flatten_cons,List.length_append,
           List.length_replicate,List.length_singleton]
         omega
       rw [hlen_T,hlen_top,hsp_props.1,hsum_gs,hlast]
       simp only [K_dist,List.map_cons,_k1,List.sum_cons]
       have : 1+(d*K_dist t v'+(d - 1))=d*(1+K_dist t v'):=by
         have : d - 1+1=d:=Nat.sub_add_cancel hd1
         linarith
       exact this
     ·
       intro p q hpq hpne
       cases p with
       | nil => exact absurd rfl hpne
       | cons m0 p' =>
         have hm0 : m0=.r:=by
           have:=congrArg List.head? hpq
           simpa using this.symm
         subst hm0
         have hv' : v'=p'++q:=by simpa using hpq
         have hT_eq : true :: _j39 (2 :: rest)=T_out t W (.r :: v')++[true]:=by
           rw [hw_top,hw2_val]
           simp only [T_out,List.map_cons,_q6,List.flatten_cons,List.append_assoc]
           have hrep : true :: List.replicate (t - 1) true=List.replicate t true:=by
             cases t with | zero => omega | succ _ => rfl
           rw [← List.cons_append,hrep]
         cases p' with
         | nil =>
           simp only [K_dist,List.map_cons,List.map_nil,_k1,List.sum_cons,List.sum_nil,
             add_zero,Nat.sub_self,zero_mul,add_zero]
           simp only [T_out,List.map_cons,_q6,List.flatten_cons,List.append_assoc]
           have ht2 : 1 < t:=by omega
           rw [List.getElem?_append_left (by simp;omega)]
           simp [ht2]
         | cons m1 p'' =>
           have hkp_pos : 1 ≤ K_dist t (m1 :: p''):=by
             simp only [K_dist,List.map_cons,List.sum_cons]
             cases m1 <;> simp [_k1] <;> omega
           have hkp_le : K_dist t (m1 :: p'') ≤ K_dist t v':=by
             rw [hv',_k5];omega
           obtain ⟨pref,mlast,hpm⟩ : ∃ pref mlast,m1 :: p''=pref++[mlast]:=by
             have hne : (m1 :: p'') ≠ []:=List.cons_ne_nil _ _
             exact ⟨(m1 :: p'').dropLast,(m1 :: p'').getLast hne,(List.dropLast_append_getLast hne).symm⟩
           have hv'_split : v'=pref++(mlast :: q):=by
             rw [hv',hpm,List.append_assoc];rfl
           have hgs_split : gs=(pref.map fun m => _k1 t m*d - 1) ++
               ((_k1 t mlast*d - 1) :: (q.map fun m => _k1 t m*d - 1)):=by
             rw [hgs,hv'_split,List.map_append,List.map_cons]
           have hsp_props:=_j200 rest
           rw [hsp] at hsp_props
           have hA:=hsp_props.2 (pref.map fun m => _k1 t m*d - 1)
             ((_k1 t mlast*d - 1) :: (q.map fun m => _k1 t m*d - 1))
             hgs_split (List.cons_ne_nil _ _)
           have hsum_pref : ((pref.map fun m => _k1 t m*d - 1).map (· + 1)).sum =
               d*K_dist t pref:=by
             clear hA hgs_split hv'_split hpm hkp_le hkp_pos hsp_props hgs
             induction pref with
             | nil => simp [K_dist]
             | cons m ms ihm =>
               simp only [List.map_cons,List.sum_cons,K_dist] at ihm ⊢
               have hpos : 1 ≤ _k1 t m*d:=Nat.mul_pos (by cases m <;> simp [_k1]) hd1
               rw [Nat.sub_add_cancel hpos,ihm];ring
           simp only [List.head!_cons,hsum_pref] at hA
           have hidx_eq : d*K_dist t pref+(_k1 t mlast*d - 1)+1 =
               K_dist t (m1 :: p'')*d:=by
             rw [hpm,_k5]
             simp only [K_dist,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
             have hpos : 1 ≤ _k1 t mlast*d:=Nat.mul_pos (by cases mlast <;> simp [_k1]) hd1
             have hdist : ((List.map (_k1 t) pref).sum+_k1 t mlast)*d =
                 d*(List.map (_k1 t) pref).sum+_k1 t mlast*d:=by ring
             omega
           have hrest_get : rest[K_dist t (m1 :: p'')*d - 1]?=some 2:=by
             rwa [show K_dist t (m1 :: p'')*d - 1=d*K_dist t pref+(_k1 t mlast*d - 1) by omega]
           have h2rest_get : (2 :: rest)[K_dist t (m1 :: p'')*d]?=some 2:=by
             have hpos : 0 < K_dist t (m1 :: p'')*d:=Nat.mul_pos hkp_pos hd1
             obtain ⟨k',hk'⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : K_dist t (m1 :: p'')*d ≠ 0)
             rw [hk',List.getElem?_cons_succ]
             simpa [hk'] using hrest_get
           have htile_get : (_j39 (2 :: rest))[K_dist t (m1 :: p'')*d]?=some true:=by
             unfold _j39
             rw [List.getElem?_map,h2rest_get]
             rfl
           have hk_eq : 1+(K_dist t (.r :: m1 :: p'') - 1)*d=K_dist t (m1 :: p'')*d+1:=by
             simp [K_dist,_k1];omega
           rw [hk_eq]
           have hlen_top : (_j39 (2 :: rest)).length=1+rest.length:=by simp [_j39];omega
           have hrest_lt : K_dist t (m1 :: p'')*d - 1 < rest.length:=by
             by_contra hge
             have:=List.getElem?_eq_none (by omega : rest.length ≤ K_dist t (m1 :: p'')*d - 1)
             rw [this] at hrest_get;simp at hrest_get
           have hlt_top : K_dist t (m1 :: p'')*d < (_j39 (2 :: rest)).length:=by omega
           have h1:=congrArg (fun l => l[K_dist t (m1 :: p'')*d+1]?) hT_eq
           simp only [List.getElem?_cons_succ,htile_get] at h1
           have hlen_T : (T_out t W (.r :: v')).length=(_j39 (2 :: rest)).length:=by
             have:=congrArg List.length hT_eq;simp at this;omega
           have hlen_T_val : (T_out t W (.r :: v')).length=d*(1+K_dist t v'):=by
             have hlen_top' : (_j39 (2 :: rest)).length=1+rest.length:=hlen_top
             have hsum_gs' : (gs.map (· + 1)).sum=d*K_dist t v':=by
               rw [hgs]
               suffices ∀ ms : List Move,
                   ((ms.map fun m => _k1 t m*d - 1).map (· + 1)).sum=d*K_dist t ms from
                 this v'
               intro ms
               induction ms with
               | nil => simp [K_dist]
               | cons m ms ihm =>
                 simp only [List.map_cons,List.sum_cons,K_dist] at ihm ⊢
                 have hpos : 1 ≤ _k1 t m*d:=Nat.mul_pos (by cases m <;> simp [_k1]) hd1
                 rw [Nat.sub_add_cancel hpos,ihm];ring
             rw [hlen_T,hlen_top',hsp_props.1,hsum_gs',hlast]
             have : d - 1+1=d:=Nat.sub_add_cancel hd1
             linarith
           have hidx_lt_T : K_dist t (m1 :: p'')*d+1 < (T_out t W (.r :: v')).length:=by
             rw [hlen_T_val]
             have : K_dist t (m1 :: p'')*d ≤ K_dist t v'*d:=Nat.mul_le_mul_right d hkp_le
             nlinarith
           rw [List.getElem?_append_left hidx_lt_T] at h1
           exact h1.symm
 ·
   rintro ⟨v,hvhead,hlen,hland⟩
   cases v with
   | nil => simp at hvhead
   | cons m0 v' =>
     simp only [List.head?_cons,Option.some.injEq] at hvhead
     subst hvhead
     have hT_head : ∃ tail,T_out t W (.r :: v')=true :: tail:=by
       simp only [T_out,List.map_cons,_q6,List.flatten_cons]
       obtain ⟨t',ht'⟩ : ∃ t',t=t'+1:=⟨t - 1,by omega⟩
       rw [ht']
       exact ⟨List.replicate t' true++W++T_out (t'+1) W v',
         by simp [T_out,List.replicate_succ,List.append_assoc]⟩
     obtain ⟨tail,htail⟩:=hT_head
     let wTop : List Bool:=tail++[true]
     have hwTop_len : wTop.length=d*K_dist t (.r :: v'):=by
       have:=congrArg List.length htail
       simp [wTop] at this ⊢;omega
     let nonATile : Bool → Fin 3:=fun b => if b then 0 else 1
     have htile_nonA : ∀ xs : List Bool,_j39 (xs.map nonATile)=xs:=by
       intro xs
       induction xs with
       | nil => rfl
       | cons b bs ih =>
         cases b
         · simp only [List.map_cons,nonATile,Bool.false_eq_true,↓reduceIte,_j39] at ih ⊢
           exact congrArg (false :: ·) ih
         · simp only [List.map_cons,nonATile,↓reduceIte,_j39] at ih ⊢
           exact congrArg (true :: ·) ih
     have hlow_nonA : ∀ xs : List Bool,
         ((xs.map nonATile).map fun i => (pair i).2).flatten=List.replicate xs.length false:=by
       intro xs
       induction xs with
       | nil => rfl
       | cons b bs ih =>
         cases b
         · simp only [List.map_cons,nonATile,Bool.false_eq_true,↓reduceIte,List.flatten_cons,
             List.length_cons,List.replicate_succ] at ih ⊢
           exact congrArg (false :: ·) ih
         · simp only [List.map_cons,nonATile,↓reduceIte,List.flatten_cons,
             List.length_cons,List.replicate_succ] at ih ⊢
           exact congrArg (false :: ·) ih
     have hbuild : ∀ (pref suf : List Move) (rem : List Bool),
         v'=pref++suf →
         rem.length=d*K_dist t suf+(d - 1) →
         (∀ j < rem.length,rem[j]?=wTop[K_dist t pref*d+1+j]?) →
         ∃ s_suf : List (Fin 3),
           _j39 s_suf=rem ∧
           (s_suf.map fun i => (pair i).2).flatten++[true] =
             (suf.map fun m => List.replicate (_k1 t m*d - 1) false ++
               true :: _j6 (t - 1) (wordB d)++_j8 d t W).flatten ++
             List.replicate (d - 1) false++[true]:=by
       intro pref suf
       induction suf generalizing pref with
       | nil =>
         intro rem _ hrem_len _
         refine ⟨rem.map nonATile,htile_nonA rem,?_⟩
         simp only [List.map_nil,List.flatten_nil,List.nil_append,K_dist,List.sum_nil,
           mul_zero,zero_add] at hrem_len ⊢
         rw [hlow_nonA,hrem_len]
       | cons m suf ih =>
         intro rem hv_eq hrem_len hrem_get
         let chunkLen:=_k1 t m*d - 1
         have hstep_pos : 1 ≤ _k1 t m:=by cases m <;> simp [_k1]
         have hmul_pos : 1 ≤ _k1 t m*d:=Nat.mul_pos hstep_pos hd1
         have hchunk_lt : chunkLen < rem.length:=by
           simp only [K_dist,List.map_cons,List.sum_cons] at hrem_len
           have : _k1 t m*d ≤ d*(_k1 t m+(suf.map (_k1 t)).sum):=by
             rw [mul_comm];exact Nat.mul_le_mul_left d (Nat.le_add_right _ _)
           omega
         let preBits:=rem.take chunkLen
         let afterChunk:=rem.drop (chunkLen+1)
         have hbit_A : rem[chunkLen]?=some true:=by
           rw [hrem_get chunkLen hchunk_lt]
           have hland_m:=hland (.r :: (pref++[m])) suf (by rw [hv_eq];simp [List.append_assoc])
             (List.cons_ne_nil _ _)
           have hk_m : 1+(K_dist t (.r :: (pref++[m])) - 1)*d =
               (K_dist t pref*d+1+chunkLen)+1:=by
             have hK1 : K_dist t (.r :: (pref++[m]))=1+K_dist t pref+_k1 t m:=by
               simp [K_dist,_k1];omega
             rw [hK1]
             have hsub : 1+K_dist t pref+_k1 t m - 1=K_dist t pref+_k1 t m:=by omega
             rw [hsub]
             have hmul : (K_dist t pref+_k1 t m)*d=K_dist t pref*d+_k1 t m*d:=by ring
             rw [hmul]
             simp only [chunkLen];omega
           rw [hk_m,htail,List.getElem?_cons_succ] at hland_m
           have hidx_lt : K_dist t pref*d+1+chunkLen < tail.length:=by
             have hlen_tail : tail.length=d*K_dist t (.r :: v') - 1:=by
               have:=congrArg List.length htail;simp at this;omega
             have hK_split : K_dist t (.r :: v')=1+K_dist t pref+_k1 t m+K_dist t suf:=by
               rw [hv_eq];simp [K_dist,_k1];omega
             have h1 : K_dist t pref*d+1+chunkLen=d*(K_dist t pref+_k1 t m):=by
               have h2 : d*(K_dist t pref+_k1 t m)=K_dist t pref*d+_k1 t m*d:=by ring
               rw [h2];simp only [chunkLen];omega
             rw [h1,hlen_tail,hK_split]
             have hmul_eq : d*(1+K_dist t pref+_k1 t m+K_dist t suf) =
                 d+d*(K_dist t pref+_k1 t m)+d*K_dist t suf:=by ring
             rw [hmul_eq];omega
           rw [show wTop=tail++[true] from rfl,List.getElem?_append_left hidx_lt]
           exact hland_m
         have hrem_split : rem=preBits++true :: afterChunk:=by
           have h1:=List.take_append_drop chunkLen rem
           have h2 : rem.drop chunkLen=true :: afterChunk:=by
             have hget:=List.getElem?_eq_getElem hchunk_lt
             rw [hbit_A] at hget
             have hval : rem[chunkLen]=true:=Option.some.inj hget.symm
             rw [List.drop_eq_getElem_cons hchunk_lt,hval]
           rw [← h2];exact h1.symm
         obtain ⟨s_suf,hs_top,hs_low⟩:=ih (pref++[m]) afterChunk
           (by rw [hv_eq,List.append_assoc];rfl)
           (by
             simp only [afterChunk,List.length_drop,hrem_len,K_dist,List.map_cons,List.sum_cons]
             have h1 : chunkLen+1=d*_k1 t m:=by
               have : _k1 t m*d=d*_k1 t m:=mul_comm _ _
               simp only [chunkLen];omega
             rw [h1,Nat.mul_add];omega)
           (by
             intro j hj
             simp only [afterChunk,List.length_drop] at hj ⊢
             rw [List.getElem?_drop,hrem_get (chunkLen+1+j) (by omega)]
             congr 1
             have hK2 : K_dist t (pref++[m])=K_dist t pref+_k1 t m:=by
               simp [K_dist]
             rw [hK2]
             have hmul : (K_dist t pref+_k1 t m)*d=K_dist t pref*d+_k1 t m*d:=by ring
             rw [hmul]
             have h1 : chunkLen+1=_k1 t m*d:=by simp only [chunkLen];omega
             omega)
         refine ⟨preBits.map nonATile++2 :: s_suf,?_,?_⟩
         · rw [hrem_split]
           simp only [_j39,List.map_append,List.map_cons,ne_eq,Fin.reduceEq,
             not_false_eq_true,decide_true]
           rw [← hs_top]
           exact congrArg (· ++ true :: _j39 s_suf) (htile_nonA preBits)
         · simp only [List.map_append,List.map_cons,List.flatten_append,List.flatten_cons,
             List.append_assoc,hs_low]
           rw [hlow_nonA]
           have hpre_len : preBits.length=chunkLen:=by
             simp [preBits,Nat.min_eq_left (Nat.le_of_lt hchunk_lt)]
           rw [hpre_len]
           simp [pair,_j33,chunkLen,List.append_assoc]
     have hwTop_head : wTop[0]?=some true:=by
       have h1 : (T_out t W (.r :: v'))[1]?=some true:=by
         have:=hland [.r] v' rfl (List.cons_ne_nil _ _)
         simpa [K_dist,_k1] using this
       rw [htail,List.getElem?_cons_succ] at h1
       have htlen : 0 < tail.length:=by
         by_contra h0;have : tail=[]:=List.eq_nil_of_length_eq_zero (by omega)
         rw [this] at h1;simp at h1
       rw [show wTop=tail++[true] from rfl,List.getElem?_append_left htlen]
       exact h1
     have hwTop_split : wTop=true :: wTop.drop 1:=by
       cases hw : wTop with
       | nil => rw [hw] at hwTop_head;simp at hwTop_head
       | cons b bs =>
         rw [hw] at hwTop_head
         simp only [List.getElem?_cons_zero,Option.some.injEq] at hwTop_head
         subst hwTop_head;rfl
     obtain ⟨s_rest,hs_top,hs_low⟩:=hbuild [] v' (wTop.drop 1) rfl
       (by
         simp only [List.length_drop,hwTop_len,K_dist,List.map_cons,_k1,List.sum_cons]
         have : d*(1+(v'.map (_k1 t)).sum)=d*(v'.map (_k1 t)).sum+d:=by ring
         omega)
       (by
         intro j hj
         simp only [K_dist,List.map_nil,List.sum_nil,zero_mul,zero_add]
         rw [List.getElem?_drop])
     refine ⟨2 :: s_rest,List.cons_ne_nil _ _,?_⟩
     apply List.append_cancel_right (bs:=[true])
     change ((2 :: s_rest).map fun i => (![(_j33 d t W).1,(_j33 d t W).2.1,(_j33 d t W).2.2] i).1).flatten++[true]=_
     rw [_j161 ht W (2 :: s_rest)]
     have htop_eq : _j39 (2 :: s_rest)=wTop:=by
       rw [hwTop_split]
       simp only [_j39,List.map_cons,ne_eq,Fin.reduceEq,not_false_eq_true,decide_true]
       exact congrArg (true :: ·) hs_top
     rw [htop_eq]
     change true :: _j8 d t wTop =
       ((2 :: s_rest).map fun i => (pair i).2).flatten++[true]
     rw [List.map_cons,List.flatten_cons,List.append_assoc,hs_low]
     simp only [pair,_j33,Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons,
       List.cons_append,List.append_assoc]
     congr 1
     have hE_v' : ∀ (ms : List Move),
         _j8 d t (T_out t W ms++[true]) =
           (ms.map fun m => List.replicate (_k1 t m*d - 1) false ++
             true :: _j6 (t - 1) (wordB d)++_j8 d t W).flatten ++
           List.replicate (d - 1) false++[true]:=by
       intro ms
       induction ms with
       | nil =>
         simp [T_out,_j8,_z3,wordB]
       | cons m ms ihm =>
         have hstep : T_out t W (m :: ms)++[true]=_q6 t W m++(T_out t W ms++[true]):=by
           simp [T_out,List.append_assoc]
         rw [hstep,_j41,ihm]
         cases m with
         | r =>
           simp only [_q6,_k1,one_mul,_j41,_j32,
             List.map_cons,List.flatten_cons]
           have hrep : _j6 t (wordB d)=wordB d++_j6 (t - 1) (wordB d):=by
             conv_lhs => rw [show t=1+(t - 1) by omega,_j81]
             simp [_j6]
           rw [hrep]
           simp [wordB,List.append_assoc]
         | s =>
           simp only [_q6,_k1,List.cons_append,_j8,List.map_cons,
             _z3,Bool.false_eq_true,↓reduceIte,List.flatten_cons,wordJ,
             List.append_assoc,List.nil_append]
     have hwTop_eq_T : wTop=List.replicate (t - 1) true++W++(T_out t W v'++[true]):=by
       have hT' : T_out t W (.r :: v')=true :: (List.replicate (t - 1) true++W++T_out t W v'):=by
         simp only [T_out,List.map_cons,_q6,List.flatten_cons,List.append_assoc]
         cases t with | zero => omega | succ _ => rfl
       have htail_eq : tail=List.replicate (t - 1) true++W++T_out t W v' :=
         (List.cons.inj (htail.symm.trans hT')).2
       simp [wTop,htail_eq,List.append_assoc]
     rw [hwTop_eq_T,_j41,_j41,_j32,hE_v']
     simp [List.append_assoc]
theorem _j187 {d t : ℕ} {W : List Bool} {v : List Move}
   (hv : _j14 d t W v) {p q : List Move} (hpq : v=p++q) (hpne : p ≠ [])
   {k : ℕ} (hpk : K_dist t p ≤ k) (hkv : k+(t+1) ≤ K_dist t v)
   (hholes : ∀ j < t+1,(T_out t W v)[1+(k+j)*d]?=some false) :
   False:=by
 induction q generalizing p with
 | nil =>
   simp at hpq;subst hpq;omega
 | cons m qs ih =>
   have hstep_le : _k1 t m ≤ t+1:=by cases m <;> simp [_k1] <;> omega
   have hnext_K : K_dist t (p++[m])=K_dist t p+_k1 t m:=by
     simp [K_dist]
   by_cases hhit : k < K_dist t (p++[m])
   ·
     have hj_lt : K_dist t (p++[m]) - 1 - k < t+1:=by omega
     have hland:=hv.2.2 (p++[m]) qs (by rw [hpq];simp [List.append_assoc]) (by simp)
     have hhole:=hholes (K_dist t (p++[m]) - 1 - k) hj_lt
     rw [show k+(K_dist t (p++[m]) - 1 - k)=K_dist t (p++[m]) - 1 by omega] at hhole
     rw [hland] at hhole
     simp at hhole
   · exact ih (p:=p++[m]) (by rw [hpq];simp [List.append_assoc]) (by simp) (by omega)
def _j65 (d L : ℕ) : ℕ :=
 if d=0 ∨ L ≤ 1 then 0 else (L - 2) / d+1
theorem _j13 {d L k : ℕ} (hd : 0 < d) :
   k < _j65 d L ↔ 1+k*d < L:=by
 unfold _j65
 have hd0 : d ≠ 0:=by omega
 by_cases hL : L ≤ 1
 · simp [hd0,hL];omega
 · simp only [hd0,hL,or_self,↓reduceIte]
   constructor
   · intro hk
     have h1 : k ≤ (L - 2) / d:=by omega
     have h2 : k*d ≤ (L - 2) / d*d:=Nat.mul_le_mul_right d h1
     have h3 : (L - 2) / d*d ≤ L - 2:=Nat.div_mul_le_self (L - 2) d
     omega
   · intro hk
     have h1 : k*d ≤ L - 2:=by omega
     have h2 : k ≤ (L - 2) / d:=(Nat.le_div_iff_mul_le hd).mpr h1
     omega
def _j4 (d : ℕ) (w : List Bool) : List Bool :=
 List.ofFn fun k : Fin (_j65 d w.length) =>
   w[1+k.val*d]'(by
     have hd : 0 < d:=by
       by_contra h0;have : d=0:=by omega
       have hlt:=k.isLt;simp [_j65,this] at hlt
     exact (_j13 hd).mp k.isLt)
theorem _j18 (d : ℕ) (w : List Bool) :
   (_j4 d w).length=_j65 d w.length:=by
 simp [_j4]
theorem _z4? {d : ℕ} (hd : 0 < d) (w : List Bool) (k : ℕ) :
   (_j4 d w)[k]?=w[1+k*d]?:=by
 by_cases hk : k < _j65 d w.length
 · have hlt : 1+k*d < w.length:=(_j13 hd).mp hk
   rw [List.getElem?_eq_getElem (by rw [_j18];exact hk),
       List.getElem?_eq_getElem hlt]
   simp [_j4]
 · have hge : w.length ≤ 1+k*d:=by
     have:=mt (_j13 (L:=w.length) (k:=k) hd).mpr hk;omega
   rw [List.getElem?_eq_none (by rw [_j18];omega),
       List.getElem?_eq_none hge]
def rowLen (d z L : ℕ) : ℕ :=
 if d=0 ∨ L ≤ z then 0 else (L - z - 1) / d+1
theorem _j167 {d z L x : ℕ} (hd : 0 < d) :
   x < rowLen d z L ↔ z+x*d < L:=by
 unfold rowLen
 have hd0 : d ≠ 0:=by omega
 by_cases hL : L ≤ z
 · simp [hd0,hL];omega
 · simp only [hd0,hL,or_self,↓reduceIte]
   constructor
   · intro hx
     have h1 : x ≤ (L - z - 1) / d:=by omega
     have h2 : x*d ≤ (L - z - 1) / d*d:=Nat.mul_le_mul_right d h1
     have h3 : (L - z - 1) / d*d ≤ L - z - 1:=Nat.div_mul_le_self _ d
     omega
   · intro hx
     have h1 : x*d ≤ L - z - 1:=by omega
     have h2 : x ≤ (L - z - 1) / d:=(Nat.le_div_iff_mul_le hd).mpr h1
     omega
def _q7 (d u : ℕ) (blk : List Bool) : List Bool :=
 let z:=(1+u) % d
 List.ofFn fun x : Fin (rowLen d z blk.length) =>
   blk[z+x.val*d]'(by
     have hd : 0 < d:=by
       by_contra h0;have : d=0:=by omega
       have hlt:=x.isLt;simp [rowLen,this] at hlt
     exact (_j167 hd).mp x.isLt)
theorem _j150 (d u : ℕ) (blk : List Bool) :
   (_q7 d u blk).length=rowLen d ((1+u) % d) blk.length:=by
 simp [_q7]
theorem _z6? {d : ℕ} (hd : 0 < d) (u : ℕ) (blk : List Bool) (x : ℕ) :
   (_q7 d u blk)[x]?=blk[(1+u) % d+x*d]?:=by
 by_cases hx : x < rowLen d ((1+u) % d) blk.length
 · have hlt : (1+u) % d+x*d < blk.length:=(_j167 hd).mp hx
   rw [List.getElem?_eq_getElem (by rw [_j150];exact hx),
       List.getElem?_eq_getElem hlt]
   simp [_q7]
 · have hge : blk.length ≤ (1+u) % d+x*d:=by
     have:=mt (_j167 (L:=blk.length) (x:=x) hd).mpr hx;omega
   rw [List.getElem?_eq_none (by rw [_j150];omega),
       List.getElem?_eq_none hge]
theorem _j201 {d : ℕ} (hd : 2 ≤ d) (w blk : List Bool) (u : ℕ)
   (hw1 : w.length ≠ 1) (hmod : (w.length+u) % d=0) :
   _j4 d (w++blk)=_j4 d w++_q7 d u blk:=by
 have hd0 : 0 < d:=by omega
 set k0:=_j65 d w.length
 set z:=(1+u) % d
 have hk0_eq : 1+k0*d=w.length+z:=by
   by_cases hw0 : w.length=0
   · have hk0 : k0=0:=by simp [k0,_j65,hw0]
     have hu0 : u % d=0:=by simpa [hw0] using hmod
     have hz1 : z=1:=by
       simp only [z]
       rw [Nat.add_mod,hu0,add_zero,Nat.mod_mod,Nat.mod_eq_of_lt (by omega)]
     simp [hk0,hw0,hz1]
   · have hw2 : 2 ≤ w.length:=by omega
     have hge : w.length ≤ 1+k0*d:=by
       by_contra hlt
       have:=(_j13 (L:=w.length) (k:=k0) hd0).mpr (by omega)
       omega
     have hlt : 1+k0*d < w.length+d:=by
       have hk0_pos : 0 < k0:=(_j13 (L:=w.length) (k:=0) hd0).mpr (by omega)
       have hprev : 1+(k0 - 1)*d < w.length :=
         (_j13 hd0).mp (by omega : k0 - 1 < k0)
       have : (k0 - 1)*d+d=k0*d:=by
         calc (k0 - 1)*d+d=(k0 - 1+1)*d:=by ring
           _=k0*d:=by rw [Nat.sub_add_cancel hk0_pos]
       omega
     set rem:=1+k0*d - w.length
     have hrem_lt : rem < d:=by omega
     have hrem_mod : rem % d=z:=by
       have h1 : (rem+(w.length+u)) % d=(1+u) % d:=by
         have : rem+(w.length+u)=(1+u)+k0*d:=by omega
         rw [this,Nat.add_mul_mod_self_right]
       rw [Nat.add_mod,hmod,add_zero,Nat.mod_mod] at h1
       exact h1
     rw [Nat.mod_eq_of_lt hrem_lt] at hrem_mod
     omega
 apply List.ext_getElem?
 intro k
 rw [_z4? hd0]
 by_cases hk : k < k0
 · have hlt : 1+k*d < w.length:=(_j13 hd0).mp hk
   rw [List.getElem?_append_left hlt,
       List.getElem?_append_left (by rw [_j18];exact hk),
       _z4? hd0]
 · have hge : w.length ≤ 1+k*d:=by
     have:=mt (_j13 (L:=w.length) (k:=k) hd0).mpr hk;omega
   rw [List.getElem?_append_right hge,
       List.getElem?_append_right (by rw [_j18];omega),
       _j18,_z6? hd0]
   have hidx : 1+k*d - w.length=z+(k - k0)*d:=by
     have : k*d=k0*d+(k - k0)*d:=by
       calc k*d=(k0+(k - k0))*d:=by rw [Nat.add_sub_cancel' (by omega)]
         _=k0*d+(k - k0)*d:=by ring
     omega
   rw [hidx]
def rCount (v : List Move) : ℕ:=v.count .r
def sCount (v : List Move) : ℕ:=v.count .s
theorem _z2 (u v : List Move) : rCount (u++v)=rCount u+rCount v:=by
 simp [rCount,List.count_append]
theorem _z1 (u v : List Move) : sCount (u++v)=sCount u+sCount v:=by
 simp [sCount,List.count_append]
theorem _j183 {d t : ℕ} {W : List Bool}
   (hW : W.length=(t+1)*d - t - 1) (hd : 2 ≤ d) (ht : 2 ≤ t) (v : List Move) :
   (T_out t W v).length+rCount v+t*sCount v=(t+1)*d*v.length:=by
 have h1 : t+1 ≤ (t+1)*d:=by nlinarith
 induction v with
 | nil => simp [T_out,rCount,sCount]
 | cons m ms ih =>
   cases m with
   | r =>
     have hr : (T_out t W (Move.r :: ms)).length=(t+1)*d - 1+(T_out t W ms).length:=by
       simp only [T_out,List.map_cons,_q6,List.flatten_cons,List.length_append,
         List.length_replicate,hW];omega
     have hrc : rCount (Move.r :: ms)=rCount ms+1:=by simp [rCount]
     have hsc : sCount (Move.r :: ms)=sCount ms:=by simp [sCount]
     rw [hr,hrc,hsc,List.length_cons]
     have hmul : (t+1)*d*(ms.length+1)=(t+1)*d+(t+1)*d*ms.length:=by ring
     rw [hmul];omega
   | s =>
     have hs : (T_out t W (Move.s :: ms)).length=(t+1)*d - t+(T_out t W ms).length:=by
       simp only [T_out,List.map_cons,_q6,List.flatten_cons,List.length_append,
         List.length_cons,hW];omega
     have hrc : rCount (Move.s :: ms)=rCount ms:=by simp [rCount]
     have hsc : sCount (Move.s :: ms)=sCount ms+1:=by simp [sCount]
     rw [hs,hrc,hsc,List.length_cons]
     have hmul : (t+1)*d*(ms.length+1)=(t+1)*d+(t+1)*d*ms.length:=by ring
     have hts : t*(sCount ms+1)=t*sCount ms+t:=by ring
     rw [hmul,hts];omega
theorem _j172 {d t : ℕ} {W : List Bool}
   (hW : W.length=(t+1)*d - t - 1) (hd : 2 ≤ d) (ht : 2 ≤ t) (v : List Move) :
   ((T_out t W v).length+(rCount v+t*sCount v)) % d=0:=by
 have h:=_j183 hW hd ht v
 have hsum : (T_out t W v).length+(rCount v+t*sCount v)=d*((t+1)*v.length):=by
   linarith
 rw [hsum,Nat.mul_mod_right]
def isS (r : ℕ) : Bool:=r == 3 || r == 7 || r == 11 || r == 19
def _j34 (r : ℕ) : Bool:=r == 5 || r == 9 || r == 13 || r == 21
def isH (r : ℕ) : Bool:=r == 4 || r == 8 || r == 12 || r == 20
def isLive (i : ℕ) : Bool:=i == 0 || isS (i % 32) || _j34 (i % 32)
def slab (t : ℕ) : List Bool:=List.replicate (t+1) true
def mesh (t : ℕ) : List Bool :=
 List.ofFn fun x : Fin (t+1) => decide (x.val ≠ 0 ∧ x.val ≠ t - 2 ∧ x.val ≠ t - 1)
def buildW (D t : ℕ) (A : ℕ → ℕ → ℕ → Bool) : List Bool :=
 let d:=t*D
 List.ofFn fun y : Fin ((t+1)*d - t - 1) =>
   let w:=(y.val+t - 2) % d
   A (w / t) (1+w % t) ((y.val+t) / d)
theorem _v1 (D t : ℕ) (A : ℕ → ℕ → ℕ → Bool) :
   (buildW D t A).length=(t+1)*(t*D) - t - 1:=by
 simp [buildW]
theorem _j47 {D t : ℕ} (A : ℕ → ℕ → ℕ → Bool) {y : ℕ}
   (hy : y < (t+1)*(t*D) - t - 1) :
   (buildW D t A)[y]'(by rw [_v1];exact hy) =
     A (((y+t - 2) % (t*D)) / t) (1+((y+t - 2) % (t*D)) % t) ((y+t) / (t*D)):=by
 simp [buildW]
structure _j22 (D t : ℕ) (A : ℕ → ℕ → ℕ → Bool) : Prop where
 hD32 : 32 ∣ D
 hDpos : 32 ≤ D
 ht : 10 ≤ t
 col_penult : ∀ i < D,∀ x < t+1,A i (t - 1) x=true
 col_last_slab : ∀ i < D,(i=D - 1 ∨ isH (i % 32)=true) → ∀ x < t+1,A i t x=true
 col_last_mesh : ∀ i < D,i ≠ D - 1 → isH (i % 32)=false → ∀ x < t+1,
   A i t x=decide (x ≠ 0 ∧ x ≠ t - 2 ∧ x ≠ t - 1)
 col_eplus : ∀ i < D,_j34 (i % 32)=true → ∀ j,1 ≤ j → j ≤ t - 2 → ∀ x < t+1,A i j x=true
 col_nonlive : ∀ i < D,isLive i=false → ∀ j,1 ≤ j → j ≤ t - 2 → ∀ x < t+1,A i j x=false
 col_zero_first : ∀ j,1 ≤ j → j ≤ t - 2 → A 0 j 0=true
theorem _j55 {D i : ℕ} (hD32 : 32 ∣ D) (hi : i < D) (hlive : isLive i=true) :
   i+1 < D ∧ isLive (i+1)=false:=by
 have hmodD : D % 32=0:=Nat.mod_eq_zero_of_dvd hD32
 have h1 : (i % 32=3 ∨ i % 32=7 ∨ i % 32=11 ∨ i % 32=19 ∨
     i % 32=5 ∨ i % 32=9 ∨ i % 32=13 ∨ i % 32=21 ∨ i=0):=by
   simp only [isLive,isS,_j34,Bool.or_eq_true,beq_iff_eq] at hlive
   tauto
 constructor
 · by_contra hge
   have hiD : i=D - 1:=by omega
   have hD_pos : 32 ≤ D:=by
     rcases hD32 with ⟨k,hk⟩
     have hk0 : k ≠ 0:=by intro h;rw [h] at hk;omega
     omega
   have hm : i % 32=31:=by
     rcases hD32 with ⟨k,hk⟩
     have : i=32*(k - 1)+31:=by omega
     rw [this,Nat.mul_add_mod]
   rcases h1 with h | h | h | h | h | h | h | h | h <;> omega
 · have hm' : (i+1) % 32=(i % 32+1) % 32:=by rw [Nat.add_mod]
   rcases h1 with h | h | h | h | h | h | h | h | h
   all_goals simp [isLive,isS,_j34,hm',h]
theorem _j190 {D t : ℕ} {A : ℕ → ℕ → ℕ → Bool} (hT : _j22 D t A)
   {i j : ℕ} (hi : i+1 < D) (hj1 : 1 ≤ j) (hjt : j ≤ t) :
   _q7 (t*D) (t*i+j) (_q6 t (buildW D t A) .r) =
     List.ofFn fun x : Fin (t+1) => A i j x.val:=by
 have ht:=hT.ht
 have hD:=hT.hDpos
 set d:=t*D
 have hd_def : d=t*D:=rfl
 have hd : 2 ≤ d:=by nlinarith
 have hd0 : 0 < d:=by omega
 have hz_lt : 1+(t*i+j)+1 < d:=by
   have : t*(i+2) ≤ t*D:=Nat.mul_le_mul_left t (by omega)
   nlinarith
 have hz : (1+(t*i+j)) % d=1+t*i+j:=by
   rw [show 1+(t*i+j)=1+t*i+j by omega]
   exact Nat.mod_eq_of_lt (by omega)
 have hlen_blk : (_q6 t (buildW D t A) .r).length=(t+1)*d - 1:=by
   simp only [_q6,List.length_append,List.length_replicate,_v1,← hd_def]
   have : t+1 ≤ (t+1)*d:=by nlinarith
   omega
 apply List.ext_getElem?
 intro x
 rw [_z6? hd0,hz]
 by_cases hx : x < t+1
 · have hmul : x*d ≤ t*d:=Nat.mul_le_mul_right d (by omega)
   have htd : (t+1)*d=t*d+d:=by ring
   rw [List.getElem?_eq_getElem (by rw [hlen_blk];omega),
       List.getElem?_eq_getElem (by rw [List.length_ofFn];exact hx)]
   simp only [List.getElem_ofFn,Option.some.injEq]
   by_cases hsmall : 1+t*i+j+x*d < t
   · have hx0 : x=0:=by
       by_contra hxne
       have : d ≤ x*d:=Nat.le_mul_of_pos_left d (by omega)
       nlinarith
     have hi0 : i=0:=by
       by_contra hine
       have : t ≤ t*i:=Nat.le_mul_of_pos_right t (by omega)
       omega
     subst hx0;subst hi0
     have hj2 : j ≤ t - 2:=by omega
     simp only [_q6]
     rw [List.getElem_append_left (by simp;omega)]
     simp [hT.col_zero_first j hj1 hj2]
   · simp only [_q6]
     rw [List.getElem_append_right (by simp;omega)]
     simp only [List.length_replicate]
     set y:=1+t*i+j+x*d - t
     have hy_lt : y < (t+1)*d - t - 1:=by omega
     rw [_j47 A hy_lt]
     have hyt : y+t=(1+t*i+j)+x*d:=by omega
     have hdiv_d : (y+t) / d=x:=by
       rw [hyt,add_comm,mul_comm x d,Nat.mul_add_div hd0,Nat.div_eq_of_lt (by omega),add_zero]
     have hmod_d : (y+t - 2) % d=t*i+(j - 1):=by
       have h1 : y+t - 2=(t*i+(j - 1))+x*d:=by omega
       rw [h1,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega)]
     have hdiv_t : (t*i+(j - 1)) / t=i:=by
       rw [Nat.mul_add_div (by omega),Nat.div_eq_of_lt (by omega),add_zero]
     have hmod_t : (t*i+(j - 1)) % t=j - 1:=by
       rw [Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)]
     rw [hdiv_d,hmod_d,hdiv_t,hmod_t,show 1+(j - 1)=j by omega]
 · have hmul : (t+1)*d ≤ x*d:=Nat.mul_le_mul_right d (by omega)
   rw [List.getElem?_eq_none (by rw [hlen_blk];omega),
       List.getElem?_eq_none (by rw [List.length_ofFn];omega)]
theorem _j260 {D t : ℕ} {A : ℕ → ℕ → ℕ → Bool} (hT : _j22 D t A)
   {i : ℕ} (hi : i+1 < D) :
   _q7 (t*D) (1+t*i) (_q6 t (buildW D t A) .s) =
     List.ofFn fun x : Fin (t+1) => A i t x.val:=by
 have ht:=hT.ht
 have hD:=hT.hDpos
 set d:=t*D
 have hd_def : d=t*D:=rfl
 have hd0 : 0 < d:=by nlinarith
 have hz_lt : 2+t*i+t < d:=by
   have : t*(i+2) ≤ t*D:=Nat.mul_le_mul_left t (by omega)
   nlinarith
 have hz : (1+(1+t*i)) % d=2+t*i:=by
   rw [show 1+(1+t*i)=2+t*i by omega]
   exact Nat.mod_eq_of_lt (by omega)
 have hlen_blk : (_q6 t (buildW D t A) .s).length=(t+1)*d - t:=by
   simp only [_q6,List.length_cons,_v1,← hd_def]
   have : t+1 ≤ (t+1)*d:=by nlinarith
   omega
 apply List.ext_getElem?
 intro x
 rw [_z6? hd0,hz]
 by_cases hx : x < t+1
 · have hmul : x*d ≤ t*d:=Nat.mul_le_mul_right d (by omega)
   have htd : (t+1)*d=t*d+d:=by ring
   set y:=t*i+1+x*d
   have hy_lt : y < (t+1)*d - t - 1:=by omega
   have hget_lhs : (_q6 t (buildW D t A) .s)[2+t*i+x*d]? =
       some ((buildW D t A)[y]'(by rw [_v1,← hd_def];exact hy_lt)):=by
     simp only [_q6,show 2+t*i+x*d=y+1 by omega,List.getElem?_cons_succ]
     rw [List.getElem?_eq_getElem]
   rw [hget_lhs,List.getElem?_eq_getElem (by rw [List.length_ofFn];exact hx),
       List.getElem_ofFn,Option.some.injEq,_j47 A hy_lt]
   have hyt : y+t=(t*i+t+1)+x*d:=by omega
   have hlt_d : t*i+t+1 < d:=by omega
   have hdiv_d : (y+t) / d=x:=by
     rw [hyt,add_comm,mul_comm _ d,Nat.mul_add_div hd0,Nat.div_eq_of_lt hlt_d,add_zero]
   have hmod_d : (y+t - 2) % d=t*i+(t - 1):=by
     have h1 : y+t - 2=(t*i+(t - 1))+x*d:=by omega
     rw [h1,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega)]
   have hdiv_t : (t*i+(t - 1)) / t=i:=by
     rw [Nat.mul_add_div (by omega),Nat.div_eq_of_lt (by omega),add_zero]
   have hmod_t : (t*i+(t - 1)) % t=t - 1:=by
     rw [Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)]
   rw [hdiv_d,hmod_d,hdiv_t,hmod_t,show 1+(t - 1)=t by omega]
 · have hmul : (t+1)*d ≤ x*d:=Nat.mul_le_mul_right d (by omega)
   rw [List.getElem?_eq_none (by rw [hlen_blk];omega),
       List.getElem?_eq_none (by rw [List.length_ofFn];omega)]
theorem _j259 {D t : ℕ} {A : ℕ → ℕ → ℕ → Bool} (hT : _j22 D t A) :
   _q7 (t*D) (1+t*(D - 1)) (_q6 t (buildW D t A) .s)=List.replicate t true:=by
 have ht:=hT.ht
 have hD:=hT.hDpos
 set d:=t*D
 have hd_def : d=t*D:=rfl
 have hd0 : 0 < d:=by nlinarith
 have hd_eq : t*(D - 1)+t=d:=by
   calc t*(D - 1)+t=t*(D - 1+1):=by ring
     _=t*D:=by rw [Nat.sub_add_cancel (by omega)]
 have hz : (1+(1+t*(D - 1))) % d=d - t+2:=by
   rw [show 1+(1+t*(D - 1))=d - t+2 by omega]
   exact Nat.mod_eq_of_lt (by omega)
 have hlen_blk : (_q6 t (buildW D t A) .s).length=(t+1)*d - t:=by
   simp only [_q6,List.length_cons,_v1,← hd_def]
   have : t+1 ≤ (t+1)*d:=by nlinarith
   omega
 apply List.ext_getElem?
 intro x
 rw [_z6? hd0,hz]
 by_cases hx : x < t
 · have hmul : (x+1)*d ≤ t*d:=Nat.mul_le_mul_right d hx
   have htd : (t+1)*d=t*d+d:=by ring
   have hxd : (x+1)*d=x*d+d:=by ring
   set y:=d - t+1+x*d
   have hy_lt : y < (t+1)*d - t - 1:=by omega
   have hget_lhs : (_q6 t (buildW D t A) .s)[d - t+2+x*d]? =
       some ((buildW D t A)[y]'(by rw [_v1,← hd_def];exact hy_lt)):=by
     simp only [_q6,show d - t+2+x*d=y+1 by omega,List.getElem?_cons_succ]
     rw [List.getElem?_eq_getElem]
   rw [hget_lhs,List.getElem?_eq_getElem (by rw [List.length_replicate];exact hx),
       List.getElem_replicate,Option.some.injEq,_j47 A hy_lt]
   have hyt : y+t=1+(x+1)*d:=by omega
   have hdiv_d : (y+t) / d=x+1:=by
     rw [hyt,add_comm,mul_comm _ d,Nat.mul_add_div hd0,Nat.div_eq_of_lt (by nlinarith),add_zero]
   have hmod_d : (y+t - 2) % d=d - 1:=by
     have h1 : y+t - 2=(d - 1)+x*d:=by omega
     rw [h1,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega)]
   have hd1 : d - 1=t*(D - 1)+(t - 1):=by omega
   have hdiv_t : (d - 1) / t=D - 1:=by
     rw [hd1,Nat.mul_add_div (by omega),Nat.div_eq_of_lt (by omega),add_zero]
   have hmod_t : (d - 1) % t=t - 1:=by
     rw [hd1,Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)]
   rw [hdiv_d,hmod_d,hdiv_t,hmod_t,show 1+(t - 1)=t by omega]
   exact hT.col_last_slab (D - 1) (by omega) (Or.inl rfl) (x+1) (by omega)
 · have hmul : t*d ≤ x*d:=Nat.mul_le_mul_right d (by omega)
   have htd : (t+1)*d=t*d+d:=by ring
   rw [List.getElem?_eq_none (by rw [hlen_blk];omega),
       List.getElem?_eq_none (by rw [List.length_replicate];omega)]
theorem _j261 {D t : ℕ} {A : ℕ → ℕ → ℕ → Bool} (hT : _j22 D t A) :
   _q7 (t*D) 0 (_q6 t (buildW D t A) .r)=List.replicate (t+1) true:=by
 have ht:=hT.ht
 have hD:=hT.hDpos
 set d:=t*D
 have hd_def : d=t*D:=rfl
 have hd0 : 0 < d:=by nlinarith
 have hd_eq : t*(D - 1)+t=d:=by
   calc t*(D - 1)+t=t*(D - 1+1):=by ring
     _=t*D:=by rw [Nat.sub_add_cancel (by omega)]
 have hz : (1+0) % d=1:=Nat.mod_eq_of_lt (by nlinarith)
 have hlen_blk : (_q6 t (buildW D t A) .r).length=(t+1)*d - 1:=by
   simp only [_q6,List.length_append,List.length_replicate,_v1,← hd_def]
   have : t+1 ≤ (t+1)*d:=by nlinarith
   omega
 apply List.ext_getElem?
 intro x
 rw [_z6? hd0,hz]
 by_cases hx : x < t+1
 · have hmul : x*d ≤ t*d:=Nat.mul_le_mul_right d (by omega)
   have htd : (t+1)*d=t*d+d:=by ring
   rw [List.getElem?_eq_getElem (by rw [hlen_blk];omega),
       List.getElem?_eq_getElem (by rw [List.length_replicate];exact hx)]
   simp only [List.getElem_replicate,Option.some.injEq,_q6]
   cases x with
   | zero =>
     rw [List.getElem_append_left (by simp;omega)]
     simp
   | succ x' =>
     have hge_t : t ≤ 1+(x'+1)*d:=by
       have : d ≤ (x'+1)*d:=Nat.le_mul_of_pos_left d (by omega)
       nlinarith
     rw [List.getElem_append_right (by simp;exact hge_t)]
     simp only [List.length_replicate]
     set y:=1+(x'+1)*d - t
     have hy_lt : y < (t+1)*d - t - 1:=by
       have hx' : (x'+1)*d ≤ t*d:=hmul
       omega
     rw [_j47 A hy_lt]
     have hyt : y+t=1+(x'+1)*d:=by omega
     have hdiv_d : (y+t) / d=x'+1:=by
       rw [hyt,add_comm,mul_comm _ d,Nat.mul_add_div hd0,Nat.div_eq_of_lt (by nlinarith),add_zero]
     have hmod_d : (y+t - 2) % d=d - 1:=by
       have h1 : y+t - 2=(d - 1)+x'*d:=by
         have : (x'+1)*d=x'*d+d:=by ring
         omega
       rw [h1,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega)]
     have hd1 : d - 1=t*(D - 1)+(t - 1):=by omega
     have hdiv_t : (d - 1) / t=D - 1:=by
       rw [hd1,Nat.mul_add_div (by omega),Nat.div_eq_of_lt (by omega),add_zero]
     have hmod_t : (d - 1) % t=t - 1:=by
       rw [hd1,Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)]
     rw [hdiv_d,hmod_d,hdiv_t,hmod_t,show 1+(t - 1)=t by omega]
     exact hT.col_last_slab (D - 1) (by omega) (Or.inl rfl) (x'+1) (by omega)
 · have hmul : (t+1)*d ≤ x*d:=Nat.mul_le_mul_right d (by omega)
   rw [List.getElem?_eq_none (by rw [hlen_blk];omega),
       List.getElem?_eq_none (by rw [List.length_replicate];omega)]
theorem _j222 {D t : ℕ} {A : ℕ → ℕ → ℕ → Bool} (hT : _j22 D t A)
   {i : ℕ} (hi : i < D) :
   ∀ b ∈ _q7 (t*D) (t*i) (_q6 t (buildW D t A) .s),b=true:=by
 have ht:=hT.ht
 have hD:=hT.hDpos
 set d:=t*D
 have hd_def : d=t*D:=rfl
 have hd0 : 0 < d:=by nlinarith
 have hz : (1+t*i) % d=1+t*i:=Nat.mod_eq_of_lt (by nlinarith)
 have hlen_blk : (_q6 t (buildW D t A) .s).length=(t+1)*d - t:=by
   simp only [_q6,List.length_cons,_v1,← hd_def]
   have : t+1 ≤ (t+1)*d:=by nlinarith
   omega
 intro b hb
 obtain ⟨x,hx,rfl⟩:=List.mem_iff_getElem.mp hb
 have hget:=_z6? hd0 (t*i) (_q6 t (buildW D t A) .s) x
 rw [List.getElem?_eq_getElem hx,hz] at hget
 have hlt : 1+t*i+x*d < (_q6 t (buildW D t A) .s).length:=by
   by_contra hge
   rw [List.getElem?_eq_none (by omega)] at hget;simp at hget
 set y:=t*i+x*d
 have hy_lt : y < (t+1)*d - t - 1:=by rw [hlen_blk] at hlt;omega
 have hget_rhs : (_q6 t (buildW D t A) .s)[1+t*i+x*d]? =
     some ((buildW D t A)[y]'(by rw [_v1,← hd_def];exact hy_lt)):=by
   simp only [_q6,show 1+t*i+x*d=y+1 by omega,List.getElem?_cons_succ]
   rw [List.getElem?_eq_getElem]
 rw [hget_rhs,Option.some.injEq] at hget
 rw [hget,_j47 A hy_lt]
 have hti_le : t*i+t ≤ d:=by
   calc t*i+t=t*(i+1):=by ring
     _ ≤ t*D:=Nat.mul_le_mul_left t hi
 have hmod_d : (y+t - 2) % d=t*i+(t - 2):=by
   have h1 : y+t - 2=(t*i+(t - 2))+x*d:=by omega
   rw [h1,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega)]
 have hdiv_t : (t*i+(t - 2)) / t=i:=by
   rw [Nat.mul_add_div (by omega),Nat.div_eq_of_lt (by omega),add_zero]
 have hmod_t : (t*i+(t - 2)) % t=t - 2:=by
   rw [Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)]
 have hdiv_lt : (y+t) / d < t+1:=by
   have : y+t < (t+1)*d:=by omega
   exact (Nat.div_lt_iff_lt_mul hd0).mpr this
 rw [hmod_d,hdiv_t,hmod_t,show 1+(t - 2)=t - 1 by omega]
 exact hT.col_penult i hi _ hdiv_lt
theorem _j84 {D t : ℕ} {A : ℕ → ℕ → ℕ → Bool} (hT : _j22 D t A)
   {i j : ℕ} (hi : i < D) (he : _j34 (i % 32)=true) (hjt : j < t) :
   ∀ b ∈ _q7 (t*D) (t*i+j) (_q6 t (buildW D t A) .r),b=true:=by
 have ht:=hT.ht
 have hD:=hT.hDpos
 have hlive : isLive i=true:=by simp [isLive,he]
 have hi_lt : i+1 < D:=(_j55 hT.hD32 hi hlive).1
 cases j with
 | zero =>
   have hi_pos : 0 < i:=by
     by_contra h0
     have hi0 : i=0:=by omega
     rw [hi0] at he;simp [_j34] at he
   have hi_H : isH ((i - 1) % 32)=true:=by
     have hm : i % 32=5 ∨ i % 32=9 ∨ i % 32=13 ∨ i % 32=21:=by
       simp only [_j34,Bool.or_eq_true,beq_iff_eq] at he;tauto
     have hsub : (i - 1) % 32=i % 32 - 1:=by
       have hdm:=Nat.div_add_mod i 32
       have hm1 : 1 ≤ i % 32:=by rcases hm with h | h | h | h <;> omega
       have : i - 1=32*(i / 32)+(i % 32 - 1):=by omega
       rw [this,Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)]
     rw [hsub]
     rcases hm with h | h | h | h <;> simp [isH,h]
   set d:=t*D
   have hd_def : d=t*D:=rfl
   have hd0 : 0 < d:=by nlinarith
   have hz : (1+(t*i+0)) % d=1+t*i:=by
     rw [add_zero];exact Nat.mod_eq_of_lt (by nlinarith)
   have hlen_blk : (_q6 t (buildW D t A) .r).length=(t+1)*d - 1:=by
     simp only [_q6,List.length_append,List.length_replicate,_v1,← hd_def]
     have : t+1 ≤ (t+1)*d:=by nlinarith
     omega
   intro b hb
   obtain ⟨x,hx,rfl⟩:=List.mem_iff_getElem.mp hb
   have hget:=_z6? hd0 (t*i+0) (_q6 t (buildW D t A) .r) x
   rw [List.getElem?_eq_getElem hx,hz] at hget
   have hlt : 1+t*i+x*d < (_q6 t (buildW D t A) .r).length:=by
     by_contra hge
     rw [List.getElem?_eq_none (by omega)] at hget;simp at hget
   rw [List.getElem?_eq_getElem hlt,Option.some.injEq] at hget
   rw [hget]
   simp only [_q6]
   have hge_t : t ≤ 1+t*i+x*d:=by
     have : t ≤ t*i:=Nat.le_mul_of_pos_right t hi_pos;omega
   rw [List.getElem_append_right (by simp;omega)]
   simp only [List.length_replicate]
   set y:=1+t*i+x*d - t
   have hy_lt : y < (t+1)*d - t - 1:=by rw [hlen_blk] at hlt;omega
   rw [_j47 A hy_lt]
   have hti : t*i=t*(i - 1)+t:=by
     calc t*i=t*(i - 1+1):=by rw [Nat.sub_add_cancel hi_pos]
       _=t*(i - 1)+t:=by ring
   have hti_lt : t*(i - 1)+t ≤ d:=by
     rw [← hti];exact Nat.mul_le_mul_left t (by omega)
   have hmod_d : (y+t - 2) % d=t*(i - 1)+(t - 1):=by
     have h1 : y+t - 2=(t*(i - 1)+(t - 1))+x*d:=by omega
     rw [h1,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega)]
   have hdiv_t : (t*(i - 1)+(t - 1)) / t=i - 1:=by
     rw [Nat.mul_add_div (by omega),Nat.div_eq_of_lt (by omega),add_zero]
   have hmod_t : (t*(i - 1)+(t - 1)) % t=t - 1:=by
     rw [Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)]
   have hdiv_lt : (y+t) / d < t+1:=by
     have : y+t < (t+1)*d:=by omega
     exact (Nat.div_lt_iff_lt_mul hd0).mpr this
   rw [hmod_d,hdiv_t,hmod_t,show 1+(t - 1)=t by omega]
   exact hT.col_last_slab (i - 1) (by omega) (Or.inr hi_H) _ hdiv_lt
 | succ j' =>
   rw [_j190 hT hi_lt (by omega) (by omega)]
   intro b hb
   obtain ⟨x,hx,rfl⟩:=List.mem_iff_getElem.mp hb
   simp only [List.getElem_ofFn]
   have hx_lt : x < t+1:=by rw [List.length_ofFn] at hx;exact hx
   by_cases hpen : j'+1=t - 1
   · rw [hpen];exact hT.col_penult i hi x hx_lt
   · exact hT.col_eplus i hi he (j'+1) (by omega) (by omega) x hx_lt
theorem _j107 {D t : ℕ} {A : ℕ → ℕ → ℕ → Bool} (hT : _j22 D t A)
   {i : ℕ} (hi : i < D) (hnl : isLive i=false) :
   _q7 (t*D) (1+t*i) (_q6 t (buildW D t A) .r)=List.replicate (t+1) false:=by
 have ht:=hT.ht
 have hD:=hT.hDpos
 have hi_pos : 0 < i:=by
   by_contra h0;have : i=0:=by omega
   subst this;simp [isLive] at hnl
 set d:=t*D
 have hd_def : d=t*D:=rfl
 have hd0 : 0 < d:=by nlinarith
 have hti_le : t*i+t ≤ d:=by
   calc t*i+t=t*(i+1):=by ring
     _ ≤ t*D:=Nat.mul_le_mul_left t hi
 have hz_lt : 2+t*i < d:=by omega
 have hz : (1+(1+t*i)) % d=2+t*i:=by
   rw [show 1+(1+t*i)=2+t*i by omega]
   exact Nat.mod_eq_of_lt hz_lt
 have hlen_blk : (_q6 t (buildW D t A) .r).length=(t+1)*d - 1:=by
   simp only [_q6,List.length_append,List.length_replicate,_v1,← hd_def]
   have : t+1 ≤ (t+1)*d:=by nlinarith
   omega
 apply List.ext_getElem?
 intro x
 rw [_z6? hd0,hz]
 by_cases hx : x < t+1
 · have hmul : x*d ≤ t*d:=Nat.mul_le_mul_right d (by omega)
   have htd : (t+1)*d=t*d+d:=by ring
   have hlt_blk : 2+t*i+x*d < (t+1)*d - 1:=by omega
   rw [List.getElem?_eq_getElem (by rw [hlen_blk];exact hlt_blk),
       List.getElem?_eq_getElem (by rw [List.length_replicate];exact hx)]
   simp only [List.getElem_replicate,Option.some.injEq,_q6]
   have hge_t : t ≤ 2+t*i+x*d:=by
     have : t ≤ t*i:=Nat.le_mul_of_pos_right t hi_pos;omega
   rw [List.getElem_append_right (by simp;omega)]
   simp only [List.length_replicate]
   set y:=2+t*i+x*d - t
   have hy_lt : y < (t+1)*d - t - 1:=by omega
   rw [_j47 A hy_lt]
   have hyt : y+t=(2+t*i)+x*d:=by omega
   have hdiv_d : (y+t) / d=x:=by
     rw [hyt,add_comm,mul_comm _ d,Nat.mul_add_div hd0,Nat.div_eq_of_lt hz_lt,add_zero]
   have hmod_d : (y+t - 2) % d=t*i:=by
     have h1 : y+t - 2=t*i+x*d:=by omega
     rw [h1,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega)]
   have hdiv_t : (t*i) / t=i:=Nat.mul_div_cancel_left i (by omega)
   have hmod_t : (t*i) % t=0:=Nat.mul_mod_right t i
   rw [hdiv_d,hmod_d,hdiv_t,hmod_t]
   exact hT.col_nonlive i hi hnl 1 (by omega) (by omega) x hx
 · have hmul : (t+1)*d ≤ x*d:=Nat.mul_le_mul_right d (by omega)
   rw [List.getElem?_eq_none (by rw [hlen_blk];omega),
       List.getElem?_eq_none (by rw [List.length_replicate];omega)]
theorem _j49 {D t : ℕ} {A : ℕ → ℕ → ℕ → Bool} (hT : _j22 D t A)
   {i j : ℕ} (hi : i < D) (hlive : isLive i=true) (hj1 : 1 ≤ j) (hj3 : j ≤ t - 3) :
   _q7 (t*D) (1+t*i+j) (_q6 t (buildW D t A) .s)=List.replicate (t+1) false:=by
 have ht:=hT.ht
 have hD:=hT.hDpos
 obtain ⟨hi_lt,hnext_nl⟩:=_j55 hT.hD32 hi hlive
 set d:=t*D
 have hd_def : d=t*D:=rfl
 have hd0 : 0 < d:=by nlinarith
 have hti2 : t*(i+2) ≤ d:=Nat.mul_le_mul_left t (by omega)
 have hti2' : t*(i+2)=t*i+t+t:=by ring
 have hz_lt : 2+t*i+j+t < d:=by omega
 have hz : (1+(1+t*i+j)) % d=2+t*i+j:=by
   rw [show 1+(1+t*i+j)=2+t*i+j by omega]
   exact Nat.mod_eq_of_lt (by omega)
 have hlen_blk : (_q6 t (buildW D t A) .s).length=(t+1)*d - t:=by
   simp only [_q6,List.length_cons,_v1,← hd_def]
   have : t+1 ≤ (t+1)*d:=by nlinarith
   omega
 apply List.ext_getElem?
 intro x
 rw [_z6? hd0,hz]
 by_cases hx : x < t+1
 · have hmul : x*d ≤ t*d:=Nat.mul_le_mul_right d (by omega)
   have htd : (t+1)*d=t*d+d:=by ring
   set y:=t*i+j+1+x*d
   have hy_lt : y < (t+1)*d - t - 1:=by omega
   have hget_lhs : (_q6 t (buildW D t A) .s)[2+t*i+j+x*d]? =
       some ((buildW D t A)[y]'(by rw [_v1,← hd_def];exact hy_lt)):=by
     simp only [_q6,show 2+t*i+j+x*d=y+1 by omega,List.getElem?_cons_succ]
     rw [List.getElem?_eq_getElem]
   rw [hget_lhs,List.getElem?_eq_getElem (by rw [List.length_replicate];exact hx),
       List.getElem_replicate,Option.some.injEq,_j47 A hy_lt]
   have hyt : y+t=(t*(i+1)+j+1)+x*d:=by ring
   have hlt_d : t*(i+1)+j+1 < d:=by nlinarith
   have hdiv_d : (y+t) / d=x:=by
     rw [hyt,add_comm,mul_comm _ d,Nat.mul_add_div hd0,Nat.div_eq_of_lt hlt_d,add_zero]
   have hmod_d : (y+t - 2) % d=t*(i+1)+(j - 1):=by
     have h1 : y+t - 2=(t*(i+1)+(j - 1))+x*d:=by omega
     rw [h1,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega)]
   have hdiv_t : (t*(i+1)+(j - 1)) / t=i+1:=by
     rw [Nat.mul_add_div (by omega),Nat.div_eq_of_lt (by omega),add_zero]
   have hmod_t : (t*(i+1)+(j - 1)) % t=j - 1:=by
     rw [Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)]
   rw [hdiv_d,hmod_d,hdiv_t,hmod_t,show 1+(j - 1)=j by omega]
   exact hT.col_nonlive (i+1) hi_lt hnext_nl j hj1 (by omega) x hx
 · have hmul : (t+1)*d ≤ x*d:=Nat.mul_le_mul_right d (by omega)
   rw [List.getElem?_eq_none (by rw [hlen_blk];omega),
       List.getElem?_eq_none (by rw [List.length_replicate];omega)]
theorem _j160 {d t : ℕ} {W : List Bool} {v w : List Move}
   (hd : 0 < d) (hv : _j14 d t W (v++w))
   (hunread : K_dist t v < (_j4 d (T_out t W v)).length) :
   w ≠ []:=by
 intro hw0
 subst hw0
 simp only [List.append_nil] at hv
 rw [_j18] at hunread
 have hlt:=(_j13 hd).mp hunread
 have hlen:=hv.2.1
 rw [mul_comm] at hlen
 omega
theorem _z0' {d t : ℕ} {W : List Bool} {v p q : List Move}
   (hW : W.length=(t+1)*d - t - 1) (hd : 2 ≤ d) (ht : 2 ≤ t)
   (hv : _j14 d t W (v++(p++q))) (hvne : v ≠ [])
   (hpne : p ≠ [])
   (hlead : d*K_dist t (v++p.dropLast) ≤ (T_out t W (v++p.dropLast)).length)
   (hholes : _q7 d (rCount (v++p.dropLast)+t*sCount (v++p.dropLast))
       (_q6 t W (p.getLast hpne))=List.replicate (t+1) false) :
   False:=by
 have hd0 : 0 < d:=by omega
 set p0:=p.dropLast
 set m:=p.getLast hpne
 have hp_eq : p=p0++[m]:=(List.dropLast_append_getLast hpne).symm
 have hvp_eq : v++p=(v++p0)++[m]:=by rw [hp_eq,List.append_assoc]
 set k:=(_j4 d (T_out t W (v++p0))).length
 have hlen_ne1 : (T_out t W (v++p0)).length ≠ 1:=by
   cases hv' : v with
   | nil => exact absurd hv' hvne
   | cons m0 vs =>
     simp only [List.cons_append,T_out,List.map_cons,List.flatten_cons,List.length_append]
     have hmul : t+3 ≤ (t+1)*d:=by nlinarith
     cases m0 <;> simp [_q6,hW] <;> omega
 have hs_app : _j4 d (T_out t W (v++p)) =
     _j4 d (T_out t W (v++p0))++List.replicate (t+1) false:=by
   rw [hvp_eq,_v7]
   have hmod:=_j172 hW hd ht (v++p0)
   rw [_j201 hd _ _ _ hlen_ne1 hmod]
   simpa [T_out] using congrArg (_j4 d (T_out t W (v++p0)) ++ ·) hholes
 have hpk : K_dist t (v++p0) ≤ k:=by
   have hKpos : 1 ≤ K_dist t (v++p0):=by
     cases hv' : v with
     | nil => exact absurd hv' hvne
     | cons m0 vs =>
       simp only [List.cons_append,K_dist,List.map_cons,List.sum_cons]
       cases m0 <;> simp [_k1] <;> omega
   have hlt : 1+(K_dist t (v++p0) - 1)*d < (T_out t W (v++p0)).length:=by
     have : (K_dist t (v++p0) - 1)*d+d=K_dist t (v++p0)*d:=by
       calc (K_dist t (v++p0) - 1)*d+d=(K_dist t (v++p0) - 1+1)*d:=by ring
         _=K_dist t (v++p0)*d:=by rw [Nat.sub_add_cancel hKpos]
     nlinarith
   have hns:=(_j13 hd0).mpr hlt
   have hk_eq : k=_j65 d (T_out t W (v++p0)).length:=_j18 d _
   omega
 have hkv : k+(t+1) ≤ K_dist t (v++(p++q)):=by
   have hlen_vp : (_j4 d (T_out t W (v++p))).length=k+(t+1):=by
     rw [hs_app,List.length_append,List.length_replicate]
   have hT_le : (T_out t W (v++p)).length ≤ (T_out t W (v++(p++q))).length:=by
     have hassoc : v++(p++q)=(v++p)++q:=(List.append_assoc v p q).symm
     conv_rhs => rw [hassoc,_v7,List.length_append]
     omega
   have hns_le : _j65 d (T_out t W (v++p)).length ≤
       _j65 d (T_out t W (v++(p++q))).length:=by
     unfold _j65
     have hdne : d ≠ 0:=by omega
     simp only [hdne,false_or]
     split_ifs with h1 h2
     · exact le_rfl
     · exact Nat.zero_le _
     · omega
     · exact Nat.add_le_add_right (Nat.div_le_div_right (by omega)) 1
   have hfull_ns : _j65 d (T_out t W (v++(p++q))).length=K_dist t (v++(p++q)):=by
     rw [hv.2.1]
     have hKpos : 1 ≤ K_dist t (v++(p++q)):=by
       cases hv' : v with
       | nil => exact absurd hv' hvne
       | cons m0 vs =>
         simp only [List.cons_append,K_dist,List.map_cons,List.sum_cons]
         cases m0 <;> simp [_k1] <;> omega
     unfold _j65
     have hdne : d ≠ 0:=by omega
     have h2 : ¬ d*K_dist t (v++(p++q)) ≤ 1:=by nlinarith
     simp only [hdne,h2,or_self,↓reduceIte]
     have hsub : d*K_dist t (v++(p++q)) - 2=d*(K_dist t (v++(p++q)) - 1)+(d - 2):=by
       have : d*(K_dist t (v++(p++q)) - 1)+d=d*K_dist t (v++(p++q)):=by
         calc d*(K_dist t (v++(p++q)) - 1)+d=d*(K_dist t (v++(p++q)) - 1+1):=by ring
           _=d*K_dist t (v++(p++q)):=by rw [Nat.sub_add_cancel hKpos]
       omega
     rw [hsub,Nat.mul_add_div hd0,Nat.div_eq_of_lt (by omega),add_zero,Nat.sub_add_cancel hKpos]
   rw [_j18] at hlen_vp
   omega
 have hholes_full : ∀ j < t+1,(T_out t W (v++(p++q)))[1+(k+j)*d]?=some false:=by
   intro j hj
   have hs_get : (_j4 d (T_out t W (v++p)))[k+j]?=some false:=by
     rw [hs_app,List.getElem?_append_right (Nat.le_add_right k j)]
     rw [Nat.add_sub_cancel_left,List.getElem?_replicate]
     simp [hj]
   rw [_z4? hd0] at hs_get
   have hlt_vp : 1+(k+j)*d < (T_out t W (v++p)).length:=by
     by_contra hge
     rw [List.getElem?_eq_none (by omega)] at hs_get;simp at hs_get
   rw [← List.append_assoc,_v7,List.getElem?_append_left hlt_vp]
   exact hs_get
 exact _j187 hv (p:=v++p0) (q:=m :: q)
   (by rw [hp_eq];simp [List.append_assoc]) (by simp [hvne]) hpk hkv hholes_full
theorem _z5 (n : ℕ) : sCount (List.replicate n Move.r)=0:=by
 induction n with
 | zero => rfl
 | succ k ih => simpa [sCount,List.replicate_succ] using ih
theorem _v6 (t n : ℕ) : K_dist t (List.replicate n Move.r)=n:=by
 induction n with
 | zero => rfl
 | succ k ih => simp [K_dist,List.replicate_succ,_k1] at ih ⊢;omega
theorem lead_add_r {d t : ℕ} {W : List Bool}
   (hW : W.length=(t+1)*d - t - 1) (hd : 2 ≤ d) (ht : 2 ≤ t)
   (v : List Move) (j : ℕ)
   (hlead : d*K_dist t v ≤ (T_out t W v).length) :
   d*K_dist t (v++List.replicate j .r) ≤ (T_out t W (v++List.replicate j .r)).length:=by
 have hstep : d < (t+1)*d - 1:=by
   have h1 : (t+1)*d=d+t*d:=by ring
   have h2 : 4 ≤ t*d:=by nlinarith
   omega
 induction j with
 | zero => simpa using hlead
 | succ j ih =>
   have hrep : List.replicate (j+1) Move.r=List.replicate j Move.r++[.r]:=List.replicate_succ'
   rw [hrep,← List.append_assoc,_v7,_k5,List.length_append]
   have h1 : t+1 ≤ (t+1)*d:=by nlinarith
   have hTr : (T_out t W [.r]).length=(t+1)*d - 1:=by
     simp [T_out,_q6,hW];omega
   have hKr : K_dist t [.r]=1:=by simp [K_dist,_k1]
   rw [hTr,hKr,show d*(K_dist t (v++List.replicate j Move.r)+1) =
       d*K_dist t (v++List.replicate j Move.r)+d by ring]
   omega
theorem _j97 {d t : ℕ} {W : List Bool}
   (hW : W.length=(t+1)*d - t - 1) (hd : 2 ≤ d) (ht : 2 ≤ t)
   (v : List Move) (j : ℕ)
   (hlead : d*K_dist t v < (T_out t W v).length) :
   d*K_dist t (v++List.replicate j .r) < (T_out t W (v++List.replicate j .r)).length:=by
 have hstep : d < (t+1)*d - 1:=by
   have h1 : (t+1)*d=d+t*d:=by ring
   have h2 : 4 ≤ t*d:=by nlinarith
   omega
 induction j with
 | zero => simpa using hlead
 | succ j ih =>
   have hrep : List.replicate (j+1) Move.r=List.replicate j Move.r++[.r]:=List.replicate_succ'
   rw [hrep,← List.append_assoc,_v7,_k5,List.length_append]
   have h1 : t+1 ≤ (t+1)*d:=by nlinarith
   have hTr : (T_out t W [.r]).length=(t+1)*d - 1:=by
     simp [T_out,_q6,hW];omega
   have hKr : K_dist t [.r]=1:=by simp [K_dist,_k1]
   rw [hTr,hKr,show d*(K_dist t (v++List.replicate j Move.r)+1) =
       d*K_dist t (v++List.replicate j Move.r)+d by ring]
   omega
theorem _j132 {d t : ℕ} {W : List Bool} {v : List Move} (hd : 2 ≤ d)
   (hunread : K_dist t v < (_j4 d (T_out t W v)).length) :
   d*K_dist t v < (T_out t W v).length:=by
 rw [_j18] at hunread
 have hlt:=(_j13 (by omega : 0 < d)).mp hunread
 nlinarith
theorem _j274 {D t : ℕ} {A : ℕ → ℕ → ℕ → Bool} (hT : _j22 D t A)
   {v w : List Move} (hv : _j14 (t*D) t (buildW D t A) (v++w)) (hvne : v ≠ [])
   {i : ℕ} (hi : i < D) (hS : isS (i % 32)=true)
   (hphase : (rCount v+t*sCount v) % (t*D)=(1+t*i) % (t*D))
   (hunread : K_dist t v < (_j4 (t*D) (T_out t (buildW D t A) v)).length)
   (hR0 : (_j4 (t*D) (T_out t (buildW D t A) v))[K_dist t v+t]?=some false)
   (hR1 : (_j4 (t*D) (T_out t (buildW D t A) v))[K_dist t v+t+(t - 2)]?=some false)
   (hR2 : (_j4 (t*D) (T_out t (buildW D t A) v))[K_dist t v+t+(t - 1)]?=some false) :
   ∃ w',w=List.replicate t .r++w':=by
 have ht:=hT.ht
 have hD:=hT.hDpos
 set d:=t*D
 set W:=buildW D t A
 have hd_def : d=t*D:=rfl
 have hd : 2 ≤ d:=by nlinarith
 have hd0 : 0 < d:=by omega
 have hW : W.length=(t+1)*d - t - 1:=_v1 D t A
 have hlive : isLive i=true:=by simp [isLive,hS]
 have hlead0 : d*K_dist t v < (T_out t W v).length:=_j132 hd hunread
 suffices ∀ j ≤ t,∃ w',w=List.replicate j .r++w' from this t le_rfl
 intro j
 induction j with
 | zero => intro _;exact ⟨w,rfl⟩
 | succ j ih =>
   intro hjt
   obtain ⟨w',hw'⟩:=ih (by omega)
   have hlead_j : d*K_dist t (v++List.replicate j .r) <
       (T_out t W (v++List.replicate j .r)).length :=
     _j97 hW hd (by omega) v j hlead0
   cases w' with
   | nil =>
     rw [hw',List.append_nil] at hv
     have hlen:=hv.2.1
     omega
   | cons m w'' =>
     cases m with
     | r =>
       refine ⟨w'',?_⟩
       rw [hw',List.replicate_succ',List.append_assoc];rfl
     | s =>
       exfalso
       by_cases hj_mid : 1 ≤ j ∧ j ≤ t - 3
       ·
         have hphase_j : (rCount (v++List.replicate j .r)+t*sCount (v++List.replicate j .r)) % d =
             (1+t*i+j) % d:=by
           rw [_z2,_z1]
           have hrc : rCount (List.replicate j Move.r)=j:=by simp [rCount]
           have hsc : sCount (List.replicate j Move.r)=0:=_z5 j
           rw [hrc,hsc,add_zero,show rCount v+j+t*sCount v=(rCount v+t*sCount v)+j by omega]
           rw [Nat.add_mod,hphase,← Nat.add_mod]
         have hrow_eq : _q7 d (rCount (v++List.replicate j Move.r)+t*sCount (v++List.replicate j Move.r))
               (_q6 t W .s)=List.replicate (t+1) false:=by
           have hmod_pr : ∀ u₁ u₂,u₁ % d=u₂ % d → _q7 d u₁ (_q6 t W .s)=_q7 d u₂ (_q6 t W .s):=by
             intro u₁ u₂ hu
             have hz : (1+u₁) % d=(1+u₂) % d:=by rw [Nat.add_mod,hu,← Nat.add_mod]
             simp [_q7,hz]
           rw [hmod_pr _ _ hphase_j]
           exact _j49 hT hi hlive hj_mid.1 hj_mid.2
         have hv' : _j14 d t W (v++((List.replicate j Move.r++[Move.s])++w'')):=by
           simpa [hw',List.append_assoc] using hv
         have hdrop : (List.replicate j Move.r++[Move.s]).dropLast=List.replicate j Move.r:=by
           simp [List.dropLast_append_of_ne_nil]
         have hlast : (List.replicate j Move.r++[Move.s]).getLast (by simp)=Move.s:=by
           simp
         exact _z0' hW hd (by omega) hv' hvne (by simp)
           (by rw [hdrop];omega) (by rw [hdrop,hlast];exact hrow_eq)
       ·
         have hland:=hv.2.2 (v++List.replicate j .r++[.s]) w''
           (by rw [hw'];simp [List.append_assoc]) (by simp)
         have hK_eq : K_dist t (v++List.replicate j .r++[.s]) - 1=K_dist t v+t+j:=by
           rw [_k5,_k5,_v6]
           simp [K_dist,_k1];omega
         rw [hK_eq] at hland
         have hhole_v : (_j4 d (T_out t W v))[K_dist t v+t+j]?=some false:=by
           have hj_cases : j=0 ∨ j=t - 2 ∨ j=t - 1:=by omega
           rcases hj_cases with rfl | rfl | rfl
           · simpa using hR0
           · exact hR1
           · exact hR2
         rw [_z4? hd0] at hhole_v
         have hlt_v : 1+(K_dist t v+t+j)*d < (T_out t W v).length:=by
           by_contra hge
           rw [List.getElem?_eq_none (by omega)] at hhole_v;simp at hhole_v
         rw [_v7,List.getElem?_append_left hlt_v] at hland
         rw [hland] at hhole_v;simp at hhole_v
theorem _j273 {D t : ℕ} {A : ℕ → ℕ → ℕ → Bool} (hT : _j22 D t A)
   {v w : List Move} (hv : _j14 (t*D) t (buildW D t A) (v++w)) (hvne : v ≠ [])
   {i : ℕ} (hi : i < D)
   (hphase : (rCount v+t*sCount v) % (t*D)=(1+t*i) % (t*D))
   (hunread : K_dist t v < (_j4 (t*D) (T_out t (buildW D t A) v)).length)
   (hcond : isLive i=false ∨
     ∃ e ≤ t - 3,(_j4 (t*D) (T_out t (buildW D t A) v))[K_dist t v+e]?=some false) :
   ∃ w',w=.s :: w':=by
 have ht:=hT.ht
 have hD:=hT.hDpos
 set d:=t*D
 set W:=buildW D t A
 have hd_def : d=t*D:=rfl
 have hd : 2 ≤ d:=by nlinarith
 have hd0 : 0 < d:=by omega
 have hW : W.length=(t+1)*d - t - 1:=_v1 D t A
 have hlead0 : d*K_dist t v < (T_out t W v).length:=_j132 hd hunread
 have hwne : w ≠ []:=_j160 hd0 hv hunread
 cases w with
 | nil => exact absurd rfl hwne
 | cons m w' =>
   cases m with
   | s => exact ⟨w',rfl⟩
   | r =>
     exfalso
     rcases hcond with hnl | ⟨e,he3,hhole_e⟩
     ·
       have hrow_eq : _q7 d (rCount v+t*sCount v) (_q6 t W .r) =
           List.replicate (t+1) false:=by
         have hz : (1+(rCount v+t*sCount v)) % d=(1+(1+t*i)) % d:=by
           rw [Nat.add_mod,hphase,← Nat.add_mod]
         have hpr : _q7 d (rCount v+t*sCount v) (_q6 t W .r) =
             _q7 d (1+t*i) (_q6 t W .r):=by simp [_q7,hz]
         rw [hpr]
         exact _j107 hT hi hnl
       have hv' : _j14 d t W (v++([.r]++w')):=by simpa using hv
       exact _z0' hW hd (by omega) hv' hvne (by simp)
         (by simp;omega) (by simpa using hrow_eq)
     ·
       by_cases hnl : isLive i=false
       ·
         have hrow_eq : _q7 d (rCount v+t*sCount v) (_q6 t W .r) =
             List.replicate (t+1) false:=by
           have hz : (1+(rCount v+t*sCount v)) % d=(1+(1+t*i)) % d:=by
             rw [Nat.add_mod,hphase,← Nat.add_mod]
           have hpr : _q7 d (rCount v+t*sCount v) (_q6 t W .r) =
               _q7 d (1+t*i) (_q6 t W .r):=by simp [_q7,hz]
           rw [hpr]
           exact _j107 hT hi hnl
         have hv' : _j14 d t W (v++([.r]++w')):=by simpa using hv
         exact _z0' hW hd (by omega) hv' hvne (by simp)
           (by simp;omega) (by simpa using hrow_eq)
       · have hlive : isLive i=true:=by cases h : isLive i <;> simp_all
         have hpref : ∀ j ≤ e+1,∃ u,Move.r :: w'=List.replicate j .r++u:=by
           intro j
           induction j with
           | zero => intro _;exact ⟨.r :: w',rfl⟩
           | succ j ih =>
             intro hj
             cases j with
             | zero => exact ⟨w',rfl⟩
             | succ j' =>
               obtain ⟨u,hu⟩:=ih (by omega)
               have hlead_j : d*K_dist t (v++List.replicate (j'+1) .r) <
                   (T_out t W (v++List.replicate (j'+1) .r)).length :=
                 _j97 hW hd (by omega) v (j'+1) hlead0
               cases u with
               | nil =>
                 rw [hu,List.append_nil] at hv
                 have hlen:=hv.2.1;omega
               | cons mu u' =>
                 cases mu with
                 | r =>
                   refine ⟨u',?_⟩
                   rw [hu,List.replicate_succ' (n:=j'+1),List.append_assoc];rfl
                 | s =>
                   exfalso
                   have hphase_j : (rCount (v++List.replicate (j'+1) Move.r) +
                       t*sCount (v++List.replicate (j'+1) Move.r)) % d =
                       (1+t*i+(j'+1)) % d:=by
                     rw [_z2,_z1]
                     have hrc : rCount (List.replicate (j'+1) Move.r)=j'+1:=by simp [rCount]
                     have hsc : sCount (List.replicate (j'+1) Move.r)=0:=_z5 (j'+1)
                     rw [hrc,hsc,add_zero,show rCount v+(j'+1)+t*sCount v =
                         (rCount v+t*sCount v)+(j'+1) by omega]
                     rw [Nat.add_mod,hphase,← Nat.add_mod]
                   have hrow_eq : _q7 d
                         (rCount (v++List.replicate (j'+1) Move.r)+t*sCount (v++List.replicate (j'+1) Move.r))
                         (_q6 t W .s)=List.replicate (t+1) false:=by
                     have hz : (1+(rCount (v++List.replicate (j'+1) Move.r) +
                         t*sCount (v++List.replicate (j'+1) Move.r))) % d =
                         (1+(1+t*i+(j'+1))) % d:=by
                       rw [Nat.add_mod,hphase_j,← Nat.add_mod]
                     have hpr : _q7 d (rCount (v++List.replicate (j'+1) Move.r) +
                         t*sCount (v++List.replicate (j'+1) Move.r)) (_q6 t W .s) =
                         _q7 d (1+t*i+(j'+1)) (_q6 t W .s):=by simp [_q7,hz]
                     rw [hpr]
                     exact _j49 hT hi hlive (by omega) (by omega)
                   have hv' : _j14 d t W (v++((List.replicate (j'+1) Move.r++[Move.s])++u')):=by
                     simpa [hu,List.append_assoc] using hv
                   have hdrop : (List.replicate (j'+1) Move.r++[Move.s]).dropLast =
                       List.replicate (j'+1) Move.r:=by simp [List.dropLast_append_of_ne_nil]
                   have hlast : (List.replicate (j'+1) Move.r++[Move.s]).getLast (by simp)=Move.s:=by simp
                   exact _z0' hW hd (by omega) hv' hvne (by simp)
                     (by rw [hdrop];omega) (by rw [hdrop,hlast];exact hrow_eq)
         obtain ⟨u,hu⟩:=hpref (e+1) le_rfl
         have hland:=hv.2.2 (v++List.replicate (e+1) .r) u
           (by rw [hu,List.append_assoc]) (by simp [hvne])
         have hK_eq : K_dist t (v++List.replicate (e+1) .r) - 1=K_dist t v+e:=by
           rw [_k5,_v6];omega
         rw [hK_eq] at hland
         rw [_z4? hd0] at hhole_e
         have hlt_v : 1+(K_dist t v+e)*d < (T_out t W v).length:=by
           by_contra hge
           rw [List.getElem?_eq_none (by omega)] at hhole_e;simp at hhole_e
         rw [_v7,List.getElem?_append_left hlt_v] at hland
         rw [hland] at hhole_e;simp at hhole_e
theorem _j63 (t : ℕ) : (slab t).length=t+1:=by simp [slab]
theorem _j16 (t : ℕ) : (mesh t).length=t+1:=by simp [mesh]
inductive Cmd : Type
 | X
 | Y
 deriving DecidableEq
def _j52 (t : ℕ) : Cmd → ℕ
 | .X => t
 | .Y => t+1
def _q8 (t : ℕ) (cs : List Cmd) : ℕ :=
 (cs.map (_j52 t)).sum
theorem _j234 (t : ℕ) (u v : List Cmd) :
   _q8 t (u++v)=_q8 t u+_q8 t v:=by
 simp [_q8]
theorem _j195 (t : ℕ) (cs : List Cmd) :
   _q8 t cs+cs.count .X=cs.length*(t+1):=by
 induction cs with
 | nil => simp [_q8]
 | cons c cs ih =>
   cases c <;> simp [_q8,_j52,List.count_cons] at ih ⊢ <;> linarith
def _j88 (t k : ℕ) : Cmd → List Bool → Prop
 | .X,bs => bs.length=t ∧ isS (k % 32)=true ∧ ∀ b ∈ bs,b=true
 | .Y,bs => bs.length=t+1 ∧ bs[t]?=some true
def _j100 (t : ℕ) (bs : List Bool) : Prop :=
 bs.length=t+1 ∧ bs[t]?=some true ∧
 bs[0]?=some false ∧ bs[t - 2]?=some false ∧ bs[t - 1]?=some false
def _j82 (D t k : ℕ) : Cmd → List Bool → Prop
 | .X,bs => _j88 t k .X bs
 | .Y,bs => _j88 t k .Y bs ∧
     (isLive (k % D)=false ∨ ∃ e ≤ t - 3,bs[e]?=some false)
inductive WeakSeg (t : ℕ) : ℕ → List Cmd → List Bool → Prop
 | nil (k : ℕ) : WeakSeg t k [] []
 | cons {k : ℕ} {c : Cmd} {cs : List Cmd} {b1 b2 : List Bool} :
     _j88 t k c b1 →
     WeakSeg t (k+1) cs b2 →
     WeakSeg t k (c :: cs) (b1++b2)
theorem WeakSeg.append {t k : ℕ} {cs1 cs2 : List Cmd} {b1 b2 : List Bool}
   (h1 : WeakSeg t k cs1 b1) (h2 : WeakSeg t (k+cs1.length) cs2 b2) :
   WeakSeg t k (cs1++cs2) (b1++b2):=by
 induction h1 with
 | nil => simpa using h2
 | @cons k' c cs bs1 bs2 hb _ ih =>
   rw [List.cons_append,List.append_assoc]
   refine WeakSeg.cons hb (ih ?_)
   simpa [Nat.add_assoc,Nat.add_comm 1 cs.length] using h2
theorem WeakSeg.length_eq {t k : ℕ} {cs : List Cmd} {bs : List Bool}
   (h : WeakSeg t k cs bs) : bs.length=_q8 t cs:=by
 induction h with
 | nil => rfl
 | @cons k' c cs b1 b2 hb _ ih =>
   simp only [List.length_append,_q8,List.map_cons,List.sum_cons,ih]
   cases c <;> simp [_j52,hb.1]
inductive StrictSeg (D t : ℕ) : ℕ → Bool → Bool → List Cmd → List Bool → Prop
 | nil (k : ℕ) (p : Bool) : StrictSeg D t k p p [] []
 | cons_X {k : ℕ} {outP : Bool} {cs : List Cmd} {b1 b2 : List Bool} :
     _j88 t k .X b1 →
     StrictSeg D t (k+1) true outP cs b2 →
     StrictSeg D t k false outP (.X :: cs) (b1++b2)
 | cons_Y {k : ℕ} {inP outP : Bool} {cs : List Cmd} {b1 b2 : List Bool} :
     _j82 D t k .Y b1 →
     (inP=true → _j100 t b1) →
     StrictSeg D t (k+1) false outP cs b2 →
     StrictSeg D t k inP outP (.Y :: cs) (b1++b2)
theorem StrictSeg.toWeak {D t k : ℕ} {inP outP : Bool} {cs : List Cmd} {bs : List Bool}
   (h : StrictSeg D t k inP outP cs bs) : WeakSeg t k cs bs:=by
 induction h with
 | nil => exact WeakSeg.nil _
 | cons_X hb _ ih => exact WeakSeg.cons hb ih
 | cons_Y hb _ _ ih => exact WeakSeg.cons hb.1 ih
theorem StrictSeg.append {D t k : ℕ} {p1 p2 p3 : Bool} {cs1 cs2 : List Cmd} {b1 b2 : List Bool}
   (h1 : StrictSeg D t k p1 p2 cs1 b1)
   (h2 : StrictSeg D t (k+cs1.length) p2 p3 cs2 b2) :
   StrictSeg D t k p1 p3 (cs1++cs2) (b1++b2):=by
 induction h1 with
 | nil => simpa using h2
 | @cons_X k' outP cs bs1 bs2 hb _ ih =>
   rw [List.cons_append,List.append_assoc]
   refine StrictSeg.cons_X hb (ih ?_)
   simpa [Nat.add_assoc,Nat.add_comm 1 cs.length] using h2
 | @cons_Y k' inP outP cs bs1 bs2 hb hp _ ih =>
   rw [List.cons_append,List.append_assoc]
   refine StrictSeg.cons_Y hb hp (ih ?_)
   simpa [Nat.add_assoc,Nat.add_comm 1 cs.length] using h2
def qConst : ℕ:=131200
def NConst : ℕ:=4100*qConst
structure DimParams where
 P : ℕ
 hP : 0 < P
 a : ℕ
def DimParams.D (p : DimParams) : ℕ:=qConst*p.P
def DimParams.R (p : DimParams) : ℕ:=256*p.D*(p.a+2)*(NConst+p.D+qConst)
def DimParams.t (p : DimParams) : ℕ:=256*p.R+1
def DimParams.h (p : DimParams) : ℕ:=p.t+1
def DimParams.d (p : DimParams) : ℕ:=p.t*p.D
theorem DimParams.D_dvd32 (p : DimParams) : 32 ∣ p.D:=by
 use 4100*p.P;unfold D qConst;ring
theorem DimParams.D_ge32 (p : DimParams) : 32 ≤ p.D:=by
 have:=p.hP;unfold D qConst;nlinarith
theorem DimParams.R_ge (p : DimParams) : 109+p.a*(NConst+p.D+qConst) ≤ p.R:=by
 have hD:=p.D_ge32
 set M:=NConst+p.D+qConst
 have hM : 109 ≤ M:=by unfold M NConst qConst;omega
 change 109+p.a*M ≤ 256*p.D*(p.a+2)*M
 have h1 : p.a+1 ≤ 256*p.D*(p.a+2):=by nlinarith
 have h2 : (p.a+1)*M ≤ 256*p.D*(p.a+2)*M:=Nat.mul_le_mul_right M h1
 nlinarith
theorem DimParams.t_ge10 (p : DimParams) : 10 ≤ p.t:=by
 have:=p.R_ge;unfold t;omega
theorem DimParams.D_dvd_t_sub1 (p : DimParams) : p.D ∣ (p.t - 1):=by
 refine ⟨256*256*(p.a+2)*(NConst+p.D+qConst),?_⟩
 unfold t R
 rw [Nat.add_sub_cancel]
 ring
theorem DimParams.t_mod_D (p : DimParams) : p.t % p.D=1:=by
 obtain ⟨k,hk⟩:=p.D_dvd_t_sub1
 have hD:=p.D_ge32
 have ht1 : p.t=p.D*k+1:=by have:=p.t_ge10;omega
 rw [ht1,Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)]
theorem DimParams.t_mod32 (p : DimParams) : p.t % 32=1:=by
 have h32 : 32 ∣ p.t - 1:=dvd_trans p.D_dvd32 p.D_dvd_t_sub1
 obtain ⟨k,hk⟩:=h32
 have ht1 : p.t=32*k+1:=by have:=p.t_ge10;omega
 rw [ht1,Nat.mul_add_mod]
def burstT (R t c ell : ℕ) : ℕ :=
 if ell=0 then 0
 else if ell < 128*c then (2*ell+1)*R
 else c*(t+1)
def burstG (c ell : ℕ) : ℕ:=min c (ell / 128)
def burstA (R t c ell : ℕ) : ℕ:=burstT R t c ell - burstG c ell*(t+1)
def burstN (R t c ell : ℕ) : ℕ:=burstT R t c (ell+1) - burstT R t c ell
def burstM (t c ell : ℕ) : ℕ:=t - 2+burstG c (ell+1) - burstG c ell
theorem _j106 (R t c : ℕ) : burstA R t c 0=0:=by
 simp [burstA,burstT,burstG]
theorem _j208 (R t c : ℕ) (hc : 1 ≤ c) : burstA R t c (128*c)=0:=by
 have h1 : 128*c ≠ 0:=by omega
 have h2 : ¬ 128*c < 128*c:=by omega
 have h3 : (128*c) / 128=c:=Nat.mul_div_cancel_left c (by omega)
 simp [burstA,burstT,burstG,h1,h2,h3]
theorem _j220 (R t c ell : ℕ) (hc : 1 ≤ c) (hell : 128*c ≤ ell) :
   burstA R t c ell=0:=by
 have h1 : ell ≠ 0:=by omega
 have h2 : ¬ ell < 128*c:=by omega
 have h3 : c ≤ ell / 128:=(Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
 simp [burstA,burstT,burstG,h1,h2,Nat.min_eq_left h3]
theorem _j50 (R c ell : ℕ) (hR : 100 ≤ R) (hc : c ≤ 32)
   (h1 : 1 ≤ ell) (h2 : ell < 128*c) :
   let t:=256*R+1
   3 ≤ burstA R t c ell ∧ burstA R t c ell ≤ t - 3:=by
 intro t
 have hne : ell ≠ 0:=by omega
 have hg_lt : ell / 128 < c:=(Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
 have hg : burstG c ell=ell / 128:=by simp [burstG,Nat.min_eq_right (le_of_lt hg_lt)]
 have hrem:=Nat.div_add_mod ell 128
 have hmod : ell % 128 < 128:=Nat.mod_lt ell (by omega)
 have hT : burstT R t c ell=(2*ell+1)*R:=by simp [burstT,hne,h2]
 simp only [burstA,hT,hg]
 have hsub : 2*(ell / 128) ≤ (2*(ell % 128)+1)*R:=by
   have h1 : 2*(ell / 128) < 64:=by omega
   have h2 : R ≤ (2*(ell % 128)+1)*R:=Nat.le_mul_of_pos_left R (by omega)
   omega
 have hval : (2*ell+1)*R=(ell / 128)*(t+1)+((2*(ell % 128)+1)*R - 2*(ell / 128)):=by
   have hmul : (ell / 128)*(t+1)=(ell / 128)*(256*R)+2*(ell / 128):=by
     simp only [t];ring
   have h128 : 2*ell=256*(ell / 128)+2*(ell % 128):=by omega
   have hlin : (2*ell+1)*R=(ell / 128)*(256*R)+(2*(ell % 128)+1)*R:=by
     rw [h128];ring
   omega
 have hA : (2*ell+1)*R - (ell / 128)*(t+1)=(2*(ell % 128)+1)*R - 2*(ell / 128):=by
   omega
 rw [hA]
 constructor
 · have h1 : 2*(ell / 128) < 64:=by omega
   have h2 : R ≤ (2*(ell % 128)+1)*R:=Nat.le_mul_of_pos_left R (by omega)
   omega
 · have h1 : 2*(ell % 128)+1 ≤ 255:=by omega
   have h2 : (2*(ell % 128)+1)*R ≤ 255*R:=Nat.mul_le_mul_right R h1
   simp only [t];omega
theorem _j102 (R c ell : ℕ) (hR : 100 ≤ R) (hc1 : 1 ≤ c) (hc32 : c ≤ 32) :
   let t:=256*R+1
   burstM t c ell*(t+1) - burstN R t c ell+burstA R t c (ell+1) =
     burstA R t c ell+(t - 2)*(t+1):=by
 intro t
 have hge_g : burstG c ell ≤ burstG c (ell+1):=by
   simp only [burstG]
   exact min_le_min le_rfl (Nat.div_le_div_right (by omega))
 have hge_T : burstT R t c ell ≤ burstT R t c (ell+1):=by
   unfold burstT
   by_cases h0 : ell=0
   · subst h0;simp
   · by_cases hlt1 : ell < 128*c
     · by_cases hlt2 : ell+1 < 128*c
       · simp only [h0,hlt1,hlt2,↓reduceIte,Nat.succ_ne_zero];nlinarith
       · have heq : ell+1=128*c:=by omega
         simp only [h0,hlt1,hlt2,↓reduceIte,Nat.succ_ne_zero]
         have : 2*ell+1 < 256*c:=by omega
         have h1 : (2*ell+1)*R ≤ 256*c*R:=Nat.mul_le_mul_right R (by omega)
         have h2 : c*(t+1)=256*c*R+2*c:=by simp only [t];ring
         omega
     · have h2 : ¬ ell+1 < 128*c:=by omega
       simp [h0,hlt1,h2]
 have hT_ge_g : ∀ k,burstG c k*(t+1) ≤ burstT R t c k:=by
   intro k
   by_cases hk0 : k=0
   · subst hk0;simp [burstG,burstT]
   · by_cases hkc : k < 128*c
     · have hlt : k / 128 < c:=(Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
       have hg : burstG c k=k / 128:=by simp [burstG,Nat.min_eq_right (le_of_lt hlt)]
       have hT : burstT R t c k=(2*k+1)*R:=by simp [burstT,hk0,hkc]
       have hrem:=Nat.div_add_mod k 128
       rw [hg,hT]
       have hmul : k / 128*(t+1)=k / 128*(256*R)+2*(k / 128):=by simp only [t];ring
       have h2k : 2*k+1=256*(k / 128)+(2*(k % 128)+1):=by omega
       have hlin : (2*k+1)*R=k / 128*(256*R)+(2*(k % 128)+1)*R:=by rw [h2k];ring
       have hsub : 2*(k / 128) ≤ (2*(k % 128)+1)*R:=by
         have : 2*(k / 128) < 64:=by omega
         have : R ≤ (2*(k % 128)+1)*R:=Nat.le_mul_of_pos_left R (by omega)
         omega
       omega
     · have h3 : c ≤ k / 128:=(Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
       simp [burstG,burstT,hk0,hkc,Nat.min_eq_left h3]
 have h1:=hT_ge_g ell
 have h2:=hT_ge_g (ell+1)
 have hN_ub : burstN R t c ell ≤ 3*R:=by
   unfold burstN burstT
   by_cases h0 : ell=0
   · subst h0
     have hlt : 1 < 128*c:=by omega
     simp [hlt]
   · by_cases hlt1 : ell < 128*c
     · by_cases hlt2 : ell+1 < 128*c
       · simp only [h0,hlt1,hlt2,↓reduceIte,Nat.succ_ne_zero]
         have : (2*(ell+1)+1)*R=(2*ell+1)*R+2*R:=by ring
         omega
       · have heq : ell+1=128*c:=by omega
         simp only [h0,hlt1,hlt2,↓reduceIte,Nat.succ_ne_zero]
         have h1 : (2*ell+1)*R=(256*c - 1)*R:=by congr 1;omega
         have h2 : c*(t+1)=256*c*R+2*c:=by simp only [t];ring
         have h3 : (256*c - 1)*R+R=256*c*R:=by
           calc (256*c - 1)*R+R=(256*c - 1+1)*R:=by ring
             _=256*c*R:=by rw [Nat.sub_add_cancel (by omega)]
         omega
     · have hlt2 : ¬ ell+1 < 128*c:=by omega
       simp [h0,hlt1,hlt2]
 have hN_le : burstN R t c ell ≤ burstM t c ell*(t+1):=by
   have hM_ge : t - 2 ≤ burstM t c ell:=by unfold burstM;omega
   have hmul : (t - 2)*(t+1) ≤ burstM t c ell*(t+1):=Nat.mul_le_mul_right _ hM_ge
   have h3 : 3*R ≤ (t - 2)*(t+1):=by
     have : 3*R ≤ t - 2:=by simp only [t];omega
     have : t - 2 ≤ (t - 2)*(t+1):=Nat.le_mul_of_pos_right _ (by omega)
     omega
   omega
 have hM_mul : burstM t c ell*(t+1) =
     (t - 2)*(t+1)+(burstG c (ell+1) - burstG c ell)*(t+1):=by
   unfold burstM
   have : t - 2+burstG c (ell+1) - burstG c ell=(t - 2)+(burstG c (ell+1) - burstG c ell):=by omega
   rw [this,Nat.add_mul]
 have hg_mul : (burstG c (ell+1) - burstG c ell)*(t+1)+burstG c ell*(t+1) =
     burstG c (ell+1)*(t+1):=by
   rw [← Nat.add_mul,Nat.sub_add_cancel hge_g]
 unfold burstA burstN at hN_le ⊢
 omega
theorem _j66 (R c ell : ℕ) (hR : 100 ≤ R) (hc1 : 1 ≤ c) (hc32 : c ≤ 32) :
   let t:=256*R+1
   (ell < 128*c → R ≤ burstN R t c ell ∧ burstN R t c ell ≤ 3*R) ∧
   (128*c ≤ ell → burstN R t c ell=0):=by
 intro t
 constructor
 · intro hlt
   unfold burstN burstT
   by_cases h0 : ell=0
   · subst h0
     have h1 : 1 < 128*c:=by omega
     simp [h1];omega
   · by_cases hlast : ell+1 < 128*c
     · simp only [h0,hlt,hlast,↓reduceIte,Nat.succ_ne_zero]
       have : (2*(ell+1)+1)*R=(2*ell+1)*R+2*R:=by ring
       omega
     · have heq : ell+1=128*c:=by omega
       simp only [h0,hlt,hlast,↓reduceIte,Nat.succ_ne_zero]
       have h1 : (2*ell+1)*R=(256*c - 1)*R:=by congr 1;omega
       have h2 : c*(t+1)=256*c*R+2*c:=by simp only [t];ring
       have h3 : (256*c - 1)*R+R=256*c*R:=by
         calc (256*c - 1)*R+R=(256*c - 1+1)*R:=by ring
           _=256*c*R:=by rw [Nat.sub_add_cancel (by omega)]
       omega
 · intro hge
   unfold burstN burstT
   have h1 : ell ≠ 0:=by omega
   have h2 : ¬ ell < 128*c:=by omega
   have h3 : ¬ ell+1 < 128*c:=by omega
   simp [h1,h2,h3]
def _x5 (r : ℕ) : List Cmd :=
 List.ofFn fun idx : Fin qConst =>
   if r ≤ idx.val ∧ idx.val < 131041+r ∧ (idx.val - r) % 32=0 then .X else .Y
def headerSector : List Cmd:=_x5 11
def bodySector : List Cmd:=_x5 7
def pulseCmds : List Cmd:=headerSector++_j6 4099 bodySector
theorem _k4 (r : ℕ) : (_x5 r).length=qConst:=by
 simp [_x5]
theorem _v5 : pulseCmds.length=NConst:=by
 simp [pulseCmds,headerSector,bodySector,_x7,_k4,NConst,qConst]
def startupU : List Cmd :=
 [.Y,.Y,.X]++List.replicate 15 .Y++[.X]++_j6 382 (List.replicate 31 .Y++[.X])
theorem _j62 : startupU.length=12243:=by
 simp [startupU,_x7]
theorem _j179 : startupU.count .X=384:=by
 have hrep : ∀ n (w : List Cmd),(_j6 n w).count .X=n*w.count .X:=by
   intro n w;induction n with
   | zero => simp [_j6]
   | succ n ih =>
     rw [show _j6 (n+1) w=w++_j6 n w from rfl,List.count_append,ih];ring
 simp only [startupU,List.count_append,hrep]
 decide
def _x8 (D : ℕ) : ℕ → List ℕ → List Cmd
 | _,[] => []
 | pos,u :: us =>
   let wait:=64+(qConst*u+D - (pos+64) % D) % D
   List.replicate wait .Y++pulseCmds++_x8 D (pos+wait+NConst) us
theorem _j177 (D pos : ℕ) (hD : 0 < D) (ps : List ℕ) :
   (_x8 D pos ps).length ≤ ps.length*(64+D+NConst):=by
 induction ps generalizing pos with
 | nil => simp [_x8]
 | cons u us ih =>
   simp only [_x8,List.length_append,List.length_replicate,_v5,List.length_cons]
   have hlt : (qConst*u+D - (pos+64) % D) % D < D:=Nat.mod_lt _ hD
   have hrec:=ih (pos+(64+(qConst*u+D - (pos+64) % D) % D)+NConst)
   nlinarith
def _z7 : ℕ → ℕ → List Cmd
 | _,0 => []
 | pos,k+1 =>
   let r:=(3+32 - pos % 32) % 32
   let wait:=if r=0 then 32 else r
   List.replicate wait .Y++[.X]++_z7 (pos+wait+1) k
theorem _j178 (pos k : ℕ) :
   (_z7 pos k).length ≤ 33*k:=by
 induction k generalizing pos with
 | zero => simp [_z7]
 | succ k ih =>
   simp only [_z7,List.length_append,List.length_replicate,List.length_singleton]
   set r:=(3+32 - pos % 32) % 32
   have hr : r < 32:=Nat.mod_lt _ (by omega)
   have hw : (if r=0 then 32 else r) ≤ 32:=by split_ifs <;> omega
   have hrec:=ih (pos+(if r=0 then 32 else r)+1)
   omega
theorem _j214 (pos k : ℕ) :
   (_z7 pos k).count .X=k:=by
 induction k generalizing pos with
 | zero => rfl
 | succ k ih =>
   simp only [_z7,List.count_append,ih]
   have h1 : ∀ m,(List.replicate m Cmd.Y).count Cmd.X=0:=by
     intro m;induction m with | zero => rfl | succ m ihm => simp [List.replicate_succ,ihm]
   rw [h1]
   simp;omega
def _k2 (D nomStart : ℕ) (prefixCmds : List Cmd) (payload : List ℕ)
   (targetX totalLen : ℕ) : List Cmd :=
 if targetX=0 then List.replicate totalLen .Y
 else
   let p1:=prefixCmds
   let p2:=_x8 D (nomStart+p1.length) payload
   let p3:=List.replicate 64 .Y
   let usedX:=p1.count .X+p2.count .X
   let p4:=_z7 (nomStart+p1.length+p2.length+64) (targetX - usedX)
   let body:=p1++p2++p3++p4
   body++List.replicate (totalLen - body.length) .Y
def _j20 (t : ℕ) : List Cmd → List Bool
 | [] => []
 | .X :: cs => List.replicate t true++_j20 t cs
 | .Y :: cs => List.replicate t false++[true]++_j20 t cs
def _q5 (t A B' : ℕ) (cs : List Cmd) : List Bool :=
 match cs with
 | [] => List.replicate B' false
 | _ :: csRest =>
   List.replicate (t - A) false++[true]++_j20 t csRest++List.replicate B' false
theorem _j224 (t : ℕ) (cs : List Cmd) :
   (_j20 t cs).length=_q8 t cs:=by
 induction cs with
 | nil => rfl
 | cons c cs ih =>
   cases c <;> simp [_j20,_q8,_j52,ih] <;> omega
theorem _j192 {t A B' : ℕ} {cs : List Cmd} (hA : A ≤ t) (hhead : cs.head?=some .Y) :
   (_q5 t A B' cs).length+A=_q8 t cs+B':=by
 cases cs with
 | nil => simp at hhead
 | cons c csRest =>
   simp only [List.head?_cons,Option.some.injEq] at hhead
   subst hhead
   simp only [_q5,List.length_append,List.length_replicate,List.length_singleton,
     _j224,_q8,List.map_cons,List.sum_cons,_j52]
   omega
def _v2 (t : ℕ) (bs : List Bool) : List Bool :=
 List.ofFn fun idx : Fin bs.length =>
   if idx.val % (t+1)=0 then true else bs[idx.val]
theorem _j73 (t : ℕ) (bs : List Bool) :
   (_v2 t bs).length=bs.length:=by
 simp [_v2]
structure _x6 where
 P : ℕ
 hP : 0 < P
 table : ℕ → List ℕ
 target : ℕ
 htarget : target < P
 hbound : ∀ v x,x ∈ table v → x < P
def _j67 (L : _x6) (seed : List ℕ) : ℕ :=
 (List.range L.P).foldl (fun acc v => max acc (L.table v).length) seed.length
theorem _j126 (L : _x6) (seed : List ℕ) :
   seed.length ≤ _j67 L seed:=by
 unfold _j67
 suffices ∀ (xs : List ℕ) (init : ℕ),init ≤ xs.foldl (fun acc v => max acc (L.table v).length) init from
   this (List.range L.P) seed.length
 intro xs
 induction xs with
 | nil => intro init;exact le_rfl
 | cons x xs ih =>
   intro init
   simp only [List.foldl_cons]
   exact le_trans (le_max_left _ _) (ih _)
theorem _j115 (L : _x6) (seed : List ℕ) {v : ℕ} (hv : v < L.P) :
   (L.table v).length ≤ _j67 L seed:=by
 unfold _j67
 have hmem : v ∈ List.range L.P:=List.mem_range.mpr hv
 suffices ∀ (xs : List ℕ) (init : ℕ),v ∈ xs →
     (L.table v).length ≤ xs.foldl (fun acc w => max acc (L.table w).length) init from
   this (List.range L.P) seed.length hmem
 intro xs
 induction xs with
 | nil => intro _ h;simp at h
 | cons x xs ih =>
   intro init hm
   simp only [List.foldl_cons]
   rcases List.mem_cons.mp hm with rfl | htail
   · have h1 : (L.table v).length ≤ max init (L.table v).length:=le_max_right _ _
     have hmono : ∀ (ys : List ℕ) (a : ℕ),a ≤ ys.foldl (fun acc w => max acc (L.table w).length) a:=by
       intro ys;induction ys with
       | nil => intro a;exact le_rfl
       | cons y ys ihy => intro a;simp only [List.foldl_cons];exact le_trans (le_max_left _ _) (ihy _)
     exact le_trans h1 (hmono xs _)
   · exact ih _ htail
def dimOf (L : _x6) (seed : List ℕ) : DimParams :=
 ⟨L.P,L.hP,_j67 L seed⟩
def _q9 (L : _x6) (seed : List ℕ) (i0 : ℕ) : List Bool :=
 let p : DimParams:=dimOf L seed
 let D:=p.D;let R:=p.R;let t:=p.t;let h:=p.h
 if i0=0 then
   let cs:=_k2 D 1 startupU seed (burstN R t 3 0) (burstM t 3 0)
   _v2 t (_q5 t (burstA R t 3 0) (burstA R t 3 1) cs)
 else if i0 % 32=3 then
   _j6 (t - 2) (mesh t)
 else if i0 % 32=11 then
   let v:=i0 / qConst
   if v=L.target then
     List.replicate ((t - 2)*h) true
   else
     let ell:=(i0 % qConst) / 32
     let nomStart:=i0+4+burstG 32 ell
     let pref:=if ell=0 then List.replicate 22 .Y else [.Y]
     let pay:=if ell=0 then L.table v else []
     let cs:=_k2 D nomStart pref pay (burstN R t 32 ell) (burstM t 32 ell)
     _q5 t (burstA R t 32 ell) (burstA R t 32 (ell+1)) cs
 else if i0 % 32=7 then
   let ell:=(i0 % qConst) / 32
   let nomStart:=i0+4+burstG 32 ell
   let cs:=_k2 D nomStart [.Y] [] (burstN R t 32 ell) (burstM t 32 ell)
   _q5 t (burstA R t 32 ell) (burstA R t 32 (ell+1)) cs
 else if i0 % 32=19 then
   let ell:=1+i0 / 32
   let nomStart:=i0+1+burstG 3 ell
   let cs:=_k2 D nomStart [.Y] [] (burstN R t 3 ell) (burstM t 3 ell)
   _q5 t (burstA R t 3 ell) (burstA R t 3 (ell+1)) cs
 else if _j34 (i0 % 32) then
   List.replicate ((t - 2)*h) true
 else
   List.replicate ((t - 2)*h) false
def _q1 (L : _x6) (seed : List ℕ) (i j x : ℕ) : Bool :=
 let p : DimParams:=dimOf L seed
 let D:=p.D;let t:=p.t;let h:=p.h
 if j=t - 1 then true
 else if j=t then
   if i=D - 1 ∨ isH (i % 32)=true then true
   else decide (x ≠ 0 ∧ x ≠ t - 2 ∧ x ≠ t - 1)
 else if _j34 (i % 32)=true then true
 else if isLive i=false then false
 else (_q9 L seed i).getD ((j - 1)*h+x) false
def _q3 (t : ℕ) : Cmd → List Move
 | .X => List.replicate t .r
 | .Y => [.s]
def _j1 (t : ℕ) (cs : List Cmd) : List Move :=
 (cs.map (_q3 t)).flatten
theorem cmdsMoves_nil (t : ℕ) : _j1 t []=[]:=rfl
theorem _x4 (t : ℕ) (c : Cmd) (cs : List Cmd) :
   _j1 t (c :: cs)=_q3 t c++_j1 t cs:=rfl
theorem _k9 (t : ℕ) (u v : List Cmd) :
   _j1 t (u++v)=_j1 t u++_j1 t v:=by
 simp [_j1]
theorem _j185 (t : ℕ) (c : Cmd) : K_dist t (_q3 t c)=_j52 t c:=by
 cases c with
 | X => simp [_q3,_j52,_v6]
 | Y => simp [_q3,_j52,K_dist,_k1]
theorem _j30 (t : ℕ) (cs : List Cmd) : K_dist t (_j1 t cs)=_q8 t cs:=by
 induction cs with
 | nil => rfl
 | cons c cs ih =>
   rw [_x4,_k5,_j185,ih]
   simp [_q8]
theorem _j180 (t : ℕ) (c : Cmd) :
   rCount (_q3 t c)+t*sCount (_q3 t c)=t:=by
 cases c with
 | X => simp [_q3,rCount,_z5]
 | Y => simp [_q3,rCount,sCount]
theorem _j241 (t : ℕ) (cs : List Cmd) :
   rCount (_j1 t cs)+t*sCount (_j1 t cs)=t*cs.length:=by
 induction cs with
 | nil => simp [_j1,rCount,sCount]
 | cons c cs ih =>
   rw [_x4,_z2,_z1,List.length_cons]
   have h1:=_j180 t c
   have h2 : t*(sCount (_q3 t c)+sCount (_j1 t cs)) =
       t*sCount (_q3 t c)+t*sCount (_j1 t cs):=by ring
   have h3 : t*(cs.length+1)=t+t*cs.length:=by ring
   omega
theorem _j129 (D t k : ℕ) (hD : 0 < D) :
   (1+t*(k % D)) % (t*D)=(1+t*k) % (t*D):=by
 have hdm:=Nat.div_add_mod k D
 have h1 : 1+t*k=1+t*(k % D)+(k / D)*(t*D):=by
   have : t*k=t*(D*(k / D)+k % D):=by rw [hdm]
   linarith
 rw [h1,Nat.add_mul_mod_self_right]
theorem _j165 (D t k : ℕ) :
   (t*(k % D)) % (t*D)=(t*k) % (t*D):=by
 have hdm:=Nat.div_add_mod k D
 have h1 : t*k=t*(k % D)+(k / D)*(t*D):=by
   have : t*k=t*(D*(k / D)+k % D):=by rw [hdm]
   linarith
 rw [h1,Nat.add_mul_mod_self_right]
theorem _k7 {D : ℕ} (hD32 : 32 ∣ D) (k : ℕ) : (k % D) % 32=k % 32 :=
 Nat.mod_mod_of_dvd k hD32
theorem _j26 {d t : ℕ} {W : List Bool}
   (hW : W.length=(t+1)*d - t - 1) (hd : 2 ≤ d) (ht : 2 ≤ t)
   {v : List Move} (hvne : v ≠ []) (m : Move) :
   _j4 d (T_out t W (v++[m])) =
     _j4 d (T_out t W v)++_q7 d (rCount v+t*sCount v) (_q6 t W m):=by
 rw [_v7]
 have hlen_ne1 : (T_out t W v).length ≠ 1:=by
   cases v with
   | nil => exact absurd rfl hvne
   | cons m0 vs =>
     simp only [T_out,List.map_cons,List.flatten_cons,List.length_append]
     have hmul : t+3 ≤ (t+1)*d:=by nlinarith
     cases m0 <;> simp [_q6,hW] <;> omega
 have hmod:=_j172 hW hd ht v
 rw [_j201 hd _ _ _ hlen_ne1 hmod]
 simp [T_out]
theorem _j71 {d t : ℕ} {W : List Bool}
   (hW : W.length=(t+1)*d - t - 1) (hd : 2 ≤ d) (ht : 2 ≤ t)
   {v : List Move} (hvne : v ≠ []) (u : List Move) :
   ∃ extra,_j4 d (T_out t W (v++u))=_j4 d (T_out t W v)++extra:=by
 induction u generalizing v with
 | nil => exact ⟨[],by simp⟩
 | cons m ms ih =>
   have h1:=_j26 hW hd ht hvne m
   obtain ⟨ex,hex⟩:=ih (v:=v++[m]) (by simp)
   refine ⟨_q7 d (rCount v+t*sCount v) (_q6 t W m)++ex,?_⟩
   rw [show v++(m :: ms)=(v++[m])++ms by simp,hex,h1,List.append_assoc]
theorem _j23 {α : Type} {l1 l2 : List α} {n : ℕ} (hn : n ≤ l1.length) :
   (l1++l2).drop n=l1.drop n++l2:=by
 rw [List.drop_append,Nat.sub_eq_zero_of_le hn,List.drop_zero]
theorem StrictSeg.force {D t : ℕ} {A : ℕ → ℕ → ℕ → Bool} (hT : _j22 D t A)
   {k : ℕ} {inP outP : Bool} {cs : List Cmd} {bs : List Bool}
   (hseg : StrictSeg D t k inP outP cs bs)
   {v w : List Move} {rem : List Bool}
   (hv : _j14 (t*D) t (buildW D t A) (v++w)) (hvne : v ≠ [])
   (hphase : (rCount v+t*sCount v) % (t*D)=(1+t*k) % (t*D))
   (hsites : (_j4 (t*D) (T_out t (buildW D t A) v)).drop (K_dist t v)=bs++rem)
   (hrem : outP=true → ∃ b_next rem',rem=b_next++rem' ∧ _j100 t b_next) :
   ∃ w',w=_j1 t cs++w':=by
 have ht:=hT.ht
 have hD:=hT.hDpos
 set d:=t*D
 set W:=buildW D t A
 have hd_def : d=t*D:=rfl
 have hd : 2 ≤ d:=by nlinarith
 have hD0 : 0 < D:=by omega
 have hW : W.length=(t+1)*d - t - 1:=_v1 D t A
 induction hseg generalizing v w rem with
 | nil _ _ => exact ⟨w,rfl⟩
 | @cons_X k' outP' cs' b1 b2 hb htail ih =>
   have hnext_prec : ∃ b_next rest,b2++rem=b_next++rest ∧ _j100 t b_next:=by
     cases htail with
     | nil =>
       obtain ⟨bn,rn,hbn,hpr⟩:=hrem rfl
       exact ⟨bn,rn,by simpa using hbn,hpr⟩
     | @cons_Y _ _ _ _ bn b2' _ hprec _ =>
       exact ⟨bn,b2'++rem,by simp [List.append_assoc],hprec rfl⟩
   obtain ⟨b_next,rest,hrest,hprec⟩:=hnext_prec
   have hdrop_eq : (_j4 d (T_out t W v)).drop (K_dist t v)=b1++(b_next++rest):=by
     rw [hsites,List.append_assoc,hrest]
   have hlen_b1 : b1.length=t:=hb.1
   have hK_le : K_dist t v ≤ (_j4 d (T_out t W v)).length:=by
     by_contra hgt
     have hnil : (_j4 d (T_out t W v)).drop (K_dist t v)=[]:=List.drop_eq_nil_of_le (by omega)
     rw [hnil] at hdrop_eq
     have:=congrArg List.length hdrop_eq
     simp [hlen_b1] at this;omega
   have hunread : K_dist t v < (_j4 d (T_out t W v)).length:=by
     have:=congrArg List.length hdrop_eq
     simp [hlen_b1] at this;omega
   have hget_next : ∀ j < t+1,(_j4 d (T_out t W v))[K_dist t v+t+j]?=b_next[j]?:=by
     intro j hj
     have h1 : (_j4 d (T_out t W v))[K_dist t v+(t+j)]? =
         ((_j4 d (T_out t W v)).drop (K_dist t v))[t+j]?:=(List.getElem?_drop ..).symm
     rw [show K_dist t v+t+j=K_dist t v+(t+j) by omega,h1,hdrop_eq,
         List.getElem?_append_right (by rw [hlen_b1];omega),hlen_b1,Nat.add_sub_cancel_left,
         List.getElem?_append_left (by rw [hprec.1];exact hj)]
   have hR0 : (_j4 d (T_out t W v))[K_dist t v+t]?=some false:=by
     simpa using (hget_next 0 (by omega)).trans hprec.2.2.1
   have hR1 : (_j4 d (T_out t W v))[K_dist t v+t+(t - 2)]?=some false :=
     (hget_next (t - 2) (by omega)).trans hprec.2.2.2.1
   have hR2 : (_j4 d (T_out t W v))[K_dist t v+t+(t - 1)]?=some false :=
     (hget_next (t - 1) (by omega)).trans hprec.2.2.2.2
   have hS : isS ((k' % D) % 32)=true:=by rw [_k7 hT.hD32];exact hb.2.1
   have hph' : (rCount v+t*sCount v) % d=(1+t*(k' % D)) % d:=by
     rw [hphase,_j129 D t k' hD0]
   obtain ⟨w1,hw1⟩:=_j274 hT hv hvne (Nat.mod_lt k' hD0) hS hph' hunread hR0 hR1 hR2
   set v1:=v++List.replicate t .r
   have hv1ne : v1 ≠ []:=by simp [v1,hvne]
   have hv1 : _j14 d t W (v1++w1):=by simpa [v1,hw1,List.append_assoc] using hv
   have hph1 : (rCount v1+t*sCount v1) % d=(1+t*(k'+1)) % d:=by
     have hrc : rCount (List.replicate t Move.r)=t:=by simp [rCount]
     have hsc : sCount (List.replicate t Move.r)=0:=_z5 t
     rw [show rCount v1+t*sCount v1=(rCount v+t*sCount v)+t by
       simp only [v1,_z2,_z1,hrc,hsc];ring]
     rw [Nat.add_mod,hphase,← Nat.add_mod]
     congr 1;ring
   obtain ⟨ex,hex⟩:=_j71 hW hd (by omega) hvne (List.replicate t .r)
   have hdrop1 : (_j4 d (T_out t W v1)).drop (K_dist t v1)=b2++(rem++ex):=by
     have hK1 : K_dist t v1=K_dist t v+t:=by simp [v1,_k5,_v6]
     rw [hK1,hex,_j23 (by
       have:=congrArg List.length hsites;simp [hlen_b1] at this;omega)]
     rw [← List.drop_drop,hsites]
     rw [show b1++b2++rem=b1++(b2++rem) by simp [List.append_assoc]]
     rw [← hlen_b1,List.drop_append,Nat.sub_self,List.drop_zero,List.drop_length,List.nil_append,List.append_assoc]
   have hrem1 : outP'=true → ∃ bn rn,rem++ex=bn++rn ∧ _j100 t bn:=by
     intro hout
     obtain ⟨bn,rn,hbn,hpr⟩:=hrem hout
     exact ⟨bn,rn++ex,by rw [hbn,List.append_assoc],hpr⟩
   obtain ⟨w',hw'⟩:=ih hv1ne hrem1 hph1 hv1 hdrop1
   refine ⟨w',?_⟩
   rw [hw1,hw',_x4,_q3,List.append_assoc]
 | @cons_Y k' inP' outP' cs' b1 b2 hb _ htail ih =>
   have hlen_b1 : b1.length=t+1:=hb.1.1
   have hK_le : K_dist t v ≤ (_j4 d (T_out t W v)).length:=by
     by_contra hgt
     have hnil : (_j4 d (T_out t W v)).drop (K_dist t v)=[]:=List.drop_eq_nil_of_le (by omega)
     rw [hnil] at hsites
     have:=congrArg List.length hsites
     simp [hlen_b1] at this;omega
   have hunread : K_dist t v < (_j4 d (T_out t W v)).length:=by
     have:=congrArg List.length hsites
     simp [hlen_b1] at this;omega
   have hcond : isLive (k' % D)=false ∨
       ∃ e ≤ t - 3,(_j4 d (T_out t W v))[K_dist t v+e]?=some false:=by
     rcases hb.2 with hnl | ⟨e,he3,hbe⟩
     · exact Or.inl hnl
     · right;refine ⟨e,he3,?_⟩
       rw [← List.getElem?_drop,hsites,List.append_assoc,
           List.getElem?_append_left (by rw [hlen_b1];omega)]
       exact hbe
   have hph' : (rCount v+t*sCount v) % d=(1+t*(k' % D)) % d:=by
     rw [hphase,_j129 D t k' hD0]
   obtain ⟨w1,hw1⟩:=_j273 hT hv hvne (Nat.mod_lt k' hD0) hph' hunread hcond
   set v1:=v++[.s]
   have hv1ne : v1 ≠ []:=by simp [v1,hvne]
   have hv1 : _j14 d t W (v1++w1):=by simpa [v1,hw1,List.append_assoc] using hv
   have hph1 : (rCount v1+t*sCount v1) % d=(1+t*(k'+1)) % d:=by
     rw [show rCount v1+t*sCount v1=(rCount v+t*sCount v)+t by
       simp only [v1,_z2,_z1,rCount,sCount];simp;ring]
     rw [Nat.add_mod,hphase,← Nat.add_mod]
     congr 1;ring
   obtain ⟨ex,hex⟩:=_j71 hW hd (by omega) hvne [.s]
   have hdrop1 : (_j4 d (T_out t W v1)).drop (K_dist t v1)=b2++(rem++ex):=by
     have hK1 : K_dist t v1=K_dist t v+(t+1):=by simp [v1,K_dist,_k1]
     rw [hK1,hex,_j23 (by
       have:=congrArg List.length hsites;simp [hlen_b1] at this;omega)]
     rw [← List.drop_drop,hsites]
     rw [show b1++b2++rem=b1++(b2++rem) by simp [List.append_assoc]]
     rw [← hlen_b1,List.drop_append,Nat.sub_self,List.drop_zero,List.drop_length,List.nil_append,List.append_assoc]
   have hrem1 : outP'=true → ∃ bn rn,rem++ex=bn++rn ∧ _j100 t bn:=by
     intro hout
     obtain ⟨bn,rn,hbn,hpr⟩:=hrem hout
     exact ⟨bn,rn++ex,by rw [hbn,List.append_assoc],hpr⟩
   obtain ⟨w',hw'⟩:=ih hv1ne hrem1 hph1 hv1 hdrop1
   refine ⟨w',?_⟩
   rw [hw1,hw',_x4,_q3];rfl
theorem WeakSeg.landings_ok {t k : ℕ} {cs : List Cmd} {bs : List Bool}
   (hseg : WeakSeg t k cs bs) {p q : List Move}
   (hpq : _j1 t cs=p++q) (hpne : p ≠ []) :
   K_dist t p - 1 < bs.length ∧ bs[K_dist t p - 1]?=some true:=by
 induction hseg generalizing p q with
 | nil _ =>
   simp [_j1] at hpq
   exact absurd hpq.1 hpne
 | @cons k' c cs' b1 b2 hb htail ih =>
   rw [_x4] at hpq
   by_cases hshort : p.length ≤ (_q3 t c).length
   ·
     cases c with
     | X =>
       have hlen_p : 1 ≤ p.length ∧ p.length ≤ t:=by
         have hpos : 0 < p.length:=List.length_pos_of_ne_nil hpne
         simp [_q3] at hshort;omega
       have hp_rep : p=List.replicate p.length .r:=by
         have h1:=congrArg (List.take p.length) hpq
         rw [List.take_left,List.take_append_of_le_length hshort] at h1
         simpa [_q3,List.take_replicate,Nat.min_eq_left hlen_p.2] using h1.symm
       have hKp : K_dist t p=p.length:=by rw [hp_rep];simpa [List.length_replicate] using _v6 t p.length
       have hlt : K_dist t p - 1 < b1.length:=by rw [hb.1,hKp];omega
       refine ⟨by simp;omega,?_⟩
       rw [List.getElem?_append_left hlt,List.getElem?_eq_getElem hlt]
       congr 1
       exact hb.2.2 _ (List.getElem_mem hlt)
     | Y =>
       simp [_q3] at hshort
       have hlen_p : p.length=1:=by
         have hpos : 0 < p.length:=List.length_pos_of_ne_nil hpne;omega
       have hp_eq : p=[.s]:=by
         have h1:=congrArg (List.take 1) hpq
         rw [← hlen_p,List.take_left,List.take_append_of_le_length (by simp [_q3];omega)] at h1
         simpa [_q3,hlen_p] using h1.symm
       have hKp : K_dist t p=t+1:=by rw [hp_eq];simp [K_dist,_k1]
       rw [hKp,Nat.add_sub_cancel]
       refine ⟨by simp [hb.1];omega,?_⟩
       rw [List.getElem?_append_left (by rw [hb.1];omega)]
       exact hb.2
   ·
     have hlt_c : (_q3 t c).length < p.length:=by omega
     have htake : p.take (_q3 t c).length=_q3 t c:=by
       have h1:=congrArg (List.take (_q3 t c).length) hpq
       rw [List.take_left,List.take_append_of_le_length (by omega)] at h1
       exact h1.symm
     set p':=p.drop (_q3 t c).length
     have hp_split : p=_q3 t c++p':=by rw [← htake,List.take_append_drop]
     have hp'ne : p' ≠ []:=by
       intro h;have:=congrArg List.length hp_split;simp [h] at this;omega
     have hp'q : _j1 t cs'=p'++q:=by
       rw [hp_split,List.append_assoc] at hpq
       exact List.append_cancel_left hpq
     obtain ⟨hlt2,hget2⟩:=ih hp'q hp'ne
     have hK_c : K_dist t (_q3 t c)=b1.length:=by
       rw [_j185];cases c <;> simp [_j52,hb.1]
     have hKp' : 1 ≤ K_dist t p':=by
       cases hp' : p' with
       | nil => exact absurd hp' hp'ne
       | cons m _ => simp [K_dist];cases m <;> simp [_k1] <;> omega
     have hK_eq : K_dist t p - 1=b1.length+(K_dist t p' - 1):=by
       rw [hp_split,_k5,hK_c];omega
     rw [hK_eq]
     refine ⟨by simp;omega,?_⟩
     rw [List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
     exact hget2
theorem _j149 (r : ℕ) (hr : r ≤ 19) : (_x5 r).count .X=4096:=by
 unfold _x5
 have hcount_ofFn : ∀ n (f : ℕ → Cmd),
     (List.ofFn fun i : Fin n => f i.val).count .X =
     ((List.range n).filter (fun i => f i == .X)).length:=by
   intro n f
   induction n with
   | zero => rfl
   | succ n ih =>
     rw [List.ofFn_succ',List.concat_eq_append,List.count_append,
         show (List.ofFn fun i : Fin n => f i.castSucc.val)=(List.ofFn fun i : Fin n => f i.val) from rfl,
         ih,List.range_succ,List.filter_append,List.length_append]
     congr 1
     simp only [Fin.val_last]
     cases h : f n <;> simp [h]
 rw [hcount_ofFn qConst (fun i => if r ≤ i ∧ i < 131041+r ∧ (i - r) % 32=0 then Cmd.X else Cmd.Y)]
 have hfilt : (List.range qConst).filter (fun i =>
     (if r ≤ i ∧ i < 131041+r ∧ (i - r) % 32=0 then Cmd.X else Cmd.Y) == Cmd.X) =
     (List.range 4096).map (fun ell => r+32*ell):=by
   set P : ℕ → Bool:=fun i =>
     (if r ≤ i ∧ i < 131041+r ∧ (i - r) % 32=0 then Cmd.X else Cmd.Y) == Cmd.X
   have hsub : ∀ i,i ∈ (List.range qConst).filter P ↔
       i ∈ (List.range 4096).map (fun ell => r+32*ell):=by
     intro i
     simp only [P,List.mem_filter,List.mem_range,List.mem_map]
     constructor
     · rintro ⟨hi,hcond⟩
       split_ifs at hcond with hc
       · refine ⟨(i - r) / 32,?_,?_⟩ <;> omega
       · simp at hcond
     · rintro ⟨ell,hell,rfl⟩
       refine ⟨by unfold qConst;omega,?_⟩
       have hc : r ≤ r+32*ell ∧ r+32*ell < 131041+r ∧ (r+32*ell - r) % 32=0:=by omega
       simp [hc]
   have hs1 : ((List.range qConst).filter P).Pairwise (· < ·) :=
     List.Pairwise.filter P List.pairwise_lt_range
   have hs2 : ((List.range 4096).map (fun ell => r+32*ell)).Pairwise (· < ·):=by
     rw [List.pairwise_map]
     exact List.Pairwise.imp (fun {a b} hab => by omega) List.pairwise_lt_range
   have hsort : ∀ (l₁ l₂ : List ℕ),l₁.Perm l₂ → l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) → l₁=l₂:=by
     intro l₁;induction l₁ with
     | nil => intro l₂ hp _ _;exact hp.nil_eq
     | cons a l₁ ih =>
       intro l₂ hp h1 h2
       cases l₂ with
       | nil => exact absurd hp.symm.nil_eq (by simp)
       | cons b l₂ =>
         have h1p:=List.pairwise_cons.mp h1
         have h2p:=List.pairwise_cons.mp h2
         have hab : a=b:=by
           have ha : a ∈ b :: l₂:=hp.subset (by simp)
           have hb : b ∈ a :: l₁:=hp.symm.subset (by simp)
           rcases List.mem_cons.mp ha with rfl | ha'
           · rfl
           · rcases List.mem_cons.mp hb with rfl | hb'
             · rfl
             · exact absurd (lt_trans (h2p.1 a ha') (h1p.1 b hb')) (lt_irrefl _)
         subst hab
         exact congrArg (a :: ·) (ih l₂ hp.cons_inv h1p.2 h2p.2)
   exact hsort _ _
     (List.perm_ext_iff_of_nodup (hs1.imp ne_of_lt) (hs2.imp ne_of_lt) |>.mpr hsub) hs1 hs2
 rw [hfilt,List.length_map,List.length_range]
theorem _j233 : pulseCmds.count .X=4100*4096:=by
 have hrep : ∀ n (w : List Cmd),(_j6 n w).count .X=n*w.count .X:=by
   intro n w;induction n with
   | zero => simp [_j6]
   | succ n ih =>
     rw [show _j6 (n+1) w=w++_j6 n w from rfl,List.count_append,ih];ring
 simp only [pulseCmds,List.count_append,hrep,headerSector,bodySector,
   _j149 11 (by omega),_j149 7 (by omega)]
theorem _j213 (D pos : ℕ) (ps : List ℕ) :
   (_x8 D pos ps).count .X=ps.length*(4100*4096):=by
 have hrepY : ∀ m,(List.replicate m Cmd.Y).count .X=0:=by
   intro m;induction m with | zero => rfl | succ m ih => simp [List.replicate_succ,ih]
 induction ps generalizing pos with
 | nil => simp [_x8]
 | cons u us ih =>
   simp only [_x8,List.count_append,hrepY,zero_add,_j233,ih,List.length_cons]
   ring
theorem _z8 {p : DimParams} {c ell nomStart : ℕ}
   {prefixCmds : List Cmd} {payload : List ℕ}
   (hc1 : 1 ≤ c) (hc32 : c ≤ 32)
   (hpref_len : prefixCmds.length ≤ 12243)
   (hpref_X : prefixCmds.count .X ≤ 384)
   (hpref_head : prefixCmds.head?=some .Y)
   (hpay_len : payload.length ≤ p.a) :
   let cs:=_k2 p.D nomStart prefixCmds payload
       (burstN p.R p.t c ell) (burstM p.t c ell)
   cs.length=burstM p.t c ell ∧
   cs.count .X=burstN p.R p.t c ell ∧
   cs.head?=some .Y ∧
   cs.getLast?=some .Y:=by
 intro cs
 have hR : 100 ≤ p.R:=by have:=p.R_ge;omega
 have ht:=p.t_ge10
 have hD0 : 0 < p.D:=by have:=p.D_ge32;omega
 have hM_ge : p.t - 2 ≤ burstM p.t c ell:=by
   unfold burstM
   have : burstG c ell ≤ burstG c (ell+1) :=
     min_le_min le_rfl (Nat.div_le_div_right (by omega))
   omega
 have hrepY_X : ∀ m,(List.replicate m Cmd.Y).count .X=0:=by
   intro m;induction m with | zero => rfl | succ m ih => simp [List.replicate_succ,ih]
 by_cases hN0 : burstN p.R p.t c ell=0
 · simp only [cs,_k2,hN0,↓reduceIte,List.length_replicate,hrepY_X]
   have hMpos : 1 ≤ burstM p.t c ell:=by omega
   refine ⟨trivial,trivial,?_,?_⟩
   · cases hm : burstM p.t c ell with
     | zero => omega
     | succ m' => rfl
   · cases hm : burstM p.t c ell with
     | zero => omega
     | succ m' => simp [List.getLast?_replicate]
 · simp only [cs,_k2,hN0,↓reduceIte]
   have hell_lt : ell < 128*c:=by
     by_contra hge
     exact hN0 ((_j66 p.R c ell hR hc1 hc32).2 (by omega))
   obtain ⟨hN_lo,hN_hi⟩:=(_j66 p.R c ell hR hc1 hc32).1 hell_lt
   set p1:=prefixCmds
   set p2:=_x8 p.D (nomStart+p1.length) payload
   set p3:=List.replicate 64 Cmd.Y
   set usedX:=p1.count .X+p2.count .X
   set p4:=_z7 (nomStart+p1.length+p2.length+64) (burstN p.R p.t c ell - usedX)
   set body:=p1++p2++p3++p4
   have hused_le : usedX ≤ burstN p.R p.t c ell:=by
     have hp2X : p2.count .X ≤ p.a*NConst:=by
       rw [_j213]
       have : 4100*4096 ≤ NConst:=by unfold NConst qConst;omega
       exact Nat.mul_le_mul hpay_len this
     have hR_big : 384+p.a*NConst ≤ p.R:=by
       have hD_big : 131200 ≤ p.D:=by unfold DimParams.D qConst;have:=p.hP;nlinarith
       have hR_def : p.R=256*p.D*(p.a+2)*(NConst+p.D+qConst):=rfl
       have h2 : (p.a+1)*(NConst+p.D+qConst) ≤ p.R:=by
         rw [hR_def]
         have : p.a+1 ≤ 256*p.D*(p.a+2):=by nlinarith
         exact Nat.mul_le_mul_right _ this
       have h3 : 384 ≤ NConst+p.D+qConst:=by unfold NConst qConst;omega
       have h4 : p.a*NConst ≤ p.a*(NConst+p.D+qConst):=Nat.mul_le_mul_left p.a (by omega)
       nlinarith
     have hused_def : usedX=p1.count .X+p2.count .X:=rfl
     have hN_lo' : p.R ≤ burstN p.R p.t c ell:=hN_lo
     omega
   have hbody_lt : body.length+1 ≤ burstM p.t c ell:=by
     have hp2_len : p2.length ≤ p.a*(64+p.D+NConst) :=
       le_trans (_j177 p.D _ hD0 payload) (Nat.mul_le_mul_right _ hpay_len)
     have hp4_len : p4.length ≤ 33*(3*p.R) :=
       le_trans (_j178 _ _) (Nat.mul_le_mul_left 33 (by have : burstN p.R p.t c ell ≤ 3*p.R:=hN_hi;omega))
     have h12 : 12243+64+1+p.a*(64+p.D+NConst) ≤ p.R:=by
       have hD_big : 131200 ≤ p.D:=by unfold DimParams.D qConst;have:=p.hP;nlinarith
       have hR_def : p.R=256*p.D*(p.a+2)*(NConst+p.D+qConst):=rfl
       have h2 : (p.a+1)*(NConst+p.D+qConst) ≤ p.R:=by
         rw [hR_def]
         have : p.a+1 ≤ 256*p.D*(p.a+2):=by nlinarith
         exact Nat.mul_le_mul_right _ this
       have h3 : 12308 ≤ NConst+p.D+qConst:=by unfold NConst qConst;omega
       have h4 : 64+p.D+NConst ≤ NConst+p.D+qConst:=by unfold qConst;omega
       have h5 : p.a*(64+p.D+NConst) ≤ p.a*(NConst+p.D+qConst):=Nat.mul_le_mul_left p.a h4
       nlinarith
     have ht_def : p.t=256*p.R+1:=rfl
     have hblen : body.length=p1.length+p2.length+64+p4.length:=by
       simp [body,p3,List.length_append,List.length_replicate];omega
     omega
   refine ⟨?_,?_,?_,?_⟩
   · simp only [List.length_append,List.length_replicate];omega
   · have hp4_X : p4.count .X=burstN p.R p.t c ell - usedX:=_j214 _ _
     simp only [List.count_append,hrepY_X,add_zero]
     have hbody_X : body.count .X=p1.count .X+p2.count .X+p4.count .X:=by
       simp [body,p3,List.count_append];omega
     rw [hbody_X,hp4_X]
     have : usedX=p1.count .X+p2.count .X:=rfl
     omega
   · cases hp1 : p1 with
     | nil => rw [hp1] at hpref_head;simp at hpref_head
     | cons c0 cs0 =>
       rw [hp1] at hpref_head;simp at hpref_head;subst hpref_head
       simp [body,hp1]
   · have htail_pos : 1 ≤ burstM p.t c ell - body.length:=by omega
     rw [List.getLast?_append_of_ne_nil _ (by intro h;simp at h;omega)]
     cases hm : burstM p.t c ell - body.length with
     | zero => omega
     | succ m' => simp [List.getLast?_replicate]
theorem _j76 (L : _x6) (seed : List ℕ) {i0 : ℕ}
   (hi0 : i0 < (dimOf L seed).D) :
   (_q9 L seed i0).length=((dimOf L seed).t - 2)*(dimOf L seed).h:=by
 set p:=dimOf L seed
 have hR : 100 ≤ p.R:=by have:=p.R_ge;omega
 have ht:=p.t_ge10
 have ht_def : p.t=256*p.R+1:=rfl
 have hrender : ∀ c ell nomStart pref pay,
     1 ≤ c → c ≤ 32 →
     pref.length ≤ 12243 → pref.count .X ≤ 384 → pref.head?=some .Y → pay.length ≤ p.a →
     (_q5 p.t (burstA p.R p.t c ell) (burstA p.R p.t c (ell+1))
       (_k2 p.D nomStart pref pay (burstN p.R p.t c ell) (burstM p.t c ell))).length =
     (p.t - 2)*p.h:=by
   intro c ell nomStart pref pay hc1 hc32 hplen hpX hphd hpay
   obtain ⟨hlen,hcntX,hhd,_⟩ :=
     _z8 (p:=p) (c:=c) (ell:=ell) (nomStart:=nomStart)
       hc1 hc32 hplen hpX hphd hpay
   have hA_le : burstA p.R p.t c ell ≤ p.t:=by
     by_cases h0 : ell=0
     · rw [h0,_j106];omega
     · by_cases hlt : ell < 128*c
       · have h1:=(_j50 p.R c ell hR hc32 (by omega) hlt).2
         change burstA p.R p.t c ell ≤ p.t - 3 at h1;omega
       · rw [_j220 p.R p.t c ell hc1 (by omega)];omega
   have hst:=_j192 (B':=burstA p.R p.t c (ell+1)) hA_le hhd
   have hcs_sites:=_j195 p.t
     (_k2 p.D nomStart pref pay (burstN p.R p.t c ell) (burstM p.t c ell))
   rw [hlen,hcntX] at hcs_sites
   have hid : burstM p.t c ell*(p.t+1) - burstN p.R p.t c ell+burstA p.R p.t c (ell+1) =
       burstA p.R p.t c ell+(p.t - 2)*(p.t+1) :=
     _j102 p.R c ell hR hc1 hc32
   change (_q5 _ _ _ _).length=(p.t - 2)*(p.t+1)
   omega
 unfold _q9
 dsimp only
 by_cases h0 : i0=0
 · simp only [h0,↓reduceIte,_j73]
   exact hrender 3 0 1 startupU seed (by omega) (by omega)
     (by rw [_j62]) (by rw [_j179]) rfl (_j126 L seed)
 · simp only [h0,↓reduceIte]
   by_cases h3 : i0 % 32=3
   · simp only [h3,↓reduceIte,_x7,_j16,DimParams.h];rfl
   · simp only [h3,↓reduceIte]
     by_cases h11 : i0 % 32=11
     · simp only [h11,↓reduceIte]
       by_cases htar : i0 / qConst=L.target
       · simp [htar];rfl
       · simp only [htar,↓reduceIte]
         have hv : i0 / qConst < L.P:=(Nat.div_lt_iff_lt_mul (by unfold qConst;omega)).mpr (by
           simpa [DimParams.D,mul_comm,p,dimOf] using hi0)
         by_cases hell0 : (i0 % qConst) / 32=0
         · simp only [hell0,↓reduceIte]
           exact hrender 32 0 _ (List.replicate 22 .Y) (L.table (i0 / qConst))
             (by omega) (by omega) (by simp) (by decide) rfl (_j115 L seed hv)
         · simp only [hell0,↓reduceIte]
           exact hrender 32 _ _ [.Y] [] (by omega) (by omega) (by simp) (by decide) rfl (by simp)
     · simp only [h11,↓reduceIte]
       by_cases h7 : i0 % 32=7
       · simp only [h7,↓reduceIte]
         exact hrender 32 _ _ [.Y] [] (by omega) (by omega) (by simp) (by decide) rfl (by simp)
       · simp only [h7,↓reduceIte]
         by_cases h19 : i0 % 32=19
         · simp only [h19,↓reduceIte]
           exact hrender 3 _ _ [.Y] [] (by omega) (by omega) (by simp) (by decide) rfl (by simp)
         · simp only [h19,↓reduceIte]
           split_ifs <;> simp <;> rfl
theorem _j74 (L : _x6) (seed : List ℕ) :
   _j22 (dimOf L seed).D (dimOf L seed).t (_q1 L seed):=by
 set p:=dimOf L seed
 have ht:=p.t_ge10
 have hD:=p.D_ge32
 refine ⟨p.D_dvd32,p.D_ge32,p.t_ge10,?_,?_,?_,?_,?_,?_⟩
 · intro i _ x _;simp [_q1,p]
 · intro i _ hcond x _
   have hne : p.t ≠ p.t - 1:=by omega
   simp [_q1,p,hne,hcond]
 · intro i _ hneD hH x _
   have hne : p.t ≠ p.t - 1:=by omega
   simp [_q1,p,hne,hneD,hH]
 · intro i _ he j hj1 hj2 x _
   have h1 : j ≠ p.t - 1:=by omega
   have h2 : j ≠ p.t:=by omega
   simp [_q1,p,h1,h2,he]
 · intro i _ hnl j hj1 hj2 x _
   have h1 : j ≠ p.t - 1:=by omega
   have h2 : j ≠ p.t:=by omega
   have he : _j34 (i % 32)=false:=by
     cases h : _j34 (i % 32)
     · rfl
     · simp [isLive,h] at hnl
   simp [_q1,p,h1,h2,he,hnl]
 · intro j hj1 hj2
   have h1 : j ≠ (dimOf L seed).t - 1:=by change j ≠ p.t - 1;omega
   have h2 : j ≠ (dimOf L seed).t:=by change j ≠ p.t;omega
   have he : _j34 (0 % 32)=false:=by decide
   have hl : isLive 0=true:=by simp [isLive]
   have hlen : (_q9 L seed 0).length=(p.t - 2)*p.h :=
     _j76 L seed (i0:=0) (by change 0 < p.D;omega)
   have hidx_lt : (j - 1)*(dimOf L seed).h < (_q9 L seed 0).length:=by
     change (j - 1)*p.h < (_q9 L seed 0).length
     rw [hlen]
     exact Nat.mul_lt_mul_of_pos_right (by omega) (by unfold DimParams.h;omega)
   have hmod : ((j - 1)*(dimOf L seed).h) % ((dimOf L seed).t+1)=0:=by
     change ((j - 1)*(p.t+1)) % (p.t+1)=0
     exact Nat.mul_mod_left (j - 1) (p.t+1)
   unfold _q1
   simp only [h1,h2,he,hl,↓reduceIte,Bool.true_eq_false,add_zero]
   rw [List.getD_eq_getElem _ _ hidx_lt]
   simp only [_q9,↓reduceIte,_v2,List.getElem_ofFn,hmod];simp
theorem _j54 {d u1 u2 : ℕ} (blk : List Bool) (hu : u1 % d=u2 % d) :
   _q7 d u1 blk=_q7 d u2 blk:=by
 have hz : (1+u1) % d=(1+u2) % d:=by rw [Nat.add_mod,hu,← Nat.add_mod]
 simp [_q7,hz]
theorem _j44 (L : _x6) (seed : List ℕ) {v : List Move} (hvne : v ≠ [])
   {k : ℕ}
   (hphase : (rCount v+(dimOf L seed).t*sCount v) % (dimOf L seed).d =
     (1+(dimOf L seed).t*k) % (dimOf L seed).d) :
   let p:=dimOf L seed
   let W:=buildW p.D p.t (_q1 L seed)
   _j4 p.d (T_out p.t W (v++[.s])) =
     _j4 p.d (T_out p.t W v) ++
       if k % p.D=p.D - 1 then List.replicate p.t true
       else if isH (k % 32) then slab p.t else mesh p.t:=by
 intro p W
 have hT : _j22 p.D p.t (_q1 L seed):=_j74 L seed
 have ht:=p.t_ge10
 have hD:=p.D_ge32
 have hd_def : p.d=p.t*p.D:=rfl
 have hd : 2 ≤ p.d:=by rw [hd_def];nlinarith
 have hW : W.length=(p.t+1)*p.d - p.t - 1:=_v1 p.D p.t _
 rw [_j26 hW hd (by omega) hvne .s]
 congr 1
 have hph' : (rCount v+p.t*sCount v) % p.d=(1+p.t*(k % p.D)) % p.d:=by
   rw [hphase];change (1+p.t*k) % (p.t*p.D)=(1+p.t*(k % p.D)) % (p.t*p.D)
   exact (_j129 p.D p.t k (by omega)).symm
 rw [_j54 _ hph']
 set i0:=k % p.D
 have hi0 : i0 < p.D:=Nat.mod_lt k (by omega)
 by_cases hwrap : i0=p.D - 1
 · simp only [hwrap,↓reduceIte]
   exact _j259 hT
 · simp only [hwrap,↓reduceIte]
   change _q7 (p.t*p.D) (1+p.t*i0) (_q6 p.t (buildW p.D p.t (_q1 L seed)) .s)=_
   rw [_j260 hT (by omega : i0+1 < p.D)]
   have hHmod : isH (i0 % 32)=isH (k % 32):=by
     rw [_k7 p.D_dvd32]
   by_cases hH : isH (k % 32)=true
   · simp only [hH,↓reduceIte]
     apply List.ext_getElem?
     intro x
     by_cases hx : x < p.t+1
     · rw [List.getElem?_eq_getElem (by rw [List.length_ofFn];exact hx),
           List.getElem?_eq_getElem (by rw [_j63];exact hx)]
       simp only [List.getElem_ofFn,slab,List.getElem_replicate,Option.some.injEq]
       exact hT.col_last_slab i0 hi0 (Or.inr (by rw [hHmod];exact hH)) x hx
     · rw [List.getElem?_eq_none (by rw [List.length_ofFn];omega),
           List.getElem?_eq_none (by rw [_j63];omega)]
   · have hHf : isH (k % 32)=false:=by cases h : isH (k % 32) <;> simp_all
     simp only [hHf,Bool.false_eq_true,↓reduceIte]
     apply List.ext_getElem?
     intro x
     by_cases hx : x < p.t+1
     · rw [List.getElem?_eq_getElem (by rw [List.length_ofFn];exact hx),
           List.getElem?_eq_getElem (by rw [_j16];exact hx)]
       simp only [List.getElem_ofFn,mesh,Option.some.injEq]
       exact hT.col_last_mesh i0 hi0 hwrap (by rw [hHmod];exact hHf) x hx
     · rw [List.getElem?_eq_none (by rw [List.length_ofFn];omega),
           List.getElem?_eq_none (by rw [_j16];omega)]
theorem _j15 (L : _x6) (seed : List ℕ) {v : List Move} (hvne : v ≠ [])
   {k : ℕ} (hlive : isLive (k % (dimOf L seed).D)=true)
   (hneE : _j34 (k % 32)=false)
   (hphase : (rCount v+(dimOf L seed).t*sCount v) % (dimOf L seed).d =
     (1+(dimOf L seed).t*k) % (dimOf L seed).d) :
   let p:=dimOf L seed
   let W:=buildW p.D p.t (_q1 L seed)
   _j4 p.d (T_out p.t W (v++List.replicate p.t .r)) =
     _j4 p.d (T_out p.t W v)++_q9 L seed (k % p.D)++slab p.t++mesh p.t:=by
 intro p W
 have hT : _j22 p.D p.t (_q1 L seed):=_j74 L seed
 have ht:=p.t_ge10
 have hD:=p.D_ge32
 have hd_def : p.d=p.t*p.D:=rfl
 have hd : 2 ≤ p.d:=by rw [hd_def];nlinarith
 have hW : W.length=(p.t+1)*p.d - p.t - 1:=_v1 p.D p.t _
 set i0:=k % p.D
 have hi0 : i0 < p.D:=Nat.mod_lt k (by omega)
 have hi0_lt : i0+1 < p.D:=(_j55 p.D_dvd32 hi0 hlive).1
 have hi0_H : isH (i0 % 32)=false:=by
   have h1 : i0=0 ∨ isS (i0 % 32)=true ∨ _j34 (i0 % 32)=true:=by
     simp only [isLive,Bool.or_eq_true,beq_iff_eq] at hlive;tauto
   rcases h1 with h | h | h
   · rw [h];decide
   · have hS : i0 % 32=3 ∨ i0 % 32=7 ∨ i0 % 32=11 ∨ i0 % 32=19:=by
       simp only [isS,Bool.or_eq_true,beq_iff_eq] at h;tauto
     rcases hS with h | h | h | h <;> (rw [h];decide)
   · rw [_k7 p.D_dvd32] at h;rw [h] at hneE;simp at hneE
 have hi0_E : _j34 (i0 % 32)=false:=by rw [_k7 p.D_dvd32];exact hneE
 have hcols : ∀ m ≤ p.t,
     _j4 p.d (T_out p.t W (v++List.replicate m .r)) =
       _j4 p.d (T_out p.t W v) ++
         ((List.range m).map fun j => List.ofFn fun x : Fin (p.t+1) => _q1 L seed i0 (j+1) x.val).flatten:=by
   intro m
   induction m with
   | zero => intro _;simp
   | succ m ih =>
     intro hm
     rw [List.replicate_succ',← List.append_assoc,
         _j26 hW hd (by omega) (by simp [hvne]) .r,ih (by omega),
         List.range_succ,List.map_append,List.map_singleton,List.flatten_append,
         List.flatten_singleton,List.append_assoc]
     congr 2
     have hph_m : (rCount (v++List.replicate m Move.r)+p.t*sCount (v++List.replicate m Move.r)) % p.d =
         (p.t*i0+(m+1)) % p.d:=by
       rw [_z2,_z1,_z5,add_zero]
       have hrc : rCount (List.replicate m Move.r)=m:=by simp [rCount]
       rw [hrc,show rCount v+m+p.t*sCount v=(rCount v+p.t*sCount v)+m by omega]
       have hph0 : (rCount v+p.t*sCount v) % p.d=(1+p.t*i0) % p.d:=by
         rw [hphase];change (1+p.t*k) % (p.t*p.D)=(1+p.t*i0) % (p.t*p.D)
         exact (_j129 p.D p.t k (by omega)).symm
       rw [Nat.add_mod,hph0,← Nat.add_mod]
       congr 1;omega
     rw [_j54 _ hph_m]
     exact _j190 hT hi0_lt (by omega) hm
 rw [hcols p.t le_rfl]
 simp only [List.append_assoc]
 congr 1
 have hrange : List.range p.t=List.range (p.t - 2)++[p.t - 2,p.t - 1]:=by
   have ht2 : p.t=(p.t - 2)+1+1:=by omega
   conv_lhs => rw [ht2]
   rw [List.range_succ,List.range_succ,List.append_assoc]
   simp [show p.t - 2+1=p.t - 1 by omega]
 rw [hrange,List.map_append,List.flatten_append]
 have hfree_eq : ((List.range (p.t - 2)).map fun j =>
     List.ofFn fun x : Fin (p.t+1) => _q1 L seed i0 (j+1) x.val).flatten =
     _q9 L seed i0:=by
   have hflen : (_q9 L seed i0).length=(p.t - 2)*p.h:=_j76 L seed hi0
   have hlen_n_fn : ∀ n,(((List.range n).map fun j =>
       List.ofFn fun x : Fin (p.t+1) => _q1 L seed i0 (j+1) x.val).flatten).length =
       n*p.h:=by
     intro n;induction n with
     | zero => simp
     | succ n ihn =>
       rw [List.range_succ,List.map_append,List.map_singleton,List.flatten_append,
           List.flatten_singleton,List.length_append,ihn,List.length_ofFn]
       change n*(p.t+1)+(p.t+1)=(n+1)*(p.t+1);ring
   apply List.ext_getElem?
   intro idx
   have hlen_lhs:=hlen_n_fn (p.t - 2)
   by_cases hlt : idx < (p.t - 2)*p.h
   · have hpos : 0 < p.h:=by unfold DimParams.h;omega
     set q:=idx / p.h
     set r:=idx % p.h
     have hq : q < p.t - 2:=(Nat.div_lt_iff_lt_mul hpos).mpr (by simpa [mul_comm] using hlt)
     have hr : r < p.h:=Nat.mod_lt idx hpos
     have hqr : q*p.h+r=idx:=by rw [mul_comm];exact Nat.div_add_mod idx p.h
     have hget_lhs : ∀ n (hn : q < n),
         (((List.range n).map fun j =>
           List.ofFn fun x : Fin (p.t+1) => _q1 L seed i0 (j+1) x.val).flatten)[q*p.h+r]? =
         some (_q1 L seed i0 (q+1) r):=by
       intro n
       induction n with
       | zero => intro h;exact absurd h (Nat.not_lt_zero _)
       | succ n ihn =>
         intro hqn
         rw [List.range_succ,List.map_append,List.map_singleton,List.flatten_append,
             List.flatten_singleton]
         have hlen_n:=hlen_n_fn n
         by_cases hlt_n : q < n
         · have hidx_lt : q*p.h+r < n*p.h:=by
             have hle : (q+1)*p.h ≤ n*p.h:=Nat.mul_le_mul_right p.h hlt_n
             have heq : (q+1)*p.h=q*p.h+p.h:=by ring
             linarith
           rw [List.getElem?_append_left (by rw [hlen_n];exact hidx_lt)]
           exact ihn hlt_n
         · have hqn_eq : q=n:=by omega
           subst hqn_eq
           have hr' : r < p.t+1:=hr
           rw [List.getElem?_append_right (by rw [hlen_n];omega),hlen_n,
               Nat.add_sub_cancel_left,List.getElem?_eq_getElem (by rw [List.length_ofFn];exact hr'),
               List.getElem_ofFn]
     rw [← hqr,hget_lhs (p.t - 2) hq,List.getElem?_eq_getElem (by rw [hflen,hqr];exact hlt)]
     congr 1
     have h1 : q+1 ≠ (dimOf L seed).t - 1:=by change q+1 ≠ p.t - 1;omega
     have h2 : q+1 ≠ (dimOf L seed).t:=by change q+1 ≠ p.t;omega
     unfold _q1
     simp only [h1,h2,hi0_E,hlive,↓reduceIte,Bool.true_eq_false,Nat.add_sub_cancel]
     exact List.getD_eq_getElem _ _ (by change q*p.h+r < (_q9 L seed i0).length;rw [hflen,hqr];exact hlt)
   · rw [List.getElem?_eq_none (by rw [hlen_lhs];omega),
         List.getElem?_eq_none (by rw [hflen];omega)]
 rw [hfree_eq]
 congr 1
 simp only [List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,List.append_nil]
 congr 1
 · apply List.ext_getElem?
   intro x
   by_cases hx : x < p.t+1
   · rw [List.getElem?_eq_getElem (by rw [List.length_ofFn];exact hx),
         List.getElem?_eq_getElem (by rw [_j63];exact hx)]
     simp only [List.getElem_ofFn,slab,List.getElem_replicate,Option.some.injEq]
     rw [show p.t - 2+1=p.t - 1 by omega]
     exact hT.col_penult i0 hi0 x hx
   · rw [List.getElem?_eq_none (by rw [List.length_ofFn];omega),
         List.getElem?_eq_none (by rw [_j63];omega)]
 · apply List.ext_getElem?
   intro x
   by_cases hx : x < p.t+1
   · rw [List.getElem?_eq_getElem (by rw [List.length_ofFn];exact hx),
         List.getElem?_eq_getElem (by rw [_j16];exact hx)]
     simp only [List.getElem_ofFn,mesh,Option.some.injEq]
     rw [show p.t - 1+1=p.t by omega]
     exact hT.col_last_mesh i0 hi0 (by omega) hi0_H x hx
   · rw [List.getElem?_eq_none (by rw [List.length_ofFn];omega),
         List.getElem?_eq_none (by rw [_j16];omega)]
theorem _j60 {D t : ℕ} {A : ℕ → ℕ → ℕ → Bool} (hT : _j22 D t A)
   {v : List Move} (hvne : v ≠ []) {k : ℕ}
   (hphase : (rCount v+t*sCount v) % (t*D)=(t*k) % (t*D)) :
   ∃ ex,_j4 (t*D) (T_out t (buildW D t A) (v++[.s])) =
     _j4 (t*D) (T_out t (buildW D t A) v)++ex ∧ ∀ b ∈ ex,b=true:=by
 have ht:=hT.ht;have hD:=hT.hDpos
 have hd : 2 ≤ t*D:=by nlinarith
 have hW : (buildW D t A).length=(t+1)*(t*D) - t - 1:=_v1 D t A
 refine ⟨_q7 (t*D) (rCount v+t*sCount v) (_q6 t (buildW D t A) .s),
   _j26 hW hd (by omega) hvne .s,?_⟩
 have hph' : (rCount v+t*sCount v) % (t*D)=(t*(k % D)) % (t*D):=by
   rw [hphase,_j165]
 rw [_j54 _ hph']
 exact _j222 hT (Nat.mod_lt k (by omega))
theorem _j96 {D t : ℕ} {A : ℕ → ℕ → ℕ → Bool} (hT : _j22 D t A)
   {v : List Move} (hvne : v ≠ []) {k : ℕ} (he : _j34 (k % 32)=true)
   (hphase : (rCount v+t*sCount v) % (t*D)=(t*k) % (t*D)) :
   ∃ ex,_j4 (t*D) (T_out t (buildW D t A) (v++List.replicate t .r)) =
     _j4 (t*D) (T_out t (buildW D t A) v)++ex ∧ ∀ b ∈ ex,b=true:=by
 have ht:=hT.ht;have hD:=hT.hDpos
 have hd : 2 ≤ t*D:=by nlinarith
 have hW : (buildW D t A).length=(t+1)*(t*D) - t - 1:=_v1 D t A
 have he' : _j34 ((k % D) % 32)=true:=by rw [_k7 hT.hD32];exact he
 suffices ∀ m ≤ t,∃ ex,_j4 (t*D) (T_out t (buildW D t A) (v++List.replicate m .r)) =
     _j4 (t*D) (T_out t (buildW D t A) v)++ex ∧ ∀ b ∈ ex,b=true from this t le_rfl
 intro m
 induction m with
 | zero => intro _;exact ⟨[],by simp,by simp⟩
 | succ m ih =>
   intro hm
   obtain ⟨ex,hex,hall⟩:=ih (by omega)
   rw [List.replicate_succ',← List.append_assoc,
       _j26 hW hd (by omega) (by simp [hvne]) .r,hex,List.append_assoc]
   refine ⟨ex++_,rfl,?_⟩
   intro b hb
   rcases List.mem_append.mp hb with hb1 | hb2
   · exact hall b hb1
   · have hph_m : (rCount (v++List.replicate m Move.r)+t*sCount (v++List.replicate m Move.r)) % (t*D) =
         (t*(k % D)+m) % (t*D):=by
       rw [_z2,_z1,_z5,add_zero]
       have hrc : rCount (List.replicate m Move.r)=m:=by simp [rCount]
       rw [hrc,show rCount v+m+t*sCount v=(rCount v+t*sCount v)+m by omega]
       rw [Nat.add_mod,hphase,← _j165,← Nat.add_mod]
     rw [_j54 _ hph_m] at hb2
     exact _j84 hT (Nat.mod_lt k (by omega)) he' (by omega) b hb2
theorem _j104 {D t : ℕ} {A : ℕ → ℕ → ℕ → Bool} (hT : _j22 D t A)
   {v : List Move} (hvne : v ≠ []) {p : ℕ} (he : _j34 (p % 32)=true)
   (hphase : (rCount v+t*sCount v) % (t*D)=(1+t*p) % (t*D)) :
   ∃ ex,_j4 (t*D) (T_out t (buildW D t A) (v++List.replicate (t - 1) .r)) =
     _j4 (t*D) (T_out t (buildW D t A) v)++ex ∧
     (∀ b ∈ ex,b=true) ∧
     (rCount (v++List.replicate (t - 1) .r)+t*sCount (v++List.replicate (t - 1) .r)) % (t*D) =
       (t*(p+1)) % (t*D):=by
 have ht:=hT.ht;have hD:=hT.hDpos
 have hd : 2 ≤ t*D:=by nlinarith
 have hW : (buildW D t A).length=(t+1)*(t*D) - t - 1:=_v1 D t A
 have he' : _j34 ((p % D) % 32)=true:=by rw [_k7 hT.hD32];exact he
 have hmain : ∀ m ≤ t - 1,∃ ex,
     _j4 (t*D) (T_out t (buildW D t A) (v++List.replicate m .r)) =
       _j4 (t*D) (T_out t (buildW D t A) v)++ex ∧ ∀ b ∈ ex,b=true:=by
   intro m
   induction m with
   | zero => intro _;exact ⟨[],by simp,by simp⟩
   | succ m ih =>
     intro hm
     obtain ⟨ex,hex,hall⟩:=ih (by omega)
     rw [List.replicate_succ',← List.append_assoc,
         _j26 hW hd (by omega) (by simp [hvne]) .r,hex,List.append_assoc]
     refine ⟨ex++_,rfl,?_⟩
     intro b hb
     rcases List.mem_append.mp hb with hb1 | hb2
     · exact hall b hb1
     · have hph_m : (rCount (v++List.replicate m Move.r)+t*sCount (v++List.replicate m Move.r)) % (t*D) =
           (t*(p % D)+(m+1)) % (t*D):=by
         rw [_z2,_z1,_z5,add_zero]
         have hrc : rCount (List.replicate m Move.r)=m:=by simp [rCount]
         rw [hrc,show rCount v+m+t*sCount v=(rCount v+t*sCount v)+m by omega]
         rw [Nat.add_mod,hphase,← _j129 D t p (by omega),← Nat.add_mod]
         congr 1;omega
       rw [_j54 _ hph_m] at hb2
       exact _j84 hT (Nat.mod_lt p (by omega)) he' (by omega) b hb2
 obtain ⟨ex,hex,hall⟩:=hmain (t - 1) le_rfl
 refine ⟨ex,hex,hall,?_⟩
 rw [_z2,_z1,_z5,add_zero]
 have hrc : rCount (List.replicate (t - 1) Move.r)=t - 1:=by simp [rCount]
 rw [hrc,show rCount v+(t - 1)+t*sCount v=(rCount v+t*sCount v)+(t - 1) by omega]
 rw [Nat.add_mod,hphase,← Nat.add_mod]
 congr 1
 have : 1+t*p+(t - 1)=t*(p+1):=by
   have : t*(p+1)=t*p+t:=by ring
   omega
 exact this
def _j121 (t A : ℕ) : Prop:=A=0 ∨ (3 ≤ A ∧ A ≤ t - 3)
def _j42 (A : ℕ) (hasHole : Bool) (carry : List Bool) : Prop :=
 carry.length=A ∧ (hasHole=true → A ≠ 0 → ∃ e < A,carry[e]?=some false)
theorem _j103 {D t k A : ℕ} {hasHole : Bool} {carry : List Bool}
   (ht : 10 ≤ t) (hA : _j121 t A) (hc : carry.length=A) :
   ∃ blk carry',
     carry++mesh t=blk++carry' ∧
     _j82 D t k .Y blk ∧
     (A=0 → _j100 t blk) ∧
     _j42 A true carry':=by
 have hAle_t : A ≤ t:=by rcases hA with rfl | ⟨_,_⟩ <;> omega
 have hAle : A ≤ t+1:=by omega
 set blk:=carry++(mesh t).take (t+1 - A)
 set carry':=(mesh t).drop (t+1 - A)
 have hsplit : carry++mesh t=blk++carry':=by
   simp only [blk,carry',List.append_assoc,List.take_append_drop]
 have hblk_len : blk.length=t+1:=by
   simp [blk,_j16,hc];omega
 have hland : blk[t]?=some true:=by
   simp only [blk]
   rw [List.getElem?_append_right (by rw [hc];exact hAle_t),hc,
       List.getElem?_take_of_lt (by omega),
       List.getElem?_eq_getElem (by rw [_j16];omega)]
   simp only [mesh,List.getElem_ofFn,Option.some.injEq,decide_eq_true_eq]
   rcases hA with rfl | ⟨_,_⟩ <;> omega
 have hholeA : blk[A]?=some false:=by
   simp only [blk]
   rw [List.getElem?_append_right (by rw [hc]),hc,Nat.sub_self,
       List.getElem?_take_of_lt (by omega),
       List.getElem?_eq_getElem (by rw [_j16];omega)]
   simp [mesh]
 refine ⟨blk,carry',hsplit,⟨⟨hblk_len,hland⟩,Or.inr ⟨A,by rcases hA with rfl | ⟨_,_⟩ <;> omega,hholeA⟩⟩,?_,?_⟩
 · intro hA0
   subst hA0
   have hcnil : carry=[]:=List.eq_nil_of_length_eq_zero hc
   have hblk_eq : blk=mesh t:=by
     simp only [blk,hcnil,List.nil_append,Nat.sub_zero]
     exact List.take_of_length_le (by rw [_j16])
   refine ⟨hblk_len,hland,?_,?_,?_⟩
   · rw [hblk_eq,List.getElem?_eq_getElem (by rw [_j16];omega)]
     simp only [mesh,List.getElem_ofFn,Option.some.injEq,decide_eq_false_iff_not];omega
   · rw [hblk_eq,List.getElem?_eq_getElem (by rw [_j16];omega)]
     simp only [mesh,List.getElem_ofFn,Option.some.injEq,decide_eq_false_iff_not];omega
   · rw [hblk_eq,List.getElem?_eq_getElem (by rw [_j16];omega)]
     simp only [mesh,List.getElem_ofFn,Option.some.injEq,decide_eq_false_iff_not];omega
 · refine ⟨by simp [carry',_j16];omega,?_⟩
   intro _ hAne0
   have h3 : 3 ≤ A ∧ A ≤ t - 3:=by rcases hA with rfl | h;exact absurd rfl hAne0;exact h
   refine ⟨A - 3,by omega,?_⟩
   rw [List.getElem?_drop,List.getElem?_eq_getElem (by rw [_j16];omega)]
   simp only [mesh,List.getElem_ofFn,Option.some.injEq,decide_eq_false_iff_not]
   omega
theorem _j51 {D t k A : ℕ} {hasHole : Bool} {carry : List Bool}
   (ht : 10 ≤ t) (hA : _j121 t A) (hc : _j42 A hasHole carry)
   (hguard : (A ≠ 0 → hasHole=true) ∧ (A=0 → isLive (k % D)=false)) :
   ∃ blk carry',
     carry++slab t=blk++carry' ∧
     _j82 D t k .Y blk ∧
     _j42 A false carry':=by
 have hAle_t : A ≤ t:=by rcases hA with rfl | ⟨_,_⟩ <;> omega
 have hAle : A ≤ t+1:=by omega
 set blk:=carry++(slab t).take (t+1 - A)
 set carry':=(slab t).drop (t+1 - A)
 have hsplit : carry++slab t=blk++carry':=by
   simp only [blk,carry',List.append_assoc,List.take_append_drop]
 have hblk_len : blk.length=t+1:=by simp [blk,_j63,hc.1];omega
 have hland : blk[t]?=some true:=by
   simp only [blk]
   rw [List.getElem?_append_right (by rw [hc.1];exact hAle_t),hc.1,
       List.getElem?_take_of_lt (by omega),
       List.getElem?_eq_getElem (by rw [_j63];omega)]
   simp [slab]
 have hstrict : isLive (k % D)=false ∨ ∃ e ≤ t - 3,blk[e]?=some false:=by
   by_cases hA0 : A=0
   · exact Or.inl (hguard.2 hA0)
   · right
     obtain ⟨e,heA,hce⟩:=hc.2 (hguard.1 hA0) hA0
     refine ⟨e,by rcases hA with rfl | ⟨_,_⟩ <;> omega,?_⟩
     rw [List.getElem?_append_left (by rw [hc.1];exact heA)]
     exact hce
 refine ⟨blk,carry',hsplit,⟨⟨hblk_len,hland⟩,hstrict⟩,⟨by simp [carry',_j63];omega,by simp⟩⟩
theorem _j198 {t k A : ℕ} {carry : List Bool} (hA : A ≤ t) (hc : carry.length=A) :
   ∃ blk carry',
     carry++slab t=blk++carry' ∧
     _j88 t k .Y blk ∧
     carry'.length=A:=by
 set blk:=carry++(slab t).take (t+1 - A)
 set carry':=(slab t).drop (t+1 - A)
 refine ⟨blk,carry',by simp only [blk,carry',List.append_assoc,List.take_append_drop],?_,by simp [carry',_j63];omega⟩
 refine ⟨by simp [blk,_j63,hc];omega,?_⟩
 rw [List.getElem?_append_right (by omega),hc,
     List.getElem?_take_of_lt (by omega),
     List.getElem?_eq_getElem (by rw [_j63];omega)]
 simp [slab]
theorem _j199 {t k A : ℕ} {carry : List Bool} (ht : 10 ≤ t)
   (hA : _j121 t A) (hc : carry.length=A) :
   ∃ blk carry',
     carry++mesh t=blk++carry' ∧
     _j88 t k .Y blk ∧
     carry'.length=A:=by
 obtain ⟨blk,carry',hsp,hst,_,hc'⟩:=_j103 (D:=32) (k:=k) (hasHole:=false) ht hA hc
 exact ⟨blk,carry',hsp,hst.1,hc'.1⟩
theorem _j223 {D t : ℕ} (ht : 10 ≤ t) :
   ∀ (k : ℕ) (inP : Bool) (cs : List Cmd),
     (cs=[] → inP=false) →
     (inP=true → cs.head? ≠ some .X) →
     cs.getLast? ≠ some .X →
     (∀ idx < cs.length,cs[idx]?=some .X → isS ((k+idx) % 32)=true) →
     (∀ idx,idx+1 < cs.length → cs[idx]?=some .X → cs[idx+1]? ≠ some .X) →
     StrictSeg D t k inP false cs (_j20 t cs):=by
 intro k inP cs
 induction cs generalizing k inP with
 | nil =>
   intro hnil _ _ _ _
   rw [hnil rfl]
   exact StrictSeg.nil k false
 | cons c cs ih =>
   intro _ hinP hlast hS hnoAdj
   cases c with
   | X =>
     have hinPf : inP=false:=by
       cases inP
       · rfl
       · exfalso;exact hinP rfl rfl
     subst hinPf
     have hcs_ne : cs ≠ []:=by
       intro h;subst h;exact hlast rfl
     have hhead_ne : cs.head? ≠ some .X:=by
       cases hcs : cs with
       | nil => exact absurd hcs hcs_ne
       | cons c1 cs1 =>
         have h1:=hnoAdj 0 (by simp [hcs]) (by simp)
         simpa [hcs] using h1
     have hlast' : cs.getLast? ≠ some .X:=by
       rwa [List.getLast?_cons_of_ne_nil hcs_ne] at hlast
     have hwb : _j88 t k .X (List.replicate t true) :=
       ⟨by simp,by simpa using hS 0 (by simp) (by simp),by intro b hb;exact List.eq_of_mem_replicate hb⟩
     refine StrictSeg.cons_X hwb (ih (k+1) true (fun h => absurd h hcs_ne) (fun _ => hhead_ne) hlast' ?_ ?_)
     · intro idx hidx hget
       have h1:=hS (idx+1) (by simp;omega) (by simpa using hget)
       rwa [show k+(idx+1)=k+1+idx by omega] at h1
     · intro idx hidx hget
       have h1:=hnoAdj (idx+1) (by simp;omega) (by simpa using hget)
       simpa using h1
   | Y =>
     have hblk : List.replicate t false++[true]=List.replicate t false++[true]:=rfl
     have hlen : (List.replicate t false++[true]).length=t+1:=by simp
     have hland : (List.replicate t false++[true])[t]?=some true:=by
       rw [List.getElem?_append_right (by simp),List.length_replicate,Nat.sub_self];rfl
     have hhole : ∀ e < t,(List.replicate t false++[true])[e]?=some false:=by
       intro e he
       rw [List.getElem?_append_left (by simp;exact he),List.getElem?_replicate]
       simp [he]
     have hsb : _j82 D t k .Y (List.replicate t false++[true]) :=
       ⟨⟨hlen,hland⟩,Or.inr ⟨0,by omega,hhole 0 (by omega)⟩⟩
     have hprec : _j100 t (List.replicate t false++[true]) :=
       ⟨hlen,hland,hhole 0 (by omega),hhole (t - 2) (by omega),hhole (t - 1) (by omega)⟩
     have hlast' : cs.getLast? ≠ some .X:=by
       cases hcs : cs with
       | nil => simp
       | cons c1 cs1 =>
         rw [← hcs];rwa [List.getLast?_cons_of_ne_nil (by simp [hcs])] at hlast
     refine StrictSeg.cons_Y hsb (fun _ => hprec) (ih (k+1) false (fun _ => rfl) (by simp) hlast' ?_ ?_)
     · intro idx hidx hget
       have h1:=hS (idx+1) (by simp;omega) (by simpa using hget)
       rwa [show k+(idx+1)=k+1+idx by omega] at h1
     · intro idx hidx hget
       have h1:=hnoAdj (idx+1) (by simp;omega) (by simpa using hget)
       simpa using h1
theorem _j197 {D t k A B' : ℕ} {cs : List Cmd} {carry : List Bool}
   (ht : 10 ≤ t) (hA : _j121 t A) (hB : _j121 t B') (hc : carry.length=A)
   (hhead : cs.head?=some .Y) (hlast : cs.getLast? ≠ some .X)
   (hS : ∀ idx < cs.length,cs[idx]?=some .X → isS ((k+idx) % 32)=true)
   (hnoAdj : ∀ idx,idx+1 < cs.length → cs[idx]?=some .X → cs[idx+1]? ≠ some .X) :
   ∃ segBits carry',
     carry++_q5 t A B' cs=segBits++carry' ∧
     StrictSeg D t k false false cs segBits ∧
     _j42 B' true carry':=by
 cases cs with
 | nil => simp at hhead
 | cons c0 csRest =>
   simp only [List.head?_cons,Option.some.injEq] at hhead
   subst hhead
   have hAle : A ≤ t - 3:=by rcases hA with rfl | ⟨_,_⟩ <;> omega
   set b0:=carry++List.replicate (t - A) false++[true]
   set segRest:=_j20 t csRest
   set carry':=List.replicate B' false
   have hsplit : carry++_q5 t A B' (.Y :: csRest)=(b0++segRest)++carry':=by
     simp [_q5,b0,segRest,carry',List.append_assoc]
   have hb0_len : b0.length=t+1:=by simp [b0,hc];omega
   have hb0_land : b0[t]?=some true:=by
     simp only [b0]
     have h1 : (carry++List.replicate (t - A) false).length=t:=by simp [hc];omega
     rw [List.getElem?_append_right (by omega),h1,Nat.sub_self];rfl
   have hb0_hole : b0[A]?=some false:=by
     simp only [b0]
     rw [List.append_assoc,List.getElem?_append_right (by omega),hc,Nat.sub_self,
         List.getElem?_append_left (by simp;omega),List.getElem?_replicate]
     simp [show 0 < t - A by omega]
   have hsb0 : _j82 D t k .Y b0:=⟨⟨hb0_len,hb0_land⟩,Or.inr ⟨A,hAle,hb0_hole⟩⟩
   have hlast' : csRest.getLast? ≠ some .X:=by
     cases hcs : csRest with
     | nil => simp
     | cons _ _ => rw [← hcs];rwa [List.getLast?_cons_of_ne_nil (by simp [hcs])] at hlast
   have hrest:=_j223 (D:=D) ht (k+1) false csRest (fun _ => rfl) (by simp) hlast'
     (fun idx hidx hget => by
       have h1:=hS (idx+1) (by simp;omega) (by simpa using hget)
       rwa [show k+(idx+1)=k+1+idx by omega] at h1)
     (fun idx hidx hget => by
       have h1:=hnoAdj (idx+1) (by simp;omega) (by simpa using hget)
       simpa using h1)
   refine ⟨b0++segRest,carry',hsplit,StrictSeg.cons_Y hsb0 (by simp) hrest,?_⟩
   refine ⟨by simp [carry'],?_⟩
   intro _ hBne
   refine ⟨0,by omega,by simp [carry',Nat.pos_of_ne_zero hBne]⟩
def _x3 (t off : ℕ) (bs : List Bool) : List Bool :=
 List.ofFn fun idx : Fin bs.length =>
   if (off+idx.val) % (t+1)=0 then true else bs[idx.val]
theorem _j87 (t : ℕ) (bs : List Bool) :
   _v2 t bs=_x3 t 0 bs:=by
 simp [_v2,_x3]
theorem _x2 (t off : ℕ) (bs : List Bool) :
   (_x3 t off bs).length=bs.length:=by
 simp [_x3]
theorem _j75 (t off : ℕ) (b1 b2 : List Bool) :
   _x3 t off (b1++b2)=_x3 t off b1++_x3 t (off+b1.length) b2:=by
 apply List.ext_getElem?
 intro idx
 by_cases hlt : idx < b1.length+b2.length
 · rw [List.getElem?_eq_getElem (by rw [_x2,List.length_append];exact hlt)]
   by_cases h1 : idx < b1.length
   · rw [List.getElem?_append_left (by rw [_x2];exact h1),
         List.getElem?_eq_getElem (by rw [_x2];exact h1)]
     simp [_x3,List.getElem_append_left h1]
   · rw [List.getElem?_append_right (by rw [_x2];omega)]
     simp only [_x2]
     rw [List.getElem?_eq_getElem (by rw [_x2];omega)]
     simp only [_x3,List.getElem_ofFn,Option.some.injEq]
     rw [show off+b1.length+(idx - b1.length)=off+idx by omega,
         List.getElem_append_right (by omega)]
 · rw [List.getElem?_eq_none (by rw [_x2,List.length_append];omega),
       List.getElem?_eq_none (by simp [_x2];omega)]
theorem _j130 (t off n : ℕ) :
   _x3 t off (List.replicate n true)=List.replicate n true:=by
 apply List.ext_getElem?
 intro idx
 by_cases h : idx < n
 · rw [List.getElem?_eq_getElem (by simp [_x3];exact h),
       List.getElem?_eq_getElem (by simp;exact h)]
   simp [_x3]
 · rw [List.getElem?_eq_none (by simp [_x3];omega),
       List.getElem?_eq_none (by simp;omega)]
theorem _j108 {D t : ℕ} (ht : 10 ≤ t) :
   ∀ (k off m' : ℕ) (inP : Bool) (cs : List Cmd),
     (off+m') % (t+1)=0 →
     m'+cs.count .X ≤ t - 3 →
     (inP=true → 1 ≤ m') →
     (cs=[] → inP=false) →
     (inP=true → cs.head? ≠ some .X) →
     cs.getLast? ≠ some .X →
     (∀ idx < cs.length,cs[idx]?=some .X → isS ((k+idx) % 32)=true) →
     (∀ idx,idx+1 < cs.length → cs[idx]?=some .X → cs[idx+1]? ≠ some .X) →
     StrictSeg D t k inP false cs (_x3 t off (_j20 t cs)):=by
 intro k off m' inP cs
 induction cs generalizing k off m' inP with
 | nil =>
   intro _ _ _ hnil _ _ _ _
   rw [hnil rfl]
   exact StrictSeg.nil k false
 | cons c cs ih =>
   intro hoff hm' hinPm _ hinP hlast hS hnoAdj
   cases c with
   | X =>
     have hinPf : inP=false:=by cases inP;rfl;exact absurd rfl (hinP rfl)
     subst hinPf
     have hcs_ne : cs ≠ []:=by intro h;subst h;exact hlast rfl
     have hhead_ne : cs.head? ≠ some .X:=by
       cases hcs : cs with
       | nil => exact absurd hcs hcs_ne
       | cons c1 cs1 => simpa [hcs] using hnoAdj 0 (by simp [hcs]) (by simp)
     have hlast' : cs.getLast? ≠ some .X:=by rwa [List.getLast?_cons_of_ne_nil hcs_ne] at hlast
     simp only [_j20,_j75,_j130,List.length_replicate]
     have hwb : _j88 t k .X (List.replicate t true) :=
       ⟨by simp,by simpa using hS 0 (by simp) (by simp),by intro b hb;exact List.eq_of_mem_replicate hb⟩
     have hoff' : (off+t+(m'+1)) % (t+1)=0:=by
       rw [show off+t+(m'+1)=(off+m')+(t+1) by omega,Nat.add_mod_right];exact hoff
     have hm'' : (m'+1)+cs.count .X ≤ t - 3:=by simp [List.count_cons] at hm';omega
     refine StrictSeg.cons_X hwb (ih (k+1) (off+t) (m'+1) true hoff' hm'' (by omega)
       (fun h => absurd h hcs_ne) (fun _ => hhead_ne) hlast' ?_ ?_)
     · intro idx hidx hget
       have h1:=hS (idx+1) (by simp;omega) (by simpa using hget)
       rwa [show k+(idx+1)=k+1+idx by omega] at h1
     · intro idx hidx hget
       simpa using hnoAdj (idx+1) (by simp;omega) (by simpa using hget)
   | Y =>
     have hsplit_Y : _x3 t off (_j20 t (.Y :: cs)) =
         _x3 t off (List.replicate t false++[true]) ++
         _x3 t (off+(t+1)) (_j20 t cs):=by
       simp only [_j20]
       rw [List.append_assoc,← List.append_assoc (List.replicate t false) [true],_j75]
       simp
     rw [hsplit_Y]
     set b1:=_x3 t off (List.replicate t false++[true])
     have hb1_len : b1.length=t+1:=by simp [b1,_x2]
     have hb1_land : b1[t]?=some true:=by
       rw [List.getElem?_eq_getElem (by rw [hb1_len];omega)]
       simp only [b1,_x3,List.getElem_ofFn,Option.some.injEq]
       split_ifs
       · rfl
       · rw [List.getElem_append_right (by simp)];simp
     have hb1_hole : ∀ e < t,(off+e) % (t+1) ≠ 0 → b1[e]?=some false:=by
       intro e he hne
       rw [List.getElem?_eq_getElem (by rw [hb1_len];omega)]
       simp only [b1,_x3,List.getElem_ofFn,hne,↓reduceIte,Option.some.injEq]
       rw [List.getElem_append_left (by simp;exact he)];simp
     have hmod_ne : ∀ e < t,e ≠ m' → (off+e) % (t+1) ≠ 0:=by
       intro e he hne h0
       have h1 : (off+m') % (t+1)=(off+e) % (t+1):=by rw [hoff,h0]
       have hm_lt : m' < t+1:=by omega
       have h2 : (m'+off) % (t+1)=(e+off) % (t+1):=by simpa [add_comm] using h1
       have h3 : (m'+(off+m')) % (t+1)=(e+(off+m')) % (t+1):=by
         rw [show m'+(off+m')=(m'+off)+m' by omega,
             show e+(off+m')=(e+off)+m' by omega,
             Nat.add_mod (m'+off),Nat.add_mod (e+off),h2]
       rw [Nat.add_mod m',Nat.add_mod e,hoff,add_zero,add_zero,Nat.mod_mod,Nat.mod_mod,
           Nat.mod_eq_of_lt hm_lt,Nat.mod_eq_of_lt (by omega)] at h3
       exact hne h3.symm
     have hsb : _j82 D t k .Y b1:=by
       refine ⟨⟨hb1_len,hb1_land⟩,Or.inr ?_⟩
       by_cases hm0 : m'=0
       · exact ⟨1,by omega,hb1_hole 1 (by omega) (hmod_ne 1 (by omega) (by omega))⟩
       · exact ⟨0,by omega,hb1_hole 0 (by omega) (hmod_ne 0 (by omega) (by omega))⟩
     have hprec : inP=true → _j100 t b1:=by
       intro hin
       have hm1 : 1 ≤ m':=hinPm hin
       refine ⟨hb1_len,hb1_land,
         hb1_hole 0 (by omega) (hmod_ne 0 (by omega) (by omega)),
         hb1_hole (t - 2) (by omega) (hmod_ne (t - 2) (by omega) (by omega)),
         hb1_hole (t - 1) (by omega) (hmod_ne (t - 1) (by omega) (by omega))⟩
     have hlast' : cs.getLast? ≠ some .X:=by
       cases hcs : cs with
       | nil => simp
       | cons _ _ => rw [← hcs];rwa [List.getLast?_cons_of_ne_nil (by simp [hcs])] at hlast
     have hoff' : (off+(t+1)+m') % (t+1)=0:=by
       rw [show off+(t+1)+m'=(off+m')+(t+1) by omega,Nat.add_mod_right];exact hoff
     have hm'' : m'+cs.count .X ≤ t - 3:=by simp [List.count_cons] at hm';omega
     refine StrictSeg.cons_Y hsb hprec (ih (k+1) (off+(t+1)) m' false hoff' hm'' (by simp)
       (fun _ => rfl) (by simp) hlast' ?_ ?_)
     · intro idx hidx hget
       have h1:=hS (idx+1) (by simp;omega) (by simpa using hget)
       rwa [show k+(idx+1)=k+1+idx by omega] at h1
     · intro idx hidx hget
       simpa using hnoAdj (idx+1) (by simp;omega) (by simpa using hget)
theorem _j112 {D t k B' : ℕ} {cs : List Cmd}
   (ht : 10 ≤ t) (hB1 : 3 ≤ B') (hB2 : B' ≤ t - 3)
   (hhead : cs.head?=some .Y) (hlast : cs.getLast? ≠ some .X)
   (hcntX : cs.count .X ≤ t - 3)
   (hlen_eq : (_q5 t 0 B' cs).length=(t - 2)*(t+1))
   (hS : ∀ idx < cs.length,cs[idx]?=some .X → isS ((k+idx) % 32)=true)
   (hnoAdj : ∀ idx,idx+1 < cs.length → cs[idx]?=some .X → cs[idx+1]? ≠ some .X) :
   ∃ segBits carry',
     _v2 t (_q5 t 0 B' cs)=segBits++carry' ∧
     StrictSeg D t k false false cs segBits ∧
     _j42 B' true carry':=by
 cases cs with
 | nil => simp at hhead
 | cons c0 csRest =>
   simp only [List.head?_cons,Option.some.injEq] at hhead
   subst hhead
   rw [_j87]
   simp only [_q5,Nat.sub_zero,List.append_assoc,_j75,
     List.length_append,List.length_replicate,List.length_singleton]
   set b0:=_x3 t 0 (List.replicate t false++[true])
   set segRest:=_x3 t (t+1) (_j20 t csRest)
   set carry':=_x3 t (t+1+(_j20 t csRest).length) (List.replicate B' false)
   have hsplit : b0++(segRest++carry')=(b0++segRest)++carry':=(List.append_assoc _ _ _).symm
   have hb0_len : b0.length=t+1:=by simp [b0,_x2]
   have hb0_land : b0[t]?=some true:=by
     rw [List.getElem?_eq_getElem (by rw [hb0_len];omega)]
     simp only [b0,_x3,List.getElem_ofFn,Option.some.injEq]
     split_ifs
     · rfl
     · rw [List.getElem_append_right (by simp)];simp
   have hb0_hole1 : b0[1]?=some false:=by
     rw [List.getElem?_eq_getElem (by rw [hb0_len];omega)]
     have h1 : (0+1) % (t+1) ≠ 0:=by rw [zero_add,Nat.mod_eq_of_lt (by omega)];omega
     simp only [b0,_x3,List.getElem_ofFn,h1,↓reduceIte,Option.some.injEq]
     rw [List.getElem_append_left (by simp;omega)];simp
   have hsb0 : _j82 D t k .Y b0:=⟨⟨hb0_len,hb0_land⟩,Or.inr ⟨1,by omega,hb0_hole1⟩⟩
   have hlast' : csRest.getLast? ≠ some .X:=by
     cases hcs : csRest with
     | nil => simp
     | cons _ _ => rw [← hcs];rwa [List.getLast?_cons_of_ne_nil (by simp [hcs])] at hlast
   have hcntX' : 0+csRest.count .X ≤ t - 3:=by simp [List.count_cons] at hcntX;omega
   have hrest:=_j108 (D:=D) ht (k+1) (t+1) 0 false csRest
     (by simp) hcntX' (by simp) (fun _ => rfl) (by simp) hlast'
     (fun idx hidx hget => by
       have h1:=hS (idx+1) (by simp;omega) (by simpa using hget)
       rwa [show k+(idx+1)=k+1+idx by omega] at h1)
     (fun idx hidx hget => by
       simpa using hnoAdj (idx+1) (by simp;omega) (by simpa using hget))
   refine ⟨b0++segRest,carry',?_,StrictSeg.cons_Y hsb0 (by simp) hrest,?_⟩
   · simp only [b0,segRest,carry',_j75,List.length_replicate,
       List.length_singleton,List.append_assoc,Nat.zero_add]
   · refine ⟨by simp [carry',_x2],?_⟩
     intro _ _
     refine ⟨B' - 1,by omega,?_⟩
     rw [List.getElem?_eq_getElem (by simp [carry',_x2];omega)]
     simp only [carry',_x3,List.getElem_ofFn,Option.some.injEq]
     have htot : t+1+(_j20 t csRest).length+B'=(t - 2)*(t+1):=by
       simp only [_q5,Nat.sub_zero,List.length_append,List.length_replicate,
         List.length_singleton] at hlen_eq
       omega
     have hne0 : (t+1+(_j20 t csRest).length+(B' - 1)) % (t+1) ≠ 0:=by
       have h1 : t+1+(_j20 t csRest).length+(B' - 1)=(t - 3)*(t+1)+t:=by
         have : (t - 2)*(t+1)=(t - 3)*(t+1)+(t+1):=by
           have : t - 2=(t - 3)+1:=by omega
           rw [this,Nat.add_mul,one_mul]
         omega
       rw [h1,mul_comm (t - 3),Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)]
       omega
     simp [hne0]
theorem _j221 {t k A B' : ℕ} {cs : List Cmd} {carry : List Bool}
   (hA : A ≤ t) (hc : carry.length=A) (hhead : cs.head?=some .Y)
   (hsum : _q8 t cs+B'=A+(t - 2)*(t+1))
   (hS : ∀ idx < cs.length,cs[idx]?=some .X → isS ((k+idx) % 32)=true) :
   ∃ segBits carry',
     carry++List.replicate ((t - 2)*(t+1)) true=segBits++carry' ∧
     WeakSeg t k cs segBits ∧
     carry'.length=B':=by
 cases cs with
 | nil => simp at hhead
 | cons c0 csRest =>
   simp only [List.head?_cons,Option.some.injEq] at hhead
   subst hhead
   have hrest_sum : _q8 t csRest+B'+(t+1 - A)=(t - 2)*(t+1):=by
     simp only [_q8,List.map_cons,List.sum_cons,_j52] at hsum ⊢;omega
   have hrep_split : List.replicate ((t - 2)*(t+1)) true =
       List.replicate (t+1 - A) true++List.replicate (_q8 t csRest) true ++
       List.replicate B' true:=by
     rw [← List.replicate_add,← List.replicate_add];congr 1;omega
   rw [hrep_split]
   set b0:=carry++List.replicate (t+1 - A) true
   have hb0 : _j88 t k .Y b0:=by
     refine ⟨by simp [b0,hc];omega,?_⟩
     simp only [b0]
     rw [List.getElem?_append_right (by rw [hc];exact hA),hc,List.getElem?_replicate]
     simp [show t - A < t+1 - A by omega]
   have hweak_all : ∀ k' (ds : List Cmd),
       (∀ idx < ds.length,ds[idx]?=some .X → isS ((k'+idx) % 32)=true) →
       WeakSeg t k' ds (List.replicate (_q8 t ds) true):=by
     intro k' ds
     induction ds generalizing k' with
     | nil => intro _;exact WeakSeg.nil k'
     | cons d ds ih =>
       intro hSd
       have hsites : _q8 t (d :: ds)=_j52 t d+_q8 t ds:=by simp [_q8]
       rw [hsites,List.replicate_add]
       refine WeakSeg.cons ?_ (ih (k'+1) fun idx hidx hget => by
         have h1:=hSd (idx+1) (by simp;omega) (by simpa using hget)
         rwa [show k'+(idx+1)=k'+1+idx by omega] at h1)
       cases d with
       | X => exact ⟨by simp [_j52],by simpa using hSd 0 (by simp) (by simp),
           fun b hb => List.eq_of_mem_replicate hb⟩
       | Y => exact ⟨by simp [_j52],by simp [_j52,List.getElem?_replicate]⟩
   have hrest:=hweak_all (k+1) csRest (fun idx hidx hget => by
     have h1:=hS (idx+1) (by simp;omega) (by simpa using hget)
     rwa [show k+(idx+1)=k+1+idx by omega] at h1)
   refine ⟨b0++List.replicate (_q8 t csRest) true,List.replicate B' true,?_,
     WeakSeg.cons hb0 hrest,by simp⟩
   simp [b0,List.append_assoc]
inductive LHits (L : _x6) : ℕ → List ℕ → Prop
 | hit {j : ℕ} {q : List ℕ} : LHits L j (L.target :: q)
 | step {j v : ℕ} {q : List ℕ} :
     v % L.P ≠ L.target →
     LHits L (j+1) (q++(L.table (v % L.P)).map (fun u => (u+j) % L.P)) →
     LHits L j (v :: q)
inductive Chunk : Type
 | blank
 | dummy
 | pulse (v : ℕ)
 deriving DecidableEq
def _k3 : Chunk → List Cmd
 | .blank => [.Y]
 | .dummy => [.X]
 | .pulse _ => pulseCmds
def _j0 (Q : List Chunk) : List Cmd :=
 (Q.map _k3).flatten
def _j236 (P D i : ℕ) : Chunk → Prop
 | .blank => True
 | .dummy => i % 32=3
 | .pulse v => v < P ∧ i % D=qConst*v
def _k8 (P D : ℕ) : ℕ → List Chunk → Prop
 | _,[] => True
 | i,ch :: rest => _j236 P D i ch ∧ _k8 P D (i+(_k3 ch).length) rest
def _j5 : List Chunk → List ℕ
 | [] => []
 | .pulse v :: rest => v :: _j5 rest
 | _ :: rest => _j5 rest
theorem _j59 : _j0 []=[]:=rfl
theorem _q0 (ch : Chunk) (Q : List Chunk) :
   _j0 (ch :: Q)=_k3 ch++_j0 Q:=rfl
theorem _j3 (Q1 Q2 : List Chunk) :
   _j0 (Q1++Q2)=_j0 Q1++_j0 Q2:=by simp [_j0]
theorem _q2 (Q1 Q2 : List Chunk) :
   _j5 (Q1++Q2)=_j5 Q1++_j5 Q2:=by
 induction Q1 with
 | nil => rfl
 | cons ch Q1 ih => cases ch <;> simp [_j5,ih]
theorem _j7 {P D i : ℕ} {Q1 Q2 : List Chunk}
   (h1 : _k8 P D i Q1)
   (h2 : _k8 P D (i+(_j0 Q1).length) Q2) :
   _k8 P D i (Q1++Q2):=by
 induction Q1 generalizing i with
 | nil => simpa [_j0] using h2
 | cons ch Q1 ih =>
   refine ⟨h1.1,ih h1.2 ?_⟩
   simpa [_q0,List.length_append,Nat.add_assoc] using h2
theorem _j2 (P D i n : ℕ) :
   _k8 P D i (List.replicate n .blank) ∧
   _j0 (List.replicate n .blank)=List.replicate n .Y ∧
   _j5 (List.replicate n .blank)=[]:=by
 induction n generalizing i with
 | zero => simp [_k8,_j0,_j5]
 | succ n ih =>
   obtain ⟨ha,hc,hp⟩:=ih (i+1)
   refine ⟨⟨trivial,ha⟩,?_,?_⟩
   · simp [List.replicate_succ,_q0,_k3,hc]
   · simp [List.replicate_succ,_j5,hp]
theorem _j148 (r : ℕ) (hr : r ≤ 19) :
   _x5 r =
     List.replicate r .Y++[.X] ++
     _j6 4095 (List.replicate 31 .Y++[.X]) ++
     List.replicate (159 - r) .Y:=by
 have hrep_len : (_j6 4095 (List.replicate 31 Cmd.Y++[.X])).length=4095*32:=by
   simp [_x7]
 have hrep_get : ∀ m (j : ℕ),j < m*32 →
     (_j6 m (List.replicate 31 Cmd.Y++[.X]))[j]? =
     some (if j % 32=31 then Cmd.X else Cmd.Y):=by
   intro m
   induction m with
   | zero => intro j hj;omega
   | succ m ih =>
     intro j hj
     rw [show _j6 (m+1) (List.replicate 31 Cmd.Y++[.X]) =
         (List.replicate 31 Cmd.Y++[.X])++_j6 m (List.replicate 31 Cmd.Y++[.X]) from rfl]
     by_cases h32 : j < 32
     · rw [List.getElem?_append_left (by simp;exact h32)]
       by_cases h31 : j < 31
       · rw [List.getElem?_append_left (by simp;exact h31),List.getElem?_replicate]
         have hmod : j % 32 ≠ 31:=by rw [Nat.mod_eq_of_lt h32];omega
         simp [h31,hmod]
       · have hj31 : j=31:=by omega
         subst hj31
         rw [List.getElem?_append_right (by simp),List.length_replicate,Nat.sub_self];rfl
     · rw [List.getElem?_append_right (by simp;omega)]
       simp only [List.length_append,List.length_replicate,List.length_singleton]
       rw [ih (j - 32) (by omega)]
       congr 2
       have : (j - 32) % 32=j % 32:=by
         have h1 : j=(j - 32)+32:=by omega
         conv_rhs => rw [h1,Nat.add_mod_right]
       rw [this]
 apply List.ext_getElem?
 intro idx
 have hlen_rhs : (List.replicate r Cmd.Y++[Cmd.X] ++
     _j6 4095 (List.replicate 31 Cmd.Y++[Cmd.X])++List.replicate (159 - r) Cmd.Y).length=qConst:=by
   simp only [List.length_append,List.length_replicate,List.length_singleton,hrep_len,qConst];omega
 by_cases hlt : idx < qConst
 · rw [List.getElem?_eq_getElem (by rw [_k4];exact hlt)]
   simp only [_x5,List.getElem_ofFn]
   by_cases h1 : idx < r
   · rw [List.append_assoc,List.append_assoc,List.getElem?_append_left (by simp;exact h1),
         List.getElem?_replicate]
     simp [h1,show ¬ r ≤ idx by omega]
   · by_cases h2 : idx=r
     · subst h2
       rw [List.append_assoc,List.append_assoc,
           List.getElem?_append_right (by simp),List.length_replicate,Nat.sub_self]
       simp [show idx < 131041+idx by omega]
     · by_cases h3 : idx < 131041+r
       · rw [List.append_assoc,
             List.getElem?_append_right (by simp;omega),
             List.getElem?_append_left (by simp only [List.length_append,List.length_replicate,List.length_singleton,hrep_len];omega)]
         simp only [List.length_append,List.length_replicate,List.length_singleton]
         rw [hrep_get 4095 (idx - (r+1)) (by omega)]
         congr 1
         have hcond : (r ≤ idx ∧ idx < 131041+r ∧ (idx - r) % 32=0) ↔ (idx - (r+1)) % 32=31:=by
           have hsub : idx - r=(idx - (r+1))+1:=by omega
           omega
         by_cases hc : (idx - (r+1)) % 32=31
         · simp [hc,hcond.mpr hc]
         · simp [hc,show ¬ (r ≤ idx ∧ idx < 131041+r ∧ (idx - r) % 32=0) by intro h;exact hc (hcond.mp h)]
       · rw [List.getElem?_append_right (by simp only [List.length_append,List.length_replicate,List.length_singleton,hrep_len];omega),List.getElem?_replicate]
         simp only [List.length_append,List.length_replicate,List.length_singleton,hrep_len]
         have hlt2 : idx - (r+1+4095*32) < 159 - r:=by unfold qConst at hlt;omega
         simp [hlt2,show ¬ idx < 131041+r by omega]
 · rw [List.getElem?_eq_none (by rw [_k4];omega),
       List.getElem?_eq_none (by rw [hlen_rhs];omega)]
theorem _j127 {r k : ℕ} (hr : r=7 ∨ r=11) (hk : k % 32=0) :
   (∀ idx < (_x5 r).length,(_x5 r)[idx]?=some .X → isS ((k+idx) % 32)=true) ∧
   (∀ idx,idx+1 < (_x5 r).length → (_x5 r)[idx]?=some .X →
     (_x5 r)[idx+1]? ≠ some .X):=by
 constructor
 · intro idx hidx hget
   rw [_k4] at hidx
   rw [List.getElem?_eq_getElem (by rw [_k4];exact hidx)] at hget
   simp only [_x5,List.getElem_ofFn,Option.some.injEq] at hget
   split_ifs at hget with hc
   · have hmod : (k+idx) % 32=r:=by
       have h1 : idx % 32=r:=by
         have : idx=r+(idx - r):=by omega
         rcases hr with rfl | rfl <;> omega
       omega
     rw [hmod];rcases hr with rfl | rfl <;> decide
 · intro idx hidx hget hget1
   rw [_k4] at hidx
   rw [List.getElem?_eq_getElem (by rw [_k4];omega)] at hget
   rw [List.getElem?_eq_getElem (by rw [_k4];omega)] at hget1
   simp only [_x5,List.getElem_ofFn,Option.some.injEq] at hget hget1
   split_ifs at hget with hc1
   · split_ifs at hget1 with hc2
     omega
theorem _j225 {k : ℕ} (hk : k % 32=0) :
   (∀ idx < pulseCmds.length,pulseCmds[idx]?=some .X → isS ((k+idx) % 32)=true) ∧
   (∀ idx,idx+1 < pulseCmds.length → pulseCmds[idx]?=some .X → pulseCmds[idx+1]? ≠ some .X):=by
 have hq32 : qConst % 32=0:=by decide
 have hrep : ∀ n k0,k0 % 32=0 →
     (∀ idx < (_j6 n bodySector).length,(_j6 n bodySector)[idx]?=some .X →
       isS ((k0+idx) % 32)=true) ∧
     (∀ idx,idx+1 < (_j6 n bodySector).length → (_j6 n bodySector)[idx]?=some .X →
       (_j6 n bodySector)[idx+1]? ≠ some .X):=by
   intro n
   induction n with
   | zero => intro _ _;simp [_j6]
   | succ n ih =>
     intro k0 hk0
     have hsec:=_j127 (r:=7) (k:=k0) (Or.inl rfl) hk0
     have htail:=ih (k0+qConst) (by omega)
     have hlen_b : bodySector.length=qConst:=_k4 7
     have hlast_b : bodySector[qConst - 1]?=some .Y:=by
       rw [List.getElem?_eq_getElem (by rw [hlen_b];unfold qConst;omega)]
       simp only [bodySector,_x5,List.getElem_ofFn];norm_num [qConst]
     rw [show _j6 (n+1) bodySector=bodySector++_j6 n bodySector from rfl]
     constructor
     · intro idx hidx hget
       by_cases h1 : idx < qConst
       · rw [List.getElem?_append_left (by rw [hlen_b];exact h1)] at hget
         exact hsec.1 idx (by rw [_k4];exact h1) hget
       · rw [List.getElem?_append_right (by rw [hlen_b];omega),hlen_b] at hget
         have h2:=htail.1 (idx - qConst) (by simp [hlen_b] at hidx;omega) hget
         rwa [show k0+qConst+(idx - qConst)=k0+idx by omega] at h2
     · intro idx hidx hget hget1
       by_cases h1 : idx+1 < qConst
       · rw [List.getElem?_append_left (by rw [hlen_b];omega)] at hget hget1
         exact hsec.2 idx (by rw [_k4];exact h1) hget hget1
       · by_cases heq : idx+1=qConst
         · have hidx_eq : idx=qConst - 1:=by omega
           rw [List.getElem?_append_left (by rw [hlen_b];omega),hidx_eq,hlast_b] at hget
           cases hget
         · rw [List.getElem?_append_right (by rw [hlen_b];omega),hlen_b] at hget hget1
           have h2:=htail.2 (idx - qConst) (by simp [hlen_b] at hidx;omega) hget
           rw [show idx+1 - qConst=idx - qConst+1 by omega] at hget1
           exact h2 hget1
 have hhead:=_j127 (r:=11) (k:=k) (Or.inr rfl) hk
 have hbody:=hrep 4099 (k+qConst) (by omega)
 have hlen_h : headerSector.length=qConst:=_k4 11
 have hlast_h : headerSector[qConst - 1]?=some .Y:=by
   rw [List.getElem?_eq_getElem (by rw [hlen_h];unfold qConst;omega)]
   simp only [headerSector,_x5,List.getElem_ofFn];norm_num [qConst]
 unfold pulseCmds
 constructor
 · intro idx hidx hget
   by_cases h1 : idx < qConst
   · rw [List.getElem?_append_left (by rw [hlen_h];exact h1)] at hget
     exact hhead.1 idx (by rw [_k4];exact h1) hget
   · rw [List.getElem?_append_right (by rw [hlen_h];omega),hlen_h] at hget
     have h2:=hbody.1 (idx - qConst) (by simp [hlen_h] at hidx;omega) hget
     rwa [show k+qConst+(idx - qConst)=k+idx by omega] at h2
 · intro idx hidx hget hget1
   by_cases h1 : idx+1 < qConst
   · rw [List.getElem?_append_left (by rw [hlen_h];omega)] at hget hget1
     exact hhead.2 idx (by rw [_k4];exact h1) hget hget1
   · by_cases heq : idx+1=qConst
     · have hidx_eq : idx=qConst - 1:=by omega
       rw [List.getElem?_append_left (by rw [hlen_h];omega),hidx_eq,hlast_h] at hget
       cases hget
     · rw [List.getElem?_append_right (by rw [hlen_h];omega),hlen_h] at hget hget1
       have h2:=hbody.2 (idx - qConst) (by simp [hlen_h] at hidx;omega) hget
       rw [show idx+1 - qConst=idx - qConst+1 by omega] at hget1
       exact h2 hget1
theorem _j136 {P : ℕ} (hP : 0 < P) (pos k j : ℕ) (ps : List ℕ)
   (hps : ∀ u ∈ ps,u < P)
   (hkD : k % (qConst*P)=(pos+qConst*j) % (qConst*P)) :
   let D:=qConst*P
   ∃ Q : List Chunk,
     _j0 Q=_x8 D pos ps ∧
     _k8 P D k Q ∧
     _j5 Q=ps.map (fun u => (u+j) % P):=by
 intro D
 have hD0 : 0 < D:=by unfold D qConst;nlinarith
 induction ps generalizing pos k with
 | nil => exact ⟨[],rfl,trivial,rfl⟩
 | cons u us ih =>
   set wait:=64+(qConst*u+D - (pos+64) % D) % D
   have hu : u < P:=hps u (by simp)
   have hus : ∀ x ∈ us,x < P:=fun x hx => hps x (by simp [hx])
   have hkD' : (k+wait+NConst) % D=((pos+wait+NConst)+qConst*j) % D:=by
     rw [show k+wait+NConst=k+(wait+NConst) by omega,
         show pos+wait+NConst+qConst*j=(pos+qConst*j)+(wait+NConst) by omega,
         Nat.add_mod k,Nat.add_mod (pos+qConst*j),hkD]
   obtain ⟨Q_rest,hQr_cmds,hQr_al,hQr_lbl⟩:=ih (pos+wait+NConst) (k+wait+NConst) hus hkD'
   obtain ⟨hbl_al,hbl_cmds,hbl_lbl⟩:=_j2 P D k wait
   have hpos_mod : (pos+wait) % D=qConst*u:=by
     have hqu_lt : qConst*u < D:=Nat.mul_lt_mul_of_pos_left hu (by unfold qConst;omega)
     have hm_lt : (pos+64) % D < D:=Nat.mod_lt _ hD0
     have h1 : pos+wait=(pos+64)+(qConst*u+D - (pos+64) % D) % D:=by omega
     rw [h1]
     have h2 : (pos+64) % D+(qConst*u+D - (pos+64) % D)=qConst*u+D:=by omega
     rw [Nat.add_mod_mod,← Nat.mod_add_mod,h2,Nat.add_mod_right,Nat.mod_eq_of_lt hqu_lt]
   have hshift_mod : (k+wait) % D=qConst*((u+j) % P):=by
     rw [Nat.add_mod k wait,hkD,← Nat.add_mod,
         show pos+qConst*j+wait=(pos+wait)+qConst*j by omega,
         ← Nat.mod_add_mod,hpos_mod,
         show qConst*u+qConst*j=qConst*(u+j) by ring]
     exact Nat.mul_mod_mul_left qConst (u+j) P
   refine ⟨List.replicate wait .blank++[.pulse ((u+j) % P)]++Q_rest,?_,?_,?_⟩
   · simp only [_j3,hbl_cmds,_q0,_j59,List.append_nil,
       _k3,hQr_cmds,_x8,wait]
   · refine _j7 (_j7 hbl_al ?_) ?_
     · rw [hbl_cmds,List.length_replicate]
       exact ⟨⟨Nat.mod_lt _ hP,hshift_mod⟩,trivial⟩
     · simp only [_j3,hbl_cmds,_q0,_j59,List.append_nil,
         _k3,List.length_append,List.length_replicate,_v5]
       simpa [Nat.add_assoc] using hQr_al
   · simp [_q2,hbl_lbl,_j5,hQr_lbl]
theorem _j92 (P D pos k n : ℕ) (hk32 : k % 32=pos % 32) :
   ∃ Q : List Chunk,
     _j0 Q=_z7 pos n ∧
     _k8 P D k Q ∧
     _j5 Q=[]:=by
 induction n generalizing pos k with
 | zero => exact ⟨[],rfl,trivial,rfl⟩
 | succ n ih =>
   set r:=(3+32 - pos % 32) % 32
   set wait:=if r=0 then 32 else r
   have hk32' : (k+wait+1) % 32=(pos+wait+1) % 32:=by
     rw [show k+wait+1=k+(wait+1) by omega,
         show pos+wait+1=pos+(wait+1) by omega,
         Nat.add_mod k,Nat.add_mod pos,hk32]
   obtain ⟨Q_rest,hQr_cmds,hQr_al,hQr_lbl⟩:=ih (pos+wait+1) (k+wait+1) hk32'
   obtain ⟨hbl_al,hbl_cmds,hbl_lbl⟩:=_j2 P D k wait
   have hmod3 : (k+wait) % 32=3:=by
     have hw_mod : wait % 32=r:=by
       simp only [wait];split_ifs with h0
       · simp [h0]
       · exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))
     rw [Nat.add_mod k wait,hk32,hw_mod]
     have hlt : pos % 32 < 32:=Nat.mod_lt pos (by omega)
     have hsum : pos % 32+(3+32 - pos % 32)=3+32:=by omega
     change (pos % 32+(3+32 - pos % 32) % 32) % 32=3
     rw [Nat.add_mod_mod,hsum]
   refine ⟨List.replicate wait .blank++[.dummy]++Q_rest,?_,?_,?_⟩
   · simp only [_j3,hbl_cmds,_q0,_j59,List.append_nil,
       _k3,hQr_cmds,_z7,r,wait]
   · refine _j7 (_j7 hbl_al ?_) ?_
     · rw [hbl_cmds,List.length_replicate]
       exact ⟨hmod3,trivial⟩
     · simp only [_j3,hbl_cmds,_q0,_j59,List.append_nil,
         _k3,List.length_append,List.length_replicate,List.length_singleton]
       simpa [Nat.add_assoc] using hQr_al
   · simp [_q2,hbl_lbl,_j5,hQr_lbl]
theorem _j35 {P k : ℕ} {Q : List Chunk}
   (hal : _k8 P (qConst*P) k Q) :
   (∀ idx < (_j0 Q).length,(_j0 Q)[idx]?=some .X → isS ((k+idx) % 32)=true) ∧
   (∀ idx,idx+1 < (_j0 Q).length → (_j0 Q)[idx]?=some .X →
     (_j0 Q)[idx+1]? ≠ some .X):=by
 have hD32 : 32 ∣ qConst*P:=⟨4100*P,by unfold qConst;ring⟩
 induction Q generalizing k with
 | nil => simp [_j0]
 | cons ch Q ih =>
   obtain ⟨hch,hQ⟩:=hal
   obtain ⟨hS_Q,hAdj_Q⟩:=ih hQ
   rw [_q0]
   cases ch with
   | blank =>
     simp only [_k3,List.singleton_append]
     constructor
     · intro idx hidx hget
       cases idx with
       | zero => simp at hget
       | succ idx' =>
         have h1:=hS_Q idx' (by simp at hidx;omega) (by simpa using hget)
         rwa [show k+(idx'+1)=k+1+idx' by omega]
     · intro idx hidx hget hget1
       cases idx with
       | zero => simp at hget
       | succ idx' =>
         exact hAdj_Q idx' (by simp at hidx;omega) (by simpa using hget) (by simpa using hget1)
   | dummy =>
     simp only [_k3,List.singleton_append]
     have hk3 : k % 32=3:=hch
     have hhead_ne : (_j0 Q)[0]? ≠ some .X:=by
       cases Q with
       | nil => simp [_j0]
       | cons ch2 Q2 =>
         cases ch2 with
         | blank => simp [_q0,_k3]
         | dummy =>
           have h1 : (k+1) % 32=3:=hQ.1
           omega
         | pulse v =>
           rw [_q0,_k3,List.getElem?_append_left (by rw [_v5];unfold NConst qConst;omega)]
           unfold pulseCmds
           have hhlen : headerSector.length=qConst:=_k4 11
           rw [List.getElem?_append_left (by rw [hhlen];unfold qConst;omega)]
           rw [List.getElem?_eq_getElem (by rw [hhlen];unfold qConst;omega)]
           simp only [headerSector,_x5,List.getElem_ofFn]
           decide
     constructor
     · intro idx hidx hget
       cases idx with
       | zero => rw [add_zero,hk3];decide
       | succ idx' =>
         have h1:=hS_Q idx' (by simp at hidx;omega) (by simpa using hget)
         rwa [show k+(idx'+1)=k+1+idx' by omega]
     · intro idx hidx hget hget1
       cases idx with
       | zero => exact hhead_ne (by simpa using hget1)
       | succ idx' =>
         exact hAdj_Q idx' (by simp at hidx;omega) (by simpa using hget) (by simpa using hget1)
   | pulse v =>
     simp only [_k3]
     have hk32 : k % 32=0:=by
       have hm : (k % (qConst*P)) % 32=k % 32:=Nat.mod_mod_of_dvd k hD32
       rw [hch.2] at hm
       have hq32 : (qConst*v) % 32=0:=by
         rw [show qConst*v=32*(4100*v) by unfold qConst;ring,Nat.mul_mod_right]
       omega
     obtain ⟨hSp,hAdjp⟩:=_j225 hk32
     have hlast_p : pulseCmds[NConst - 1]?=some .Y:=by
       unfold pulseCmds
       have hlen_h : headerSector.length=qConst:=_k4 11
       have hlen_b : bodySector.length=qConst:=_k4 7
       have hlen_r : (_j6 4099 bodySector).length=4099*qConst:=by simp [_x7,hlen_b]
       rw [List.getElem?_append_right (by rw [hlen_h];unfold NConst qConst;omega),hlen_h]
       have hrep_last : ∀ m,0 < m → (_j6 m bodySector)[m*qConst - 1]?=some .Y:=by
         intro m hm
         induction m with
         | zero => omega
         | succ m ihm =>
           rw [show _j6 (m+1) bodySector=bodySector++_j6 m bodySector from rfl]
           cases m with
           | zero =>
             simp only [_j6,List.replicate_zero,List.flatten_nil,List.append_nil]
             rw [List.getElem?_eq_getElem (by rw [hlen_b];unfold qConst;omega)]
             simp only [bodySector,_x5,List.getElem_ofFn];norm_num [qConst]
           | succ m' =>
             rw [List.getElem?_append_right (by rw [hlen_b];unfold qConst;omega),hlen_b]
             have hsub : (m'+1+1)*qConst - 1 - qConst=(m'+1)*qConst - 1:=by
               have : (m'+1+1)*qConst=(m'+1)*qConst+qConst:=by ring
               unfold qConst at *;omega
             rw [hsub]
             exact ihm (by omega)
       have hsub : NConst - 1 - qConst=4099*qConst - 1:=by unfold NConst qConst;omega
       rw [hsub]
       exact hrep_last 4099 (by omega)
     constructor
     · intro idx hidx hget
       by_cases h1 : idx < pulseCmds.length
       · rw [List.getElem?_append_left h1] at hget
         exact hSp idx h1 hget
       · rw [List.getElem?_append_right (by omega)] at hget
         have h2:=hS_Q (idx - pulseCmds.length) (by simp at hidx;omega) hget
         rwa [show k+(_k3 (Chunk.pulse v)).length+(idx - pulseCmds.length)=k+idx by simp only [_k3];omega] at h2
     · intro idx hidx hget hget1
       by_cases h1 : idx+1 < pulseCmds.length
       · rw [List.getElem?_append_left (by omega)] at hget hget1
         exact hAdjp idx h1 hget hget1
       · by_cases heq : idx+1=pulseCmds.length
         · rw [List.getElem?_append_left (by omega)] at hget
           rw [show idx=NConst - 1 by rw [_v5] at heq;omega,hlast_p] at hget
           cases hget
         · rw [List.getElem?_append_right (by omega)] at hget hget1
           have h2:=hAdj_Q (idx - pulseCmds.length) (by simp at hidx;omega) hget
           rw [show idx+1 - pulseCmds.length=idx - pulseCmds.length+1 by omega] at hget1
           exact h2 hget1
theorem _j29 {p : DimParams} {c ell nomStart k j prefLen : ℕ}
   {pay : List ℕ}
   (hc1 : 1 ≤ c) (hc32 : c ≤ 32)
   (hpref : prefLen=1 ∨ prefLen=22)
   (hpay_len : pay.length ≤ p.a)
   (hpay_lt : ∀ u ∈ pay,u < p.P)
   (hk32 : k % 32=nomStart % 32)
   (hkD : pay ≠ [] → k % p.D=(nomStart+qConst*j) % p.D) :
   let cs:=_k2 p.D nomStart (List.replicate prefLen .Y) pay
       (burstN p.R p.t c ell) (burstM p.t c ell)
   ∃ Q : List Chunk,
     _j0 Q=cs ∧
     _k8 p.P p.D k Q ∧
     _j5 Q=(if burstN p.R p.t c ell=0 then [] else pay.map (fun u => (u+j) % p.P)):=by
 intro cs
 have hplen : (List.replicate prefLen Cmd.Y).length ≤ 12243:=by simp;omega
 have hpX : (List.replicate prefLen Cmd.Y).count .X ≤ 384:=by
   have : (List.replicate prefLen Cmd.Y).count .X=0:=by
     rcases hpref with rfl | rfl <;> decide
   omega
 have hphd : (List.replicate prefLen Cmd.Y).head?=some .Y:=by
   rcases hpref with rfl | rfl <;> rfl
 obtain ⟨hclen,_,_,_⟩ :=
   _z8 (p:=p) (c:=c) (ell:=ell) (nomStart:=nomStart)
     hc1 hc32 hplen hpX hphd hpay_len
 by_cases hN0 : burstN p.R p.t c ell=0
 · simp only [cs,_k2,hN0,↓reduceIte]
   obtain ⟨hal,hcmds,hlbl⟩:=_j2 p.P p.D k (burstM p.t c ell)
   exact ⟨List.replicate (burstM p.t c ell) .blank,hcmds,hal,hlbl⟩
 · simp only [cs,_k2,hN0,↓reduceIte]
   set p1:=List.replicate prefLen Cmd.Y
   set p2:=_x8 p.D (nomStart+p1.length) pay
   set p3:=List.replicate 64 Cmd.Y
   set usedX:=p1.count .X+p2.count .X
   set p4:=_z7 (nomStart+p1.length+p2.length+64) (burstN p.R p.t c ell - usedX)
   set body:=p1++p2++p3++p4
   set tailLen:=burstM p.t c ell - body.length
   obtain ⟨h1_al,h1_cmds,h1_lbl⟩:=_j2 p.P p.D k prefLen
   have hQ2 : ∃ Q2,_j0 Q2=p2 ∧ _k8 p.P p.D (k+prefLen) Q2 ∧
       _j5 Q2=pay.map (fun u => (u+j) % p.P):=by
     by_cases hpay0 : pay=[]
     · subst hpay0;exact ⟨[],rfl,trivial,rfl⟩
     · have hkD0 : k % (qConst*p.P)=(nomStart+qConst*j) % (qConst*p.P):=hkD hpay0
       have hkD' : (k+prefLen) % (qConst*p.P)=(nomStart+prefLen+qConst*j) % (qConst*p.P):=by
         rw [show nomStart+prefLen+qConst*j=(nomStart+qConst*j)+prefLen by omega,
             Nat.add_mod k,Nat.add_mod (nomStart+qConst*j),hkD0]
       obtain ⟨Q2,hQ2c,hQ2a,hQ2l⟩:=_j136 p.hP (nomStart+prefLen) (k+prefLen) j pay hpay_lt hkD'
       exact ⟨Q2,by simpa [p2,p1,DimParams.D] using hQ2c,hQ2a,hQ2l⟩
   obtain ⟨Q2,h2_cmds,h2_al,h2_lbl⟩:=hQ2
   obtain ⟨h3_al,h3_cmds,h3_lbl⟩:=_j2 p.P p.D (k+prefLen+p2.length) 64
   have hk4_32 : (k+prefLen+p2.length+64) % 32=(nomStart+p1.length+p2.length+64) % 32:=by
     have hp1len : p1.length=prefLen:=List.length_replicate
     rw [hp1len,show k+prefLen+p2.length+64=k+(prefLen+p2.length+64) by omega,
         show nomStart+prefLen+p2.length+64=nomStart+(prefLen+p2.length+64) by omega,
         Nat.add_mod k,Nat.add_mod nomStart,hk32]
   obtain ⟨Q4,h4_cmds,h4_al,h4_lbl⟩ :=
     _j92 p.P p.D (nomStart+p1.length+p2.length+64) (k+prefLen+p2.length+64)
       (burstN p.R p.t c ell - usedX) hk4_32
   obtain ⟨h5_al,h5_cmds,h5_lbl⟩ :=
     _j2 p.P p.D (k+prefLen+p2.length+64+p4.length) tailLen
   refine ⟨List.replicate prefLen .blank++Q2++List.replicate 64 .blank++Q4++List.replicate tailLen .blank,
     ?_,?_,?_⟩
   · simp only [_j3,h1_cmds,h2_cmds,h3_cmds,h4_cmds,h5_cmds,p1,p2,p3,p4,body,tailLen]
   · refine _j7 (_j7 (_j7 (_j7 h1_al ?_) ?_) ?_) ?_
     · simpa [h1_cmds] using h2_al
     · simpa [_j3,h1_cmds,h2_cmds,List.length_append,List.length_replicate,Nat.add_assoc] using h3_al
     · simp only [_j3,h1_cmds,h2_cmds,h3_cmds,List.length_append,List.length_replicate]
       rw [show k+(prefLen+p2.length+64)=k+prefLen+p2.length+64 by omega]
       exact h4_al
     · simp only [_j3,h1_cmds,h2_cmds,h3_cmds,h4_cmds,List.length_append,List.length_replicate]
       rw [show k+(prefLen+p2.length+64+p4.length)=k+prefLen+p2.length+64+p4.length by omega]
       exact h5_al
   · simp only [_q2,h1_lbl,h2_lbl,h3_lbl,h4_lbl,h5_lbl,List.nil_append,List.append_nil]
theorem _j232 :
   (∀ idx < startupU.length,startupU[idx]?=some .X → isS ((1+idx) % 32)=true) ∧
   (∀ idx,idx+1 < startupU.length → startupU[idx]?=some .X → startupU[idx+1]? ≠ some .X):=by
 have hrep_get : ∀ m (j : ℕ),j < m*32 →
     (_j6 m (List.replicate 31 Cmd.Y++[.X]))[j]? =
     some (if j % 32=31 then Cmd.X else Cmd.Y):=by
   intro m
   induction m with
   | zero => intro j hj;omega
   | succ m ih =>
     intro j hj
     rw [show _j6 (m+1) (List.replicate 31 Cmd.Y++[.X]) =
         (List.replicate 31 Cmd.Y++[.X])++_j6 m (List.replicate 31 Cmd.Y++[.X]) from rfl]
     by_cases h32 : j < 32
     · rw [List.getElem?_append_left (by simp;exact h32)]
       by_cases h31 : j < 31
       · rw [List.getElem?_append_left (by simp;exact h31),List.getElem?_replicate]
         have hmod : j % 32 ≠ 31:=by rw [Nat.mod_eq_of_lt h32];omega
         simp [h31,hmod]
       · have hj31 : j=31:=by omega
         subst hj31
         rw [List.getElem?_append_right (by simp),List.length_replicate,Nat.sub_self];rfl
     · rw [List.getElem?_append_right (by simp;omega)]
       simp only [List.length_append,List.length_replicate,List.length_singleton]
       rw [ih (j - 32) (by omega)]
       congr 2
       have : (j - 32) % 32=j % 32:=by
         have h1 : j=(j - 32)+32:=by omega
         conv_rhs => rw [h1,Nat.add_mod_right]
       rw [this]
 have hpref19 : ([Cmd.Y,Cmd.Y,Cmd.X]++List.replicate 15 Cmd.Y++[Cmd.X]).length=19:=by simp
 have hget_u : ∀ idx < 12243,
     startupU[idx]?=some (if idx=2 ∨ (18 ≤ idx ∧ (idx - 18) % 32=0) then Cmd.X else Cmd.Y):=by
   intro idx hidx
   unfold startupU
   by_cases h19 : idx < 19
   · rw [List.getElem?_append_left (by rw [hpref19];exact h19)]
     have hcond : (idx=2 ∨ (18 ≤ idx ∧ (idx - 18) % 32=0)) ↔ (idx=2 ∨ idx=18):=by omega
     by_cases h2 : idx=2
     · subst h2;simp
     · by_cases h18 : idx=18
       · subst h18;simp
       · have hne : ¬ (idx=2 ∨ 18 ≤ idx ∧ (idx - 18) % 32=0):=by omega
         simp only [hne,↓reduceIte]
         by_cases h3 : idx < 3
         · rw [List.append_assoc,List.getElem?_append_left (by simp;exact h3)]
           have : idx=0 ∨ idx=1:=by omega
           rcases this with rfl | rfl <;> rfl
         · rw [List.getElem?_append_left (by simp;omega),
               List.getElem?_append_right (by simp;omega),List.getElem?_replicate]
           simp [show idx - 3 < 15 by omega]
   · rw [List.getElem?_append_right (by rw [hpref19];omega),hpref19,
         hrep_get 382 (idx - 19) (by omega)]
     congr 1
     have hcond : (idx - 19) % 32=31 ↔ (idx=2 ∨ (18 ≤ idx ∧ (idx - 18) % 32=0)):=by
       have : idx - 18=(idx - 19)+1:=by omega
       omega
     by_cases hc : (idx - 19) % 32=31
     · simp [hc,hcond.mp hc]
     · simp [hc,show ¬ (idx=2 ∨ 18 ≤ idx ∧ (idx - 18) % 32=0) by intro h;exact hc (hcond.mpr h)]
 constructor
 · intro idx hidx hget
   rw [_j62] at hidx
   rw [hget_u idx hidx,Option.some.injEq] at hget
   split_ifs at hget with hc
   · rcases hc with rfl | ⟨h18,hmod⟩
     · decide
     · have h1 : (1+idx) % 32=19:=by
         have : 1+idx=19+(idx - 18):=by omega
         omega
       rw [h1];decide
 · intro idx hidx hget hget1
   rw [_j62] at hidx
   rw [hget_u idx (by omega),Option.some.injEq] at hget
   rw [hget_u (idx+1) (by omega),Option.some.injEq] at hget1
   split_ifs at hget with hc1
   · split_ifs at hget1 with hc2
     omega
theorem _j114 (L : _x6) (seed : List ℕ)
   (hseed : ∀ u ∈ seed,u < L.P) (pref : List Cmd)
   (hSu : ∀ idx < pref.length,pref[idx]?=some .X → isS ((1+idx) % 32)=true)
   (hAdju : ∀ idx,idx+1 < pref.length → pref[idx]?=some .X → pref[idx+1]? ≠ some .X) :
   let p:=dimOf L seed
   let cs:=_k2 p.D 1 pref seed (burstN p.R p.t 3 0) (burstM p.t 3 0)
   ∃ Q_tail : List Chunk,
     cs=pref++_j0 Q_tail ∧
     _k8 p.P p.D (1+pref.length) Q_tail ∧
     _j5 Q_tail=seed ∧
     (_j0 Q_tail).head?=some .Y ∧
     (∀ idx < cs.length,cs[idx]?=some .X → isS ((1+idx) % 32)=true) ∧
     (∀ idx,idx+1 < cs.length → cs[idx]?=some .X → cs[idx+1]? ≠ some .X):=by
 intro p cs
 have hR : 100 ≤ p.R:=by have:=p.R_ge;omega
 have hNpos : p.R ≤ burstN p.R p.t 3 0:=(_j66 p.R 3 0 hR (by omega) (by omega)).1 (by omega) |>.1
 have hN0 : burstN p.R p.t 3 0 ≠ 0:=by omega
 set p2:=_x8 p.D (1+pref.length) seed
 set p3:=List.replicate 64 Cmd.Y
 set usedX:=pref.count Cmd.X+p2.count Cmd.X
 set p4:=_z7 (1+pref.length+p2.length+64) (burstN p.R p.t 3 0 - usedX)
 set tailLen:=burstM p.t 3 0 - (pref++p2++p3++p4).length
 have hcs_def : cs=pref++p2++p3++p4++List.replicate tailLen Cmd.Y:=by
   simp only [cs,_k2,hN0,↓reduceIte,p2,p3,usedX,p4,tailLen]
 obtain ⟨Q2,h2_cmds,h2_al,h2_lbl⟩ :=
   _j136 p.hP (1+pref.length) (1+pref.length) 0 seed hseed (by simp)
 have h2_cmds' : _j0 Q2=p2:=by simpa [p2,DimParams.D] using h2_cmds
 have h2_lbl' : _j5 Q2=seed:=by
   rw [h2_lbl]
   calc List.map (fun u => (u+0) % p.P) seed
       = List.map id seed:=List.map_congr_left fun u hu => by
           simp only [add_zero,id_eq];exact Nat.mod_eq_of_lt (hseed u hu)
     _=seed:=List.map_id seed
 obtain ⟨h3_al,h3_cmds,h3_lbl⟩:=_j2 p.P p.D (1+pref.length+p2.length) 64
 obtain ⟨Q4,h4_cmds,h4_al,h4_lbl⟩ :=
   _j92 p.P p.D (1+pref.length+p2.length+64) (1+pref.length+p2.length+64)
     (burstN p.R p.t 3 0 - usedX) rfl
 obtain ⟨h5_al,h5_cmds,h5_lbl⟩ :=
   _j2 p.P p.D (1+pref.length+p2.length+64+p4.length) tailLen
 set Q_tail:=Q2++List.replicate 64 Chunk.blank++Q4++List.replicate tailLen Chunk.blank
 have h4_cmds' : _j0 Q4=p4:=h4_cmds
 have hQt_cmds : _j0 Q_tail=p2++p3++p4++List.replicate tailLen Cmd.Y:=by
   simp only [Q_tail,_j3,h2_cmds',h3_cmds,h4_cmds',h5_cmds,p3]
 have h2_al' : _k8 p.P p.D (1+pref.length) Q2:=by
   rw [DimParams.D];exact h2_al
 have hQt_al : _k8 p.P p.D (1+pref.length) Q_tail:=by
   have hgen : ∀ (n0 : ℕ) (Qa Qb : List Chunk) (pa pb : List Cmd) (tL : ℕ),
       _k8 p.P p.D n0 Qa → _j0 Qa=pa →
       _k8 p.P p.D (n0+pa.length+64) Qb → _j0 Qb=pb →
       _k8 p.P p.D n0 (Qa++List.replicate 64 .blank++Qb++List.replicate tL .blank):=by
     intro n0 Qa Qb pa pb tL ha hac hb hbc
     have h1:=_j7 ha (by rw [hac];exact (_j2 p.P p.D _ 64).1)
     have h12:=_j7 h1 (by
       rw [_j3,hac,(_j2 p.P p.D 0 64).2.1,
           List.length_append,List.length_replicate,← Nat.add_assoc]
       exact hb)
     exact _j7 h12 (_j2 p.P p.D _ tL).1
   exact hgen (1+pref.length) Q2 Q4 p2 p4 tailLen h2_al' h2_cmds' h4_al h4_cmds'
 have hQt_lbl : _j5 Q_tail=seed:=by
   simp only [Q_tail,_q2,h2_lbl',h3_lbl,h4_lbl,h5_lbl,List.append_nil]
 have hQt_head : (_j0 Q_tail).head?=some Cmd.Y:=by
   rw [hQt_cmds]
   cases seed with
   | nil => simp only [p2,_x8,List.nil_append,p3,List.append_assoc,
       List.replicate_succ,List.cons_append,List.head?_cons]
   | cons u us =>
     simp only [p2,_x8,List.append_assoc]
     set w:=(qConst*u+p.D - (1+pref.length+64) % p.D) % p.D
     rw [show 64+w=(63+w)+1 by omega,List.replicate_succ];rfl
 have hcs_eq : cs=pref++_j0 Q_tail:=by
   rw [hcs_def,hQt_cmds];simp only [List.append_assoc]
 obtain ⟨hSt,hAdjt⟩:=_j35 hQt_al
 refine ⟨Q_tail,hcs_eq,hQt_al,hQt_lbl,hQt_head,?_,?_⟩
 · intro idx hidx hget
   rw [hcs_eq] at hidx hget
   by_cases h1 : idx < pref.length
   · rw [List.getElem?_append_left h1] at hget
     exact hSu idx h1 hget
   · rw [List.getElem?_append_right (by omega)] at hget
     have h2:=hSt (idx - pref.length) (by simp at hidx;omega) hget
     rwa [show 1+pref.length+(idx - pref.length)=1+idx by omega] at h2
 · intro idx hidx hget hget1
   rw [hcs_eq] at hidx hget hget1
   by_cases h1 : idx+1 < pref.length
   · rw [List.getElem?_append_left (by omega)] at hget hget1
     exact hAdju idx h1 hget hget1
   · by_cases heq : idx+1=pref.length
     · rw [List.getElem?_append_right (by omega),show idx+1 - pref.length=0 by omega] at hget1
       cases hqt : _j0 Q_tail with
       | nil => rw [hqt] at hQt_head;simp at hQt_head
       | cons c0 cs0 =>
         rw [hqt] at hQt_head hget1;simp at hQt_head hget1;subst hQt_head;cases hget1
     · rw [List.getElem?_append_right (by omega)] at hget hget1
       have h2:=hAdjt (idx - pref.length) (by simp at hidx;omega) hget
       rw [show idx+1 - pref.length=idx - pref.length+1 by omega] at hget1
       exact h2 hget1
theorem _j98 (L : _x6) (seed : List ℕ)
   (hseed : ∀ u ∈ seed,u < L.P) :
   let p:=dimOf L seed
   let cs:=_k2 p.D 1 startupU seed (burstN p.R p.t 3 0) (burstM p.t 3 0)
   ∃ Q_tail : List Chunk,
     cs=startupU++_j0 Q_tail ∧
     _k8 p.P p.D (1+startupU.length) Q_tail ∧
     _j5 Q_tail=seed ∧
     (_j0 Q_tail).head?=some .Y ∧
     (∀ idx < cs.length,cs[idx]?=some .X → isS ((1+idx) % 32)=true) ∧
     (∀ idx,idx+1 < cs.length → cs[idx]?=some .X → cs[idx+1]? ≠ some .X):=by
 obtain ⟨hSu,hAdju⟩:=_j232
 exact _j114 L seed hseed startupU hSu hAdju
theorem _j166 {D k : ℕ} (hD32 : 32 ∣ D)
   (h1 : k % 32 ≠ 0) (h2 : isS (k % 32)=false) (h3 : _j34 (k % 32)=false) :
   isLive (k % D)=false:=by
 have hm : (k % D) % 32=k % 32:=Nat.mod_mod_of_dvd k hD32
 have hne0 : k % D ≠ 0:=by intro h;rw [h] at hm;exact h1 hm.symm
 simp [isLive,hne0,hm,h2,h3]
theorem _j124 {D i k : ℕ} (hD32 : 32 ∣ D) (hH : isH (i % 32)=true)
   (hk : k % 32=(i+4) % 32) : isLive (k % D)=false:=by
 have hi : i % 32=4 ∨ i % 32=8 ∨ i % 32=12 ∨ i % 32=20:=by
   simp only [isH,Bool.or_eq_true,beq_iff_eq] at hH;tauto
 have hk' : k % 32=8 ∨ k % 32=12 ∨ k % 32=16 ∨ k % 32=24:=by
   rcases hi with h | h | h | h <;> omega
 apply _j166 hD32
 · rcases hk' with h | h | h | h <;> omega
 · rcases hk' with h | h | h | h <;> simp [isS,h]
 · rcases hk' with h | h | h | h <;> simp [_j34,h]
theorem _j184 {D r k : ℕ} (hD32 : 32 ∣ D) (hr : isS r=true)
   (hk : k % 32=(r+3) % 32) : isLive (k % D)=false:=by
 have hr' : r=3 ∨ r=7 ∨ r=11 ∨ r=19:=by
   simp only [isS,Bool.or_eq_true,beq_iff_eq] at hr;tauto
 have hk' : k % 32=6 ∨ k % 32=10 ∨ k % 32=14 ∨ k % 32=22:=by
   rcases hr' with rfl | rfl | rfl | rfl <;> omega
 apply _j166 hD32
 · rcases hk' with h | h | h | h <;> omega
 · rcases hk' with h | h | h | h <;> simp [isS,h]
 · rcases hk' with h | h | h | h <;> simp [_j34,h]
theorem _j169 (L : _x6) (seed : List ℕ) {v : List Move} (hvne : v ≠ [])
   {i k : ℕ} {inP : Bool}
   (hphase : (rCount v+(dimOf L seed).t*sCount v) %
       (dimOf L seed).d =
     (1+(dimOf L seed).t*i) %
       (dimOf L seed).d)
   (hk32 : k % 32=(i+4) % 32)
   (hinP : inP=true → i % (dimOf L seed).D=0) :
   let p:=dimOf L seed
   let W:=buildW p.D p.t (_q1 L seed)
   ∃ (Q_new : List Chunk) (out : List Bool) (outP : Bool),
     _j4 p.d (T_out p.t W (v++[.s]))=_j4 p.d (T_out p.t W v)++out ∧
     StrictSeg p.D p.t k inP outP (_j0 Q_new) out ∧
     _k8 p.P p.D k Q_new ∧
     Q_new.length=1 ∧
     (_j0 Q_new).length=1 ∧
     _j5 Q_new=[] ∧
     (outP=true → (i+1) % p.D=0):=by
 intro p W
 have ht:=p.t_ge10
 have hD:=p.D_ge32
 have hD0 : 0 < p.D:=by omega
 have happ:=_j44 L seed hvne hphase
 change _j4 p.d (T_out p.t W (v++[.s]))=_j4 p.d (T_out p.t W v) ++
   (if i % p.D=p.D - 1 then List.replicate p.t true
    else if isH (i % 32)=true then slab p.t else mesh p.t) at happ
 by_cases hwrap : i % p.D=p.D - 1
 ·
   have hinPf : inP=false:=by
     cases inP
     · rfl
     · have hi0:=hinP rfl;rw [hi0] at hwrap;omega
   subst hinPf
   have hk3 : k % 32=3:=by
     have hm : (i % p.D) % 32=i % 32:=_k7 p.D_dvd32 i
     have hD31 : (p.D - 1) % 32=31:=by
       obtain ⟨m,hmD⟩:=p.D_dvd32
       have hmpos : 1 ≤ m:=by omega
       have : p.D - 1=32*(m - 1)+31:=by omega
       rw [this,Nat.mul_add_mod]
     omega
   have hwb : _j88 p.t k .X (List.replicate p.t true) :=
     ⟨by simp,by rw [hk3];decide,fun b hb => List.eq_of_mem_replicate hb⟩
   refine ⟨[.dummy],List.replicate p.t true,true,?_,
     by rw [← List.append_nil (List.replicate p.t true)];exact StrictSeg.cons_X hwb (StrictSeg.nil (k+1) true),⟨hk3,trivial⟩,rfl,rfl,rfl,?_⟩
   · simpa [hwrap] using happ
   · intro _
     have hdm:=Nat.div_add_mod i p.D
     have : i+1=p.D*(i / p.D+1):=by
       have : p.D*(i / p.D+1)=p.D*(i / p.D)+p.D:=by ring
       omega
     rw [this,Nat.mul_mod_right]
 ·
   by_cases hH : isH (i % 32)=true
   · have hinPf : inP=false:=by
       cases inP
       · rfl
       · have hi0:=hinP rfl
         have : i % 32=0:=by rw [← _k7 p.D_dvd32,hi0]
         rw [this] at hH;simp [isH] at hH
     subst hinPf
     have hnl : isLive (k % p.D)=false:=_j124 p.D_dvd32 hH hk32
     obtain ⟨blk,carry',hsp,hsb,hc'⟩ :=
       _j51 (D:=p.D) (k:=k) (A:=0) (hasHole:=false) (carry:=[])
         ht (Or.inl rfl) ⟨rfl,by simp⟩ ⟨by simp,fun _ => hnl⟩
     have hcnil : carry'=[]:=List.eq_nil_of_length_eq_zero hc'.1
     rw [List.nil_append,hcnil,List.append_nil] at hsp
     refine ⟨[.blank],slab p.t,false,?_,
       by rw [hsp,← List.append_nil blk];exact StrictSeg.cons_Y hsb (fun h => by cases h) (StrictSeg.nil (k+1) false),
       ⟨trivial,trivial⟩,rfl,rfl,rfl,by simp⟩
     simpa [hwrap,hH,p,W] using happ
   · have hHf : isH (i % 32)=false:=Bool.eq_false_iff.mpr hH
     obtain ⟨blk,carry',hsp,hsb,hprec,hc'⟩ :=
       _j103 (D:=p.D) (k:=k) (A:=0) (hasHole:=false) (carry:=[])
         ht (Or.inl rfl) rfl
     have hcnil : carry'=[]:=List.eq_nil_of_length_eq_zero hc'.1
     rw [List.nil_append,hcnil,List.append_nil] at hsp
     refine ⟨[.blank],mesh p.t,false,?_,
       by rw [hsp,← List.append_nil blk];exact StrictSeg.cons_Y hsb (fun _ => hprec rfl) (StrictSeg.nil (k+1) false),
       ⟨trivial,trivial⟩,rfl,rfl,rfl,by simp⟩
     simpa [hwrap,hHf] using happ
theorem _j263 (L : _x6) (seed : List ℕ) {v : List Move} (hvne : v ≠ [])
   {i k : ℕ}
   (hphase : (rCount v+(dimOf L seed).t*sCount v) %
       (dimOf L seed).d =
     (1+(dimOf L seed).t*i) %
       (dimOf L seed).d)
   (hi3 : i % 32=3)
   (hk32 : k % 32=(i+4) % 32) :
   let p:=dimOf L seed
   let W:=buildW p.D p.t (_q1 L seed)
   ∃ (Q_new : List Chunk) (out : List Bool),
     _j4 p.d (T_out p.t W (v++List.replicate p.t .r))=_j4 p.d (T_out p.t W v)++out ∧
     StrictSeg p.D p.t k false false (_j0 Q_new) out ∧
     _k8 p.P p.D k Q_new ∧
     Q_new.length=p.t ∧
     (_j0 Q_new).length=p.t ∧
     _j5 Q_new=[]:=by
 intro p W
 have ht:=p.t_ge10
 have hD:=p.D_ge32
 have hi0_3 : (i % p.D) % 32=3:=by rw [_k7 p.D_dvd32];exact hi3
 have hi0_ne0 : i % p.D ≠ 0:=by intro h;rw [h] at hi0_3;omega
 have hlive : isLive (i % p.D)=true:=by simp [isLive,isS,hi0_3]
 have hneE : _j34 (i % 32)=false:=by rw [hi3];decide
 have happ:=_j15 L seed hvne hlive hneE hphase
 dsimp only at happ
 have hfree : _q9 L seed (i % p.D)=_j6 (p.t - 2) (mesh p.t):=by
   simp only [_q9,hi0_ne0,hi0_3,↓reduceIte];rfl
 rw [hfree] at happ
 have hrep_seg : ∀ n k0,StrictSeg p.D p.t k0 false false (List.replicate n .Y) (_j6 n (mesh p.t)):=by
   intro n
   induction n with
   | zero => intro k0;exact StrictSeg.nil k0 false
   | succ n ih =>
     intro k0
     rw [List.replicate_succ,show _j6 (n+1) (mesh p.t)=mesh p.t++_j6 n (mesh p.t) from rfl]
     obtain ⟨blk,carry',hsp,hsb,_,hc'⟩ :=
       _j103 (D:=p.D) (k:=k0) (A:=0) (hasHole:=false) (carry:=[]) ht (Or.inl rfl) rfl
     have hcnil : carry'=[]:=List.eq_nil_of_length_eq_zero hc'.1
     rw [List.nil_append,hcnil,List.append_nil] at hsp
     rw [show mesh p.t++_j6 n (mesh p.t)=blk++_j6 n (mesh p.t) by rw [hsp]]
     exact StrictSeg.cons_Y hsb (by simp) (ih (k0+1))
 have hseg1:=hrep_seg (p.t - 2) k
 have hk_pen_nl : isLive ((k+(p.t - 2)) % p.D)=false:=by
   have ht32:=p.t_mod32
   apply _j184 p.D_dvd32 (r:=3) (by decide)
   omega
 obtain ⟨blk_s,c_s,hsp_s,hsb_s,hc_s⟩ :=
   _j51 (D:=p.D) (k:=k+(p.t - 2)) (A:=0) (hasHole:=false) (carry:=[])
     ht (Or.inl rfl) ⟨rfl,by simp⟩ ⟨by simp,fun _ => hk_pen_nl⟩
 rw [List.nil_append,List.eq_nil_of_length_eq_zero hc_s.1,List.append_nil] at hsp_s
 obtain ⟨blk_m,c_m,hsp_m,hsb_m,_,hc_m⟩ :=
   _j103 (D:=p.D) (k:=k+(p.t - 2)+1) (A:=0) (hasHole:=false) (carry:=[]) ht (Or.inl rfl) rfl
 rw [List.nil_append,List.eq_nil_of_length_eq_zero hc_m.1,List.append_nil] at hsp_m
 have hseg2 : StrictSeg p.D p.t (k+(p.t - 2)) false false [.Y,.Y] (slab p.t++mesh p.t):=by
   rw [hsp_s,hsp_m]
   exact StrictSeg.cons_Y hsb_s (by simp)
     (by rw [← List.append_nil blk_m];exact StrictSeg.cons_Y hsb_m (by simp) (StrictSeg.nil _ false))
 have hseg_all:=hseg1.append (by simpa [List.length_replicate] using hseg2)
 have hcmds_eq : List.replicate (p.t - 2) Cmd.Y++[.Y,.Y]=List.replicate p.t Cmd.Y:=by
   have : List.replicate p.t Cmd.Y=List.replicate (p.t - 2) Cmd.Y++List.replicate 2 Cmd.Y:=by
     rw [← List.replicate_add,show p.t - 2+2=p.t by omega]
   rw [this];rfl
 rw [hcmds_eq] at hseg_all
 obtain ⟨hal,hcmds,hlbl⟩:=_j2 p.P p.D k p.t
 refine ⟨List.replicate p.t .blank,_j6 (p.t - 2) (mesh p.t)++slab p.t++mesh p.t,?_,?_,hal,
   by simp,by rw [hcmds];simp,hlbl⟩
 · simpa [List.append_assoc] using happ
 · rw [hcmds];simpa [List.append_assoc] using hseg_all
theorem _j266 (i : ℕ) (h1 : isH (i % 32)=true) : isH ((i+1) % 32)=false:=by
 have hm : i % 32=4 ∨ i % 32=8 ∨ i % 32=12 ∨ i % 32=20:=by
   simp only [isH,Bool.or_eq_true,beq_iff_eq] at h1;tauto
 have hm' : (i+1) % 32=(i % 32+1) % 32:=by rw [Nat.add_mod]
 rw [hm']
 rcases hm with h | h | h | h <;> simp [isH,h]
theorem _j45 (L : _x6) (seed : List ℕ) {v : List Move} (hvne : v ≠ [])
   {i k A m : ℕ} {inP hasHole : Bool} {carry : List Bool}
   (hphase : (rCount v+(dimOf L seed).t*sCount v) %
       (dimOf L seed).d =
     (1+(dimOf L seed).t*i) %
       (dimOf L seed).d)
   (hA : _j121 (dimOf L seed).t A)
   (hc : _j42 A hasHole carry)
   (hnowrap : ∀ r < m,(i+r) % (dimOf L seed).D <
       (dimOf L seed).D - 1)
   (hfirstH : 0 < m → isH (i % 32)=true → A ≠ 0 → hasHole=true)
   (hlane0H : A=0 → ∀ r < m,isH ((i+r) % 32)=true →
       isLive ((k+r) % (dimOf L seed).D)=false)
   (hinP : inP=true → 0 < m ∧ A=0 ∧ isH (i % 32)=false) :
   let p:=dimOf L seed
   let W:=buildW p.D p.t (_q1 L seed)
   ∃ (out segBits carry' : List Bool) (hasHole' : Bool),
     _j4 p.d (T_out p.t W (v++List.replicate m .s))=_j4 p.d (T_out p.t W v)++out ∧
     carry++out=segBits++carry' ∧
     StrictSeg p.D p.t k inP (if m=0 then inP else false) (List.replicate m .Y) segBits ∧
     _j42 A hasHole' carry' ∧
     (0 < m → isH ((i+m - 1) % 32)=false → hasHole'=true) ∧
     (m=0 → hasHole'=hasHole):=by
 intro p W
 have ht:=p.t_ge10
 have hD:=p.D_ge32
 induction m generalizing v i k inP hasHole carry with
 | zero =>
   refine ⟨[],[],carry,hasHole,by simp,by simp,?_,hc,by omega,fun _ => rfl⟩
   simp only [List.replicate_zero,↓reduceIte]
   exact StrictSeg.nil k inP
 | succ m ih =>
   have hi_nw : i % p.D ≠ p.D - 1:=by
     have h0:=hnowrap 0 (by omega)
     rw [Nat.add_zero] at h0
     exact Nat.ne_of_lt h0
   have happ1:=_j44 L seed hvne hphase
   change _j4 p.d (T_out p.t W (v++[.s]))=_j4 p.d (T_out p.t W v) ++
     (if i % p.D=p.D - 1 then List.replicate p.t true
      else if isH (i % 32)=true then slab p.t else mesh p.t) at happ1
   simp only [hi_nw,↓reduceIte] at happ1
   have hstep1 : ∃ blk1 carry1 hasHole1,
       carry++(if isH (i % 32) then slab p.t else mesh p.t)=blk1++carry1 ∧
       _j82 p.D p.t k .Y blk1 ∧
       (inP=true → _j100 p.t blk1) ∧
       _j42 A hasHole1 carry1 ∧
       (isH (i % 32)=false → hasHole1=true):=by
     by_cases hH : isH (i % 32)=true
     · simp only [hH,↓reduceIte]
       have hinPf : inP=false:=by
         cases inP;rfl;have:=(hinP rfl).2.2;rw [hH] at this;simp at this
       have hguard : (A ≠ 0 → hasHole=true) ∧ (A=0 → isLive (k % p.D)=false) :=
         ⟨hfirstH (by omega) hH,fun hA0 => by simpa using hlane0H hA0 0 (by omega) (by simpa using hH)⟩
       obtain ⟨blk1,c1,hsp1,hsb1,hc1⟩:=_j51 ht hA hc hguard
       exact ⟨blk1,c1,false,hsp1,hsb1,by simp [hinPf],hc1,by simp⟩
     · have hHf : isH (i % 32)=false:=Bool.eq_false_iff.mpr hH
       simp only [hHf,Bool.false_eq_true,↓reduceIte]
       obtain ⟨blk1,c1,hsp1,hsb1,hpr1,hc1⟩:=_j103 (D:=p.D) (k:=k) (hasHole:=hasHole) ht hA hc.1
       exact ⟨blk1,c1,true,hsp1,hsb1,fun hin => hpr1 (hinP hin).2.1,hc1,fun _ => rfl⟩
   obtain ⟨blk1,carry1,hasHole1,hsp1,hsb1,hpr1,hc1,hhole1⟩:=hstep1
   have hphase1 : (rCount (v++[.s])+p.t*sCount (v++[.s])) % p.d=(1+p.t*(i+1)) % p.d:=by
     rw [_z2,_z1,show rCount [.s]=0 by rfl,show sCount [.s]=1 by rfl]
     rw [show rCount v+0+p.t*(sCount v+1)=(rCount v+p.t*sCount v)+p.t by ring,
         Nat.add_mod,hphase,← Nat.add_mod]
     congr 1;ring
   have hfirstH1 : 0 < m → isH ((i+1) % 32)=true → A ≠ 0 → hasHole1=true:=by
     intro _ hHnext _
     have hHprev : isH (i % 32)=false:=by
       cases h : isH (i % 32)
       · rfl
       · have:=_j266 i h;rw [this] at hHnext;simp at hHnext
     exact hhole1 hHprev
   obtain ⟨out2,seg2,carry',hasHole',happ2,hsp2,hseg2,hc',hlastH,hm0⟩ :=
     ih (v:=v++[.s]) (by simp [hvne]) (i:=i+1) (k:=k+1) (inP:=false)
       (hasHole:=hasHole1) (carry:=carry1) hphase1 hc1
       (fun r hr => by rw [show i+1+r=i+(r+1) by omega];exact hnowrap (r+1) (by omega))
       hfirstH1
       (fun hA0 r hr hHr => by
         have h1:=hlane0H hA0 (r+1) (by omega) (by rw [show i+(r+1)=i+1+r by omega];exact hHr)
         rwa [show k+(r+1)=k+1+r by omega] at h1)
       (by simp)
   refine ⟨(if isH (i % 32) then slab p.t else mesh p.t)++out2,blk1++seg2,carry',hasHole',?_,?_,?_,hc',?_,by omega⟩
   · rw [List.replicate_succ,show v++(Move.s :: List.replicate m Move.s)=(v++[.s])++List.replicate m .s by simp]
     rw [happ2,happ1,List.append_assoc]
   · rw [← List.append_assoc,hsp1,List.append_assoc,hsp2,← List.append_assoc]
   · simp only [Nat.succ_ne_zero,↓reduceIte,List.replicate_succ]
     have hout_eq : (if m=0 then false else false)=false:=by split_ifs <;> rfl
     rw [hout_eq] at hseg2
     exact StrictSeg.cons_Y hsb1 hpr1 hseg2
   · intro _ hHlast
     cases m with
     | zero =>
       rw [hm0 rfl]
       exact hhole1 (by simpa using hHlast)
     | succ m' =>
       exact hlastH (by omega) (by rw [show i+1+(m'+1) - 1=i+(m'+1+1) - 1 by omega];exact hHlast)
theorem _j86 (L : _x6) (seed : List ℕ) {v : List Move} (hvne : v ≠ [])
   {i k A m : ℕ} {carry : List Bool}
   (hphase : (rCount v+(dimOf L seed).t*sCount v) %
       (dimOf L seed).d =
     (1+(dimOf L seed).t*i) %
       (dimOf L seed).d)
   (hA : _j121 (dimOf L seed).t A)
   (hc : carry.length=A)
   (hnowrap : ∀ r < m,(i+r) % (dimOf L seed).D <
       (dimOf L seed).D - 1) :
   let p:=dimOf L seed
   let W:=buildW p.D p.t (_q1 L seed)
   ∃ (out segBits carry' : List Bool),
     _j4 p.d (T_out p.t W (v++List.replicate m .s))=_j4 p.d (T_out p.t W v)++out ∧
     carry++out=segBits++carry' ∧
     WeakSeg p.t k (List.replicate m .Y) segBits ∧
     carry'.length=A:=by
 intro p W
 have ht:=p.t_ge10
 have hAle : A ≤ p.t:=by
   change A ≤ (dimOf L seed).t
   rcases hA with rfl | ⟨_,_⟩ <;> omega
 induction m generalizing v i k carry with
 | zero => exact ⟨[],[],carry,by simp,by simp,WeakSeg.nil k,hc⟩
 | succ m ih =>
   have hi_nw : i % p.D ≠ p.D - 1:=by
     have h0:=hnowrap 0 (by omega)
     rw [Nat.add_zero] at h0
     exact Nat.ne_of_lt h0
   have happ1:=_j44 L seed hvne hphase
   change _j4 p.d (T_out p.t W (v++[.s]))=_j4 p.d (T_out p.t W v) ++
     (if i % p.D=p.D - 1 then List.replicate p.t true
      else if isH (i % 32)=true then slab p.t else mesh p.t) at happ1
   simp only [hi_nw,↓reduceIte] at happ1
   have hstep1 : ∃ blk1 carry1,
       carry++(if isH (i % 32) then slab p.t else mesh p.t)=blk1++carry1 ∧
       _j88 p.t k .Y blk1 ∧ carry1.length=A:=by
     by_cases hH : isH (i % 32)=true
     · simp only [hH,↓reduceIte];exact _j198 hAle hc
     · simp only [hH,Bool.false_eq_true,↓reduceIte];exact _j199 ht hA hc
   obtain ⟨blk1,carry1,hsp1,hwb1,hc1⟩:=hstep1
   have hphase1 : (rCount (v++[.s])+p.t*sCount (v++[.s])) % p.d=(1+p.t*(i+1)) % p.d:=by
     rw [_z2,_z1,show rCount [.s]=0 by rfl,show sCount [.s]=1 by rfl]
     rw [show rCount v+0+p.t*(sCount v+1)=(rCount v+p.t*sCount v)+p.t by ring,
         Nat.add_mod,hphase,← Nat.add_mod]
     congr 1;ring
   obtain ⟨out2,seg2,carry',happ2,hsp2,hseg2,hc'⟩ :=
     ih (v:=v++[.s]) (by simp [hvne]) (i:=i+1) (k:=k+1) (carry:=carry1) hphase1 hc1
       (fun r hr => by rw [show i+1+r=i+(r+1) by omega];exact hnowrap (r+1) (by omega))
   refine ⟨(if isH (i % 32) then slab p.t else mesh p.t)++out2,blk1++seg2,carry',?_,?_,?_,hc'⟩
   · rw [List.replicate_succ,show v++(Move.s :: List.replicate m Move.s)=(v++[.s])++List.replicate m .s by simp]
     rw [happ2,happ1,List.append_assoc]
   · rw [← List.append_assoc,hsp1,List.append_assoc,hsp2,← List.append_assoc]
   · exact WeakSeg.cons hwb1 hseg2
theorem _j53 (p : DimParams) {c : ℕ} (hc1 : 1 ≤ c) (hc32 : c ≤ 32) (ell : ℕ) :
   _j121 p.t (burstA p.R p.t c ell):=by
 have hR : 100 ≤ p.R:=by have:=p.R_ge;omega
 by_cases h0 : ell=0
 · left;rw [h0,_j106]
 · by_cases hlt : ell < 128*c
   · right;exact _j50 p.R c ell hR hc32 (by omega) hlt
   · left;exact _j220 p.R p.t c ell hc1 (by omega)
theorem _j91 (L : _x6) (seed : List ℕ) {v : List Move} (hvne : v ≠ [])
   {i k j c ell prefLen : ℕ} {pay : List ℕ} {carry : List Bool}
   (hc1 : 1 ≤ c) (hc32 : c ≤ 32)
   (hr : i % 32=7 ∨ i % 32=11 ∨ i % 32=19)
   (hpref : prefLen=1 ∨ prefLen=22)
   (hpay_len : pay.length ≤ (dimOf L seed).a)
   (hpay_lt : ∀ u ∈ pay,u < L.P)
   (hphase : (rCount v+(dimOf L seed).t*sCount v) %
       (dimOf L seed).d =
     (1+(dimOf L seed).t*i) %
       (dimOf L seed).d)
   (hfree : _q9 L seed (i % (dimOf L seed).D) =
     _q5 (dimOf L seed).t
       (burstA (dimOf L seed).R (dimOf L seed).t c ell)
       (burstA (dimOf L seed).R (dimOf L seed).t c (ell+1))
       (_k2 (dimOf L seed).D
         (i % (dimOf L seed).D+(if c=3 then 1 else 4)+burstG c ell)
         (List.replicate prefLen .Y) pay
         (burstN (dimOf L seed).R (dimOf L seed).t c ell)
         (burstM (dimOf L seed).t c ell)))
   (hcarry : carry.length=burstA (dimOf L seed).R
       (dimOf L seed).t c ell)
   (hk32 : k % 32=(i+(if c=3 then 1 else 4)+burstG c ell) % 32)
   (hkD : pay ≠ [] → k % (dimOf L seed).D =
     (i % (dimOf L seed).D+(if c=3 then 1 else 4)+burstG c ell+qConst*j) %
       (dimOf L seed).D)
   (hpen_end : burstA (dimOf L seed).R
       (dimOf L seed).t c (ell+1)=0 →
       ((if c=3 then 1 else 4)+burstG c (ell+1)) % 32=4) :
   let p:=dimOf L seed
   let W:=buildW p.D p.t (_q1 L seed)
   let cs:=_k2 p.D (i % p.D+(if c=3 then 1 else 4)+burstG c ell)
       (List.replicate prefLen .Y) pay (burstN p.R p.t c ell) (burstM p.t c ell)
   ∃ (Q_new : List Chunk) (out segBits carry' : List Bool),
     _j4 p.d (T_out p.t W (v++List.replicate p.t .r))=_j4 p.d (T_out p.t W v)++out ∧
     carry++out=segBits++carry' ∧
     _j0 Q_new=cs++[.Y,.Y] ∧
     StrictSeg p.D p.t k false false (_j0 Q_new) segBits ∧
     _k8 p.P p.D k Q_new ∧
     _j42 (burstA p.R p.t c (ell+1)) true carry' ∧
     (_j0 Q_new).length=p.t+burstG c (ell+1) - burstG c ell ∧
     _j5 Q_new=(if burstN p.R p.t c ell=0 then [] else pay.map (fun u => (u+j) % p.P)):=by
 intro p W cs
 have ht:=p.t_ge10
 have hD:=p.D_ge32
 have hR : 100 ≤ p.R:=by have:=p.R_ge;omega
 set i0:=i % p.D
 have hi0_32 : i0 % 32=i % 32:=_k7 p.D_dvd32 i
 have hS_i : isS (i % 32)=true:=by rcases hr with h | h | h <;> simp [isS,h]
 have hlive : isLive i0=true:=by simp [isLive,hi0_32,hS_i]
 have hneE : _j34 (i % 32)=false:=by rcases hr with h | h | h <;> simp [_j34,h]
 have happ:=_j15 L seed hvne hlive hneE hphase
 dsimp only at happ
 rw [hfree] at happ
 set nomStart:=i0+(if c=3 then 1 else 4)+burstG c ell
 have hk32_nom : k % 32=nomStart % 32:=by
   have : nomStart % 32=(i+(if c=3 then 1 else 4)+burstG c ell) % 32:=by
     simp only [nomStart]
     rw [Nat.add_mod (i0+_),Nat.add_mod i0,hi0_32,← Nat.add_mod i,← Nat.add_mod (i+_)]
   omega
 obtain ⟨Q_w,hQw_cmds,hQw_al,hQw_lbl⟩ :=
   _j29 (p:=p) (c:=c) (ell:=ell) (nomStart:=nomStart)
     (k:=k) (j:=j) hc1 hc32 hpref hpay_len hpay_lt hk32_nom hkD
 obtain ⟨hS_w,hAdj_w⟩:=_j35 hQw_al
 rw [hQw_cmds] at hS_w hAdj_w
 have hplen : (List.replicate prefLen Cmd.Y).length ≤ 12243:=by simp;omega
 have hpX : (List.replicate prefLen Cmd.Y).count .X ≤ 384:=by
   have : (List.replicate prefLen Cmd.Y).count .X=0:=by rcases hpref with rfl | rfl <;> decide
   omega
 have hphd : (List.replicate prefLen Cmd.Y).head?=some .Y:=by rcases hpref with rfl | rfl <;> rfl
 obtain ⟨hcs_len,_,hcs_hd,hcs_last⟩ :=
   _z8 (p:=p) (c:=c) (ell:=ell) (nomStart:=nomStart)
     hc1 hc32 hplen hpX hphd hpay_len
 have hcs_last_ne : cs.getLast? ≠ some .X:=by rw [hcs_last];decide
 have hA:=_j53 p hc1 hc32 ell
 have hB:=_j53 p hc1 hc32 (ell+1)
 obtain ⟨seg1,c1,hsp1,hst1,hc1'⟩ :=
   _j197 (D:=p.D) ht hA hB hcarry hcs_hd hcs_last_ne hS_w hAdj_w
 have hpen_guard : (burstA p.R p.t c (ell+1) ≠ 0 → true=true) ∧
     (burstA p.R p.t c (ell+1)=0 → isLive ((k+cs.length) % p.D)=false):=by
   refine ⟨fun _ => rfl,fun hB0 => ?_⟩
   have h4:=hpen_end hB0
   have hge_g : burstG c ell ≤ burstG c (ell+1) :=
     min_le_min le_rfl (Nat.div_le_div_right (by omega))
   have ht32:=p.t_mod32
   apply _j184 p.D_dvd32 hS_i
   rw [hcs_len];unfold burstM
   have h1 : (k+(p.t - 2+burstG c (ell+1) - burstG c ell)) % 32 =
       (i+(if c=3 then 1 else 4)+burstG c (ell+1)+(p.t - 2)) % 32:=by
     have hsub : p.t - 2+burstG c (ell+1) - burstG c ell=(p.t - 2)+(burstG c (ell+1) - burstG c ell):=by omega
     rw [hsub,Nat.add_mod k,hk32,← Nat.add_mod]
     congr 1;omega
   rw [h1]
   have h2 : (i+(if c=3 then 1 else 4)+burstG c (ell+1)+(p.t - 2)) % 32 =
       (i % 32+((if c=3 then 1 else 4)+burstG c (ell+1)) % 32+(p.t - 2) % 32) % 32:=by
     omega
   rw [h2,h4];omega
 obtain ⟨blk_s,c2,hsp_s,hsb_s,hc2'⟩ :=
   _j51 (D:=p.D) (k:=k+cs.length) ht hB hc1' hpen_guard
 obtain ⟨blk_m,c3,hsp_m,hsb_m,_,hc3'⟩ :=
   _j103 (D:=p.D) (k:=k+cs.length+1) (hasHole:=false) ht hB hc2'.1
 have hseg_tail : StrictSeg p.D p.t (k+cs.length) false false [.Y,.Y] (blk_s++blk_m) :=
   StrictSeg.cons_Y hsb_s (by simp)
     (by rw [← List.append_nil blk_m];exact StrictSeg.cons_Y hsb_m (by simp) (StrictSeg.nil _ false))
 have hseg_all:=hst1.append hseg_tail
 have hge_g : burstG c ell ≤ burstG c (ell+1) :=
   min_le_min le_rfl (Nat.div_le_div_right (by omega))
 refine ⟨Q_w++[.blank,.blank],
   _q5 p.t (burstA p.R p.t c ell) (burstA p.R p.t c (ell+1)) cs++slab p.t++mesh p.t,
   seg1++(blk_s++blk_m),c3,?_,?_,?_,?_,?_,hc3',?_,?_⟩
 · simpa [List.append_assoc] using happ
 · calc carry++(_q5 p.t (burstA p.R p.t c ell) (burstA p.R p.t c (ell+1)) cs++slab p.t++mesh p.t)
       = (carry++_q5 p.t (burstA p.R p.t c ell) (burstA p.R p.t c (ell+1)) cs)++slab p.t++mesh p.t:=by
           simp [List.append_assoc]
     _=(seg1++c1)++slab p.t++mesh p.t:=by rw [hsp1]
     _=seg1++(c1++slab p.t)++mesh p.t:=by simp [List.append_assoc]
     _=seg1++(blk_s++c2)++mesh p.t:=by rw [hsp_s]
     _=seg1++blk_s++(c2++mesh p.t):=by simp [List.append_assoc]
     _=seg1++blk_s++(blk_m++c3):=by rw [hsp_m]
     _=(seg1++(blk_s++blk_m))++c3:=by simp [List.append_assoc]
 · simp [_j3,hQw_cmds,_q0,_j59,_k3];rfl
 · simpa [_j3,hQw_cmds,_q0,_j59,_k3] using hseg_all
 · exact _j7 hQw_al ⟨trivial,trivial,trivial⟩
 · simp only [_j3,hQw_cmds,_q0,_j59,_k3,
     List.length_append,List.length_cons,List.length_nil]
   change cs.length+2=p.t+burstG c (ell+1) - burstG c ell
   rw [hcs_len];unfold burstM;omega
 · simp [_q2,hQw_lbl,_j5]
theorem _j58 (L : _x6) (seed : List ℕ) {v : List Move} (hvne : v ≠ [])
   {i k_tpl c ell : ℕ} {cs : List Cmd} {carry : List Bool}
   (hc1 : 1 ≤ c) (hc32 : c ≤ 32)
   (hi11 : i % 32=11)
   (hphase : (rCount v+(dimOf L seed).t*sCount v) %
       (dimOf L seed).d =
     (1+(dimOf L seed).t*i) %
       (dimOf L seed).d)
   (hfree : _q9 L seed (i % (dimOf L seed).D) =
     List.replicate (((dimOf L seed).t - 2) *
       (dimOf L seed).h) true)
   (hcarry : carry.length=burstA (dimOf L seed).R
       (dimOf L seed).t c ell)
   (hcs_len : cs.length=burstM (dimOf L seed).t c ell)
   (hcs_X : cs.count .X=burstN (dimOf L seed).R
       (dimOf L seed).t c ell)
   (hcs_hd : cs.head?=some .Y)
   (hcs_S : ∀ idx < cs.length,cs[idx]?=some .X → isS ((k_tpl+idx) % 32)=true) :
   let p:=dimOf L seed
   let W:=buildW p.D p.t (_q1 L seed)
   ∃ (out segBits carry' : List Bool),
     _j4 p.d (T_out p.t W (v++List.replicate p.t .r))=_j4 p.d (T_out p.t W v)++out ∧
     carry++out=segBits++carry' ∧
     WeakSeg p.t k_tpl (cs++[.Y,.Y]) segBits ∧
     carry'.length=burstA p.R p.t c (ell+1):=by
 intro p W
 have ht:=p.t_ge10
 have hR : 100 ≤ p.R:=by have:=p.R_ge;omega
 have hi0_32 : (i % p.D) % 32=11:=by rw [_k7 p.D_dvd32];exact hi11
 have hlive : isLive (i % p.D)=true:=by simp [isLive,isS,hi0_32]
 have hneE : _j34 (i % 32)=false:=by rw [hi11];decide
 have happ:=_j15 L seed hvne hlive hneE hphase
 dsimp only at happ
 rw [hfree] at happ
 have hA:=_j53 p hc1 hc32 ell
 have hB:=_j53 p hc1 hc32 (ell+1)
 have hAle : burstA p.R p.t c ell ≤ p.t:=by rcases hA with h | ⟨_,_⟩ <;> omega
 have hBle : burstA p.R p.t c (ell+1) ≤ p.t:=by rcases hB with h | ⟨_,_⟩ <;> omega
 have hsum : _q8 p.t cs+burstA p.R p.t c (ell+1) =
     burstA p.R p.t c ell+(p.t - 2)*(p.t+1):=by
   have h1:=_j195 p.t cs
   rw [hcs_len,hcs_X] at h1
   have h2:=_j102 p.R c ell hR hc1 hc32
   have ht_eq : p.t=256*p.R+1:=rfl
   rw [ht_eq] at h1 ⊢
   change _q8 (256*p.R+1) cs+burstN p.R (256*p.R+1) c ell =
     burstM (256*p.R+1) c ell*(256*p.R+1+1) at h1
   change _q8 (256*p.R+1) cs+burstA p.R (256*p.R+1) c (ell+1) =
     burstA p.R (256*p.R+1) c ell+(256*p.R+1 - 2)*(256*p.R+1+1)
   dsimp only at h2
   omega
 obtain ⟨seg1,c1,hsp1,hw1,hc1'⟩:=_j221 hAle hcarry hcs_hd hsum hcs_S
 obtain ⟨blk_s,c2,hsp_s,hwb_s,hc2'⟩:=_j198 (k:=k_tpl+cs.length) hBle hc1'
 obtain ⟨blk_m,c3,hsp_m,hwb_m,hc3'⟩:=_j199 (k:=k_tpl+cs.length+1) ht hB hc2'
 have hw_tail : WeakSeg p.t (k_tpl+cs.length) [.Y,.Y] (blk_s++blk_m) :=
   WeakSeg.cons hwb_s (by rw [← List.append_nil blk_m];exact WeakSeg.cons hwb_m (WeakSeg.nil _))
 refine ⟨List.replicate ((p.t - 2)*p.h) true++slab p.t++mesh p.t,
   seg1++(blk_s++blk_m),c3,?_,?_,hw1.append hw_tail,hc3'⟩
 · simpa [List.append_assoc] using happ
 · calc carry++(List.replicate ((p.t - 2)*p.h) true++slab p.t++mesh p.t)
       = (carry++List.replicate ((p.t - 2)*(p.t+1)) true)++slab p.t++mesh p.t:=by
           simp [DimParams.h,List.append_assoc]
     _=(seg1++c1)++slab p.t++mesh p.t:=by rw [hsp1]
     _=seg1++(c1++slab p.t)++mesh p.t:=by simp [List.append_assoc]
     _=seg1++(blk_s++c2)++mesh p.t:=by rw [hsp_s]
     _=seg1++blk_s++(c2++mesh p.t):=by simp [List.append_assoc]
     _=seg1++blk_s++(blk_m++c3):=by rw [hsp_m]
     _=(seg1++(blk_s++blk_m))++c3:=by simp [List.append_assoc]
theorem WeakSeg.split_append {t k : ℕ} {cs1 cs2 : List Cmd} {bs : List Bool}
   (h : WeakSeg t k (cs1++cs2) bs) :
   ∃ b1 b2,bs=b1++b2 ∧ WeakSeg t k cs1 b1 ∧ WeakSeg t (k+cs1.length) cs2 b2:=by
 induction cs1 generalizing k bs with
 | nil => exact ⟨[],bs,rfl,WeakSeg.nil k,by simpa using h⟩
 | cons c cs1 ih =>
   cases h with
   | @cons _ _ _ bx by_ hbx htail =>
     obtain ⟨b1,b2,hby,h1,h2⟩:=ih htail
     refine ⟨bx++b1,b2,by rw [hby,List.append_assoc],WeakSeg.cons hbx h1,?_⟩
     simpa [Nat.add_assoc,Nat.add_comm 1 cs1.length] using h2
theorem StrictSeg.split_append {D t k : ℕ} {inP outP : Bool} {cs1 cs2 : List Cmd} {bs : List Bool}
   (h : StrictSeg D t k inP outP (cs1++cs2) bs) :
   ∃ midP b1 b2,bs=b1++b2 ∧
     StrictSeg D t k inP midP cs1 b1 ∧
     StrictSeg D t (k+cs1.length) midP outP cs2 b2:=by
 induction cs1 generalizing k inP bs with
 | nil => exact ⟨inP,[],bs,rfl,StrictSeg.nil k inP,by simpa using h⟩
 | cons c cs1 ih =>
   cases h with
   | @cons_X _ _ _ bx by_ hbx htail =>
     obtain ⟨midP,b1,b2,hby,h1,h2⟩:=ih htail
     refine ⟨midP,bx++b1,b2,by rw [hby,List.append_assoc],StrictSeg.cons_X hbx h1,?_⟩
     simpa [Nat.add_assoc,Nat.add_comm 1 cs1.length] using h2
   | @cons_Y _ _ _ _ bx by_ hbx hpr htail =>
     obtain ⟨midP,b1,b2,hby,h1,h2⟩:=ih htail
     refine ⟨midP,bx++b1,b2,by rw [hby,List.append_assoc],StrictSeg.cons_Y hbx hpr h1,?_⟩
     simpa [Nat.add_assoc,Nat.add_comm 1 cs1.length] using h2
theorem _j9 {d t : ℕ} {v : List Move} {i : ℕ} {cs : List Cmd}
   (hphase : (rCount v+t*sCount v) % d=(1+t*i) % d) :
   (rCount (v++_j1 t cs)+t*sCount (v++_j1 t cs)) % d =
     (1+t*(i+cs.length)) % d:=by
 rw [_z2,_z1]
 have hpc:=_j241 t cs
 have h1 : rCount v+rCount (_j1 t cs)+t*(sCount v+sCount (_j1 t cs)) =
     (rCount v+t*sCount v)+t*cs.length:=by
   have : t*(sCount v+sCount (_j1 t cs))=t*sCount v+t*sCount (_j1 t cs):=by ring
   omega
 rw [h1,Nat.add_mod,hphase,← Nat.add_mod]
 congr 1;ring
theorem _j95 (L : _x6) (seed : List ℕ) {v : List Move} (hvne : v ≠ [])
   {i k c r ell0 m : ℕ} {carry : List Bool}
   (hc : c=3 ∨ c=32)
   (hr : r=7 ∨ r=11 ∨ r=19)
   (hcr : (c=3 → r=19) ∧ (c=32 → (r=7 ∨ r=11)))
   (hi32 : i % 32=(r+1) % 32)
   (hphase : (rCount v+(dimOf L seed).t*sCount v) %
       (dimOf L seed).d =
     (1+(dimOf L seed).t*i) %
       (dimOf L seed).d)
   (hcarry : _j42 (burstA (dimOf L seed).R
       (dimOf L seed).t c ell0) true carry)
   (hk32 : k % 32=(i+(if c=3 then 1 else 4)+burstG c ell0) % 32)
   (hnowrap : ∀ step < m,∀ b < 32,(i+32*step+b) %
       (dimOf L seed).D <
       (dimOf L seed).D - 1)
   (hfree_step : ∀ step < m,
     let p:=dimOf L seed
     let iw:=i+32*step+31
     _q9 L seed (iw % p.D) =
       _q5 p.t (burstA p.R p.t c (ell0+step)) (burstA p.R p.t c (ell0+step+1))
         (_k2 p.D (iw % p.D+(if c=3 then 1 else 4)+burstG c (ell0+step))
           [.Y] [] (burstN p.R p.t c (ell0+step)) (burstM p.t c (ell0+step))))
   (hbound_ell : ell0+m ≤ 128*c)
   (hell0_pos : 1 ≤ ell0) :
   let p:=dimOf L seed
   let W:=buildW p.D p.t (_q1 L seed)
   let loopCmds:=_j6 m (List.replicate 31 .Y++[.X])
   ∃ (Q_new : List Chunk) (out segBits carry' : List Bool),
     _j4 p.d (T_out p.t W (v++_j1 p.t loopCmds))=_j4 p.d (T_out p.t W v)++out ∧
     carry++out=segBits++carry' ∧
     StrictSeg p.D p.t k false false (_j0 Q_new) segBits ∧
     _k8 p.P p.D k Q_new ∧
     _j42 (burstA p.R p.t c (ell0+m)) true carry' ∧
     (_j0 Q_new).length=m*(31+p.t)+burstG c (ell0+m) - burstG c ell0 ∧
     _j5 Q_new=[]:=by
 intro p W
 have ht:=p.t_ge10
 have hD:=p.D_ge32
 have hR : 100 ≤ p.R:=by have:=p.R_ge;omega
 have hc1 : 1 ≤ c:=by rcases hc with rfl | rfl <;> omega
 have hc32 : c ≤ 32:=by rcases hc with rfl | rfl <;> omega
 induction m generalizing v i k ell0 carry with
 | zero =>
   exact ⟨[],[],[],carry,by simp [_j6,_j1],by simp,
     by rw [show _j0 []=[] from rfl];exact StrictSeg.nil k false,trivial,hcarry,by simp [_j0],rfl⟩
 | succ m ih =>
   change (rCount v+p.t*sCount v) % p.d=(1+p.t*i) % p.d at hphase
   have hA_ell0:=_j53 p hc1 hc32 ell0
   have hA_pos : burstA p.R p.t c ell0 ≠ 0:=by
     have hlt : ell0 < 128*c:=by omega
     have h:=(_j50 p.R c ell0 hR hc32 hell0_pos hlt).1
     change burstA p.R (256*p.R+1) c ell0 ≠ 0
     omega
   have hcmds31 : _j1 p.t (List.replicate 31 .Y)=List.replicate 31 .s:=by
     clear ih hfree_step hnowrap
     suffices ∀ n,_j1 p.t (List.replicate n .Y)=List.replicate n .s from this 31
     intro n;induction n with | zero => rfl | succ n ihn => simp [List.replicate_succ,_x4,_q3,ihn]
   obtain ⟨out1,seg1,c1,hasH1,happ1,hsp1,hst1,hc1',hlastH1,_⟩ :=
     _j45 L seed hvne (i:=i) (k:=k) (A:=burstA p.R p.t c ell0) (m:=31)
       (inP:=false) (hasHole:=true) (carry:=carry)
       hphase hA_ell0 hcarry
       (fun b hb => by simpa using hnowrap 0 (by omega) b (by omega))
       (fun _ _ _ => rfl)
       (fun hA0 => absurd hA0 hA_pos)
       (by simp)
   have hlast_nonH : isH ((i+31 - 1) % 32)=false:=by
     have hm : (i+31 - 1) % 32=(r+31) % 32:=by omega
     rw [hm];rcases hr with rfl | rfl | rfl <;> decide
   have hhasH1_t : hasH1=true:=hlastH1 (by omega) hlast_nonH
   set v1:=v++List.replicate 31 .s
   have hv1ne : v1 ≠ []:=by simp [v1,hvne]
   have hph1 : (rCount v1+p.t*sCount v1) % p.d=(1+p.t*(i+31)) % p.d:=by
     have h1:=_j9 (cs:=List.replicate 31 .Y) hphase
     rw [hcmds31] at h1
     simpa [v1] using h1
   have hiw_32 : (i+31) % 32=r:=by rcases hr with rfl | rfl | rfl <;> omega
   have hrw : (i+31) % 32=7 ∨ (i+31) % 32=11 ∨ (i+31) % 32=19:=by rw [hiw_32];exact hr
   have hkw_32 : (k+31) % 32=(i+31+(if c=3 then 1 else 4)+burstG c ell0) % 32:=by
     rw [Nat.add_mod k 31,hk32,← Nat.add_mod]
     congr 1;omega
   have hpen_end : burstA p.R p.t c (ell0+1)=0 → ((if c=3 then 1 else 4)+burstG c (ell0+1)) % 32=4:=by
     intro hB0
     have hge : 128*c ≤ ell0+1:=by
       by_contra hlt
       have h:=(_j50 p.R c (ell0+1) hR hc32 (by omega) (by omega)).1
       change burstA p.R (256*p.R+1) c (ell0+1)=0 at hB0
       omega
     have heq : ell0+1=128*c:=by omega
     rw [heq]
     have hg : burstG c (128*c)=c:=by
       have hd128 : (128*c) / 128=c:=Nat.mul_div_cancel_left c (by decide : 0 < 128)
       simp only [burstG,hd128];exact min_self c
     rw [hg];rcases hc with rfl | rfl <;> decide
   obtain ⟨Qw,out2,seg2,c2,happ2,hsp2,hQw_cmds,hst2,hQw_al,hc2',hQw_len,hQw_lbl⟩ :=
     _j91 L seed hv1ne (i:=i+31) (k:=k+31) (j:=0) (c:=c) (ell:=ell0)
       (prefLen:=1) (pay:=[]) (carry:=c1)
       hc1 hc32 hrw (Or.inl rfl) (by simp) (by simp) hph1 (by simpa using hfree_step 0 (by omega))
       hc1'.1 hkw_32 (by simp) hpen_end
   set v2:=v1++List.replicate p.t .r
   have hv2ne : v2 ≠ []:=by simp [v2,hv1ne]
   have hph2 : (rCount v2+p.t*sCount v2) % p.d=(1+p.t*(i+32)) % p.d:=by
     have h1:=_j9 (cs:=[.X]) hph1
     simpa [v2,_j1,_q3,Nat.add_assoc] using h1
   set k2:=k+31+(_j0 Qw).length
   have hge_g0 : burstG c ell0 ≤ burstG c (ell0+1) :=
     min_le_min le_rfl (Nat.div_le_div_right (by omega))
   have hk2_32 : k2 % 32=(i+32+(if c=3 then 1 else 4)+burstG c (ell0+1)) % 32:=by
     have ht32:=p.t_mod32
     simp only [k2,hQw_len]
     have h1 : k+31+(p.t+burstG c (ell0+1) - burstG c ell0) =
         (k+(burstG c (ell0+1) - burstG c ell0))+(31+p.t):=by omega
     rw [h1,Nat.add_mod (k+_),Nat.add_mod k,hk32]
     have : (31+p.t) % 32=0:=by omega
     rw [this,add_zero,Nat.mod_mod,← Nat.add_mod]
     have h2 : i+(if c=3 then 1 else 4)+burstG c ell0+(burstG c (ell0+1) - burstG c ell0) =
         i+(if c=3 then 1 else 4)+burstG c (ell0+1):=by omega
     rw [h2]
     omega
   obtain ⟨Q_rest,out3,seg3,carry',happ3,hsp3,hst3,hQr_al,hc',hQr_len,hQr_lbl⟩ :=
     ih (v:=v2) hv2ne (i:=i+32) (k:=k2) (ell0:=ell0+1) (carry:=c2)
       (by omega) hph2 hc2' hk2_32
       (fun step hst b hb => by
         have:=hnowrap (step+1) (by omega) b hb
         simpa [show i+32*(step+1)+b=i+32+32*step+b by omega] using this)
       (fun step hst => by
         have:=hfree_step (step+1) (by omega)
         simpa [show i+32*(step+1)+31=i+32+32*step+31 by omega,
                show ell0+(step+1)=ell0+1+step by omega] using this)
       (by omega) (by omega)
   obtain ⟨hbl_al,hbl_cmds,hbl_lbl⟩:=_j2 p.P p.D k 31
   have hloop_eq : _j6 (m+1) (List.replicate 31 Cmd.Y++[.X]) =
       List.replicate 31 .Y++[.X]++_j6 m (List.replicate 31 .Y++[.X]):=by
     simp [_j6,List.replicate_succ]
   have hge_gm : burstG c (ell0+1) ≤ burstG c (ell0+1+m) :=
     min_le_min le_rfl (Nat.div_le_div_right (by omega))
   have hQw_len' : (_j0 Qw).length=p.t+burstG c (ell0+1) - burstG c ell0:=hQw_len
   refine ⟨List.replicate 31 .blank++Qw++Q_rest,out1++out2++out3,
     seg1++seg2++seg3,carry',?_,?_,?_,?_,by simpa [Nat.add_assoc,Nat.add_comm 1 m] using hc',?_,?_⟩
   · rw [hloop_eq,_k9,_k9,hcmds31]
     have hX : _j1 p.t [.X]=List.replicate p.t .r:=by simp [_j1,_q3]
     rw [hX,show v++(List.replicate 31 Move.s++List.replicate p.t Move.r++_j1 p.t (_j6 m (List.replicate 31 Cmd.Y++[.X]))) =
         v2++_j1 p.t (_j6 m (List.replicate 31 Cmd.Y++[.X])) by simp [v2,v1,List.append_assoc]]
     rw [happ3]
     change _j4 p.d (T_out p.t W v2)=_j4 p.d (T_out p.t W v1)++out2 at happ2
     change _j4 p.d (T_out p.t W v1)=_j4 p.d (T_out p.t W v)++out1 at happ1
     rw [happ2,happ1];simp only [List.append_assoc]
   · calc carry++(out1++out2++out3)
         = (carry++out1)++out2++out3:=by simp [List.append_assoc]
       _=(seg1++c1)++out2++out3:=by rw [hsp1]
       _=seg1++(c1++out2)++out3:=by simp [List.append_assoc]
       _=seg1++(seg2++c2)++out3:=by rw [hsp2]
       _=(seg1++seg2)++(c2++out3):=by simp [List.append_assoc]
       _=(seg1++seg2)++(seg3++carry'):=by rw [hsp3]
       _=(seg1++seg2++seg3)++carry':=by simp [List.append_assoc]
   · simp only [_j3,hbl_cmds]
     have hst1' : StrictSeg p.D p.t k false false (List.replicate 31 .Y) seg1:=by
       simpa using hst1
     have h12:=hst1'.append (by rw [List.length_replicate];exact hst2)
     have hk2_eq : k+(List.replicate 31 Cmd.Y++_j0 Qw).length=k2:=by
       simp only [List.length_append,List.length_replicate,k2];ring
     exact h12.append (by rw [hk2_eq];exact hst3)
   · refine _j7 (_j7 hbl_al ?_) ?_
     · rw [hbl_cmds,List.length_replicate];exact hQw_al
     · rw [_j3,hbl_cmds,List.length_append,List.length_replicate,← Nat.add_assoc]
       exact hQr_al
   · simp only [_j3,hbl_cmds,List.length_append,List.length_replicate,hQw_len',hQr_len]
     rw [show ell0+(m+1)=ell0+1+m by omega]
     have hmul : (m+1)*(31+p.t)=31+p.t+m*(31+p.t):=by ring
     rw [hmul];omega
   · simp only [_q2,hbl_lbl,hQw_lbl,hQr_lbl,List.append_nil,List.map_nil,ite_self]
set_option maxHeartbeats 800000 in
theorem _j69 (L : _x6) (seed : List ℕ) {v : List Move} (hvne : v ≠ [])
   {i k j r : ℕ} {inP : Bool}
   (hr : r=7 ∨ r=11)
   (hi_q : qConst ∣ i)
   (hnon_target : r=11 → (i % (dimOf L seed).D) / qConst ≠ L.target)
   (hphase : (rCount v+(dimOf L seed).t*sCount v) %
       (dimOf L seed).d =
     (1+(dimOf L seed).t*i) %
       (dimOf L seed).d)
   (hk32 : k % 32=(i+4) % 32)
   (hkD : r=11 → k % (dimOf L seed).D =
     (i+4+qConst*j) % (dimOf L seed).D)
   (hinP : inP=true → i % (dimOf L seed).D=0) :
   let p:=dimOf L seed
   let W:=buildW p.D p.t (_q1 L seed)
   let v_sec:=(i % p.D) / qConst
   ∃ (Q_new : List Chunk) (out : List Bool) (outP : Bool),
     _j4 p.d (T_out p.t W (v++_j1 p.t (_x5 r)))=_j4 p.d (T_out p.t W v)++out ∧
     StrictSeg p.D p.t k inP outP (_j0 Q_new) out ∧
     _k8 p.P p.D k Q_new ∧
     1 ≤ Q_new.length ∧
     (_j0 Q_new).length=qConst+4096*(p.t - 1)+32 ∧
     _j5 Q_new=(if r=11 then (L.table v_sec).map (fun u => (u+j) % p.P) else []) ∧
     (outP=true → (i+qConst) % p.D=0):=by
 intro p W v_sec
 have ht:=p.t_ge10
 have hD:=p.D_ge32
 have hR : 100 ≤ p.R:=by have:=p.R_ge;omega
 have hq32 : 32 ∣ qConst:=⟨4100,by unfold qConst;ring⟩
 have hi32 : i % 32=0:=Nat.mod_eq_zero_of_dvd (dvd_trans hq32 hi_q)
 have hqD : qConst ∣ p.D:=⟨p.P,by unfold DimParams.D;rfl⟩
 have hi0_q : qConst ∣ (i % p.D):=by
   obtain ⟨a,ha⟩:=hi_q
   obtain ⟨b,hb⟩:=hqD
   have hdm:=Nat.div_add_mod i p.D
   have : i % p.D=qConst*(a - b*(i / p.D)):=by
     have : qConst*(b*(i / p.D)) ≤ qConst*a:=by
       rw [← ha,← mul_assoc,← hb];exact Nat.mul_div_le i p.D
     rw [Nat.mul_sub_left_distrib,← ha,← mul_assoc,← hb];omega
   exact ⟨a - b*(i / p.D),this⟩
 change (rCount v+p.t*sCount v) % p.d=(1+p.t*i) % p.d at hphase
 have hv_lt : v_sec < L.P:=(Nat.div_lt_iff_lt_mul (by unfold qConst;omega)).mpr (by
   have:=Nat.mod_lt i (by omega : 0 < p.D)
   rw [show L.P*qConst=p.D by unfold DimParams.D;change L.P*qConst=qConst*L.P;ring]
   exact this)
 have hi0_eq : i % p.D=qConst*v_sec:=by
   obtain ⟨m,hm⟩:=hi0_q
   have hdiv : v_sec=m:=by simp only [v_sec,hm];exact Nat.mul_div_cancel_left m (by unfold qConst;omega)
   rw [hdiv,hm]
 have hi_add_mod : ∀ off < qConst,(i+off) % p.D=i % p.D+off:=by
   intro off hoff
   have h1 : i % p.D+off < p.D:=by
     rw [hi0_eq]
     have : qConst*(v_sec+1) ≤ qConst*L.P:=Nat.mul_le_mul_left qConst hv_lt
     have : qConst*(v_sec+1)=qConst*v_sec+qConst:=by ring
     change qConst*v_sec+off < qConst*L.P;omega
   rw [Nat.add_mod,Nat.mod_eq_of_lt (by omega : off < p.D),Nat.mod_eq_of_lt h1]
 have hle_q : qConst*v_sec+qConst ≤ p.D:=by
   have hmul : qConst*(v_sec+1) ≤ qConst*L.P:=Nat.mul_le_mul_left qConst hv_lt
   rw [Nat.mul_add,Nat.mul_one] at hmul
   exact hmul
 have hcmdsY : ∀ n,_j1 p.t (List.replicate n .Y)=List.replicate n .s:=by
   intro n;induction n with | zero => rfl | succ n ihn => simp [List.replicate_succ,_x4,_q3,ihn]
 obtain ⟨out1,seg1,c1,_,happ1,hsp1,hst1,hc1',_,_⟩ :=
   _j45 L seed hvne (i:=i) (k:=k) (A:=0) (m:=r) (inP:=inP) (hasHole:=false) (carry:=[])
     hphase (Or.inl rfl) ⟨rfl,by simp⟩
     (fun off hoff => by
       rw [hi_add_mod off (by unfold qConst;omega)]
       have hle : i % p.D+qConst ≤ p.D:=by rw [hi0_eq];exact hle_q
       change i % p.D+off < p.D - 1
       unfold qConst at *;rcases hr with rfl | rfl <;> omega)
     (by simp)
     (fun _ off hoff hH => _j124 p.D_dvd32 hH (by omega))
     (fun hin => ⟨by rcases hr with rfl | rfl <;> omega,rfl,by rw [hi32];decide⟩)
 rw [List.nil_append,List.eq_nil_of_length_eq_zero hc1'.1,List.append_nil] at hsp1
 have hr_ne0 : r ≠ 0:=by rcases hr with rfl | rfl <;> omega
 simp only [hr_ne0,↓reduceIte] at hst1
 set v1:=v++List.replicate r .s
 have hv1ne : v1 ≠ []:=by simp [v1,hvne]
 have hph1 : (rCount v1+p.t*sCount v1) % p.d=(1+p.t*(i+r)) % p.d:=by
   have:=_j9 (cs:=List.replicate r .Y) hphase
   simpa [v1,hcmdsY] using this
 have hir_mod : (i+r) % p.D=qConst*v_sec+r:=by
   rw [hi_add_mod r (by unfold qConst;omega),hi0_eq]
 have hfree0 : _q9 L seed ((i+r) % p.D) =
     _q5 p.t (burstA p.R p.t 32 0) (burstA p.R p.t 32 1)
       (_k2 p.D ((i+r) % p.D+4+burstG 32 0)
         (List.replicate (if r=11 then 22 else 1) .Y) (if r=11 then L.table v_sec else [])
         (burstN p.R p.t 32 0) (burstM p.t 32 0)):=by
   rw [hir_mod]
   have hne0 : qConst*v_sec+r ≠ 0:=by omega
   have hmod32 : (qConst*v_sec+r) % 32=r:=by
     rw [show qConst*v_sec+r=32*(4100*v_sec)+r by unfold qConst;ring,Nat.mul_add_mod]
     rcases hr with rfl | rfl <;> decide
   have hdiv_q : (qConst*v_sec+r) / qConst=v_sec:=by
     rw [Nat.mul_add_div (by unfold qConst;omega),Nat.div_eq_of_lt (by unfold qConst;omega),add_zero]
   have hmod_q : (qConst*v_sec+r) % qConst=r:=by
     rw [Nat.mul_add_mod,Nat.mod_eq_of_lt (by unfold qConst;omega)]
   have hell0 : r / 32=0:=by rcases hr with rfl | rfl <;> decide
   rcases hr with rfl | rfl
   · simp [_q9,hmod32,hmod_q,hell0];rfl
   · have hnt : v_sec ≠ L.target:=hnon_target rfl
     simp [_q9,hmod32,hdiv_q,hnt,hmod_q,hell0];rfl
 have hpay0_len : (if r=11 then L.table v_sec else []).length ≤ p.a:=by
   split_ifs
   · exact _j115 L seed hv_lt
   · simp
 have hpay0_lt : ∀ u ∈ (if r=11 then L.table v_sec else []),u < L.P:=by
   intro u hu;split_ifs at hu
   · exact L.hbound v_sec u hu
   · simp at hu
 have hkD0 : (if r=11 then L.table v_sec else []) ≠ [] →
     (k+r) % p.D=((i+r) % p.D+(if (32 : ℕ)=3 then 1 else 4)+burstG 32 0+qConst*j) % p.D:=by
   intro hne
   have hr11 : r=11:=by by_contra h;simp [h] at hne
   have h1:=hkD hr11
   simp only [burstG,Nat.zero_div,Nat.min_zero,add_zero,show (32 : ℕ) ≠ 3 by omega,↓reduceIte]
   rw [Nat.add_mod k r,h1,← Nat.add_mod,show i+4+qConst*j+r=(i+r)+(4+qConst*j) by omega]
   rw [show (i+r) % p.D+4+qConst*j=(i+r) % p.D+(4+qConst*j) by ring,
       Nat.add_mod ((i+r) % p.D),Nat.mod_mod,← Nat.add_mod]
 have hB1_ne0 : burstA p.R p.t 32 1 ≠ 0:=by
   have h:=(_j50 p.R 32 1 hR (by omega) (by omega) (by omega)).1
   change burstA p.R (256*p.R+1) 32 1 ≠ 0
   omega
 obtain ⟨Q0,out2,seg2,c2,happ2,hsp2,hQ0_cmds,hst2,hQ0_al,hc2',hQ0_len,hQ0_lbl⟩ :=
   _j91 L seed hv1ne (i:=i+r) (k:=k+r) (j:=j) (c:=32) (ell:=0)
     (prefLen:=if r=11 then 22 else 1) (pay:=if r=11 then L.table v_sec else []) (carry:=[])
     (by omega) (by omega) (by rcases hr with rfl | rfl <;> omega) (by rcases hr with rfl | rfl <;> simp)
     hpay0_len hpay0_lt hph1 (by simpa using hfree0) (by simp [_j106])
     (by simp [burstG];omega) hkD0 (fun h => absurd h hB1_ne0)
 have hN0_ne0 : burstN p.R p.t 32 0 ≠ 0:=by
   have h:=(_j66 p.R 32 0 hR (by omega) (by omega)).1 (by omega) |>.1
   change burstN p.R (256*p.R+1) 32 0 ≠ 0
   omega
 have hN0_ne0' : burstN (dimOf L seed).R (dimOf L seed).t 32 0 ≠ 0:=hN0_ne0
 simp only [hN0_ne0',↓reduceIte] at hQ0_lbl
 set v2:=v1++List.replicate p.t .r
 have hv2ne : v2 ≠ []:=by simp [v2,hv1ne]
 have hph2 : (rCount v2+p.t*sCount v2) % p.d=(1+p.t*(i+r+1)) % p.d:=by
   have:=_j9 (cs:=[.X]) hph1
   simpa [v2,_j1,_q3,Nat.add_assoc] using this
 set k2:=k+r+(_j0 Q0).length
 have hQ0_len' : (_j0 Q0).length=p.t+burstG 32 (0+1) - burstG 32 0:=hQ0_len
 have hk2_32 : k2 % 32=(i+r+1+4+burstG 32 1) % 32:=by
   have ht32:=p.t_mod32
   simp only [k2,hQ0_len',burstG];omega
 have hfree_loop : ∀ step < 4095,
     let iw:=i+r+1+32*step+31
     _q9 L seed (iw % p.D) =
       _q5 p.t (burstA p.R p.t 32 (1+step)) (burstA p.R p.t 32 (1+step+1))
         (_k2 p.D (iw % p.D+4+burstG 32 (1+step))
           [.Y] [] (burstN p.R p.t 32 (1+step)) (burstM p.t 32 (1+step))):=by
   intro step hstep iw
   have hoff_lt : r+1+32*step+31 < qConst:=by unfold qConst;omega
   have hiw_mod : iw % p.D=qConst*v_sec+(r+32*(step+1)):=by
     have h1 : iw=i+(r+1+32*step+31):=by omega
     rw [h1,hi_add_mod _ hoff_lt,hi0_eq];ring
   rw [hiw_mod]
   have hne0 : qConst*v_sec+(r+32*(step+1)) ≠ 0:=by omega
   have hmod32 : (qConst*v_sec+(r+32*(step+1))) % 32=r:=by
     rw [show qConst*v_sec+(r+32*(step+1))=32*(4100*v_sec+(step+1))+r by unfold qConst;ring,
         Nat.mul_add_mod]
     rcases hr with rfl | rfl <;> decide
   have hdiv_q : (qConst*v_sec+(r+32*(step+1))) / qConst=v_sec:=by
     rw [Nat.mul_add_div (by unfold qConst;omega),Nat.div_eq_of_lt (by unfold qConst;omega),add_zero]
   have hmod_q : (qConst*v_sec+(r+32*(step+1))) % qConst=r+32*(step+1):=by
     rw [Nat.mul_add_mod,Nat.mod_eq_of_lt (by unfold qConst;omega)]
   have hell : (r+32*(step+1)) / 32=1+step:=by rcases hr with rfl | rfl <;> omega
   have hell_ne0 : (1+step) ≠ 0:=by omega
   rcases hr with rfl | rfl
   · simp [_q9,hmod32,hmod_q,hell];rfl
   · have hnt : v_sec ≠ L.target:=hnon_target rfl
     simp [_q9,hmod32,hdiv_q,hnt,hmod_q,hell];rfl
 obtain ⟨Q_loop,out3,seg3,c3,happ3,hsp3,hst3,hQl_al,hc3',hQl_len,hQl_lbl⟩ :=
   _j95 L seed hv2ne (i:=i+r+1) (k:=k2) (c:=32) (r:=r) (ell0:=1) (m:=4095)
     (carry:=c2) (Or.inr rfl) (by rcases hr with rfl | rfl <;> simp) ⟨by omega,fun _ => hr⟩
     (by omega) hph2 hc2' (by simpa using hk2_32)
     (fun step hstep b hb => by
       have hoff : r+1+32*step+b < qConst:=by unfold qConst;omega
       rw [show i+r+1+32*step+b=i+(r+1+32*step+b) by omega,hi_add_mod _ hoff,hi0_eq]
       change qConst*v_sec+(r+1+32*step+b) < p.D - 1
       unfold qConst at *;omega)
     (fun step hstep => by simpa using hfree_loop step hstep)
     (by omega) (by omega)
 have hA_end : burstA p.R p.t 32 (1+4095)=0:=_j208 p.R p.t 32 (by omega)
 have hc3_nil : c3=[]:=List.eq_nil_of_length_eq_zero (by rw [hc3'.1,hA_end])
 rw [hc3_nil,List.append_nil] at hsp3
 set v3:=v2++_j1 p.t (_j6 4095 (List.replicate 31 .Y++[.X]))
 have hv3ne : v3 ≠ []:=by simp [v3,hv2ne]
 have hloop_len : (_j6 4095 (List.replicate 31 Cmd.Y++[.X])).length=4095*32:=by simp [_x7]
 have hph3 : (rCount v3+p.t*sCount v3) % p.d=(1+p.t*(i+r+1+4095*32)) % p.d:=by
   have h1:=_j9 (cs:=_j6 4095 (List.replicate 31 .Y++[.X])) hph2
   rw [hloop_len] at h1
   exact h1
 set k3:=k2+(_j0 Q_loop).length
 have hk3_eq : k3=k+(131041+r)+4096*(p.t - 1)+32:=by
   have hg0 : burstG 32 0=0:=by simp [burstG]
   have hg1 : burstG 32 1=0:=by simp [burstG]
   have hg4096 : burstG 32 (1+4095)=32:=by simp [burstG]
   simp only [k3,k2,hQ0_len',hQl_len,hg0,hg1,hg4096];omega
 have hk3_32 : k3 % 32=(i+r+1+4095*32+4) % 32:=by
   have ht32:=p.t_mod32
   rw [hk3_eq]
   have h1 : (4096*(p.t - 1)) % 32=0:=by
     rw [show 4096*(p.t - 1)=32*(128*(p.t - 1)) by ring,Nat.mul_mod_right]
   omega
 obtain ⟨out4,seg4,c4,_,happ4,hsp4,hst4,hc4',_,_⟩ :=
   _j45 L seed hv3ne (i:=i+r+1+4095*32) (k:=k3) (A:=0) (m:=158 - r)
     (inP:=false) (hasHole:=false) (carry:=[])
     hph3 (Or.inl rfl) ⟨rfl,by simp⟩
     (fun off hoff => by
       have hlt : r+1+4095*32+off < qConst - 1:=by unfold qConst;omega
       rw [show i+r+1+4095*32+off=i+(r+1+4095*32+off) by omega,
           hi_add_mod _ (by omega),hi0_eq]
       change qConst*v_sec+(r+1+4095*32+off) < p.D - 1
       unfold qConst at *;rcases hr with rfl | rfl <;> omega)
     (by simp)
     (fun _ off hoff hH => _j124 p.D_dvd32 hH (by omega))
     (by simp)
 rw [List.nil_append,List.eq_nil_of_length_eq_zero hc4'.1,List.append_nil] at hsp4
 have h158_ne0 : 158 - r ≠ 0:=by rcases hr with rfl | rfl <;> omega
 simp only [h158_ne0,↓reduceIte] at hst4
 set v4:=v3++List.replicate (158 - r) .s
 have hv4ne : v4 ≠ []:=by simp [v4,hv3ne]
 have hi4_eq : i+r+1+4095*32+(158 - r)=i+qConst - 1:=by unfold qConst;omega
 have hph4 : (rCount v4+p.t*sCount v4) % p.d=(1+p.t*(i+qConst - 1)) % p.d:=by
   have h1:=_j9 (cs:=List.replicate (158 - r) .Y) hph3
   rw [hcmdsY,List.length_replicate,hi4_eq] at h1
   exact h1
 set k4:=k3+(158 - r)
 have hk4_32 : k4 % 32=(i+qConst - 1+4) % 32:=by
   simp only [k4];omega
 obtain ⟨Q_last,out5,outP,happ5,hst5,hQlast_al,hQlast_len,hQlast_cmds_len,hQlast_lbl,houtP⟩ :=
   _j169 L seed hv4ne (i:=i+qConst - 1) (k:=k4) (inP:=false) hph4 hk4_32 (by simp)
 obtain ⟨hbl1_al,hbl1_cmds,hbl1_lbl⟩:=_j2 p.P p.D k r
 obtain ⟨hbl4_al,hbl4_cmds,hbl4_lbl⟩:=_j2 p.P p.D k3 (158 - r)
 set Q_all:=List.replicate r .blank++Q0++Q_loop++List.replicate (158 - r) .blank++Q_last
 have hr19 : r ≤ 19:=by rcases hr with rfl | rfl <;> decide
 have h159_split : List.replicate (159 - r) Cmd.Y=List.replicate (158 - r) .Y++[.Y]:=by
   have : 159 - r=(158 - r)+1:=by rcases hr with rfl | rfl <;> decide
   rw [this,List.replicate_succ']
 have hsec_eq : _x5 r =
     List.replicate r .Y++[.X]++_j6 4095 (List.replicate 31 .Y++[.X]) ++
     (List.replicate (158 - r) .Y++[.Y]):=by
   rw [_j148 r hr19,h159_split]
 have hcmdsX : _j1 p.t [.X]=List.replicate p.t .r:=by
   simp [_j1,_q3]
 have hcmdsY1 : _j1 p.t [.Y]=[.s]:=by
   simp [_j1,_q3]
 have hcmds_eq : _j1 p.t (_x5 r) =
     List.replicate r .s++List.replicate p.t .r ++
     _j1 p.t (_j6 4095 (List.replicate 31 .Y++[.X])) ++
     List.replicate (158 - r) .s++[.s]:=by
   rw [hsec_eq,_k9,_k9,_k9,_k9,
       hcmdsY r,hcmdsX,hcmdsY (158 - r),hcmdsY1]
   simp only [List.append_assoc]
 have hmoves_eq : v++_j1 p.t (_x5 r)=v4++[.s]:=by
   rw [hcmds_eq]
   simp only [v4,v3,v2,v1,List.append_assoc]
 refine ⟨Q_all,out1++(out2++out3)++out4++out5,outP,?_,?_,?_,?_,?_,?_,?_⟩
 · change _j4 p.d (T_out p.t W (v4++[.s]))=_j4 p.d (T_out p.t W v4)++out5 at happ5
   change _j4 p.d (T_out p.t W v4)=_j4 p.d (T_out p.t W v3)++out4 at happ4
   change _j4 p.d (T_out p.t W v2)=_j4 p.d (T_out p.t W v1)++out2 at happ2
   change _j4 p.d (T_out p.t W v1)=_j4 p.d (T_out p.t W v)++out1 at happ1
   rw [hmoves_eq,happ5,happ4,happ3,happ2,happ1];simp [List.append_assoc]
 · simp only [Q_all,_j3,hbl1_cmds,hbl4_cmds]
   have hseg23 : StrictSeg p.D p.t (k+r) false false (_j0 Q0++_j0 Q_loop) (out2++out3):=by
     have h1 : out2++out3=seg2++seg3:=by
       have:=congrArg (· ++ out3) hsp2
       simpa [List.append_assoc,hsp3] using this
     rw [h1]
     exact hst2.append (by simpa [k2] using hst3)
   have hst1' : StrictSeg p.D p.t k inP false (List.replicate r .Y) out1:=by rw [hsp1];exact hst1
   have hst4' : StrictSeg p.D p.t k3 false false (List.replicate (158 - r) .Y) out4:=by rw [hsp4];exact hst4
   have h123:=hst1'.append (by rw [List.length_replicate];exact hseg23)
   have hk3_len : k+(List.replicate r Cmd.Y++(_j0 Q0++_j0 Q_loop)).length=k3:=by
     simp [k3,k2,Nat.add_assoc]
   have h1234:=h123.append (by rw [hk3_len];exact hst4')
   have hk4_len : k+(List.replicate r Cmd.Y++(_j0 Q0++_j0 Q_loop)++List.replicate (158 - r) Cmd.Y).length=k4:=by
     simp [k4,k3,k2,Nat.add_assoc]
   simpa only [List.append_assoc] using h1234.append (by rw [hk4_len];exact hst5)
 · refine _j7 (_j7 (_j7 (_j7 hbl1_al ?_) ?_) ?_) ?_
   · rw [hbl1_cmds,List.length_replicate];exact hQ0_al
   · rw [_j3,hbl1_cmds,List.length_append,List.length_replicate,← Nat.add_assoc];exact hQl_al
   · rw [_j3,_j3,hbl1_cmds,List.length_append,List.length_append,
         List.length_replicate,← Nat.add_assoc,← Nat.add_assoc];exact hbl4_al
   · rw [_j3,_j3,_j3,hbl1_cmds,hbl4_cmds,
         List.length_append,List.length_append,List.length_append,List.length_replicate,List.length_replicate]
     rw [show k+(r+(_j0 Q0).length+(_j0 Q_loop).length+(158 - r))=k4 by
       simp [k4,k3,k2,Nat.add_assoc]]
     exact hQlast_al
 · simp [Q_all,hQlast_len];omega
 · simp only [Q_all,_j3,hbl1_cmds,hbl4_cmds,List.length_append,List.length_replicate,hQlast_cmds_len]
   have : k3 - k=r+(_j0 Q0).length+(_j0 Q_loop).length:=by simp [k3,k2];omega
   have hsum : r+(_j0 Q0).length+(_j0 Q_loop).length=(131041+r)+4096*(p.t - 1)+32:=by omega
   have hr_le : r ≤ 158:=by rcases hr with rfl | rfl <;> decide
   calc r+(_j0 Q0).length+(_j0 Q_loop).length+(158 - r)+1
       = ((131041+r)+4096*(p.t - 1)+32)+(158 - r)+1:=by rw [hsum]
     _=(131041+(r+(158 - r))+1)+4096*(p.t - 1)+32:=by ring
     _=131200+4096*(p.t - 1)+32:=by rw [Nat.add_sub_cancel' hr_le]
     _=qConst+4096*(p.t - 1)+32:=rfl
 · simp only [Q_all,_q2,hbl1_lbl,hQ0_lbl,hQl_lbl,hbl4_lbl,hQlast_lbl,
     List.nil_append,List.append_nil]
   split_ifs <;> rfl
 · intro hout
   have h1:=houtP hout
   rwa [show i+qConst - 1+1=i+qConst by unfold qConst;omega] at h1
theorem _j152 (L : _x6) (seed : List ℕ) {v : List Move} (hvne : v ≠ [])
   {i k j v_lbl : ℕ} {inP : Bool}
   (hv_lt : v_lbl < L.P) (hv_nt : v_lbl ≠ L.target)
   (hi_mod : i % (dimOf L seed).D=qConst*v_lbl)
   (hphase : (rCount v+(dimOf L seed).t*sCount v) %
       (dimOf L seed).d =
     (1+(dimOf L seed).t*i) %
       (dimOf L seed).d)
   (hkD : k % (dimOf L seed).D =
     (i+4+qConst*j) % (dimOf L seed).D)
   (hinP : inP=true → i % (dimOf L seed).D=0) :
   let p:=dimOf L seed
   let W:=buildW p.D p.t (_q1 L seed)
   ∃ (Q_new : List Chunk) (out : List Bool) (outP : Bool),
     _j4 p.d (T_out p.t W (v++_j1 p.t pulseCmds))=_j4 p.d (T_out p.t W v)++out ∧
     StrictSeg p.D p.t k inP outP (_j0 Q_new) out ∧
     _k8 p.P p.D k Q_new ∧
     1 ≤ Q_new.length ∧
     (_j0 Q_new).length=NConst+4100*4096*(p.t - 1)+qConst ∧
     _j5 Q_new=(L.table v_lbl).map (fun u => (u+j) % p.P) ∧
     (outP=true → (i+NConst) % p.D=0):=by
 intro p W
 have hi_q : qConst ∣ i:=by
   have hdm:=Nat.div_add_mod i p.D
   rw [hi_mod] at hdm
   refine ⟨p.P*(i / p.D)+v_lbl,?_⟩
   have : p.D*(i / p.D)=qConst*(p.P*(i / p.D)):=by unfold DimParams.D;ring
   linarith
 have hv_sec : (i % p.D) / qConst=v_lbl:=by
   rw [hi_mod];exact Nat.mul_div_cancel_left v_lbl (by unfold qConst;omega)
 have hk32 : k % 32=(i+4) % 32:=by
   have h1:=congrArg (· % 32) hkD
   rw [_k7 p.D_dvd32,_k7 p.D_dvd32] at h1
   have hq32 : (qConst*j) % 32=0:=by
     rw [show qConst*j=32*(4100*j) by unfold qConst;ring,Nat.mul_mod_right]
   omega
 obtain ⟨Qh,outh,outPh,happh,hsth,hQhal,hQhlen,hQhclen,hQhlbl,houtPh⟩ :=
   _j69 L seed hvne (i:=i) (k:=k) (j:=j) (r:=11) (inP:=inP)
     (Or.inr rfl) hi_q (fun _ => by rw [hv_sec];exact hv_nt) hphase hk32 (fun _ => hkD) hinP
 have hbody_loop : ∀ (m : ℕ) (v_cur : List Move) (i_cur k_cur : ℕ) (inP_cur : Bool),
     v_cur ≠ [] → qConst ∣ i_cur →
     (rCount v_cur+p.t*sCount v_cur) % p.d=(1+p.t*i_cur) % p.d →
     k_cur % 32=(i_cur+4) % 32 →
     (inP_cur=true → i_cur % p.D=0) →
     ∃ (Qb : List Chunk) (outb : List Bool) (outPb : Bool),
       _j4 p.d (T_out p.t W (v_cur++_j1 p.t (_j6 m bodySector))) =
         _j4 p.d (T_out p.t W v_cur)++outb ∧
       StrictSeg p.D p.t k_cur inP_cur outPb (_j0 Qb) outb ∧
       _k8 p.P p.D k_cur Qb ∧
       (_j0 Qb).length=m*(qConst+4096*(p.t - 1)+32) ∧
       _j5 Qb=[] ∧
       (outPb=true → (i_cur+m*qConst) % p.D=0):=by
   intro m
   induction m with
   | zero =>
     intro v_cur i_cur k_cur inP_cur _ _ _ _ hin
     exact ⟨[],[],inP_cur,by simp [_j6,_j1],by rw [show _j0 []=[] from rfl];exact StrictSeg.nil k_cur inP_cur,trivial,by simp [_j0],rfl,by simpa using hin⟩
   | succ m ih =>
     intro v_cur i_cur k_cur inP_cur hv_c hi_c hph_c hk_c hin_c
     obtain ⟨Q1,out1,outP1,happ1,hst1,hQ1al,_,hQ1clen,hQ1lbl,houtP1⟩ :=
       _j69 L seed hv_c (i:=i_cur) (k:=k_cur) (j:=0) (r:=7) (inP:=inP_cur)
         (Or.inl rfl) hi_c (by omega) hph_c hk_c (by omega) hin_c
     set v_nxt:=v_cur++_j1 p.t bodySector
     have hph_nxt : (rCount v_nxt+p.t*sCount v_nxt) % p.d=(1+p.t*(i_cur+qConst)) % p.d:=by
       simpa [v_nxt,bodySector,_k4] using _j9 (cs:=bodySector) hph_c
     have hi_nxt_q : qConst ∣ (i_cur+qConst):=dvd_add hi_c (dvd_refl qConst)
     set k_nxt:=k_cur+(_j0 Q1).length
     have hk_nxt_32 : k_nxt % 32=(i_cur+qConst+4) % 32:=by
       have hq32 : qConst % 32=0:=by decide
       have h1 : (4096*(p.t - 1)) % 32=0:=by
         rw [show 4096*(p.t - 1)=32*(128*(p.t - 1)) by ring,Nat.mul_mod_right]
       simp only [k_nxt,hQ1clen];omega
     obtain ⟨Q2,out2,outP2,happ2,hst2,hQ2al,hQ2clen,hQ2lbl,houtP2⟩ :=
       ih v_nxt (i_cur+qConst) k_nxt outP1 (by simp [v_nxt,hv_c]) hi_nxt_q hph_nxt hk_nxt_32 houtP1
     refine ⟨Q1++Q2,out1++out2,outP2,?_,?_,_j7 hQ1al hQ2al,?_,?_,?_⟩
     · rw [show _j6 (m+1) bodySector=bodySector++_j6 m bodySector from rfl,
           _k9,
           show v_cur++(_j1 p.t bodySector++_j1 p.t (_j6 m bodySector)) =
             v_nxt++_j1 p.t (_j6 m bodySector) by simp [v_nxt,List.append_assoc],
           happ2]
       change _j4 p.d (T_out p.t W v_nxt)=_j4 p.d (T_out p.t W v_cur)++out1 at happ1
       rw [happ1,List.append_assoc]
     · rw [_j3];exact hst1.append hst2
     · rw [_j3,List.length_append,hQ1clen,hQ2clen];ring
     · simp [_q2,hQ1lbl,hQ2lbl]
     · intro hout
       have h1:=houtP2 hout
       rwa [show i_cur+(m+1)*qConst=i_cur+qConst+m*qConst by ring]
 set vh:=v++_j1 p.t headerSector
 have hph_h : (rCount vh+p.t*sCount vh) % p.d=(1+p.t*(i+qConst)) % p.d:=by
   simpa [vh,headerSector,_k4] using _j9 (cs:=headerSector) hphase
 set kh:=k+(_j0 Qh).length
 have hkh_32 : kh % 32=(i+qConst+4) % 32:=by
   have hq32 : qConst % 32=0:=by decide
   have h1 : (4096*(p.t - 1)) % 32=0:=by
     rw [show 4096*(p.t - 1)=32*(128*(p.t - 1)) by ring,Nat.mul_mod_right]
   simp only [kh,hQhclen];omega
 obtain ⟨Qb,outb,outPb,happb,hstb,hQbal,hQbclen,hQblbl,houtPb⟩ :=
   hbody_loop 4099 vh (i+qConst) kh outPh (by simp [vh,hvne]) (dvd_add hi_q (dvd_refl qConst))
     hph_h hkh_32 houtPh
 refine ⟨Qh++Qb,outh++outb,outPb,?_,?_,_j7 hQhal hQbal,
   by simp;omega,?_,?_,?_⟩
 · unfold pulseCmds
   rw [_k9,
       show v++(_j1 p.t headerSector++_j1 p.t (_j6 4099 bodySector)) =
         vh++_j1 p.t (_j6 4099 bodySector) by simp [vh,List.append_assoc],
       happb]
   change _j4 p.d (T_out p.t W vh)=_j4 p.d (T_out p.t W v)++outh at happh
   rw [happh,List.append_assoc]
 · rw [_j3];exact hsth.append hstb
 · rw [_j3,List.length_append,hQhclen,hQbclen]
   unfold NConst qConst;ring
 · simp only [_q2,hQhlbl,hQblbl,List.append_nil,↓reduceIte]
   rw [show i % (dimOf L seed).D / qConst=v_lbl from hv_sec]
 · intro hout
   have h1:=houtPb hout
   rwa [show i+NConst=i+qConst+4099*qConst by unfold NConst;ring]
private theorem _j215 (t : ℕ) (ht : 0 < t) (c : Cmd) (cs : List Cmd) :
   0 < _q8 t (c :: cs):=by
 simp only [_q8,List.map_cons,List.sum_cons]
 cases c <;> simp only [_j52] <;> omega
private theorem _j216 (t : ℕ) (ht : 0 < t) (c : Cmd) (cs : List Cmd) :
   0 < (_j1 t (c :: cs)).length:=by
 simp only [_x4,List.length_append]
 cases c <;> simp only [_q3,List.length_replicate,List.length_singleton] <;> omega
private theorem _j159 (t : ℕ) (ht : 0 < t) {cs : List Cmd} (hne : cs ≠ []) :
   0 < _q8 t cs:=by
 cases cs with
 | nil => exact absurd rfl hne
 | cons c rest => exact _j215 t ht c rest
private theorem _j89 (t : ℕ) (ht : 0 < t) {cs : List Cmd} (hne : cs ≠ []) :
   0 < (_j1 t cs).length:=by
 cases cs with
 | nil => exact absurd rfl hne
 | cons c rest => exact _j216 t ht c rest
def _x0 (d t : ℕ) (W : List Bool) (v : List Move) : Prop :=
 ∀ p q : List Move,v=p++q → p ≠ [] →
   (T_out t W v)[1+(K_dist t p - 1)*d]?=some true
theorem _x9 {d t k : ℕ} {W : List Bool} {v : List Move}
   {cs : List Cmd} {bs rem : List Bool}
   (hd : 2 ≤ d) (hok : _x0 d t W v)
   (hdrop : (_j4 d (T_out t W v)).drop (K_dist t v)=bs++rem)
   (hseg : WeakSeg t k cs bs) :
   _x0 d t W (v++_j1 t cs):=by
 have hd0 : 0 < d:=by omega
 intro p q hpq hpne
 by_cases hshort : p.length ≤ v.length
 ·
   have htake : v=p++(v.drop p.length):=by
     have h1:=congrArg (List.take p.length) hpq
     rw [List.take_left,List.take_append_of_le_length hshort] at h1
     rw [← h1,List.length_take_of_le hshort,List.take_append_drop]
   have hland:=hok p (v.drop p.length) htake hpne
   have hlt : 1+(K_dist t p - 1)*d < (T_out t W v).length:=by
     by_contra hge;rw [List.getElem?_eq_none (by omega)] at hland;simp at hland
   rw [_v7,List.getElem?_append_left hlt]
   exact hland
 ·
   have htake : p.take v.length=v:=by
     have h1:=congrArg (List.take v.length) hpq
     rw [List.take_left,List.take_append_of_le_length (by omega)] at h1
     exact h1.symm
   set p':=p.drop v.length
   have hp_split : p=v++p':=by rw [← htake,List.take_append_drop]
   have hp'ne : p' ≠ []:=by
     intro h;have:=congrArg List.length hp_split;simp [h] at this;omega
   have hp'q : _j1 t cs=p'++q:=by
     rw [hp_split,List.append_assoc] at hpq
     exact List.append_cancel_left hpq
   obtain ⟨hlt_bs,hget_bs⟩:=hseg.landings_ok hp'q hp'ne
   have hKp' : 1 ≤ K_dist t p':=by
     cases hp' : p' with
     | nil => exact absurd hp' hp'ne
     | cons m _ => simp only [K_dist];cases m <;> simp [_k1] <;> omega
   have hK_eq : K_dist t p - 1=K_dist t v+(K_dist t p' - 1):=by
     rw [hp_split,_k5];omega
   have hs_get : (_j4 d (T_out t W v))[K_dist t p - 1]?=some true:=by
     rw [hK_eq,← List.getElem?_drop,hdrop,List.getElem?_append_left hlt_bs]
     exact hget_bs
   rw [_z4? hd0] at hs_get
   have hlt_v : 1+(K_dist t p - 1)*d < (T_out t W v).length:=by
     by_contra hge;rw [List.getElem?_eq_none (by omega)] at hs_get;simp at hs_get
   rw [_v7,List.getElem?_append_left hlt_v]
   exact hs_get
structure _j173 (L : _x6) (seed : List ℕ) (v : List Move)
   (i k j : ℕ) (Q : List Chunk) (outP : Bool) : Prop where
 hvne : v ≠ []
 hphase : (rCount v+(dimOf L seed).t*sCount v) %
     (dimOf L seed).d =
   (1+(dimOf L seed).t*i) %
     (dimOf L seed).d
 hk_eq : k=i+(_j0 Q).length
 hk_mod : k % (dimOf L seed).D =
   (i+4+qConst*j) % (dimOf L seed).D
 hQ_ge2 : 2 ≤ Q.length
 hQ_al : _k8 L.P (dimOf L seed).D i Q
 houtP : outP=true → i % (dimOf L seed).D=0
 hseg : StrictSeg (dimOf L seed).D
     (dimOf L seed).t i false outP (_j0 Q)
     ((_j4 (dimOf L seed).d
       (T_out (dimOf L seed).t
         (buildW (dimOf L seed).D
           (dimOf L seed).t (_q1 L seed)) v)).drop
       (K_dist (dimOf L seed).t v))
def _j99 (t : ℕ) : List Move :=
 [.r]++_j1 t (.X :: startupU)
set_option maxHeartbeats 800000 in
theorem _j207 (L : _x6) (seed : List ℕ) (hseed : ∀ u ∈ seed,u < L.P) :
   let p:=dimOf L seed
   let W:=buildW p.D p.t (_q1 L seed)
   (∀ v,_j14 p.d p.t W v → ∃ w,v=_j99 p.t++w) ∧
   (∃ k0 Q0,
     _j173 L seed (_j99 p.t) (1+startupU.length) k0 0 Q0 false ∧
     _j5 Q0=seed ∧
     _x0 p.d p.t W (_j99 p.t)):=by
 intro p W
 have hT:=_j74 L seed
 have ht:=p.t_ge10
 have hD:=p.D_ge32
 have hR : 100 ≤ p.R:=by have:=p.R_ge;omega
 have hd : 2 ≤ p.d:=by unfold DimParams.d;nlinarith
 have hd0 : 0 < p.d:=by omega
 have hW : W.length=(p.t+1)*p.d - p.t - 1:=_v1 p.D p.t _
 have hs_r : _j4 p.d (T_out p.t W [.r])=List.replicate (p.t+1) true:=by
   have h1 : T_out p.t W [.r]=_q6 p.t W .r:=by simp [T_out]
   rw [h1]
   have hsr:=_j261 hT
   have hz : (1+0) % p.d=1:=Nat.mod_eq_of_lt (by omega)
   have hpr : _j4 p.d (_q6 p.t W .r)=_q7 p.d 0 (_q6 p.t W .r):=by
     have hlen : _j65 p.d (_q6 p.t W .r).length=rowLen p.d ((1+0) % p.d) (_q6 p.t W .r).length:=by
       rw [hz];unfold _j65 rowLen
       have hdne : p.d ≠ 0:=by omega
       simp only [hdne,false_or,Nat.sub_sub]
     exact List.ext_getElem (by simp [_j4,_q7,hlen]) fun i hi1 hi2 => by
       simp [_j4,_q7,hz]
   rw [hpr];exact hsr
 have hok_r : _x0 p.d p.t W [.r]:=by
   intro q1 q2 hq hqne
   cases q1 with
   | nil => exact absurd rfl hqne
   | cons m q1' =>
     cases q1' with
     | nil =>
       have hm : m=.r:=by simp at hq;exact hq.1.symm
       subst hm
       rw [show 1+(K_dist p.t [.r] - 1)*p.d=1 by simp [K_dist,_k1]]
       have:=congrArg (fun l => l[0]?) hs_r
       rw [_z4? hd0] at this
       simpa using this
     | cons _ _ => simp at hq
 have hph_r : (rCount [.r]+p.t*sCount [.r]) % p.d=(1+p.t*0) % p.d:=by
   simp [rCount,sCount]
 set cs0:=_k2 p.D 1 startupU seed (burstN p.R p.t 3 0) (burstM p.t 3 0)
 obtain ⟨Q_tail,hcs0_eq,hQt_al,hQt_lbl,hQt_hd,hcs0_S,hcs0_Adj⟩ :=
   _j98 L seed hseed
 obtain ⟨hcs0_len,hcs0_X,hcs0_hd,hcs0_last⟩ :=
   _z8 (p:=p) (c:=3) (ell:=0) (nomStart:=1)
     (by omega) (by omega) (by rw [_j62]) (by rw [_j179]) rfl (_j126 L seed)
 have hcs0_X_le : cs0.count .X ≤ p.t - 3:=by
   rw [hcs0_X]
   have hb : burstN p.R (256*p.R+1) 3 0 ≤ 3*p.R :=
     (_j66 p.R 3 0 hR (by omega) (by omega)).1 (by omega) |>.2
   have ht_def : p.t=256*p.R+1:=rfl
   rw [ht_def];omega
 have hB1 : 3 ≤ burstA p.R p.t 3 1 ∧ burstA p.R p.t 3 1 ≤ p.t - 3 :=
   _j50 p.R 3 1 hR (by omega) (by omega) (by omega)
 have hA0 : burstA p.R p.t 3 0=0:=_j106 p.R p.t 3
 have hfree0_def : _q9 L seed 0 =
     _v2 p.t (_q5 p.t 0 (burstA p.R p.t 3 1) cs0):=by
   simp only [_q9,↓reduceIte,hA0,cs0,p]
 have hrender0_len : (_q5 p.t 0 (burstA p.R p.t 3 1) cs0).length=(p.t - 2)*(p.t+1):=by
   have h1:=_j76 L seed (i0:=0) (by change 0 < p.D;have:=p.D_ge32;omega)
   rw [hfree0_def,_j73] at h1
   exact h1
 obtain ⟨seg0,c0,hsp0,hst0,hc0'⟩ :=
   _j112 (D:=p.D) (k:=1) ht hB1.1 hB1.2 hcs0_hd
     (by rw [hcs0_last];decide) hcs0_X_le hrender0_len hcs0_S hcs0_Adj
 obtain ⟨blk0_s,c0_1,hsp0_s,hsb0_s,hc0_1⟩ :=
   _j51 (D:=p.D) (k:=1+cs0.length) ht (Or.inr hB1) hc0' ⟨fun _ => rfl,by omega⟩
 obtain ⟨blk0_m,c0_2,hsp0_m,hsb0_m,_,hc0_2⟩ :=
   _j103 (D:=p.D) (k:=1+cs0.length+1) (hasHole:=false) ht (Or.inr hB1) hc0_1.1
 have hseg0_all : StrictSeg p.D p.t 1 false false (cs0++[.Y,.Y]) (seg0++(blk0_s++blk0_m)):=by
   have htail : StrictSeg p.D p.t (1+cs0.length) false false [.Y,.Y] (blk0_s++blk0_m):=by
     simpa only [List.append_nil] using
       StrictSeg.cons_Y (inP:=false) hsb0_s (by intro h;cases h)
         (StrictSeg.cons_Y (inP:=false) hsb0_m (by intro h;cases h) (StrictSeg.nil _ false))
   exact hst0.append htail
 have hsp0_all : _q9 L seed 0++slab p.t++mesh p.t=(seg0++(blk0_s++blk0_m))++c0_2:=by
   rw [hfree0_def,hsp0]
   calc (seg0++c0)++slab p.t++mesh p.t
       = seg0++(c0++slab p.t)++mesh p.t:=by simp [List.append_assoc]
     _=seg0++(blk0_s++c0_1)++mesh p.t:=by rw [hsp0_s]
     _=seg0++blk0_s++(c0_1++mesh p.t):=by simp [List.append_assoc]
     _=seg0++blk0_s++(blk0_m++c0_2):=by rw [hsp0_m]
     _=(seg0++(blk0_s++blk0_m))++c0_2:=by simp [List.append_assoc]
 have hcs0_split : cs0++[.Y,.Y]=startupU++_j0 (Q_tail++[.blank,.blank]):=by
   change cs0=startupU++_j0 Q_tail at hcs0_eq
   rw [hcs0_eq,_j3];simp [_j0,_k3,List.append_assoc]
 rw [hcs0_split] at hseg0_all
 obtain ⟨midP,segU,segTail,hseg_eq,hstU,hstTail⟩:=hseg0_all.split_append
 set v_X : List Move:=[Move.r]++List.replicate p.t Move.r
 have hvX_sites : _j4 p.d (T_out p.t W v_X) =
     List.replicate (p.t+1) true++_q9 L seed 0++slab p.t++mesh p.t:=by
   have h1:=_j15 L seed (v:=[.r]) (by simp) (k:=0) (by simp [isLive]) (by decide) hph_r
   dsimp only at h1
   rw [Nat.zero_mod] at h1
   change _j4 p.d (T_out p.t W ([.r]++List.replicate p.t .r)) =
     _j4 p.d (T_out p.t W [.r])++_q9 L seed 0++slab p.t++mesh p.t at h1
   rw [hs_r] at h1
   simpa only [v_X,List.append_assoc] using h1
 have hvX_drop : (_j4 p.d (T_out p.t W v_X)).drop (K_dist p.t v_X)=segU++(segTail++c0_2):=by
   have hKX : K_dist p.t v_X=p.t+1:=by simp [v_X,_k5,_v6,K_dist,_k1];omega
   rw [hKX,hvX_sites,List.append_assoc,List.append_assoc,
       List.drop_append,List.length_replicate,Nat.sub_self,List.drop_zero,
       show List.drop (p.t+1) (List.replicate (p.t+1) true)=[] by simp,List.nil_append]
   rw [← List.append_assoc,hsp0_all,hseg_eq,List.append_assoc]
 have hvX_ok : _x0 p.d p.t W v_X:=by
   intro q1 q2 hq hqne
   have hlen_X : (List.replicate (p.t+1) true).length=p.t+1:=List.length_replicate
   have hKq1 : 1 ≤ K_dist p.t q1 ∧ K_dist p.t q1 ≤ p.t+1:=by
     have h1 : K_dist p.t v_X=K_dist p.t q1+K_dist p.t q2:=by rw [hq,_k5]
     have hKX : K_dist p.t v_X=p.t+1:=by simp [v_X,_k5,_v6,K_dist,_k1];omega
     have hpos : 1 ≤ K_dist p.t q1:=by
       cases hq1 : q1 with
       | nil => exact absurd hq1 hqne
       | cons m _ => simp only [K_dist];cases m <;> simp [_k1] <;> omega
     omega
   have hget : (_j4 p.d (T_out p.t W v_X))[K_dist p.t q1 - 1]?=some true:=by
     rw [hvX_sites,List.append_assoc,List.append_assoc,
         List.getElem?_append_left (by simp;omega),List.getElem?_replicate]
     simp [show K_dist p.t q1 - 1 < p.t+1 by omega]
   rwa [_z4? hd0] at hget
 have hvX_ph : (rCount v_X+p.t*sCount v_X) % p.d=(1+p.t*1) % p.d:=by
   have:=_j9 (cs:=[.X]) hph_r
   simpa [v_X,_j1,_q3] using this
 have hboot_eq : _j99 p.t=v_X++_j1 p.t startupU:=by
   unfold _j99;dsimp only [v_X];rw [_x4,_q3,← List.append_assoc]
 have hv0_ok : _x0 p.d p.t W (_j99 p.t):=by
   rw [hboot_eq]
   exact _x9 hd hvX_ok hvX_drop hstU.toWeak
 have hcmdsY : ∀ n,_j1 p.t (List.replicate n .Y)=List.replicate n .s:=by
   intro n;induction n with | zero => rfl | succ n ihn => simp [List.replicate_succ,_x4,_q3,ihn]
 set k_after0:=1+cs0.length+2
 have hk_after0_eq : k_after0=1+p.t:=by
   have hg0 : burstG 3 0=0:=by simp [burstG]
   have hg1 : burstG 3 1=0:=by simp [burstG]
   have ht_ge : 2 ≤ p.t:=by omega
   rw [show k_after0=1+cs0.length+2 from rfl,hcs0_len,burstM,hg0,hg1];omega
 obtain ⟨outU1,segU1,cU1,hasHU1,happU1,hspU1,hstU1,hcU1,hlastU1,_⟩ :=
   _j45 L seed (v:=v_X) (by simp [v_X]) (i:=1) (k:=k_after0)
     (A:=burstA p.R p.t 3 1) (m:=2) (inP:=false) (hasHole:=true) (carry:=c0_2)
     hvX_ph (Or.inr hB1) hc0_2 (fun r hr => by
       have hDbig : 131200 ≤ p.D:=by change 131200 ≤ qConst*p.P;exact Nat.le_mul_of_pos_right qConst p.hP
       have hr_lt : r < 2:=hr
       rw [Nat.mod_eq_of_lt (by omega : 1+r < p.D)]
       exact Nat.lt_of_lt_of_le (by omega : 1+r < 131199) (Nat.sub_le_sub_right hDbig 1))
     (fun _ _ _ => rfl) (fun h => by omega) (by simp)
 have hhasHU1 : hasHU1=true:=hlastU1 (by omega) (by decide)
 set vU1:=v_X++List.replicate 2 .s
 have hphU1 : (rCount vU1+p.t*sCount vU1) % p.d=(1+p.t*3) % p.d:=by
   have h1:=_j9 (cs:=List.replicate 2 .Y) hvX_ph
   rw [hcmdsY,List.length_replicate] at h1;exact h1
 have hhappU2 : _j4 p.d (T_out p.t W (vU1++List.replicate p.t .r)) =
     _j4 p.d (T_out p.t W vU1)++_j6 (p.t - 2) (mesh p.t)++slab p.t++mesh p.t:=by
   have h3_lt : 3 < p.D:=by omega
   have h1:=_j15 L seed (v:=vU1) (by simp [vU1,v_X]) (k:=3)
     (by rw [Nat.mod_eq_of_lt h3_lt];decide) (by decide) hphU1
   have hfr3 : _q9 L seed (3 % p.D)=_j6 (p.t - 2) (mesh p.t):=by
     rw [Nat.mod_eq_of_lt h3_lt];simp only [_q9,show (3 : ℕ) ≠ 0 by decide,show (3 : ℕ) % 32=3 by decide,↓reduceIte,p]
   dsimp only at h1;rw [hfr3] at h1;simpa only [List.append_assoc,p,W] using h1
 have hmesh_loop : ∀ n k_s (c_s : List Bool),0 < n → c_s.length=burstA p.R p.t 3 1 →
     ∃ seg c_e,c_s++_j6 n (mesh p.t)=seg++c_e ∧
       StrictSeg p.D p.t k_s false false (List.replicate n .Y) seg ∧
       _j42 (burstA p.R p.t 3 1) true c_e:=by
   intro n
   induction n with
   | zero => intro _ _ h;omega
   | succ n ih =>
     intro k_s c_s _ hc_s
     rw [show _j6 (n+1) (mesh p.t)=mesh p.t++_j6 n (mesh p.t) from rfl,
         List.replicate_succ]
     obtain ⟨blk1,c1,hsp1,hsb1,_,hc1⟩ :=
       _j103 (D:=p.D) (k:=k_s) (hasHole:=false) ht (Or.inr hB1) hc_s
     cases n with
     | zero =>
       refine ⟨blk1,c1,by simpa [_j6] using hsp1,
         by simpa only [List.append_nil,List.replicate_zero] using StrictSeg.cons_Y (inP:=false) hsb1 (by intro h;cases h) (StrictSeg.nil (k_s+1) false),hc1⟩
     | succ n' =>
       obtain ⟨seg2,c_e,hsp2,hst2,hce⟩:=ih (k_s+1) c1 (by omega) hc1.1
       refine ⟨blk1++seg2,c_e,?_,StrictSeg.cons_Y (inP:=false) hsb1 (by intro h;cases h) hst2,hce⟩
       rw [← List.append_assoc,hsp1,List.append_assoc,hsp2,← List.append_assoc]
 obtain ⟨segU2a,cU2a,hspU2a,hstU2a,hcU2a⟩:=hmesh_loop (p.t - 2) (k_after0+2) cU1 (by omega) hcU1.1
 obtain ⟨blkU2s,cU2b,hspU2b,hsbU2s,hcU2b⟩ :=
   _j51 (D:=p.D) (k:=k_after0+2+(p.t - 2)) ht (Or.inr hB1) hcU2a ⟨fun _ => rfl,by omega⟩
 obtain ⟨blkU2m,cU2,hspU2c,hsbU2m,_,hcU2⟩ :=
   _j103 (D:=p.D) (k:=k_after0+2+(p.t - 2)+1) (hasHole:=false) ht (Or.inr hB1) hcU2b.1
 have hsegU2 : StrictSeg p.D p.t (k_after0+2) false false (List.replicate p.t .Y) (segU2a++(blkU2s++blkU2m)):=by
   have h2 : StrictSeg p.D p.t (k_after0+2+(List.replicate (p.t - 2) Cmd.Y).length) false false [.Y,.Y] (blkU2s++blkU2m):=by
     rw [List.length_replicate]
     simpa only [List.append_nil] using
       StrictSeg.cons_Y (inP:=false) hsbU2s (by intro h;cases h)
         (StrictSeg.cons_Y (inP:=false) hsbU2m (by intro h;cases h) (StrictSeg.nil _ false))
   have h1:=hstU2a.append h2
   have hrep : List.replicate (p.t - 2) Cmd.Y++[.Y,.Y]=List.replicate p.t Cmd.Y:=by
     have : p.t=(p.t - 2)+2:=by omega
     rw [this,List.replicate_add];rfl
   rwa [hrep] at h1
 have hspU2 : cU1++(_j6 (p.t - 2) (mesh p.t)++slab p.t++mesh p.t) =
     (segU2a++(blkU2s++blkU2m))++cU2:=by
   calc cU1++(_j6 (p.t - 2) (mesh p.t)++slab p.t++mesh p.t)
       = (cU1++_j6 (p.t - 2) (mesh p.t))++slab p.t++mesh p.t:=by simp [List.append_assoc]
     _=(segU2a++cU2a)++slab p.t++mesh p.t:=by rw [hspU2a]
     _=segU2a++(cU2a++slab p.t)++mesh p.t:=by simp [List.append_assoc]
     _=segU2a++(blkU2s++cU2b)++mesh p.t:=by rw [hspU2b]
     _=segU2a++blkU2s++(cU2b++mesh p.t):=by simp [List.append_assoc]
     _=segU2a++blkU2s++(blkU2m++cU2):=by rw [hspU2c]
     _=(segU2a++(blkU2s++blkU2m))++cU2:=by simp [List.append_assoc]
 set vU2:=vU1++List.replicate p.t .r
 have hphU2 : (rCount vU2+p.t*sCount vU2) % p.d=(1+p.t*4) % p.d:=by
   simpa [vU2,_j1,_q3] using _j9 (cs:=[.X]) hphU1
 set kU2:=k_after0+2+p.t
 obtain ⟨outU3,segU3,cU3,_,happU3,hspU3,hstU3,hcU3,_,_⟩ :=
   _j45 L seed (v:=vU2) (by simp [vU2,vU1,v_X]) (i:=4) (k:=kU2)
     (A:=burstA p.R p.t 3 1) (m:=15) (inP:=false) (hasHole:=true) (carry:=cU2)
     hphU2 (Or.inr hB1) hcU2 (fun r hr => by
       have hDbig : 131200 ≤ p.D:=by change 131200 ≤ qConst*p.P;exact Nat.le_mul_of_pos_right qConst p.hP
       have hr_lt : r < 15:=hr
       rw [Nat.mod_eq_of_lt (by omega : 4+r < p.D)]
       exact Nat.lt_of_lt_of_le (by omega : 4+r < 131199) (Nat.sub_le_sub_right hDbig 1))
     (fun _ _ _ => rfl) (fun h => by omega) (by simp)
 set vU3:=vU2++List.replicate 15 .s
 have hphU3 : (rCount vU3+p.t*sCount vU3) % p.d=(1+p.t*19) % p.d:=by
   have h1:=_j9 (cs:=List.replicate 15 .Y) hphU2
   rw [hcmdsY,List.length_replicate] at h1;exact h1
 set kU3:=kU2+15
 have h19_lt : 19 < p.D:=by omega
 have hfree19 : _q9 L seed (19 % p.D) =
     _q5 p.t (burstA p.R p.t 3 1) (burstA p.R p.t 3 2)
       (_k2 p.D (19 % p.D+1+burstG 3 1) [.Y] []
         (burstN p.R p.t 3 1) (burstM p.t 3 1)):=by
   rw [Nat.mod_eq_of_lt h19_lt]
   simp only [_q9,show (19 : ℕ) ≠ 0 by decide,show (19 : ℕ) % 32=19 by decide,
     show 1+(19 : ℕ) / 32=1 by decide,↓reduceIte,p];rfl
 have hkU3_32 : kU3 % 32=(19+1+burstG 3 1) % 32:=by
   have ht32:=p.t_mod32
   simp only [kU3,kU2,hk_after0_eq,burstG];omega
 have hB2_ne0 : burstA p.R p.t 3 2 ≠ 0:=by
   have hb : 3 ≤ burstA p.R (256*p.R+1) 3 2 :=
     (_j50 p.R 3 2 hR (by omega) (by omega) (by omega)).1
   change burstA p.R (256*p.R+1) 3 2 ≠ 0;omega
 obtain ⟨QU4,outU4,segU4,cU4,happU4,hspU4,_,hstU4,hQU4_al,hcU4,hQU4_len,hQU4_lbl⟩ :=
   _j91 L seed (v:=vU3) (by simp [vU3,vU2,vU1,v_X]) (i:=19) (k:=kU3)
     (j:=0) (c:=3) (ell:=1) (prefLen:=1) (pay:=[]) (carry:=cU3)
     (by omega) (by omega) (Or.inr (Or.inr rfl)) (Or.inl rfl) (by simp) (by simp)
     hphU3 (by simpa using hfree19) hcU3.1 (by simpa using hkU3_32) (by simp) (fun h => absurd h hB2_ne0)
 set vU4:=vU3++List.replicate p.t .r
 have hphU4 : (rCount vU4+p.t*sCount vU4) % p.d=(1+p.t*20) % p.d:=by
   simpa [vU4,_j1,_q3] using _j9 (cs:=[.X]) hphU3
 set kU4:=kU3+(_j0 QU4).length
 have hkU4_32 : kU4 % 32=(20+1+burstG 3 2) % 32:=by
   have ht32:=p.t_mod32
   have hg1 : burstG 3 1=0:=by simp [burstG]
   have hg2 : burstG 3 2=0:=by simp [burstG]
   have hsub : kU4=1+p.t+2+p.t+15+(p.t+0 - 0):=by
     rw [show kU4=kU3+(_j0 QU4).length from rfl,hQU4_len,hg1,hg2,
         show kU3=kU2+15 from rfl,show kU2=k_after0+2+p.t from rfl,hk_after0_eq]
   rw [hsub];have : 1+p.t+2+p.t+15+(p.t+0 - 0)=18+3*p.t:=by omega
   rw [this];omega
 have h12244_lt : 12244 < p.D:=by
   have : 131200 ≤ p.D:=by unfold DimParams.D qConst;have:=p.hP;nlinarith
   omega
 obtain ⟨QU5,outU5,segU5,cU5,happU5,hspU5,hstU5,hQU5_al,hcU5,hQU5_len,hQU5_lbl⟩ :=
   _j95 L seed (v:=vU4) (by simp [vU4,vU3,vU2,vU1,v_X])
     (i:=20) (k:=kU4) (c:=3) (r:=19) (ell0:=2) (m:=382) (carry:=cU4)
     (Or.inl rfl) (Or.inr (Or.inr rfl)) ⟨fun _ => rfl,by omega⟩ rfl
     hphU4 hcU4 (by simpa using hkU4_32)
     (fun step hstep b hb => by
       have hlt_b : 20+32*step+b < p.D - 1:=by omega
       rw [Nat.mod_eq_of_lt (by omega : 20+32*step+b < p.D)];exact hlt_b)
     (fun step hstep => by
       have hlt : 20+32*step+31 < p.D:=by omega
       dsimp only
       rw [Nat.mod_eq_of_lt hlt]
       have hne0 : 20+32*step+31 ≠ 0:=by omega
       have hm32 : (20+32*step+31) % 32=19:=by omega
       have hdiv : 1+(20+32*step+31) / 32=2+step:=by omega
       simp [_q9,hne0,hm32,hdiv])
     (by omega) (by omega)
 have hA384 : burstA p.R p.t 3 (2+382)=0:=_j208 p.R p.t 3 (by omega)
 have hcU5_nil : cU5=[]:=List.eq_nil_of_length_eq_zero (by rw [hcU5.1,hA384])
 rw [hcU5_nil,List.append_nil] at hspU5
 obtain ⟨hb1_al,hb1_c,hb1_l⟩:=_j2 p.P p.D k_after0 2
 obtain ⟨hb2_al,hb2_c,hb2_l⟩:=_j2 p.P p.D (k_after0+2) p.t
 obtain ⟨hb3_al,hb3_c,hb3_l⟩:=_j2 p.P p.D kU2 15
 set Q_U:=List.replicate 2 .blank++List.replicate p.t .blank++List.replicate 15 .blank++QU4++QU5
 set Q0:=Q_tail++[.blank,.blank]++Q_U
 have hboot_split : _j99 p.t=vU4++_j1 p.t (_j6 382 (List.replicate 31 .Y++[.X])):=by
   rw [hboot_eq]
   unfold startupU
   rw [_k9,_k9,_k9,hcmdsY,
       show _j1 p.t [.Y,.Y,.X]=List.replicate 2 .s++List.replicate p.t .r by
         simp [_j1,_q3],
       show _j1 p.t [.X]=List.replicate p.t .r by simp [_j1,_q3]]
   simp only [vU4,vU3,vU2,vU1,List.append_assoc]
 have hU_out_sp : c0_2++(outU1++(_j6 (p.t - 2) (mesh p.t)++slab p.t++mesh p.t)++outU3++outU4++outU5) =
     segU1++(segU2a++(blkU2s++blkU2m))++segU3++segU4++segU5:=by
   calc c0_2++(outU1++(_j6 (p.t - 2) (mesh p.t)++slab p.t++mesh p.t)++outU3++outU4++outU5)
       = (c0_2++outU1)++(_j6 (p.t - 2) (mesh p.t)++slab p.t++mesh p.t)++outU3++outU4++outU5:=by
           simp [List.append_assoc]
     _=(segU1++cU1)++(_j6 (p.t - 2) (mesh p.t)++slab p.t++mesh p.t)++outU3++outU4++outU5:=by
           rw [hspU1]
     _=segU1++(cU1++(_j6 (p.t - 2) (mesh p.t)++slab p.t++mesh p.t))++outU3++outU4++outU5:=by
           simp [List.append_assoc]
     _=segU1++((segU2a++(blkU2s++blkU2m))++cU2)++outU3++outU4++outU5:=by rw [hspU2]
     _=segU1++(segU2a++(blkU2s++blkU2m))++(cU2++outU3)++outU4++outU5:=by simp [List.append_assoc]
     _=segU1++(segU2a++(blkU2s++blkU2m))++(segU3++cU3)++outU4++outU5:=by rw [hspU3]
     _=segU1++(segU2a++(blkU2s++blkU2m))++segU3++(cU3++outU4)++outU5:=by simp [List.append_assoc]
     _=segU1++(segU2a++(blkU2s++blkU2m))++segU3++(segU4++cU4)++outU5:=by rw [hspU4]
     _=segU1++(segU2a++(blkU2s++blkU2m))++segU3++segU4++(cU4++outU5):=by simp [List.append_assoc]
     _=segU1++(segU2a++(blkU2s++blkU2m))++segU3++segU4++segU5:=by rw [hspU5]
 have hmidP_clear : StrictSeg p.D p.t (1+startupU.length) false false
     (_j0 (Q_tail++[.blank,.blank])) segTail:=by
   have hclr : ∀ (n0 : ℕ) (p0 : Bool) (cs_t : List Cmd) (bs_t : List Bool),
       StrictSeg p.D p.t n0 p0 false cs_t bs_t → cs_t.head?=some .Y →
       StrictSeg p.D p.t n0 false false cs_t bs_t:=by
     intro n0 p0 cs_t bs_t h hhd
     cases h with
     | nil => exact StrictSeg.nil n0 false
     | cons_X _ _ => simp at hhd
     | cons_Y hsb _ hrest => exact StrictSeg.cons_Y (inP:=false) hsb (by intro he;cases he) hrest
   exact hclr _ midP _ segTail hstTail (by
     rw [_j3]
     cases hqt : _j0 Q_tail with
     | nil => rw [hqt] at hQt_hd;simp at hQt_hd
     | cons c0 cs0' => rw [hqt] at hQt_hd;simpa using hQt_hd)
 have hsegQU : StrictSeg p.D p.t k_after0 false false (_j0 Q_U)
     (segU1++(segU2a++(blkU2s++blkU2m))++segU3++segU4++segU5):=by
   simp only [Q_U,_j3,hb1_c,hb2_c,hb3_c]
   have h1 : StrictSeg p.D p.t k_after0 false false (List.replicate 2 .Y) segU1:=by simpa using hstU1
   have h12:=h1.append (by simpa [List.length_replicate] using hsegU2)
   have h123:=h12.append (by rw [List.length_append,List.length_replicate,List.length_replicate,← Nat.add_assoc];exact hstU3)
   have heq4 : k_after0+(List.replicate 2 Cmd.Y++List.replicate p.t Cmd.Y++List.replicate 15 Cmd.Y).length=kU3:=by
     simp only [kU3,kU2,List.length_append,List.length_replicate];omega
   have h1234:=h123.append (heq4.symm ▸ hstU4)
   have heq5 : k_after0+(List.replicate 2 Cmd.Y++List.replicate p.t Cmd.Y++List.replicate 15 Cmd.Y++_j0 QU4).length=kU4:=by
     simp only [kU4,kU3,kU2,List.length_append,List.length_replicate];omega
   exact h1234.append (heq5.symm ▸ hstU5)
 have hsegQ0 : StrictSeg p.D p.t (1+startupU.length) false false (_j0 Q0)
     (segTail++(segU1++(segU2a++(blkU2s++blkU2m))++segU3++segU4++segU5)):=by
   rw [show Q0=(Q_tail++[.blank,.blank])++Q_U from rfl,_j3]
   have hlen_t : (1+startupU.length)+(_j0 (Q_tail++[.blank,.blank])).length=k_after0:=by
     have:=congrArg List.length hcs0_split
     simp only [List.length_append,List.length_cons,List.length_nil] at this
     simp only [k_after0];omega
   exact hmidP_clear.append (by rw [hlen_t];exact hsegQU)
 have hboot_sites : _j4 p.d (T_out p.t W (_j99 p.t)) =
     _j4 p.d (T_out p.t W v_X) ++
       (outU1++(_j6 (p.t - 2) (mesh p.t)++slab p.t++mesh p.t)++outU3++outU4++outU5):=by
   rw [hboot_split,happU5,happU4,happU3,hhappU2,happU1];simp only [List.append_assoc,p,W]
 have hboot_drop : (_j4 p.d (T_out p.t W (_j99 p.t))).drop (K_dist p.t (_j99 p.t)) =
     segTail++(segU1++(segU2a++(blkU2s++blkU2m))++segU3++segU4++segU5):=by
   rw [hboot_sites,hboot_eq,_k5,_j30]
   have hlen_segU : segU.length=_q8 p.t startupU:=hstU.toWeak.length_eq
   have hK_le : K_dist p.t v_X ≤ (_j4 p.d (T_out p.t W v_X)).length:=by
     rw [hvX_sites,show K_dist p.t v_X=p.t+1 by simp [v_X,_k5,_v6,K_dist,_k1];omega]
     simp
   rw [← List.drop_drop,_j23 hK_le,hvX_drop,
       show segU++(segTail++c0_2) ++
         (outU1++(_j6 (p.t - 2) (mesh p.t)++slab p.t++mesh p.t)++outU3++outU4++outU5) =
         segU++(segTail++(c0_2 ++
         (outU1++(_j6 (p.t - 2) (mesh p.t)++slab p.t++mesh p.t)++outU3++outU4++outU5)))
         by simp only [List.append_assoc],
       List.drop_append,hlen_segU,Nat.sub_self,List.drop_zero,
       show List.drop (_q8 p.t startupU) segU=[] by rw [← hlen_segU];simp,List.nil_append,hU_out_sp]
 set k0:=(1+startupU.length)+(_j0 Q0).length
 have hk0_mod : k0 % p.D=(1+startupU.length+4+qConst*0) % p.D:=by
   have hlen_t : (1+startupU.length)+(_j0 (Q_tail++[.blank,.blank])).length=k_after0:=by
     have:=congrArg List.length hcs0_split
     simp only [List.length_append,List.length_cons,List.length_nil] at this
     simp only [k_after0];omega
   have hg1 : burstG 3 1=0:=by simp [burstG]
   have hg2 : burstG 3 2=0:=by simp [burstG]
   have hg384 : burstG 3 (2+382)=3:=by simp [burstG]
   have hk0_val : k0=(1+startupU.length)+4+385*(p.t - 1):=by
     have hQU_len : (_j0 Q_U).length=2+p.t+15+(_j0 QU4).length+(_j0 QU5).length:=by
       simp only [Q_U,_j3,hb1_c,hb2_c,hb3_c,List.length_append,List.length_replicate]
     simp only [k0,Q0,_j3,List.length_append]
     have hk_split : 1+startupU.length+((_j0 Q_tail).length+(_j0 [.blank,.blank]).length+(_j0 Q_U).length) =
         k_after0+(_j0 Q_U).length:=by
       simp only [_j3,List.length_append] at hlen_t;omega
     rw [hk_split,hQU_len,hk_after0_eq,hQU4_len,hQU5_len,hg1,hg2,hg384,_j62]
     have ht_ge : 1 ≤ p.t:=by omega
     simp only [Nat.add_zero,Nat.sub_zero]
     have hpt : p.t=(p.t - 1)+1:=by omega
     calc 1+p.t+(2+p.t+15+p.t+(382*(31+p.t)+3))
         = 1+((p.t - 1)+1)+(2+((p.t - 1)+1)+15+((p.t - 1)+1)+(382*(31+((p.t - 1)+1))+3)):=by rw [← hpt]
       _=1+12243+4+385*(p.t - 1):=by ring
   obtain ⟨mD,hmD⟩:=p.D_dvd_t_sub1
   rw [hk0_val,hmD,mul_zero,add_zero,show 1+startupU.length+4+385*(p.D*mD) =
       (1+startupU.length+4)+(385*mD)*p.D by ring,Nat.add_mul_mod_self_right]
 have hQ0_al : _k8 p.P p.D (1+startupU.length) Q0:=by
   have hlen_t : (1+startupU.length)+(_j0 (Q_tail++[.blank,.blank])).length=k_after0:=by
     have:=congrArg List.length hcs0_split
     simp only [List.length_append,List.length_cons,List.length_nil] at this
     simp only [k_after0];omega
   have hQU_al : _k8 p.P p.D k_after0 Q_U:=by
     have hgen : ∀ (ka : ℕ) (q4 q5 : List Chunk),
         _k8 p.P p.D (ka+2+p.t+15) q4 →
         _k8 p.P p.D (ka+2+p.t+15+(_j0 q4).length) q5 →
         _k8 p.P p.D ka (List.replicate 2 .blank++List.replicate p.t .blank++List.replicate 15 .blank++q4++q5):=by
       intro ka q4 q5 h4 h5
       have h1:=_j7 (_j2 p.P p.D ka 2).1
         (by rw [(_j2 p.P p.D ka 2).2.1,List.length_replicate];exact (_j2 p.P p.D (ka+2) p.t).1)
       have h12:=_j7 h1
         (by rw [_j3,(_j2 p.P p.D 0 2).2.1,(_j2 p.P p.D 0 p.t).2.1,
                 List.length_append,List.length_replicate,List.length_replicate,← Nat.add_assoc];exact (_j2 p.P p.D _ 15).1)
       have h123:=_j7 h12
         (by rw [_j3,_j3,(_j2 p.P p.D 0 2).2.1,(_j2 p.P p.D 0 p.t).2.1,
                 (_j2 p.P p.D 0 15).2.1,List.length_append,List.length_append,
                 List.length_replicate,List.length_replicate,List.length_replicate,← Nat.add_assoc,← Nat.add_assoc];exact h4)
       exact _j7 h123
         (by rw [_j3,_j3,_j3,
                 (_j2 p.P p.D 0 2).2.1,(_j2 p.P p.D 0 p.t).2.1,
                 (_j2 p.P p.D 0 15).2.1,List.length_append,List.length_append,List.length_append,
                 List.length_replicate,List.length_replicate,List.length_replicate,
                 ← Nat.add_assoc,← Nat.add_assoc,← Nat.add_assoc];exact h5)
     exact hgen k_after0 QU4 QU5 hQU4_al hQU5_al
   exact _j7 (_j7 hQt_al ⟨trivial,trivial,trivial⟩) (by rw [hlen_t];exact hQU_al)
 have hQ0_lbl : _j5 Q0=seed:=by
   simp [Q0,Q_U,_q2,hQt_lbl,_j5,hb1_l,hb2_l,hb3_l,hQU4_lbl,hQU5_lbl]
 constructor
 · intro v hv
   cases v with
   | nil => simp [_j14] at hv
   | cons m0 w0 =>
     have hm0 : m0=.r:=by simpa using hv.1
     subst hm0
     have hforce_X0 : ∀ j ≤ p.t,∃ w',w0=List.replicate j .r++w':=by
       intro j
       induction j with
       | zero => intro _;exact ⟨w0,rfl⟩
       | succ j ih =>
         intro hjt
         obtain ⟨w',hw'⟩:=ih (by omega)
         have hlead0 : p.d*K_dist p.t [.r] < (T_out p.t W [.r]).length:=by
           have hK : K_dist p.t [.r]=1:=by simp [K_dist,_k1]
           have hT1 : (T_out p.t W [.r]).length=(p.t+1)*p.d - 1:=by
             simp only [T_out,List.map_cons,List.map_nil,_q6,List.flatten_cons,List.flatten_nil,
               List.append_nil,List.length_cons,hW]
             have : p.t+1 ≤ (p.t+1)*p.d:=Nat.le_mul_of_pos_right _ (by omega)
             simp only [List.length_append,List.length_replicate];omega
           rw [hK,mul_one,hT1]
           have : (p.t+1)*p.d=p.d+p.t*p.d:=by ring
           have : 4 ≤ p.t*p.d:=Nat.mul_le_mul (by omega : 2 ≤ p.t) hd
           omega
         have hlead_j : p.d*K_dist p.t ([.r]++List.replicate j .r) <
             (T_out p.t W ([.r]++List.replicate j .r)).length :=
           _j97 hW hd (by omega) [.r] j hlead0
         cases w' with
         | nil =>
           have hlen:=hv.2.1
           rw [show Move.r :: w0=[.r]++List.replicate j .r by simp [hw']] at hlen;omega
         | cons m w'' =>
           cases m with
           | r => exact ⟨w'',by rw [hw',List.replicate_succ',List.append_assoc];rfl⟩
           | s =>
             exfalso
             by_cases hj0 : j=0
             ·
               subst hj0
               have hland:=hv.2.2 [.r,.s] w'' (by simpa [hw']) (by simp)
               have hK_eq : K_dist p.t [.r,.s] - 1=p.t+1:=by simp [K_dist,_k1]
               rw [hK_eq] at hland
               have hs_rs:=_j44 L seed (v:=[.r]) (by simp) (k:=0) hph_r
               have hneW : 0 % p.D ≠ p.D - 1:=by
                 rw [Nat.zero_mod];exact Nat.ne_of_lt (by have:=p.D_ge32;omega)
               have hneH : isH (0 % 32)=false:=by decide
               dsimp only at hs_rs
               rw [if_neg hneW,if_neg (by rw [hneH];decide)] at hs_rs
               have hhole : (_j4 p.d (T_out p.t W ([.r]++[.s])))[p.t+1]?=some false:=by
                 have hrl : (List.replicate (p.t+1) true).length=p.t+1:=List.length_replicate
                 rw [hs_rs,hs_r,List.getElem?_append_right (by rw [hrl]),hrl,Nat.sub_self,
                     List.getElem?_eq_getElem (by rw [_j16];omega)]
                 simp [mesh]
               rw [_z4? hd0] at hhole
               have hlt : 1+(p.t+1)*p.d < (T_out p.t W ([.r]++[.s])).length:=by
                 by_contra hge;rw [List.getElem?_eq_none (by omega)] at hhole;simp at hhole
               have hv_eq : Move.r :: w0=([.r]++[.s])++w'':=by simpa [hw']
               have hland':=hland
               rw [hv_eq,_v7,List.getElem?_append_left hlt] at hland'
               change (T_out p.t W ([.r]++[.s]))[1+(p.t+1)*p.d]?=some true at hland'
               rw [hland'] at hhole;cases hhole
             · by_cases hj_mid : j ≤ p.t - 3
               ·
                 have hph_j : (rCount ([.r]++List.replicate j Move.r) +
                     p.t*sCount ([.r]++List.replicate j Move.r)) % p.d=(1+p.t*0+j) % p.d:=by
                   rw [_z2,_z1,_z5]
                   simp [rCount,sCount]
                 have hrow : _q7 p.d (rCount ([.r]++List.replicate j Move.r) +
                       p.t*sCount ([.r]++List.replicate j Move.r)) (_q6 p.t W .s) =
                     List.replicate (p.t+1) false:=by
                   rw [_j54 _ hph_j]
                   exact _j49 hT (by change 0 < p.D;have:=p.D_ge32;omega) (by simp [isLive]) (by omega) hj_mid
                 have hv' : _j14 p.d p.t W ([.r]++((List.replicate j .r++[.s])++w'')):=by
                   simpa [hw',List.append_assoc] using hv
                 have hdrop : (List.replicate j Move.r++[Move.s]).dropLast=List.replicate j Move.r:=by
                   simp [List.dropLast_append_of_ne_nil]
                 exact _z0' hW hd (by omega) hv' (by simp) (by simp)
                   (by rw [hdrop];omega) (by rw [hdrop];simpa using hrow)
               ·
                 have hj_ge1 : 1 ≤ j:=by omega
                 have hland:=hv.2.2 ([.r]++List.replicate j .r++[.s]) w''
                   (by rw [hw'];simp [List.append_assoc]) (by simp)
                 have hK_eq : K_dist p.t ([.r]++List.replicate j .r++[.s]) - 1=p.t+1+j:=by
                   rw [_k5,_k5,_v6];simp [K_dist,_k1];omega
                 rw [hK_eq] at hland
                 have hs_rr : _j4 p.d (T_out p.t W ([.r]++[.r])) =
                     List.replicate (p.t+1) true++List.ofFn (fun x : Fin (p.t+1) => _q1 L seed 0 1 x.val):=by
                   rw [_j26 hW hd (by omega) (by simp) .r,hs_r,
                       _j54 _ (show (rCount [.r]+p.t*sCount [.r]) % p.d=(p.t*0+1) % p.d by simp [rCount,sCount])]
                   exact congrArg (List.replicate (p.t+1) true ++ ·)
                     (_j190 hT (by change 0+1 < p.D;have:=p.D_ge32;omega) le_rfl (Nat.le_trans (by decide) p.t_ge10))
                 have htbl_false : _q1 L seed 0 1 j=false:=by
                   have h1 : 1 ≠ p.t - 1:=by omega
                   have h2 : 1 ≠ p.t:=by omega
                   have h3 : 0 ≠ p.D - 1:=by have:=p.D_ge32;omega
                   have he : _j34 (0 % 32)=false:=by decide
                   have hl : isLive 0=true:=by simp [isLive]
                   have h1' : ¬1=(dimOf L seed).t - 1:=h1
                   have h2' : ¬1=(dimOf L seed).t:=h2
                   simp only [_q1,h1',h2',h3,he,hl,↓reduceIte,Bool.false_eq_true,Bool.true_eq_false,
                     and_false,false_and,imp_false,not_false_eq_true,not_true_eq_false,
                     Nat.sub_self,zero_mul,zero_add]
                   have hj_lt_f : j < (_q9 L seed 0).length:=by
                     rw [_j76 L seed (i0:=0) (by change 0 < p.D;have:=p.D_ge32;omega)]
                     have hph : p.h ≤ (p.t - 2)*p.h:=Nat.le_mul_of_pos_left p.h (by omega)
                     have hpe : p.h=p.t+1:=rfl
                     exact Nat.lt_of_lt_of_le (by omega : j < p.h) hph
                   rw [List.getD_eq_getElem _ _ hj_lt_f]
                   simp only [hfree0_def,_v2,List.getElem_ofFn]
                   have hmod_ne : j % (p.t+1) ≠ 0:=by rw [Nat.mod_eq_of_lt (by omega)];omega
                   simp only [hmod_ne,↓reduceIte]
                   have hcs0_cons : ∃ csRest,cs0=.Y :: csRest:=by
                     have hhd : cs0.head?=some .Y:=hcs0_hd
                     cases h : cs0 with
                     | nil => rw [h] at hhd;simp at hhd
                     | cons a b =>
                       rw [h] at hhd;simp at hhd;subst hhd;exact ⟨b,rfl⟩
                   obtain ⟨csRest,hcs0'⟩:=hcs0_cons
                   simp only [hcs0',_q5,Nat.sub_zero,List.append_assoc]
                   rw [List.getElem_append_left (by rw [List.length_replicate];omega)];simp
                 have hhole : (_j4 p.d (T_out p.t W ([.r]++[.r])))[p.t+1+j]?=some false:=by
                   rw [hs_rr,List.getElem?_append_right (by simp),List.length_replicate,Nat.add_sub_cancel_left,
                       List.getElem?_eq_getElem (by simp;omega),List.getElem_ofFn]
                   exact congrArg some htbl_false
                 rw [_z4? hd0] at hhole
                 have hlt_rr : 1+(p.t+1+j)*p.d < (T_out p.t W ([.r]++[.r])).length:=by
                   by_contra hge;rw [List.getElem?_eq_none (by omega)] at hhole;simp at hhole
                 have hv_rr : Move.r :: w0=([.r]++[.r])++(List.replicate (j - 1) .r++[.s]++w''):=by
                   rw [hw',show List.replicate j Move.r=[.r]++List.replicate (j - 1) .r by
                     conv_lhs => rw [show j=1+(j - 1) by omega,List.replicate_add,List.replicate_one]]
                   simp [List.append_assoc]
                 rw [hv_rr,_v7,List.getElem?_append_left hlt_rr] at hland
                 rw [hland] at hhole;simp at hhole
     obtain ⟨w1,hw1⟩:=hforce_X0 p.t le_rfl
     have hv_X : _j14 p.d p.t W (v_X++w1):=by simpa [v_X,hw1,List.append_assoc] using hv
     have hrem_prec : midP=true → ∃ bn rn,segTail++c0_2=bn++rn ∧ _j100 p.t bn:=by
       have hgp : ∀ (n0 : ℕ) (p0 : Bool) (cs_t : List Cmd) (bs_t : List Bool),
           StrictSeg p.D p.t n0 p0 false cs_t bs_t → p0=true → cs_t.head?=some .Y →
           ∃ bn rn,bs_t++c0_2=bn++rn ∧ _j100 p.t bn:=by
         intro n0 p0 cs_t bs_t h hp0 hhd
         cases h with
         | nil => simp at hhd
         | cons_X _ _ => simp at hhd
         | cons_Y _ hpr _ => exact ⟨_,_,by rw [List.append_assoc],hpr hp0⟩
       exact fun hmid => hgp _ midP _ segTail hstTail hmid (by
         rw [_j3]
         cases hqt : _j0 Q_tail with
         | nil => rw [hqt] at hQt_hd;simp at hQt_hd
         | cons a b => rw [hqt] at hQt_hd;simpa using hQt_hd)
     obtain ⟨w2,hw2⟩:=hstU.force hT hv_X (by simp [v_X]) hvX_ph hvX_drop hrem_prec
     refine ⟨w2,?_⟩
     have hmv : Move.r :: w0=v_X++w1:=by
       rw [hw1];dsimp only [v_X];simp only [List.cons_append,List.nil_append]
     rw [hboot_eq,hmv,hw2,List.append_assoc]
     simp only [v_X,List.append_assoc];rfl
 ·
   refine ⟨k0,Q0,?_,hQ0_lbl,hv0_ok⟩
   refine ⟨by simp [_j99],?_,rfl,hk0_mod,?_,hQ0_al,by simp,?_⟩
   · rw [hboot_eq]
     have h1:=_j9 (cs:=startupU) hvX_ph
     rw [_j62] at h1 ⊢;exact h1
   · simp only [Q0,List.length_append,List.length_cons,List.length_nil];omega
   · exact hboot_drop.symm ▸ hsegQ0
theorem _j25 {L : _x6} {seed : List ℕ}
   {v : List Move} {i k j : ℕ} {ch : Chunk} {rest : List Chunk} {outP : Bool}
   (hst : _j173 L seed v i k j (ch :: rest) outP)
   (hok : _x0 (dimOf L seed).d
       (dimOf L seed).t
       (buildW (dimOf L seed).D
         (dimOf L seed).t (_q1 L seed)) v)
   (hnt : ch ≠ .pulse L.target) :
   let p:=dimOf L seed
   let W:=buildW p.D p.t (_q1 L seed)
   let v':=v++_j1 p.t (_k3 ch)
   (∀ w,_j14 p.d p.t W (v++w) → ∃ w',w=_j1 p.t (_k3 ch)++w') ∧
   ∃ k' j' Q_new outP',
     _j173 L seed v' (i+(_k3 ch).length) k' j' (rest++Q_new) outP' ∧
     _x0 p.d p.t W v' ∧
     (match ch with
      | .blank => j'=j ∧ _j5 Q_new=[]
      | .dummy => j'=j ∧ _j5 Q_new=[]
      | .pulse v_lbl => v_lbl < L.P ∧ v_lbl ≠ L.target ∧ j'=j+1 ∧
          _j5 Q_new=(L.table v_lbl).map (fun u => (u+j) % L.P)):=by
 intro p W v'
 have hT:=_j74 L seed
 have ht:=p.t_ge10
 have hD:=p.D_ge32
 have hd : 2 ≤ p.d:=by unfold DimParams.d;nlinarith
 have hseg_eq : _j0 (ch :: rest)=_k3 ch++_j0 rest:=_q0 ch rest
 have hseg_raw:=hst.hseg
 rw [hseg_eq] at hseg_raw
 obtain ⟨midP,b_ch,b_rest,hsplit_b,hseg_ch,hseg_rest⟩:=hseg_raw.split_append
 have hrem_prec : midP=true → ∃ bn rn,b_rest=bn++rn ∧ _j100 p.t bn:=by
   intro hmid
   rw [hmid] at hseg_rest
   generalize hcr : _j0 rest=cs_r at hseg_rest
   cases hseg_rest with
   | nil =>
     exfalso
     cases rest with
     | nil => have:=hst.hQ_ge2;simp at this
     | cons ch2 _ =>
       cases ch2 with
       | blank => simp [_q0,_k3] at hcr
       | dummy => simp [_q0,_k3] at hcr
       | pulse _ =>
         have hne : pulseCmds ≠ []:=by intro h;have:=congrArg List.length h;rw [_v5] at this;simp [NConst,qConst] at this
         simp [_q0,_k3,hne] at hcr
   | cons_Y _ hpr _ => exact ⟨_,_,rfl,hpr rfl⟩
 have hforce : ∀ w,_j14 p.d p.t W (v++w) → ∃ w',w=_j1 p.t (_k3 ch)++w':=by
   intro w hv
   exact hseg_ch.force hT hv hst.hvne hst.hphase hsplit_b hrem_prec
 have hok' : _x0 p.d p.t W v' :=
   _x9 hd hok hsplit_b hseg_ch.toWeak
 have hK_le : K_dist p.t v ≤ (_j4 p.d (T_out p.t W v)).length:=by
   by_contra hgt
   have hnil : (_j4 p.d (T_out p.t W v)).drop (K_dist p.t v)=[]:=List.drop_eq_nil_of_le (by omega)
   rw [hnil] at hsplit_b
   have hlen_ch : 0 < b_ch.length:=by
     rw [hseg_ch.toWeak.length_eq]
     cases ch with
     | blank => simp [_k3,_q8,_j52]
     | dummy =>
       simp only [_k3,_q8,List.map_singleton,List.sum_singleton,_j52]
       exact Nat.lt_of_lt_of_le (by decide) p.t_ge10
     | pulse _ =>
       have hne : pulseCmds ≠ []:=by intro h;have:=congrArg List.length h;rw [_v5] at this;simp [NConst,qConst] at this
       exact _j159 p.t (Nat.lt_of_lt_of_le (by decide) p.t_ge10) hne
   have:=congrArg List.length hsplit_b;simp at this;omega
 have hdrop_after : ∀ out,
     _j4 p.d (T_out p.t W v')=_j4 p.d (T_out p.t W v)++out →
     (_j4 p.d (T_out p.t W v')).drop (K_dist p.t v')=b_rest++out:=by
   intro out hout
   rw [hout,show K_dist p.t v'=K_dist p.t v+b_ch.length by
     simp only [v',_k5,_j30];rw [← hseg_ch.toWeak.length_eq]]
   rw [← List.drop_drop,_j23 hK_le,hsplit_b,List.append_assoc,
       List.drop_append,Nat.sub_self,List.drop_zero,List.drop_length,List.nil_append]
 have hrest_mid_clear : StrictSeg p.D p.t (i+(_k3 ch).length) false outP (_j0 rest) b_rest:=by
   cases hmid : midP with
   | false => rwa [hmid] at hseg_rest
   | true =>
     rw [hmid] at hseg_rest
     generalize hcr : _j0 rest=cs_r at hseg_rest
     cases hseg_rest with
     | nil =>
       exfalso
       cases rest with
       | nil => have:=hst.hQ_ge2;simp at this
       | cons ch2 _ =>
         cases ch2 with
         | blank => simp [_q0,_k3] at hcr
         | dummy => simp [_q0,_k3] at hcr
         | pulse _ =>
           have hne : pulseCmds ≠ []:=by intro h;have:=congrArg List.length h;rw [_v5] at this;simp [NConst,qConst] at this
           simp [_q0,_k3,hne] at hcr
     | cons_Y hsb _ htail => exact StrictSeg.cons_Y hsb (by simp) htail
 have hk32 : k % 32=(i+4) % 32:=by
   have h1:=congrArg (· % 32) hst.hk_mod
   rw [_k7 p.D_dvd32,_k7 p.D_dvd32] at h1
   have hq32 : (qConst*j) % 32=0:=by
     rw [show qConst*j=32*(4100*j) by unfold qConst;ring,Nat.mul_mod_right]
   omega
 have hk_rest : (i+(_k3 ch).length)+(_j0 rest).length=k:=by
   have:=hst.hk_eq;rw [_q0,List.length_append] at this;omega
 have hrest_ge1 : 1 ≤ rest.length:=by have:=hst.hQ_ge2;simp at this;omega
 refine ⟨hforce,?_⟩
 cases ch with
 | blank =>
   obtain ⟨Q_new,out,outP',happ,hseg_new,hQnew_al,hQnew_len,hQnew_clen,hQnew_lbl,houtP'⟩ :=
     _j169 L seed hst.hvne (i:=i) (k:=k) (inP:=outP) hst.hphase hk32 hst.houtP
   refine ⟨k+(_j0 Q_new).length,j,Q_new,outP',?_,hok',rfl,hQnew_lbl⟩
   refine ⟨by simp [v',hst.hvne],_j9 hst.hphase,?_,?_,?_,?_,houtP',?_⟩
   · rw [_j3,List.length_append];omega
   · rw [hQnew_clen,show (_k3 .blank).length=1 by rfl,
         Nat.add_mod k 1,hst.hk_mod,← Nat.add_mod]
     congr 1;omega
   · simp;omega
   · exact _j7 hst.hQ_al.2 (by rw [hk_rest];exact hQnew_al)
   · rw [hdrop_after out (by simpa [v',_j1,_q3,_k3] using happ),_j3]
     exact hrest_mid_clear.append (by rw [hk_rest];exact hseg_new)
 | dummy =>
   have hi3 : i % 32=3:=hst.hQ_al.1
   have houtPf : outP=false:=by
     cases outP
     · rfl
     · have hi0:=hst.houtP rfl
       have : i % 32=0:=by rw [← _k7 p.D_dvd32,hi0]
       omega
   subst houtPf
   obtain ⟨Q_new,out,happ,hseg_new,hQnew_al,hQnew_len,hQnew_clen,hQnew_lbl⟩ :=
     _j263 L seed hst.hvne (i:=i) (k:=k) hst.hphase hi3 hk32
   refine ⟨k+(_j0 Q_new).length,j,Q_new,false,?_,hok',rfl,hQnew_lbl⟩
   refine ⟨by simp [v',hst.hvne],_j9 hst.hphase,?_,?_,?_,?_,by simp,?_⟩
   · rw [_j3,List.length_append];omega
   · rw [hQnew_clen,show (_k3 .dummy).length=1 by rfl]
     obtain ⟨mD,hmD⟩:=p.D_dvd_t_sub1
     have ht_eq : p.t=1+p.D*mD:=by omega
     rw [ht_eq,show k+(1+p.D*mD)=(k+1)+mD*p.D by ring,
         Nat.add_mul_mod_self_right,Nat.add_mod k 1,hst.hk_mod,← Nat.add_mod]
     apply congrArg (· % p.D);omega
   · simp only [List.length_append]
     have h1 : 1 ≤ Q_new.length:=by rw [hQnew_len];exact Nat.le_trans (by decide) p.t_ge10
     exact Nat.add_le_add hrest_ge1 h1
   · exact _j7 hst.hQ_al.2 (by rw [hk_rest];exact hQnew_al)
   · rw [hdrop_after out (by simpa [v',_j1,_q3,_k3] using happ),_j3]
     exact hrest_mid_clear.append (by rw [hk_rest];exact hseg_new)
 | pulse v_lbl =>
   have hv_lt : v_lbl < L.P:=hst.hQ_al.1.1
   have hi_mod : i % p.D=qConst*v_lbl:=hst.hQ_al.1.2
   have hv_nt : v_lbl ≠ L.target:=fun h => hnt (congrArg Chunk.pulse h)
   obtain ⟨Q_new,out,outP',happ,hseg_new,hQnew_al,hQnew_len,hQnew_clen,hQnew_lbl,houtP'⟩ :=
     _j152 L seed hst.hvne hv_lt hv_nt hi_mod hst.hphase hst.hk_mod hst.houtP
   refine ⟨k+(_j0 Q_new).length,j+1,Q_new,outP',?_,hok',hv_lt,hv_nt,rfl,hQnew_lbl⟩
   refine ⟨by simp [v',hst.hvne],_j9 hst.hphase,?_,?_,?_,?_,?_,?_⟩
   · rw [_j3,List.length_append];omega
   · rw [hQnew_clen,show (_k3 (.pulse v_lbl)).length=NConst by exact _v5]
     obtain ⟨mD,hmD⟩:=p.D_dvd_t_sub1
     rw [hmD,show k+(NConst+4100*4096*(p.D*mD)+qConst) =
         (k+NConst+qConst)+(4100*4096*mD)*p.D by ring,
         Nat.add_mul_mod_self_right,show k+NConst+qConst=k+(NConst+qConst) by omega,
         Nat.add_mod k,hst.hk_mod,← Nat.add_mod]
     apply congrArg (· % p.D);ring
   · simp only [List.length_append];omega
   · exact _j7 hst.hQ_al.2 (by rw [hk_rest];exact hQnew_al)
   · intro hout;simpa [_k3,_v5] using houtP' hout
   · rw [hdrop_after out (by simpa [v',_k3] using happ),_j3]
     exact hrest_mid_clear.append (by rw [hk_rest];exact hseg_new)
theorem _j154 (L : _x6) (seed : List ℕ) (hseed : ∀ u ∈ seed,u < L.P) :
   let p:=dimOf L seed
   (∃ v,_j14 p.d p.t (buildW p.D p.t (_q1 L seed)) v) →
   LHits L 0 seed:=by
 intro p ⟨v,hv⟩
 obtain ⟨hboot_force,k0,Q0,hst0,hlbl0,hok0⟩:=_j207 L seed hseed
 obtain ⟨w0,rfl⟩:=hboot_force v hv
 suffices ∀ n (w : List Move) (v_cur : List Move) (i k j : ℕ) (Q : List Chunk) (outP : Bool),
     w.length ≤ n →
     _j14 p.d p.t (buildW p.D p.t (_q1 L seed)) (v_cur++w) →
     _j173 L seed v_cur i k j Q outP →
     _x0 p.d p.t (buildW p.D p.t (_q1 L seed)) v_cur →
     LHits L j (_j5 Q) by
   rw [← hlbl0]
   exact this w0.length w0 (_j99 p.t) (1+startupU.length) k0 0 Q0 false le_rfl hv hst0 hok0
 intro n
 induction n with
 | zero =>
   intro w v_cur i k j Q outP hlen hv_cur hst hok
   have hw_nil : w=[]:=List.eq_nil_of_length_eq_zero (by omega)
   subst hw_nil
   cases Q with
   | nil => have:=hst.hQ_ge2;simp at this
   | cons ch rest =>
     by_cases htar : ch=.pulse L.target
     · subst htar;exact LHits.hit
     · exfalso
       obtain ⟨hforce,_⟩:=_j25 hst hok htar
       obtain ⟨w',hw'⟩:=hforce [] hv_cur
       have hpos : 0 < (_j1 p.t (_k3 ch)).length:=by
         cases ch with
         | blank => simp [_k3,_j1,_q3]
         | dummy => have:=p.t_ge10;simp [_k3,_j1,_q3];omega
         | pulse _ =>
           have hne : pulseCmds ≠ []:=by intro h;have:=congrArg List.length h;rw [_v5] at this;simp [NConst,qConst] at this
           exact _j89 p.t (Nat.lt_of_lt_of_le (by decide) p.t_ge10) hne
       have hlen_w:=congrArg List.length hw'
       simp only [List.length_nil,List.length_append] at hlen_w
       exact absurd (Nat.eq_zero_of_add_eq_zero_right hlen_w.symm) (Nat.ne_of_gt hpos)
 | succ n ih =>
   intro w v_cur i k j Q outP hlen hv_cur hst hok
   cases Q with
   | nil => have:=hst.hQ_ge2;simp at this
   | cons ch rest =>
     by_cases htar : ch=.pulse L.target
     · subst htar;exact LHits.hit
     · obtain ⟨hforce,k',j',Q_new,outP',hst',hok',hinfo⟩:=_j25 hst hok htar
       obtain ⟨w',hw'⟩:=hforce w hv_cur
       have hpos : 0 < (_j1 p.t (_k3 ch)).length:=by
         cases ch with
         | blank => simp [_k3,_j1,_q3]
         | dummy => have:=p.t_ge10;simp [_k3,_j1,_q3];omega
         | pulse _ =>
           have hne : pulseCmds ≠ []:=by intro h;have:=congrArg List.length h;rw [_v5] at this;simp [NConst,qConst] at this
           exact _j89 p.t (Nat.lt_of_lt_of_le (by decide) p.t_ge10) hne
       have hw'_len : w'.length ≤ n:=by
         have hlen_w : w.length=(_j1 p.t (_k3 ch)).length+w'.length:=by
           rw [hw',List.length_append]
         have hpos' : 0 < (_j1 p.t (_k3 ch)).length:=hpos
         omega
       have hv' : _j14 p.d p.t (buildW p.D p.t (_q1 L seed))
           ((v_cur++_j1 p.t (_k3 ch))++w'):=by
         simpa [hw',List.append_assoc] using hv_cur
       have hrec:=ih w' (v_cur++_j1 p.t (_k3 ch)) (i+(_k3 ch).length) k' j'
         (rest++Q_new) outP' hw'_len hv' hst' hok'
       cases ch with
       | blank =>
         obtain ⟨rfl,hlbl⟩:=hinfo
         simpa [_j5,_q2,hlbl] using hrec
       | dummy =>
         obtain ⟨rfl,hlbl⟩:=hinfo
         simpa [_j5,_q2,hlbl] using hrec
       | pulse v_lbl =>
         obtain ⟨hv_lt,hv_nt,rfl,hlbl⟩:=hinfo
         simp only [_j5,_q2,hlbl] at hrec ⊢
         exact LHits.step (by rwa [Nat.mod_eq_of_lt hv_lt]) (by rwa [Nat.mod_eq_of_lt hv_lt])
def _v8 : List Chunk → ℕ
 | [] => 0
 | .pulse _ :: _ => 0
 | _ :: rest => 1+_v8 rest
theorem _j210 (L : _x6) (seed : List ℕ)
   {v : List Move} {i k j : ℕ} {Q : List Chunk} {outP : Bool}
   (hst : _j173 L seed v i k j Q outP)
   (hok : _x0 (dimOf L seed).d
       (dimOf L seed).t
       (buildW (dimOf L seed).D
         (dimOf L seed).t (_q1 L seed)) v)
   (hhits : LHits L j (_j5 Q)) :
   ∃ v1 i1 k1 j1 Q_rest outP1,
     _j173 L seed v1 i1 k1 j1 (.pulse L.target :: Q_rest) outP1 ∧
     _x0 (dimOf L seed).d
       (dimOf L seed).t
       (buildW (dimOf L seed).D
         (dimOf L seed).t (_q1 L seed)) v1 ∧
     v1.head?=v.head?:=by
 have hpeel : ∀ (m : ℕ) (v0 : List Move) (i0 k0 j0 : ℕ) (Q0 : List Chunk) (outP0 : Bool),
     _v8 Q0=m → _j5 Q0 ≠ [] →
     _j173 L seed v0 i0 k0 j0 Q0 outP0 →
     _x0 (dimOf L seed).d
       (dimOf L seed).t
       (buildW (dimOf L seed).D
         (dimOf L seed).t (_q1 L seed)) v0 →
     ∃ v' i' k' v_lbl rest' outP',
       _j173 L seed v' i' k' j0 (.pulse v_lbl :: rest') outP' ∧
       _x0 (dimOf L seed).d
         (dimOf L seed).t
         (buildW (dimOf L seed).D
           (dimOf L seed).t (_q1 L seed)) v' ∧
       _j5 (.pulse v_lbl :: rest')=_j5 Q0 ∧
       v'.head?=v0.head?:=by
   intro m
   induction m with
   | zero =>
     intro v0 i0 k0 j0 Q0 outP0 hm hne hst0 hok0
     cases Q0 with
     | nil => simp [_j5] at hne
     | cons ch rest =>
       cases ch with
       | blank => simp [_v8] at hm
       | dummy => simp [_v8] at hm
       | pulse v_lbl => exact ⟨v0,i0,k0,v_lbl,rest,outP0,hst0,hok0,rfl,rfl⟩
   | succ m ih =>
     intro v0 i0 k0 j0 Q0 outP0 hm hne hst0 hok0
     cases Q0 with
     | nil => simp [_j5] at hne
     | cons ch rest =>
       have hlead_rest : ∀ Q_new,_v8 (rest++Q_new)=m:=by
         intro Q_new
         have hne_rest : _j5 rest ≠ []:=by
           cases ch <;> simp [_v8,_j5] at hm hne ⊢ <;> exact hne
         have hle_app : ∀ xs ys,_j5 xs ≠ [] → _v8 (xs++ys)=_v8 xs:=by
           intro xs ys;induction xs with
           | nil => intro h;simp [_j5] at h
           | cons c xs ihx =>
             intro h;cases c with
             | pulse _ => rfl
             | blank => simp [_v8,ihx (by simpa [_j5] using h)]
             | dummy => simp [_v8,ihx (by simpa [_j5] using h)]
         rw [hle_app rest Q_new hne_rest]
         cases ch <;> simp [_v8] at hm ⊢ <;> omega
       cases ch with
       | pulse _ => simp [_v8] at hm
       | blank =>
         obtain ⟨_,k',j',Q_new,outP',hst',hok',rfl,hlbl⟩ :=
           _j25 hst0 hok0 (by simp)
         have hpl : _j5 (rest++Q_new)=_j5 (.blank :: rest):=by
           simp [_j5,_q2,hlbl]
         obtain ⟨v',i',k'',v_lbl,rest',outP'',hst'',hok'',hpl',hhd'⟩ :=
           ih _ _ k' j' (rest++Q_new) outP' (hlead_rest Q_new) (by rw [hpl];exact hne) hst' hok'
         refine ⟨v',i',k'',v_lbl,rest',outP'',hst'',hok'',by rw [hpl',hpl],?_⟩
         rw [hhd',List.head?_append_of_ne_nil _ hst0.hvne]
       | dummy =>
         obtain ⟨_,k',j',Q_new,outP',hst',hok',rfl,hlbl⟩ :=
           _j25 hst0 hok0 (by simp)
         have hpl : _j5 (rest++Q_new)=_j5 (.dummy :: rest):=by
           simp [_j5,_q2,hlbl]
         obtain ⟨v',i',k'',v_lbl,rest',outP'',hst'',hok'',hpl',hhd'⟩ :=
           ih _ _ k' j' (rest++Q_new) outP' (hlead_rest Q_new) (by rw [hpl];exact hne) hst' hok'
         refine ⟨v',i',k'',v_lbl,rest',outP'',hst'',hok'',by rw [hpl',hpl],?_⟩
         rw [hhd',List.head?_append_of_ne_nil _ hst0.hvne]
 generalize hlbl_eq : _j5 Q=lbls at hhits
 induction hhits generalizing v i k Q outP with
 | @hit j' q' =>
   have hne : _j5 Q ≠ []:=by rw [hlbl_eq];simp
   obtain ⟨v',i',k',v_lbl,rest',outP',hst',hok',hpl',hhd'⟩ :=
     hpeel (_v8 Q) v i k j' Q outP rfl hne hst hok
   have hv_eq : v_lbl=L.target:=by
     rw [hlbl_eq] at hpl';simp [_j5] at hpl';exact hpl'.1
   subst hv_eq
   exact ⟨v',i',k',j',rest',outP',hst',hok',hhd'⟩
 | @step j' v_lbl q' hne_tar hnext ih =>
   have hne : _j5 Q ≠ []:=by rw [hlbl_eq];simp
   obtain ⟨v',i',k',v_h,rest',outP',hst',hok',hpl',hhd'⟩ :=
     hpeel (_v8 Q) v i k j' Q outP rfl hne hst hok
   have hvh_eq : v_h=v_lbl ∧ _j5 rest'=q':=by
     rw [hlbl_eq] at hpl';simpa [_j5] using hpl'
   obtain ⟨hvh,hrest_q⟩:=hvh_eq
   subst v_h
   have hv_lt : v_lbl < L.P:=hst'.hQ_al.1.1
   have hnt : Chunk.pulse v_lbl ≠ .pulse L.target:=by
     intro h;injection h with h';rw [h',Nat.mod_eq_of_lt L.htarget] at hne_tar;exact hne_tar rfl
   obtain ⟨_,k2,j2,Q_new,outP2,hst2,hok2,_,_,rfl,hlbl2⟩ :=
     _j25 hst' hok' hnt
   have hpl2 : _j5 (rest'++Q_new)=q'++(L.table (v_lbl % L.P)).map (fun u => (u+j') % L.P):=by
     rw [_q2,hrest_q,hlbl2,Nat.mod_eq_of_lt hv_lt]
   obtain ⟨v1,i1,k1,j1,Q_rest,outP1,hst1,hok1,hhd1⟩:=ih hst2 hok2 hpl2
   refine ⟨v1,i1,k1,j1,Q_rest,outP1,hst1,hok1,?_⟩
   rw [hhd1,List.head?_append_of_ne_nil _ hst'.hvne,hhd']
def headerCore : List Cmd :=
 List.replicate 11 .Y++[.X]++_j6 4095 (List.replicate 31 .Y++[.X])
def altPref23 : List Cmd :=
 List.replicate 6 .Y++[.X]++List.replicate 15 .Y++[.X]
def altPref34 : List Cmd :=
 List.replicate 11 .Y++altPref23
theorem _j151 : headerCore.length=131052:=by
 simp [headerCore,_x7]
theorem _j72 : headerSector=headerCore++List.replicate 148 .Y:=by
 simpa [headerSector,headerCore,List.append_assoc] using _j148 11 (by omega)
theorem _j245 :
   altPref23.length=23 ∧ altPref23.count .X=2 ∧ altPref23.head?=some .Y ∧
   (∀ k,k % 32=13 → ∀ idx < altPref23.length,altPref23[idx]?=some .X → isS ((k+idx) % 32)=true):=by
 refine ⟨by decide,by decide,rfl,?_⟩
 intro k hk idx hidx hget
 have hlt : idx < 23:=hidx
 have h1 : idx=6 ∨ idx=22:=by
   interval_cases idx <;> simp_all [altPref23]
 rcases h1 with rfl | rfl
 · have : (k+6) % 32=19:=by omega
   rw [this];decide
 · have : (k+22) % 32=3:=by omega
   rw [this];decide
theorem _j101 (L : _x6) (seed : List ℕ) {v : List Move} (hvne : v ≠ [])
   {i k : ℕ}
   (hi_mod : i % (dimOf L seed).D=qConst*L.target)
   (hphase : (rCount v+(dimOf L seed).t*sCount v) %
       (dimOf L seed).d =
     (1+(dimOf L seed).t*i) %
       (dimOf L seed).d)
   (hk32 : k % 32=4) :
   let p:=dimOf L seed
   let W:=buildW p.D p.t (_q1 L seed)
   let J0:=131052+4096*(p.t - 1)
   ∃ (corePref33 coreAfterSplice : List Bool) (o z : List Cmd),
     _j4 p.d (T_out p.t W (v++_j1 p.t headerCore)) =
       _j4 p.d (T_out p.t W v)++corePref33++List.replicate (p.t - 1) true++coreAfterSplice ∧
     WeakSeg p.t k (List.replicate 33 .Y) corePref33 ∧
     WeakSeg p.t (k+33) o (List.replicate (p.t - 1) true++coreAfterSplice) ∧
     o.length=J0 - 1 ∧
     WeakSeg p.t (k+64) z coreAfterSplice ∧
     z.length=J0 - 32:=by
 intro p W J0
 have ht:=p.t_ge10
 have hD:=p.D_ge32
 have hR : 100 ≤ p.R:=by have:=p.R_ge;omega
 have hcmdsY : ∀ n,_j1 p.t (List.replicate n .Y)=List.replicate n .s:=by
   intro n;induction n with | zero => rfl | succ n ihn => simp [List.replicate_succ,_x4,_q3,ihn]
 have hi_add_mod : ∀ off < qConst,(i+off) % p.D=qConst*L.target+off:=by
   intro off hoff
   have hlt : qConst*L.target+off < p.D:=by
     change qConst*L.target+off < qConst*L.P
     have hm : qConst*(L.target+1) ≤ qConst*L.P:=Nat.mul_le_mul_left qConst L.htarget
     rw [Nat.mul_add,Nat.mul_one] at hm;omega
   rw [Nat.add_mod,hi_mod,Nat.mod_eq_of_lt (by omega : off < p.D),Nat.mod_eq_of_lt hlt]
 have hfree_desig : ∀ ell < 4096,
     _q9 L seed ((i+11+32*ell) % p.D)=List.replicate ((p.t - 2)*p.h) true:=by
   intro ell hell
   have hoff : 11+32*ell < qConst:=by unfold qConst;omega
   rw [show i+11+32*ell=i+(11+32*ell) by omega,hi_add_mod _ hoff]
   have hne0 : qConst*L.target+(11+32*ell) ≠ 0:=by omega
   have hm32 : (qConst*L.target+(11+32*ell)) % 32=11:=by
     rw [show qConst*L.target+(11+32*ell)=32*(4100*L.target+ell)+11 by unfold qConst;ring,
         Nat.mul_add_mod]
   have hdiv : (qConst*L.target+(11+32*ell)) / qConst=L.target:=by
     rw [Nat.mul_add_div (by unfold qConst;omega),Nat.div_eq_of_lt hoff,add_zero]
   simp only [_q9,hne0,hm32,hdiv,↓reduceIte,p];rfl
 have hloop_weak : ∀ (c : ℕ) (hc : c=32 ∨ c=2) (m : ℕ) (ell0 : ℕ)
     (v_s : List Move) (i_s k_tpl : ℕ) (carry : List Bool),
     v_s ≠ [] → 1 ≤ ell0 → ell0+m ≤ 4096 →
     i_s=i+11+32*(ell0 - 1)+1 →
     (rCount v_s+p.t*sCount v_s) % p.d=(1+p.t*i_s) % p.d →
     carry.length=burstA p.R p.t c ell0 →
     k_tpl % 32=(k+(if c=32 then 0 else 30)+11+32*(ell0 - 1)+1+burstG c ell0) % 32 →
     ∃ (out : List Bool),
       _j4 p.d (T_out p.t W (v_s++_j1 p.t (_j6 m (List.replicate 31 .Y++[.X])))) =
         _j4 p.d (T_out p.t W v_s)++out ∧
       ∃ (cs_loop : List Cmd) (seg carry' : List Bool),
         carry++out=seg++carry' ∧
         WeakSeg p.t k_tpl cs_loop seg ∧
         carry'.length=burstA p.R p.t c (ell0+m) ∧
         cs_loop.length=m*(31+p.t)+burstG c (ell0+m) - burstG c ell0:=by
   intro c hc m
   have hc1 : 1 ≤ c:=by rcases hc with rfl | rfl <;> omega
   have hc32 : c ≤ 32:=by rcases hc with rfl | rfl <;> omega
   induction m with
   | zero =>
     intro ell0 v_s i_s k_tpl carry _ _ _ _ _ hcar _
     exact ⟨[],by simp [_j6,_j1],[],[],carry,by simp,WeakSeg.nil _,hcar,by simp⟩
   | succ m ih =>
     intro ell0 v_s i_s k_tpl carry hvsne hell0 hm_le his hphs hcar hktpl
     have hA:=_j53 p hc1 hc32 ell0
     obtain ⟨out1,seg1,c1,happ1,hsp1,hw1,hc1'⟩ :=
       _j86 L seed hvsne (i:=i_s) (k:=k_tpl) (A:=burstA p.R p.t c ell0) (m:=31)
         (carry:=carry) hphs hA hcar
         (fun b hb => by
           have hoff : 11+32*(ell0 - 1)+1+b < qConst:=by unfold qConst;omega
           rw [his,show i+11+32*(ell0 - 1)+1+b=i+(11+32*(ell0 - 1)+1+b) by omega,
               hi_add_mod _ hoff]
           have hqle : qConst*L.target+qConst ≤ p.D:=by
             change qConst*L.target+qConst ≤ qConst*L.P
             have hm : qConst*(L.target+1) ≤ qConst*L.P:=Nat.mul_le_mul_left qConst L.htarget
             rw [Nat.mul_add,Nat.mul_one] at hm;exact hm
           have hoff_lt : 11+32*(ell0 - 1)+1+b < qConst - 1:=by
             rw [show qConst=131200 from rfl];omega
           have hlt_D : qConst*L.target+(11+32*(ell0 - 1)+1+b) < p.D - 1:=by
             exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hoff_lt _) (by omega)
           exact hlt_D)
     set v1:=v_s++List.replicate 31 .s
     have hph1 : (rCount v1+p.t*sCount v1) % p.d=(1+p.t*(i_s+31)) % p.d:=by
       have h1:=_j9 (cs:=List.replicate 31 .Y) hphs
       rw [hcmdsY,List.length_replicate] at h1;exact h1
     have hiw_eq : i_s+31=i+11+32*ell0:=by rw [his];omega
     have hiw_32 : (i_s+31) % 32=11:=by
       have hi32 : i % 32=0:=by
         have:=_k7 p.D_dvd32 i;rw [hi_mod] at this
         have : (qConst*L.target) % 32=0:=by
           rw [show qConst*L.target=32*(4100*L.target) by unfold qConst;ring,Nat.mul_mod_right]
         omega
       omega
     set cs_w:=_k2 p.D (k_tpl+31) [.Y] [] (burstN p.R p.t c ell0) (burstM p.t c ell0)
     obtain ⟨hcs_len,hcs_X,hcs_hd,_⟩ :=
       _z8 (p:=p) (c:=c) (ell:=ell0) (nomStart:=k_tpl+31)
         (prefixCmds:=[.Y]) (payload:=[]) hc1 hc32 (by simp) (by decide) rfl (by simp)
     obtain ⟨Qw,hQw_c,hQw_al,_⟩ :=
       _j29 (p:=p) (c:=c) (ell:=ell0) (nomStart:=k_tpl+31)
         (k:=k_tpl+31) (j:=0) (prefLen:=1) (pay:=[]) hc1 hc32 (Or.inl rfl) (by simp) (by simp) rfl (by simp)
     have hcs_S : ∀ idx < cs_w.length,cs_w[idx]?=some .X → isS ((k_tpl+31+idx) % 32)=true:=by
       have:=(_j35 hQw_al).1;rwa [hQw_c] at this
     obtain ⟨out2,seg2,c2,happ2,hsp2,hw2,hc2'⟩ :=
       _j58 L seed (v:=v1) (by simp [v1,hvsne]) (i:=i_s+31) (k_tpl:=k_tpl+31)
         (c:=c) (ell:=ell0) (cs:=cs_w) (carry:=c1) hc1 hc32 hiw_32 hph1
         (by rw [hiw_eq];exact hfree_desig ell0 (by omega)) hc1' hcs_len hcs_X hcs_hd hcs_S
     set v2:=v1++List.replicate p.t .r
     have hph2 : (rCount v2+p.t*sCount v2) % p.d=(1+p.t*(i_s+32)) % p.d:=by
       simpa [v2,_j1,_q3,Nat.add_assoc] using _j9 (cs:=[.X]) hph1
     set k_nxt:=k_tpl+31+(cs_w++[Cmd.Y,Cmd.Y]).length
     have hge_g0 : burstG c ell0 ≤ burstG c (ell0+1) :=
       min_le_min le_rfl (Nat.div_le_div_right (by omega))
     have hcw_tot : (cs_w++[Cmd.Y,Cmd.Y]).length=p.t+burstG c (ell0+1) - burstG c ell0:=by
       have hg32 : burstG c ell0 ≤ 32:=Nat.le_trans (Nat.min_le_left _ _) hc32
       have ht_big : 34 ≤ p.t:=by change 34 ≤ 256*p.R+1;omega
       rw [List.length_append,List.length_cons,List.length_cons,List.length_nil,hcs_len,burstM];omega
     have hknxt_32 : k_nxt % 32=(k+(if c=32 then 0 else 30)+11+32*ell0+1+burstG c (ell0+1)) % 32:=by
       have ht32:=p.t_mod32
       simp only [k_nxt,hcw_tot]
       have h1 : k_tpl+31+(p.t+burstG c (ell0+1) - burstG c ell0) =
           (k_tpl+(burstG c (ell0+1) - burstG c ell0))+(31+p.t):=by omega
       rw [h1,Nat.add_mod (k_tpl+_),show (31+p.t) % 32=0 by omega,add_zero,Nat.mod_mod,
           Nat.add_mod k_tpl,hktpl,← Nat.add_mod]
       have h2 : k+(if c=32 then 0 else 30)+11+32*(ell0 - 1)+1+burstG c ell0 +
           (burstG c (ell0+1) - burstG c ell0) =
           k+(if c=32 then 0 else 30)+11+32*(ell0 - 1)+1+burstG c (ell0+1):=by omega
       rw [h2];omega
     obtain ⟨out3,happ3,cs3,seg3,carry',hsp3,hw3,hc',hlen3⟩ :=
       ih (ell0+1) v2 (i_s+32) k_nxt c2 (by simp [v2,v1,hvsne]) (by omega) (by omega)
         (by rw [his];omega) hph2 hc2' (by simpa using hknxt_32)
     have hloop_eq : _j6 (m+1) (List.replicate 31 Cmd.Y++[.X]) =
         List.replicate 31 .Y++[.X]++_j6 m (List.replicate 31 .Y++[.X]):=by
       simp [_j6,List.replicate_succ,List.append_assoc]
     have hge_gm : burstG c (ell0+1) ≤ burstG c (ell0+1+m) :=
       min_le_min le_rfl (Nat.div_le_div_right (by omega))
     refine ⟨out1++out2++out3,?_,List.replicate 31 .Y++(cs_w++[.Y,.Y])++cs3,
       seg1++seg2++seg3,carry',?_,?_,by simpa [Nat.add_assoc,Nat.add_comm 1 m] using hc',?_⟩
     · rw [hloop_eq,_k9,_k9,hcmdsY]
       have hX : _j1 p.t [.X]=List.replicate p.t .r:=by simp [_j1,_q3]
       rw [hX,show v_s++(List.replicate 31 Move.s++List.replicate p.t Move.r++_j1 p.t (_j6 m (List.replicate 31 Cmd.Y++[.X]))) =
           v2++_j1 p.t (_j6 m (List.replicate 31 Cmd.Y++[.X])) by
         simp [v2,v1,List.append_assoc],happ3,happ2,happ1];simp only [List.append_assoc,p,W]
     · calc carry++(out1++out2++out3)
           = (carry++out1)++out2++out3:=by simp [List.append_assoc]
         _=(seg1++c1)++out2++out3:=by rw [hsp1]
         _=seg1++(c1++out2)++out3:=by simp [List.append_assoc]
         _=seg1++(seg2++c2)++out3:=by rw [hsp2]
         _=(seg1++seg2)++(c2++out3):=by simp [List.append_assoc]
         _=(seg1++seg2)++(seg3++carry'):=by rw [hsp3]
         _=(seg1++seg2++seg3)++carry':=by simp [List.append_assoc]
     · have h12:=hw1.append (by simpa [List.length_replicate] using hw2)
       have hkn : k_tpl+(List.replicate 31 Cmd.Y++(cs_w++[Cmd.Y,Cmd.Y])).length=k_nxt:=by
         simp only [List.length_append,List.length_replicate,k_nxt];omega
       exact h12.append (hkn.symm ▸ hw3)
     · simp only [List.length_append,List.length_replicate,hcw_tot,hlen3]
       rw [show ell0+(m+1)=ell0+1+m by omega]
       have hmul : (m+1)*(31+p.t)=31+p.t+m*(31+p.t):=by ring
       omega
 obtain ⟨out0,seg0_ref,c0_r,happ0,hsp0_r,hw0_ref,hc0_r⟩ :=
   _j86 L seed hvne (i:=i) (k:=k) (A:=0) (m:=11) (carry:=[])
     hphase (Or.inl rfl) rfl
     (fun b hb => by
       rw [hi_add_mod b (by unfold qConst;omega)]
       have hqle : qConst*L.target+qConst ≤ p.D:=by
         change qConst*L.target+qConst ≤ qConst*L.P
         have hm : qConst*(L.target+1) ≤ qConst*L.P:=Nat.mul_le_mul_left qConst L.htarget
         rw [Nat.mul_add,Nat.mul_one] at hm;exact hm
       have hoff_lt : b < qConst - 1:=by rw [show qConst=131200 from rfl];omega
       have hqle' : qConst*L.target+(qConst - 1) ≤ p.D - 1:=by omega
       exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hoff_lt _) hqle')
 rw [List.nil_append,List.eq_nil_of_length_eq_zero hc0_r,List.append_nil] at hsp0_r
 have hw0_alt : WeakSeg p.t (k+30) (List.replicate 11 .Y) out0:=by
   rw [hsp0_r]
   have hshift : ∀ n k1 k2 bs,WeakSeg p.t k1 (List.replicate n .Y) bs → WeakSeg p.t k2 (List.replicate n .Y) bs:=by
     intro n;induction n with
     | zero => intro k1 k2 bs h;cases h;exact WeakSeg.nil k2
     | succ n ihn =>
       intro k1 k2 bs h;rw [List.replicate_succ] at h ⊢
       cases h with | cons hb htail => exact WeakSeg.cons hb (ihn _ _ _ htail)
   exact hshift 11 k (k+30) seg0_ref hw0_ref
 set v1:=v++List.replicate 11 .s
 have hv1ne : v1 ≠ []:=by simp [v1,hvne]
 have hph1 : (rCount v1+p.t*sCount v1) % p.d=(1+p.t*(i+11)) % p.d:=by
   have h1:=_j9 (cs:=List.replicate 11 .Y) hphase
   rw [hcmdsY,List.length_replicate] at h1;exact h1
 have hi11_32 : (i+11) % 32=11:=by
   have hi32 : i % 32=0:=by
     have:=_k7 p.D_dvd32 i;rw [hi_mod] at this
     have : (qConst*L.target) % 32=0:=by
       rw [show qConst*L.target=32*(4100*L.target) by unfold qConst;ring,Nat.mul_mod_right]
     omega
   omega
 have hfree0 : _q9 L seed ((i+11) % p.D)=List.replicate ((p.t - 2)*p.h) true:=by
   simpa using hfree_desig 0 (by omega)
 set cs_ref0:=_k2 p.D (k+11) (List.replicate 22 .Y) [] (burstN p.R p.t 32 0) (burstM p.t 32 0)
 obtain ⟨href0_len,href0_X,href0_hd,_⟩ :=
   _z8 (p:=p) (c:=32) (ell:=0) (nomStart:=k+11)
     (prefixCmds:=List.replicate 22 .Y) (payload:=[]) (by omega) (by omega) (by simp) (by decide) rfl (by simp)
 obtain ⟨Qref0,hQref0_c,hQref0_al,_⟩ :=
   _j29 (p:=p) (c:=32) (ell:=0) (nomStart:=k+11)
     (k:=k+11) (j:=0) (prefLen:=22) (pay:=[]) (by omega) (by omega) (Or.inr rfl) (by simp) (by simp) rfl (by simp)
 have href0_S : ∀ idx < cs_ref0.length,cs_ref0[idx]?=some .X → isS ((k+11+idx) % 32)=true:=by
   have:=(_j35 hQref0_al).1;rwa [hQref0_c] at this
 have href0_pref : ∃ cs_ref0_tail,cs_ref0=List.replicate 22 .Y++cs_ref0_tail:=by
   have hN0 : burstN p.R p.t 32 0 ≠ 0:=by
     have hb : p.R ≤ burstN p.R (256*p.R+1) 32 0 :=
       (_j66 p.R 32 0 hR (by omega) (by omega)).1 (by omega) |>.1
     change burstN p.R (256*p.R+1) 32 0 ≠ 0;omega
   exact ⟨_,by simp only [cs_ref0,_k2,hN0,↓reduceIte];rfl⟩
 obtain ⟨out1,seg1_ref,c1_ref,happ1,hsp1_ref,hw1_ref,hc1_ref⟩ :=
   _j58 L seed hv1ne (i:=i+11) (k_tpl:=k+11) (c:=32) (ell:=0)
     (cs:=cs_ref0) (carry:=[]) (by omega) (by omega) hi11_32 hph1 hfree0 (by simp [_j106])
     href0_len href0_X href0_hd href0_S
 set cs_alt0:=_k2 p.D (k+41) altPref23 [] (burstN p.R p.t 2 0) (burstM p.t 2 0)
 obtain ⟨h23_len,h23_X,h23_hd,h23_S⟩:=_j245
 obtain ⟨halt0_len,halt0_X,halt0_hd,_⟩ :=
   _z8 (p:=p) (c:=2) (ell:=0) (nomStart:=k+41)
     (prefixCmds:=altPref23) (payload:=[]) (by omega) (by omega) (by omega) (by omega) h23_hd (by simp)
 have hN2_ne0 : burstN p.R p.t 2 0 ≠ 0:=by
   have hb : p.R ≤ burstN p.R (256*p.R+1) 2 0 :=
     (_j66 p.R 2 0 hR (by omega) (by omega)).1 (by omega) |>.1
   change burstN p.R (256*p.R+1) 2 0 ≠ 0;omega
 have halt0_pref : ∃ cs_alt0_tail,cs_alt0=altPref23++cs_alt0_tail :=
   ⟨_,by simp only [cs_alt0,_k2,hN2_ne0,↓reduceIte];rfl⟩
 have halt0_S : ∀ idx < cs_alt0.length,cs_alt0[idx]?=some .X → isS ((k+41+idx) % 32)=true:=by
   simp only [cs_alt0,_k2,hN2_ne0,↓reduceIte,_x8,List.append_nil,List.count_nil,add_zero]
   set dums:=_z7 (k+41+altPref23.length+64) (burstN p.R p.t 2 0 - altPref23.count .X)
   obtain ⟨Qd,hQd_c,hQd_al,_⟩:=_j92 p.P p.D (k+41+altPref23.length+64)
     (k+41+altPref23.length+64) (burstN p.R p.t 2 0 - altPref23.count .X) rfl
   have hSd : ∀ idx < dums.length,dums[idx]?=some .X →
       isS ((k+41+altPref23.length+64+idx) % 32)=true:=by
     have:=(_j35 hQd_al).1;rwa [hQd_c] at this
   intro idx hidx hget
   by_cases h1 : idx < altPref23.length
   · rw [List.append_assoc,List.append_assoc,List.getElem?_append_left h1] at hget
     exact h23_S (k+41) (by omega) idx h1 hget
   · by_cases h2 : idx < altPref23.length+64
     · rw [List.append_assoc,List.getElem?_append_left (by simp;exact h2),
           List.getElem?_append_right (by omega),List.getElem?_replicate] at hget
       simp [show idx - altPref23.length < 64 by omega] at hget
     · by_cases h3 : idx < altPref23.length+64+dums.length
       · rw [List.getElem?_append_left (by simp only [List.length_append,List.length_replicate];exact h3),
             List.getElem?_append_right (by simp only [List.length_append,List.length_replicate];omega)] at hget
         simp only [List.length_append,List.length_replicate] at hget
         have h4:=hSd (idx - (altPref23.length+64)) (by omega) hget
         rwa [show k+41+altPref23.length+64+(idx - (altPref23.length+64))=k+41+idx by omega] at h4
       · have hld : (altPref23++List.replicate 64 Cmd.Y++dums).length=altPref23.length+64+dums.length:=by
           simp only [List.length_append,List.length_replicate]
         dsimp only [dums] at hld
         simp only [List.length_nil,Nat.add_zero,Nat.zero_add] at hget
         have hge_d : (altPref23++List.replicate 64 Cmd.Y ++
             _z7 (k+41+altPref23.length+64) (burstN p.R p.t 2 0 - List.count Cmd.X altPref23)).length ≤ idx:=by
           rw [show _z7 (k+41+altPref23.length+64) (burstN p.R p.t 2 0 - List.count Cmd.X altPref23)=dums from rfl,hld]
           exact Nat.le_of_not_lt h3
         rw [List.getElem?_append_right hge_d,List.getElem?_replicate] at hget
         split_ifs at hget <;> cases hget
 obtain ⟨out1',seg1_alt,c1_alt,happ1',hsp1_alt,hw1_alt,hc1_alt⟩ :=
   _j58 L seed hv1ne (i:=i+11) (k_tpl:=k+41) (c:=2) (ell:=0)
     (cs:=cs_alt0) (carry:=[]) (by omega) (by omega) hi11_32 hph1 hfree0 (by simp [_j106])
     halt0_len halt0_X halt0_hd halt0_S
 have hout1_eq : out1'=out1:=List.append_cancel_left (happ1'.symm.trans happ1)
 rw [hout1_eq] at hsp1_alt
 set v2:=v1++List.replicate p.t .r
 have hv2ne : v2 ≠ []:=by simp [v2,hv1ne]
 have hph2 : (rCount v2+p.t*sCount v2) % p.d=(1+p.t*(i+12)) % p.d:=by
   simpa [v2,_j1,_q3,Nat.add_assoc] using _j9 (cs:=[.X]) hph1
 have hg0_32 : burstG 32 0=0:=by simp [burstG]
 have hg1_32 : burstG 32 1=0:=by simp [burstG]
 have hg0_2 : burstG 2 0=0:=by simp [burstG]
 have hg1_2 : burstG 2 1=0:=by simp [burstG]
 have ht32:=p.t_mod32
 have href0_tot : (cs_ref0++[Cmd.Y,Cmd.Y]).length=p.t:=by
   have ht_ge : 2 ≤ p.t:=by omega
   rw [List.length_append,List.length_cons,List.length_cons,List.length_nil,href0_len,burstM,hg0_32,hg1_32];omega
 have halt0_tot : (cs_alt0++[Cmd.Y,Cmd.Y]).length=p.t:=by
   have ht_ge : 2 ≤ p.t:=by omega
   rw [List.length_append,List.length_cons,List.length_cons,List.length_nil,halt0_len,burstM,hg0_2,hg1_2];omega
 obtain ⟨out2_ref,happ2_ref,cs_loop_ref,seg2_ref,c2_ref,hsp2_ref,hw2_ref,hc2_ref,hlen_loop_ref⟩ :=
   hloop_weak 32 (Or.inl rfl) 4095 1 v2 (i+12) (k+11+(cs_ref0++[Cmd.Y,Cmd.Y]).length) c1_ref
     hv2ne (by omega) (by omega) (by omega) hph2 hc1_ref (by rw [href0_tot,hg1_32];simp only [↓reduceIte,Nat.sub_self,Nat.mul_zero,Nat.add_zero];omega)
 obtain ⟨out2_alt,happ2_alt,cs_loop_alt,seg2_alt,c2_alt,hsp2_alt,hw2_alt,hc2_alt,hlen_loop_alt⟩ :=
   hloop_weak 2 (Or.inr rfl) 4095 1 v2 (i+12) (k+41+(cs_alt0++[Cmd.Y,Cmd.Y]).length) c1_alt
     hv2ne (by omega) (by omega) (by omega) hph2 hc1_alt (by rw [halt0_tot,hg1_2];simp only [show (2 : ℕ) ≠ 32 by decide,↓reduceIte,Nat.sub_self,Nat.mul_zero,Nat.add_zero];omega)
 have hout2_eq : out2_alt=out2_ref:=List.append_cancel_left (happ2_alt.symm.trans happ2_ref)
 rw [hout2_eq] at hsp2_alt
 have hc2_ref_nil : c2_ref=[]:=List.eq_nil_of_length_eq_zero (by rw [hc2_ref];exact _j208 p.R p.t 32 (by omega))
 have hc2_alt_nil : c2_alt=[]:=List.eq_nil_of_length_eq_zero (by rw [hc2_alt];exact _j208 p.R p.t 2 (by omega))
 rw [hc2_ref_nil,List.append_nil] at hsp2_ref
 rw [hc2_alt_nil,List.append_nil] at hsp2_alt
 set coreBits:=out0++out1++out2_ref
 have hcore_sites : _j4 p.d (T_out p.t W (v++_j1 p.t headerCore)) =
     _j4 p.d (T_out p.t W v)++coreBits:=by
   unfold headerCore
   rw [_k9,_k9,hcmdsY,show _j1 p.t [.X]=List.replicate p.t .r by simp [_j1,_q3],
       show v++(List.replicate 11 Move.s++List.replicate p.t Move.r++_j1 p.t (_j6 4095 (List.replicate 31 Cmd.Y++[.X]))) =
         v2++_j1 p.t (_j6 4095 (List.replicate 31 Cmd.Y++[.X])) by simp [v2,v1,List.append_assoc],
       happ2_ref,happ1,happ0]
   simp only [coreBits,List.append_assoc,p,W]
 set refCore:=List.replicate 11 .Y++(cs_ref0++[.Y,.Y])++cs_loop_ref
 have hw_ref_full : WeakSeg p.t k refCore coreBits:=by
   have h12 : WeakSeg p.t (k+11) ((cs_ref0++[.Y,.Y])++cs_loop_ref) (out1++out2_ref):=by
     have hsp : out1++out2_ref=seg1_ref++seg2_ref:=by
       have:=congrArg (· ++ out2_ref) (by simpa using hsp1_ref)
       simpa [List.append_assoc,hsp2_ref] using this
     rw [hsp];exact hw1_ref.append hw2_ref
   have h0:=hw0_ref
   rw [← hsp0_r] at h0
   have hall:=h0.append (by simpa [List.length_replicate] using h12)
   simpa [refCore,coreBits,List.append_assoc] using hall
 set altCore:=List.replicate 11 .Y++(cs_alt0++[.Y,.Y])++cs_loop_alt
 have hw_alt_full : WeakSeg p.t (k+30) altCore coreBits:=by
   have h12 : WeakSeg p.t (k+41) ((cs_alt0++[.Y,.Y])++cs_loop_alt) (out1++out2_ref):=by
     have hsp : out1++out2_ref=seg1_alt++seg2_alt:=by
       have:=congrArg (· ++ out2_ref) (by simpa using hsp1_alt)
       simpa [List.append_assoc,hsp2_alt] using this
     rw [hsp];exact hw1_alt.append hw2_alt
   have hall:=hw0_alt.append (by simpa [List.length_replicate,show k+30+11=k+41 by omega] using h12)
   simpa [altCore,coreBits,List.append_assoc] using hall
 obtain ⟨cs_ref0_tail,hcs_ref0_eq⟩:=href0_pref
 obtain ⟨cs_alt0_tail,hcs_alt0_eq⟩:=halt0_pref
 set o:=cs_ref0_tail++[.Y,.Y]++cs_loop_ref
 set z:=cs_alt0_tail++[.Y,.Y]++cs_loop_alt
 have hrefCore_split : refCore=List.replicate 33 .Y++o:=by
   simp only [refCore,o,hcs_ref0_eq,List.append_assoc]
   rw [← List.append_assoc (List.replicate 11 Cmd.Y),← List.replicate_add]
 have haltCore_split : altCore=altPref34++z:=by
   simp only [altCore,altPref34,z,hcs_alt0_eq,List.append_assoc]
 rw [hrefCore_split] at hw_ref_full
 rw [haltCore_split] at hw_alt_full
 obtain ⟨corePref33,coreRest,hcb_ref,hw_pref33,hw_o⟩:=hw_ref_full.split_append
 obtain ⟨altBits34,coreAfterSplice,hcb_alt,hw_alt34,hw_z⟩:=hw_alt_full.split_append
 have hout0_len : out0.length=11*p.h:=by
   have h1:=hw0_alt.length_eq
   have h2 : _q8 p.t (List.replicate 11 .Y)=11*p.h:=by
     clear hw0_alt hw_pref33 hw_o hw_alt34 hw_z
     have : ∀ n,_q8 p.t (List.replicate n .Y)=n*(p.t+1):=by
       intro n;induction n with | zero => simp [_q8] | succ n ihn => simp [List.replicate_succ,_q8,_j52,ihn];ring
     exact this 11
   rw [h1,h2]
 have hout1_pref : ∃ out1_rest,out1=List.replicate (22*p.h) true++List.replicate (p.t - 1) true++out1_rest:=by
   have h1:=_j15 L seed hv1ne (k:=i+11)
     (by rw [isLive,_k7 p.D_dvd32,hi11_32];simp [isS]) (by rw [hi11_32];decide) hph1
   dsimp only at h1;rw [hfree0] at h1
   have hout1_def : out1=List.replicate ((p.t - 2)*p.h) true++slab p.t++mesh p.t :=
     List.append_cancel_left (happ1.symm.trans (by simpa [List.append_assoc] using h1))
   have hge : 22*p.h+(p.t - 1) ≤ (p.t - 2)*p.h:=by
     have : 23*p.h ≤ (p.t - 2)*p.h:=Nat.mul_le_mul_right p.h (by unfold DimParams.t;omega)
     unfold DimParams.h at *;omega
   refine ⟨List.replicate ((p.t - 2)*p.h - (22*p.h+(p.t - 1))) true++slab p.t++mesh p.t,?_⟩
   rw [hout1_def,← List.append_assoc,← List.append_assoc,← List.replicate_add,← List.replicate_add,
       Nat.add_sub_cancel' hge]
 obtain ⟨out1_rest,hout1_split⟩:=hout1_pref
 have hlen_pref33 : corePref33.length=33*p.h:=by
   rw [hw_pref33.length_eq]
   have : ∀ n,_q8 p.t (List.replicate n .Y)=n*(p.t+1):=by
     intro n;induction n with | zero => simp [_q8] | succ n ihn => simp [List.replicate_succ,_q8,_j52,ihn];ring
   exact this 33
 have hlen_alt34 : altBits34.length=33*p.h+(p.t - 1):=by
   rw [hw_alt34.length_eq]
   have h1:=_j195 p.t altPref34
   have h2 : altPref34.length=34:=by simp [altPref34,h23_len]
   have h3 : altPref34.count .X=2:=by
     simp [altPref34,List.count_append,h23_X]
   have ht_ge : 1 ≤ p.t:=by omega
   rw [h2,h3] at h1
   change _q8 p.t altPref34=33*(p.t+1)+(p.t - 1)
   omega
 have hcb_explicit : coreBits=(out0++List.replicate (22*p.h) true) ++
     (List.replicate (p.t - 1) true++(out1_rest++out2_ref)):=by
   simp only [coreBits,hout1_split,List.append_assoc]
 have hpref_eq : corePref33=out0++List.replicate (22*p.h) true ∧
     coreRest=List.replicate (p.t - 1) true++(out1_rest++out2_ref) :=
   List.append_inj (hcb_ref.symm.trans hcb_explicit) (by simp [hlen_pref33,hout0_len];ring)
 have halt_eq : altBits34=corePref33++List.replicate (p.t - 1) true ∧
     coreAfterSplice=out1_rest++out2_ref:=by
   have h1 : altBits34++coreAfterSplice=(corePref33++List.replicate (p.t - 1) true)++(out1_rest++out2_ref):=by
     rw [← hcb_alt,hcb_explicit,hpref_eq.1];simp only [List.append_assoc]
   exact List.append_inj h1 (by simp [hlen_alt34,hlen_pref33])
 have hlen_o : o.length=J0 - 1:=by
   have h1 : refCore.length=33+o.length:=by rw [hrefCore_split,List.length_append,List.length_replicate]
   have h2 : refCore.length=11+p.t+(4095*(31+p.t)+burstG 32 (1+4095) - burstG 32 1):=by
     rw [show refCore=List.replicate 11 .Y++(cs_ref0++[.Y,.Y])++cs_loop_ref from rfl,
         List.length_append,List.length_append,List.length_replicate,href0_tot,hlen_loop_ref]
   have hg32 : burstG 32 (1+4095)=32:=by simp [burstG]
   rw [hg32,hg1_32] at h2;simp only [J0];omega
 have hlen_z : z.length=J0 - 32:=by
   have h1 : altCore.length=34+z.length:=by
     rw [haltCore_split,List.length_append];simp [altPref34,h23_len]
   have h2 : altCore.length=11+p.t+(4095*(31+p.t)+burstG 2 (1+4095) - burstG 2 1):=by
     rw [show altCore=List.replicate 11 .Y++(cs_alt0++[.Y,.Y])++cs_loop_alt from rfl,
         List.length_append,List.length_append,List.length_replicate,halt0_tot,hlen_loop_alt]
   have hg2 : burstG 2 (1+4095)=2:=by simp [burstG]
   rw [hg2,hg1_2] at h2;simp only [J0];omega
 refine ⟨corePref33,coreAfterSplice,o,z,?_,hw_pref33,?_,hlen_o,?_,hlen_z⟩
 · rw [hcore_sites,hcb_ref,hpref_eq.2,← halt_eq.2];simp [List.append_assoc]
 · rw [halt_eq.2,← hpref_eq.2];simpa [List.length_replicate] using hw_o
 · simpa [altPref34,h23_len,show k+30+(11+23)=k+64 by omega] using hw_z
theorem _j243 (L : _x6) (seed : List ℕ) {v : List Move} (hvne : v ≠ [])
   {i k j : ℕ} {ch : Chunk}
   (hal : _j236 L.P (dimOf L seed).D i ch)
   (hphase : (rCount v+(dimOf L seed).t*sCount v) %
       (dimOf L seed).d =
     (1+(dimOf L seed).t*i) %
       (dimOf L seed).d)
   (hkD : k % (dimOf L seed).D =
     (i+4+qConst*j) % (dimOf L seed).D) :
   let p:=dimOf L seed
   let W:=buildW p.D p.t (_q1 L seed)
   ∃ (cs_new : List Cmd) (out : List Bool) (j' : ℕ),
     _j4 p.d (T_out p.t W (v++_j1 p.t (_k3 ch)))=_j4 p.d (T_out p.t W v)++out ∧
     WeakSeg p.t k cs_new out ∧
     (k+cs_new.length) % p.D=(i+(_k3 ch).length+4+qConst*j') % p.D:=by
 intro p W
 have ht:=p.t_ge10
 have hD:=p.D_ge32
 have ht32:=p.t_mod32
 have hk32 : k % 32=(i+4) % 32:=by
   have h1:=congrArg (· % 32) hkD
   rw [_k7 p.D_dvd32,_k7 p.D_dvd32] at h1
   have hq32 : (qConst*j) % 32=0:=by
     rw [show qConst*j=32*(4100*j) by unfold qConst;ring,Nat.mul_mod_right]
   omega
 cases ch with
 | blank =>
   obtain ⟨Q_new,out,_,happ,hst,_,_,hlen,_,_⟩ :=
     _j169 L seed hvne (i:=i) (k:=k) (inP:=false) hphase hk32 (by simp)
   refine ⟨_j0 Q_new,out,j,by simpa [_k3,_j1,_q3] using happ,hst.toWeak,?_⟩
   rw [hlen,show (_k3 .blank).length=1 by rfl,Nat.add_mod k 1,hkD,← Nat.add_mod]
   congr 1;omega
 | dummy =>
   obtain ⟨Q_new,out,happ,hst,_,_,hlen,_⟩ :=
     _j263 L seed hvne (i:=i) (k:=k) hphase hal hk32
   refine ⟨_j0 Q_new,out,j,by simpa [_k3,_j1,_q3] using happ,hst.toWeak,?_⟩
   rw [hlen,show (_k3 .dummy).length=1 by rfl]
   obtain ⟨mD,hmD⟩:=p.D_dvd_t_sub1
   have ht_eq : p.t=1+p.D*mD:=by omega
   rw [ht_eq,show k+(1+p.D*mD)=(k+1)+mD*p.D by ring,
       Nat.add_mul_mod_self_right,Nat.add_mod k 1,hkD,← Nat.add_mod]
   congr 1;omega
 | pulse v_lbl =>
   by_cases htar : v_lbl=L.target
   · subst htar
     obtain ⟨corePref33,coreAfterSplice,o,_,happ_core,hw_p33,hw_o,hlen_o,_,_⟩ :=
       _j101 L seed hvne hal.2 hphase (by
         have hi32 : i % 32=0:=by
           have h1:=_k7 p.D_dvd32 i;rw [hal.2] at h1
           have h2 : (qConst*L.target) % 32=0:=by
             rw [show qConst*L.target=32*(4100*L.target) by unfold qConst;ring,Nat.mul_mod_right]
           omega
         have h3 : (i+4) % 32=4:=by rw [Nat.add_mod,hi32]
         have hk4 : k % 32=(i+4) % 32:=by
           have:=_k7 p.D_dvd32 k;rw [hkD] at this
           have:=_k7 p.D_dvd32 (i+4+qConst*j)
           have hq32 : (qConst*j) % 32=0:=by
             rw [show qConst*j=32*(4100*j) by unfold qConst;ring,Nat.mul_mod_right]
           omega
         rw [hk4,h3])
     set v_c:=v++_j1 p.t headerCore
     have hvc_ne : v_c ≠ []:=by simp [v_c,hvne]
     have hph_c : (rCount v_c+p.t*sCount v_c) % p.d=(1+p.t*(i+131052)) % p.d:=by
       simpa [v_c,_j151] using _j9 (cs:=headerCore) hphase
     set k_c:=k+(List.replicate 33 Cmd.Y++o).length
     have hkc_32 : k_c % 32=(i+131052+4) % 32:=by
       simp only [k_c,List.length_append,List.length_replicate,hlen_o]
       have h1 : (4096*(p.t - 1)) % 32=0:=by
         rw [show 4096*(p.t - 1)=32*(128*(p.t - 1)) by ring,Nat.mul_mod_right]
       omega
     have hblanks : ∀ n (vx : List Move) (ix kx : ℕ),vx ≠ [] →
         (rCount vx+p.t*sCount vx) % p.d=(1+p.t*ix) % p.d → kx % 32=(ix+4) % 32 →
         ∃ cs_b out_b,
           _j4 p.d (T_out p.t W (vx++_j1 p.t (List.replicate n .Y)))=_j4 p.d (T_out p.t W vx)++out_b ∧
           WeakSeg p.t kx cs_b out_b ∧ cs_b.length=n:=by
       intro n;induction n with
       | zero => intro vx ix kx _ _ _;exact ⟨[],[],by simp [_j1],WeakSeg.nil _,rfl⟩
       | succ n ihn =>
         intro vx ix kx hvx hphx hkx
         obtain ⟨Qb,out1,_,happ1,hst1,_,_,hlen1,_,_⟩ :=
           _j169 L seed hvx (i:=ix) (k:=kx) (inP:=false) hphx hkx (by simp)
         obtain ⟨cs2,out2,happ2,hw2,hlen2⟩ :=
           ihn (vx++[.s]) (ix+1) (kx+1) (by simp [hvx])
             (by simpa [_j1,_q3] using _j9 (cs:=[.Y]) hphx) (by omega)
         refine ⟨_j0 Qb++cs2,out1++out2,?_,hst1.toWeak.append (by rw [hlen1];exact hw2),by simp [hlen1,hlen2];omega⟩
         rw [List.replicate_succ,_x4,_q3,← List.append_assoc,happ2,happ1,List.append_assoc]
     obtain ⟨cs_148,out_148,happ_148,hw_148,hlen_148⟩:=hblanks 148 v_c (i+131052) k_c hvc_ne hph_c hkc_32
     set v_h:=v_c++_j1 p.t (List.replicate 148 .Y)
     have hvh_eq : v_h=v++_j1 p.t headerSector:=by
       rw [_j72,_k9];simp [v_h,v_c,List.append_assoc]
     have hph_h : (rCount v_h+p.t*sCount v_h) % p.d=(1+p.t*(i+qConst)) % p.d:=by
       rw [hvh_eq];simpa [headerSector,_k4] using _j9 (cs:=headerSector) hphase
     have hi_q : qConst ∣ (i+qConst):=by
       have hdm:=Nat.div_add_mod i p.D;rw [hal.2] at hdm
       refine ⟨p.P*(i / p.D)+L.target+1,?_⟩
       have : p.D*(i / p.D)=qConst*(p.P*(i / p.D)):=by unfold DimParams.D;ring
       linarith
     set k_h:=k_c+148
     have hkh_32 : k_h % 32=(i+qConst+4) % 32:=by unfold qConst;omega
     have hbody_w : ∀ m (vx : List Move) (ix kx : ℕ),vx ≠ [] → qConst ∣ ix →
         (rCount vx+p.t*sCount vx) % p.d=(1+p.t*ix) % p.d → kx % 32=(ix+4) % 32 →
         ∃ cs_b out_b,
           _j4 p.d (T_out p.t W (vx++_j1 p.t (_j6 m bodySector)))=_j4 p.d (T_out p.t W vx)++out_b ∧
           WeakSeg p.t kx cs_b out_b ∧ cs_b.length=m*(qConst+4096*(p.t - 1)+32):=by
       intro m;induction m with
       | zero => intro vx ix kx _ _ _ _;exact ⟨[],[],by simp [_j6,_j1],WeakSeg.nil _,by simp⟩
       | succ m ihm =>
         intro vx ix kx hvx hix hphx hkx
         obtain ⟨Q1,out1,_,happ1,hst1,_,_,hlen1,_,_⟩ :=
           _j69 L seed hvx (i:=ix) (k:=kx) (j:=0) (r:=7) (inP:=false)
             (Or.inl rfl) hix (by omega) hphx hkx (by omega) (by simp)
         have hkx1 : (kx+(_j0 Q1).length) % 32=(ix+qConst+4) % 32:=by
           rw [hlen1]
           have h1 : (4096*(p.t - 1)) % 32=0:=by
             rw [show 4096*(p.t - 1)=32*(128*(p.t - 1)) by ring,Nat.mul_mod_right]
           have hq32 : qConst % 32=0:=by decide
           omega
         obtain ⟨cs2,out2,happ2,hw2,hlen2⟩ :=
           ihm (vx++_j1 p.t bodySector) (ix+qConst) (kx+(_j0 Q1).length)
             (by simp [hvx]) (dvd_add hix (dvd_refl qConst))
             (by simpa [bodySector,_k4] using _j9 (cs:=bodySector) hphx) hkx1
         refine ⟨_j0 Q1++cs2,out1++out2,?_,hst1.toWeak.append hw2,?_⟩
         · change _j4 p.d (T_out p.t W (vx++_j1 p.t bodySector))=_j4 p.d (T_out p.t W vx)++out1 at happ1
           rw [show _j6 (m+1) bodySector=bodySector++_j6 m bodySector from rfl,
               _k9,← List.append_assoc,happ2,happ1,List.append_assoc]
         · rw [List.length_append,hlen1,hlen2];ring
     obtain ⟨cs_b,out_b,happ_b,hw_b,hlen_b⟩ :=
       hbody_w 4099 v_h (i+qConst) k_h (by simp [v_h,v_c,hvne]) hi_q hph_h hkh_32
     have hw_core : WeakSeg p.t k (List.replicate 33 .Y++o)
         (corePref33++(List.replicate (p.t - 1) true++coreAfterSplice)) :=
       hw_p33.append (by simpa [List.length_replicate] using hw_o)
     refine ⟨(List.replicate 33 .Y++o)++cs_148++cs_b,
       (corePref33++(List.replicate (p.t - 1) true++coreAfterSplice))++out_148++out_b,j+1,?_,?_,?_⟩
     · change _j4 p.d (T_out p.t W (v++_j1 p.t (headerSector++_j6 4099 bodySector)))=_
       rw [_k9,← List.append_assoc,← hvh_eq,happ_b,happ_148,happ_core]
       simp only [List.append_assoc,p,W]
     · exact (hw_core.append (by simpa [k_c] using hw_148)).append (by
         simpa [List.length_append,k_h,k_c,hlen_148,Nat.add_assoc] using hw_b)
     · have htot : ((List.replicate 33 Cmd.Y++o)++cs_148++cs_b).length=NConst+4100*4096*(p.t - 1)+qConst:=by
         simp only [List.length_append,List.length_replicate,hlen_o,hlen_148,hlen_b]
         have h1 : 33+(131052+4096*(p.t - 1) - 1)+148=131232+4096*(p.t - 1):=by omega
         rw [h1];unfold NConst qConst;ring
       rw [htot,show (_k3 (.pulse L.target)).length=NConst by exact _v5]
       obtain ⟨mD,hmD⟩:=p.D_dvd_t_sub1
       rw [hmD,show k+(NConst+4100*4096*(p.D*mD)+qConst) =
           (k+(NConst+qConst))+(4100*4096*mD)*p.D by ring,
           Nat.add_mul_mod_self_right,Nat.add_mod k,hkD,← Nat.add_mod]
       apply congrArg (· % p.D);ring
   · obtain ⟨Q_new,out,_,happ,hst,_,_,hlen,_,_⟩ :=
       _j152 L seed hvne hal.1 htar hal.2 hphase hkD (inP:=false) (by intro h;cases h)
     refine ⟨_j0 Q_new,out,j+1,by simpa [_k3] using happ,hst.toWeak,?_⟩
     rw [hlen,show (_k3 (.pulse v_lbl)).length=NConst by exact _v5]
     obtain ⟨mD,hmD⟩:=p.D_dvd_t_sub1
     rw [hmD,show k+(NConst+4100*4096*(p.D*mD)+qConst) =
         (k+(NConst+qConst))+(4100*4096*mD)*p.D by ring,
         Nat.add_mul_mod_self_right,Nat.add_mod k,hkD,← Nat.add_mod]
     apply congrArg (· % p.D);ring
theorem _j242 (L : _x6) (seed : List ℕ) {v : List Move} (hvne : v ≠ [])
   {i k j : ℕ} {Q : List Chunk}
   (hal : _k8 L.P (dimOf L seed).D i Q)
   (hphase : (rCount v+(dimOf L seed).t*sCount v) %
       (dimOf L seed).d =
     (1+(dimOf L seed).t*i) %
       (dimOf L seed).d)
   (hkD : k % (dimOf L seed).D =
     (i+4+qConst*j) % (dimOf L seed).D) :
   let p:=dimOf L seed
   let W:=buildW p.D p.t (_q1 L seed)
   ∃ (cs_new : List Cmd) (out : List Bool) (j' : ℕ),
     _j4 p.d (T_out p.t W (v++_j1 p.t (_j0 Q)))=_j4 p.d (T_out p.t W v)++out ∧
     WeakSeg p.t k cs_new out ∧
     (k+cs_new.length) % p.D=(i+(_j0 Q).length+4+qConst*j') % p.D:=by
 intro p W
 induction Q generalizing v i k j with
 | nil => exact ⟨[],[],j,by simp [_j0,_j1],WeakSeg.nil k,by simpa [_j0] using hkD⟩
 | cons ch rest ih =>
   obtain ⟨cs1,out1,j1,happ1,hw1,hk1⟩:=_j243 L seed hvne hal.1 hphase hkD
   obtain ⟨cs2,out2,j2,happ2,hw2,hk2⟩ :=
     ih (v:=v++_j1 p.t (_k3 ch)) (by simp [hvne]) hal.2
       (_j9 hphase) hk1
   refine ⟨cs1++cs2,out1++out2,j2,?_,hw1.append hw2,?_⟩
   · rw [_q0,_k9,← List.append_assoc,happ2,happ1,List.append_assoc]
   · rw [List.length_append,← Nat.add_assoc,hk2,_q0,List.length_append]
     congr 1;omega
theorem WeakSeg.shifted_print {D t : ℕ} {A : ℕ → ℕ → ℕ → Bool} (hT : _j22 D t A)
   {k_tpl p_cur : ℕ} {cs : List Cmd} {bs : List Bool}
   (hseg : WeakSeg t k_tpl cs bs)
   {v : List Move} (hvne : v ≠ [])
   (hphase : (rCount v+t*sCount v) % (t*D)=(t*p_cur) % (t*D))
   (hshift : p_cur % 32=(k_tpl+2) % 32) :
   ∃ ex,
     _j4 (t*D) (T_out t (buildW D t A) (v++_j1 t cs)) =
       _j4 (t*D) (T_out t (buildW D t A) v)++ex ∧
     (∀ b ∈ ex,b=true) ∧
     (rCount (v++_j1 t cs)+t*sCount (v++_j1 t cs)) % (t*D) =
       (t*(p_cur+cs.length)) % (t*D):=by
 induction hseg generalizing v p_cur with
 | nil _ => exact ⟨[],by simp [_j1],by simp,by simpa [_j1] using hphase⟩
 | @cons k' c cs' b1 b2 hb htail ih =>
   have hstep1 : ∃ ex1,
       _j4 (t*D) (T_out t (buildW D t A) (v++_q3 t c)) =
         _j4 (t*D) (T_out t (buildW D t A) v)++ex1 ∧
       (∀ b ∈ ex1,b=true):=by
     cases c with
     | Y => exact _j60 hT hvne hphase
     | X =>
       have hS : isS (k' % 32)=true:=hb.2.1
       have hE : _j34 (p_cur % 32)=true:=by
         have hk : k' % 32=3 ∨ k' % 32=7 ∨ k' % 32=11 ∨ k' % 32=19:=by
           simp only [isS,Bool.or_eq_true,beq_iff_eq] at hS;tauto
         rcases hk with h | h | h | h
         · have : p_cur % 32=5:=by omega
           rw [this];decide
         · have : p_cur % 32=9:=by omega
           rw [this];decide
         · have : p_cur % 32=13:=by omega
           rw [this];decide
         · have : p_cur % 32=21:=by omega
           rw [this];decide
       exact _j96 hT hvne hE hphase
   obtain ⟨ex1,hex1,hall1⟩:=hstep1
   have hph1 : (rCount (v++_q3 t c)+t*sCount (v++_q3 t c)) % (t*D) =
       (t*(p_cur+1)) % (t*D):=by
     rw [_z2,_z1]
     have hrc:=_j180 t c
     have h1 : rCount v+rCount (_q3 t c)+t*(sCount v+sCount (_q3 t c)) =
         (rCount v+t*sCount v)+t:=by
       have : t*(sCount v+sCount (_q3 t c))=t*sCount v+t*sCount (_q3 t c):=by ring
       omega
     rw [h1,Nat.add_mod,hphase,← Nat.add_mod];congr 1
   obtain ⟨ex2,hex2,hall2,hph2⟩:=ih (v:=v++_q3 t c) (by simp [hvne]) hph1 (by omega)
   refine ⟨ex1++ex2,?_,?_,?_⟩
   · rw [_x4,← List.append_assoc,hex2,hex1,List.append_assoc]
   · intro b hb;rcases List.mem_append.mp hb with h | h;exact hall1 b h;exact hall2 b h
   · rw [_x4,← List.append_assoc,hph2];congr 2;simp;omega
theorem _j244 {D t : ℕ} {A : ℕ → ℕ → ℕ → Bool} (hT : _j22 D t A)
   {v : List Move} (hvne : v ≠ []) {p_cur : ℕ} (m : ℕ)
   (hphase : (rCount v+t*sCount v) % (t*D)=(t*p_cur) % (t*D)) :
   let d:=t*D
   let W:=buildW D t A
   ∃ ex,
     _j4 d (T_out t W (v++List.replicate m .s))=_j4 d (T_out t W v)++ex ∧
     (∀ b ∈ ex,b=true) ∧
     (T_out t W (v++List.replicate m .s)).length+m*t =
       (T_out t W v).length+m*((t+1)*d) ∧
     K_dist t (v++List.replicate m .s)=K_dist t v+m*(t+1):=by
 intro d W
 have ht:=hT.ht;have hD:=hT.hDpos
 have hW : W.length=(t+1)*d - t - 1:=_v1 D t A
 have hts : t+1 ≤ (t+1)*d:=Nat.le_mul_of_pos_right (t+1) (Nat.mul_pos (by omega : 0 < t) (by omega : 0 < D))
 induction m generalizing v p_cur with
 | zero => exact ⟨[],by simp,by simp,by simp,by simp⟩
 | succ m ih =>
   obtain ⟨ex1,hex1,hall1⟩:=_j60 hT hvne hphase
   have hph1 : (rCount (v++[.s])+t*sCount (v++[.s])) % d=(t*(p_cur+1)) % d:=by
     rw [_z2,_z1,show rCount [.s]=0 by rfl,show sCount [.s]=1 by rfl,
         show rCount v+0+t*(sCount v+1)=(rCount v+t*sCount v)+t by ring,
         Nat.add_mod,hphase,← Nat.add_mod]
     congr 1
   obtain ⟨ex2,hex2,hall2,hlen2,hK2⟩:=ih (v:=v++[.s]) (by simp [hvne]) (p_cur:=p_cur+1) hph1
   have hlen_s : (T_out t W (v++[.s])).length=(T_out t W v).length+((t+1)*d - t):=by
     rw [_v7,List.length_append]
     simp only [T_out,List.map_cons,List.map_nil,_q6,List.flatten_cons,List.flatten_nil,
       List.append_nil,List.length_cons,hW];omega
   have hK_s : K_dist t (v++[.s])=K_dist t v+(t+1):=by
     rw [_k5];simp [K_dist,_k1]
   refine ⟨ex1++ex2,?_,?_,?_,?_⟩
   · rw [List.replicate_succ,show v++(Move.s :: List.replicate m Move.s)=(v++[.s])++List.replicate m .s by simp,
         hex2,hex1,List.append_assoc]
   · intro b hb;rcases List.mem_append.mp hb with h | h;exact hall1 b h;exact hall2 b h
   · rw [List.replicate_succ,show v++(Move.s :: List.replicate m Move.s)=(v++[.s])++List.replicate m .s by simp]
     have h1 : (m+1)*t=m*t+t:=by ring
     have h2 : (m+1)*((t+1)*d)=m*((t+1)*d)+(t+1)*d:=by ring
     omega
   · rw [List.replicate_succ,show v++(Move.s :: List.replicate m Move.s)=(v++[.s])++List.replicate m .s by simp,
         hK2,hK_s];ring
set_option maxHeartbeats 800000 in
theorem _j157 (L : _x6) (seed : List ℕ) (hseed : ∀ u ∈ seed,u < L.P) :
   let p:=dimOf L seed
   LHits L 0 seed →
   ∃ v,_j14 p.d p.t (buildW p.D p.t (_q1 L seed)) v:=by
 intro p hhits
 set W:=buildW p.D p.t (_q1 L seed)
 have hT:=_j74 L seed
 have ht:=p.t_ge10
 have hD:=p.D_ge32
 have hd : 2 ≤ p.d:=by unfold DimParams.d;nlinarith
 have hd0 : 0 < p.d:=by omega
 have hW : W.length=(p.t+1)*p.d - p.t - 1:=_v1 p.D p.t _
 obtain ⟨_,k0,Q0,hst0,hlbl0,hok0⟩:=_j207 L seed hseed
 rw [← hlbl0] at hhits
 obtain ⟨v1,i1,k1,j1,Q_rest,outP1,hst1,hok1,hhd1⟩ :=
   _j210 L seed hst0 hok0 hhits
 have hv1_hd : v1.head?=some .r:=by rw [hhd1];rfl
 have hi1_mod : i1 % p.D=qConst*L.target:=hst1.hQ_al.1.2
 have hi1_32 : i1 % 32=0:=by
   have:=_k7 p.D_dvd32 i1;rw [hi1_mod] at this
   have : (qConst*L.target) % 32=0:=by
     rw [show qConst*L.target=32*(4100*L.target) by unfold qConst;ring,Nat.mul_mod_right]
   omega
 have hk1_32 : k1 % 32=4:=by
   have h1:=congrArg (· % 32) hst1.hk_mod
   rw [_k7 p.D_dvd32,_k7 p.D_dvd32] at h1
   have hq32 : (qConst*j1) % 32=0:=by
     rw [show qConst*j1=32*(4100*j1) by unfold qConst;ring,Nat.mul_mod_right]
   omega
 set J0:=131052+4096*(p.t - 1)
 obtain ⟨corePref33,coreAfterSplice,o,z,happ_core,hw_p33,hw_o,hlen_o,hw_z,hlen_z⟩ :=
   _j101 L seed hst1.hvne hi1_mod hst1.hphase hk1_32
 set v_c:=v1++_j1 p.t headerCore
 have hvc_ne : v_c ≠ []:=by simp [v_c,hst1.hvne]
 have hph_c : (rCount v_c+p.t*sCount v_c) % p.d=(1+p.t*(i1+131052)) % p.d:=by
   simpa [v_c,_j151] using _j9 (cs:=headerCore) hst1.hphase
 set k_c:=k1+(J0+32)
 have hkc_32 : k_c % 32=(i1+131052+4) % 32:=by
   simp only [k_c,J0]
   have h1 : (4096*(p.t - 1)) % 32=0:=by
     rw [show 4096*(p.t - 1)=32*(128*(p.t - 1)) by ring,Nat.mul_mod_right]
   omega
 have hblanks_w : ∀ n (vx : List Move) (ix kx : ℕ),vx ≠ [] →
     (rCount vx+p.t*sCount vx) % p.d=(1+p.t*ix) % p.d → kx % 32=(ix+4) % 32 →
     ∃ cs_b out_b,
       _j4 p.d (T_out p.t W (vx++_j1 p.t (List.replicate n .Y)))=_j4 p.d (T_out p.t W vx)++out_b ∧
       WeakSeg p.t kx cs_b out_b ∧ cs_b.length=n:=by
   intro n;induction n with
   | zero => intro vx ix kx _ _ _;exact ⟨[],[],by simp [_j1],WeakSeg.nil _,rfl⟩
   | succ n ihn =>
     intro vx ix kx hvx hphx hkx
     obtain ⟨Qb,out1,_,happ1,hst_b,_,_,hlen1,_,_⟩ :=
       _j169 L seed hvx (i:=ix) (k:=kx) (inP:=false) hphx hkx (by simp)
     obtain ⟨cs2,out2,happ2,hw2,hlen2⟩ :=
       ihn (vx++[.s]) (ix+1) (kx+1) (by simp [hvx])
         (by simpa [_j1,_q3] using _j9 (cs:=[.Y]) hphx) (by omega)
     refine ⟨_j0 Qb++cs2,out1++out2,?_,hst_b.toWeak.append (by rw [hlen1];exact hw2),by simp [hlen1,hlen2];omega⟩
     rw [List.replicate_succ,_x4,_q3,← List.append_assoc,happ2,happ1,List.append_assoc]
 obtain ⟨cs_148,out_148,happ_148,hw_148,hlen_148⟩:=hblanks_w 148 v_c (i1+131052) k_c hvc_ne hph_c hkc_32
 set v_h:=v_c++_j1 p.t (List.replicate 148 .Y)
 have hvh_eq : v_h=v1++_j1 p.t headerSector:=by
   rw [_j72,_k9];simp [v_h,v_c,List.append_assoc]
 have hph_h : (rCount v_h+p.t*sCount v_h) % p.d=(1+p.t*(i1+qConst)) % p.d:=by
   rw [hvh_eq];simpa [headerSector,_k4] using _j9 (cs:=headerSector) hst1.hphase
 have hi_q : qConst ∣ (i1+qConst):=by
   have hdm:=Nat.div_add_mod i1 p.D;rw [hi1_mod] at hdm
   refine ⟨p.P*(i1 / p.D)+L.target+1,?_⟩
   have : p.D*(i1 / p.D)=qConst*(p.P*(i1 / p.D)):=by unfold DimParams.D;ring
   linarith
 set k_h:=k_c+148
 have hkh_32 : k_h % 32=(i1+qConst+4) % 32:=by unfold qConst;omega
 have hbody_w : ∀ m (vx : List Move) (ix kx : ℕ),vx ≠ [] → qConst ∣ ix →
     (rCount vx+p.t*sCount vx) % p.d=(1+p.t*ix) % p.d → kx % 32=(ix+4) % 32 →
     ∃ cs_b out_b,
       _j4 p.d (T_out p.t W (vx++_j1 p.t (_j6 m bodySector)))=_j4 p.d (T_out p.t W vx)++out_b ∧
       WeakSeg p.t kx cs_b out_b ∧ cs_b.length=m*(qConst+4096*(p.t - 1)+32):=by
   intro m;induction m with
   | zero => intro vx ix kx _ _ _ _;exact ⟨[],[],by simp [_j6,_j1],WeakSeg.nil _,by simp⟩
   | succ m ihm =>
     intro vx ix kx hvx hix hphx hkx
     obtain ⟨Q1,out1,_,happ1,hst_s,_,_,hlen1,_,_⟩ :=
       _j69 L seed hvx (i:=ix) (k:=kx) (j:=0) (r:=7) (inP:=false)
         (Or.inl rfl) hix (by omega) hphx hkx (by omega) (by simp)
     have hkx1 : (kx+(_j0 Q1).length) % 32=(ix+qConst+4) % 32:=by
       rw [hlen1]
       have h1 : (4096*(p.t - 1)) % 32=0:=by
         rw [show 4096*(p.t - 1)=32*(128*(p.t - 1)) by ring,Nat.mul_mod_right]
       have hq32 : qConst % 32=0:=by decide
       omega
     obtain ⟨cs2,out2,happ2,hw2,hlen2⟩ :=
       ihm (vx++_j1 p.t bodySector) (ix+qConst) (kx+(_j0 Q1).length)
         (by simp [hvx]) (dvd_add hix (dvd_refl qConst))
         (by simpa [bodySector,_k4] using _j9 (cs:=bodySector) hphx) hkx1
     refine ⟨_j0 Q1++cs2,out1++out2,?_,hst_s.toWeak.append hw2,?_⟩
     · change _j4 p.d (T_out p.t W (vx++_j1 p.t bodySector))=_j4 p.d (T_out p.t W vx)++out1 at happ1
       rw [show _j6 (m+1) bodySector=bodySector++_j6 m bodySector from rfl,
           _k9,← List.append_assoc,happ2,happ1,List.append_assoc]
     · rw [List.length_append,hlen1,hlen2];ring
 obtain ⟨cs_b,out_b,happ_b,hw_b,hlen_b⟩ :=
   hbody_w 4099 v_h (i1+qConst) k_h (by simp [v_h,v_c,hst1.hvne]) hi_q hph_h hkh_32
 set v_p:=v1++_j1 p.t pulseCmds
 have hvp_eq : v_p=v_h++_j1 p.t (_j6 4099 bodySector):=by
   simp only [v_p,pulseCmds,_k9,hvh_eq,List.append_assoc]
 have hph_p : (rCount v_p+p.t*sCount v_p) % p.d=(1+p.t*(i1+NConst)) % p.d:=by
   simpa [v_p,_v5] using _j9 (cs:=pulseCmds) hst1.hphase
 set k_p:=k_h+cs_b.length
 have hkp_mod : k_p % p.D=(i1+NConst+4+qConst*(j1+1)) % p.D:=by
   have hkp_val : k_p=k1+(NConst+4100*4096*(p.t - 1)+qConst):=by
     simp only [k_p,k_h,k_c,J0,hlen_b];unfold NConst qConst;omega
   obtain ⟨mD,hmD⟩:=p.D_dvd_t_sub1
   rw [hkp_val,hmD,show k1+(NConst+4100*4096*(p.D*mD)+qConst) =
       (k1+(NConst+qConst))+(4100*4096*mD)*p.D by ring,
       Nat.add_mul_mod_self_right,Nat.add_mod k1,hst1.hk_mod,← Nat.add_mod]
   apply congrArg (· % p.D);ring
 obtain ⟨cs_q,out_q,j_q,happ_q,hw_q,hkq_mod⟩ :=
   _j242 L seed (v:=v_p) (by simp [v_p,hst1.hvne])
     (i:=i1+NConst) (k:=k_p) (j:=j1+1)
     (by simpa [_k3,_v5] using hst1.hQ_al.2) hph_p hkp_mod
 set v_q:=v1++_j1 p.t (_j0 (.pulse L.target :: Q_rest))
 have hvq_eq : v_q=v_p++_j1 p.t (_j0 Q_rest):=by
   simp [v_q,v_p,_q0,_k3,_k9,List.append_assoc]
 have hok_vq : _x0 p.d p.t W v_q :=
   _x9 hd hok1 (by rw [List.append_nil]) hst1.hseg.toWeak
 have hK1_le : K_dist p.t v1 ≤ (_j4 p.d (T_out p.t W v1)).length:=by
   by_contra hgt
   have hnil : (_j4 p.d (T_out p.t W v1)).drop (K_dist p.t v1)=[]:=List.drop_eq_nil_of_le (by omega)
   have hlen_seg:=hst1.hseg.toWeak.length_eq
   rw [hnil] at hlen_seg
   have hpos : 0 < _q8 p.t (_j0 (.pulse L.target :: Q_rest)):=by
     rw [_q0,_k3,_j234]
     have hne : pulseCmds ≠ []:=by intro h;have:=congrArg List.length h;rw [_v5] at this;simp [NConst,qConst] at this
     cases hp : pulseCmds with
     | nil => exact absurd hp hne
     | cons c0 _ => simp only [_q8,List.map_cons,List.sum_cons];cases c0 <;> simp [_j52] <;> omega
   rw [List.length_nil] at hlen_seg
   exact absurd hlen_seg (Nat.ne_of_lt hpos)
 have hvq_sites : _j4 p.d (T_out p.t W v_q) =
     _j4 p.d (T_out p.t W v1)++corePref33++List.replicate (p.t - 1) true ++
     coreAfterSplice++out_148++out_b++out_q:=by
   rw [hvq_eq,happ_q,hvp_eq,happ_b,happ_148,happ_core]
 have hvq_drop : (_j4 p.d (T_out p.t W v_q)).drop (K_dist p.t v_q) =
     corePref33++(List.replicate (p.t - 1) true++coreAfterSplice++(out_148++out_b++out_q)):=by
   have hlen_old : ((_j4 p.d (T_out p.t W v1)).drop (K_dist p.t v1)).length =
       _q8 p.t (_j0 (.pulse L.target :: Q_rest)):=hst1.hseg.toWeak.length_eq
   rw [hvq_sites,show K_dist p.t v_q=K_dist p.t v1+((_j4 p.d (T_out p.t W v1)).drop (K_dist p.t v1)).length by
     simp [v_q,_k5,_j30,hlen_old]]
   rw [← List.drop_drop,show _j4 p.d (T_out p.t W v1)++corePref33++List.replicate (p.t - 1) true ++
       coreAfterSplice++out_148++out_b++out_q =
       _j4 p.d (T_out p.t W v1)++(corePref33++(List.replicate (p.t - 1) true++coreAfterSplice++(out_148++out_b++out_q))) by
         simp [List.append_assoc]]
   rw [_j23 hK1_le,List.drop_append,Nat.sub_self,List.drop_zero,List.drop_length,List.nil_append]
 have hph_vq : (rCount v_q+p.t*sCount v_q) % p.d=(1+p.t*k1) % p.d:=by
   rw [show k1=i1+(_j0 (.pulse L.target :: Q_rest)).length from hst1.hk_eq]
   exact _j9 hst1.hphase
 set k_q:=k_p+cs_q.length
 have hkq_32 : k_q % 32=(k1+4) % 32:=by
   have h1:=congrArg (· % 32) hkq_mod
   rw [_k7 p.D_dvd32,_k7 p.D_dvd32] at h1
   have hq32 : (qConst*j_q) % 32=0:=by
     rw [show qConst*j_q=32*(4100*j_q) by unfold qConst;ring,Nat.mul_mod_right]
   have hki : i1+NConst+(_j0 Q_rest).length=k1:=by
     have:=hst1.hk_eq;rw [_q0,_k3,List.length_append,_v5] at this;omega
   omega
 obtain ⟨cs_33,out_33,happ_33,hw_33,_⟩ :=
   hblanks_w 33 v_q k1 k_q (by simp [v_q,hst1.hvne]) hph_vq hkq_32
 set y:=v_q++_j1 p.t (List.replicate 33 .Y)
 have hy_ne : y ≠ []:=by simp [y,v_q,hst1.hvne]
 have hok_y : _x0 p.d p.t W y:=_x9 hd hok_vq hvq_drop hw_p33
 have hph_y : (rCount y+p.t*sCount y) % p.d=(1+p.t*(k1+33)) % p.d:=by
   simpa [y] using _j9 (cs:=List.replicate 33 .Y) hph_vq
 set remCmds:=cs_148++cs_b++cs_q++cs_33
 set remBits:=out_148++out_b++out_q++out_33
 have hw_rem : WeakSeg p.t (k1+J0+32) remCmds remBits:=by
   have h1:=hw_148.append (by simpa [k_h,k_c,hlen_148] using hw_b)
   have h2:=h1.append (by simpa [k_p,k_h,k_c,hlen_148,List.length_append,Nat.add_assoc] using hw_q)
   have h3:=h2.append (by
     have heq : k_c+(cs_148++cs_b++cs_q).length=k_q:=by
       simp only [k_q,k_p,k_h,hlen_148,List.length_append];omega
     exact heq.symm ▸ hw_33)
   simpa [remCmds,remBits,k_c,Nat.add_assoc] using h3
 have hy_drop : (_j4 p.d (T_out p.t W y)).drop (K_dist p.t y) =
     List.replicate (p.t - 1) true++coreAfterSplice++remBits:=by
   have hKq_le : K_dist p.t v_q ≤ (_j4 p.d (T_out p.t W v_q)).length:=by
     rw [hvq_sites,show K_dist p.t v_q=(_j4 p.d (T_out p.t W v1)).length by
       have hlen_old:=hst1.hseg.toWeak.length_eq
       rw [show v_q=v1++_j1 p.t (_j0 (.pulse L.target :: Q_rest)) from rfl,
           _k5,_j30,← hlen_old,List.length_drop]
       exact Nat.add_sub_cancel' hK1_le]
     simp
   rw [show y=v_q++_j1 p.t (List.replicate 33 .Y) from rfl,happ_33,
       _k5,_j30,← hw_p33.length_eq,← List.drop_drop,
       _j23 hKq_le,hvq_drop,List.append_assoc,
       List.drop_append,Nat.sub_self,List.drop_zero,List.drop_length,List.nil_append]
   simp [remBits,List.append_assoc]
 have he_p : _j34 ((k1+33) % 32)=true:=by
   have : (k1+33) % 32=5:=by omega
   rw [this];decide
 obtain ⟨ex_sp,happ_sp,hall_sp,hph_sp⟩:=_j104 hT hy_ne he_p hph_y
 set v_sp:=y++List.replicate (p.t - 1) .r
 have hok_sp : _x0 p.d p.t W v_sp:=by
   intro q1 q2 hq hqne
   by_cases hshort : q1.length ≤ y.length
   · have htake : y=q1++y.drop q1.length:=by
       have h1:=congrArg (List.take q1.length) hq
       rw [List.take_left,List.take_append_of_le_length hshort] at h1
       rw [← h1,List.length_take_of_le hshort,List.take_append_drop]
     have hland:=hok_y q1 (y.drop q1.length) htake hqne
     have hlt : 1+(K_dist p.t q1 - 1)*p.d < (T_out p.t W y).length:=by
       by_contra hge;rw [List.getElem?_eq_none (by omega)] at hland;simp at hland
     rw [_v7,List.getElem?_append_left hlt];exact hland
   · have htake : q1.take y.length=y:=by
       have h1:=congrArg (List.take y.length) hq
       rw [List.take_left,List.take_append_of_le_length (by omega)] at h1;exact h1.symm
     set q1':=q1.drop y.length
     have hq1_eq : q1=y++q1':=by rw [← htake,List.take_append_drop]
     have hq1'_ne : q1' ≠ []:=by intro h;have:=congrArg List.length hq1_eq;simp [h] at this;omega
     have hq1'_rep : q1'=List.replicate q1'.length .r:=by
       have h1 : List.replicate (p.t - 1) .r=q1'++q2:=by
         rw [hq1_eq,List.append_assoc] at hq;exact List.append_cancel_left hq
       have hle : q1'.length ≤ p.t - 1:=by have:=congrArg List.length h1;simp at this;omega
       have h2:=congrArg (List.take q1'.length) h1
       rw [List.take_left,List.take_replicate,Nat.min_eq_left hle] at h2;exact h2.symm
     have hKq1' : 1 ≤ K_dist p.t q1' ∧ K_dist p.t q1' ≤ p.t - 1:=by
       rw [hq1'_rep,_v6]
       have hpos : 0 < q1'.length:=List.length_pos_of_ne_nil hq1'_ne
       have h1 : List.replicate (p.t - 1) .r=q1'++q2:=by
         rw [hq1_eq,List.append_assoc] at hq;exact List.append_cancel_left hq
       have hle : q1'.length ≤ p.t - 1:=by have:=congrArg List.length h1;simp at this;omega
       omega
     have hs_get : (_j4 p.d (T_out p.t W y))[K_dist p.t q1 - 1]?=some true:=by
       rw [show K_dist p.t q1 - 1=K_dist p.t y+(K_dist p.t q1' - 1) by rw [hq1_eq,_k5];omega,
           ← List.getElem?_drop,hy_drop,List.append_assoc,
           List.getElem?_append_left (by simp;omega),List.getElem?_replicate]
       simp [show K_dist p.t q1' - 1 < p.t - 1 by omega]
     rw [_z4? hd0] at hs_get
     have hlt : 1+(K_dist p.t q1 - 1)*p.d < (T_out p.t W y).length:=by
       by_contra hge;rw [List.getElem?_eq_none (by omega)] at hs_get;simp at hs_get
     rw [_v7,List.getElem?_append_left hlt];exact hs_get
 have hKy_le : K_dist p.t y ≤ (_j4 p.d (T_out p.t W y)).length:=by
   by_contra hgt
   have hnil : (_j4 p.d (T_out p.t W y)).drop (K_dist p.t y)=[]:=List.drop_eq_nil_of_le (by omega)
   rw [hnil] at hy_drop;have:=congrArg List.length hy_drop;simp at this;omega
 have hvsp_drop : (_j4 p.d (T_out p.t W v_sp)).drop (K_dist p.t v_sp) =
     coreAfterSplice++(remBits++ex_sp):=by
   change _j4 p.d (T_out p.t W (y++List.replicate (p.t - 1) .r))=_j4 p.d (T_out p.t W y)++ex_sp at happ_sp
   rw [show v_sp=y++List.replicate (p.t - 1) .r from rfl,happ_sp,_k5,_v6,
       ← List.drop_drop,_j23 hKy_le,hy_drop,
       show List.replicate (p.t - 1) true++coreAfterSplice++remBits++ex_sp =
         List.replicate (p.t - 1) true++(coreAfterSplice++(remBits++ex_sp)) by simp [List.append_assoc],
       List.drop_append,List.length_replicate,Nat.sub_self,List.drop_zero,
       show List.drop (p.t - 1) (List.replicate (p.t - 1) true)=[] by simp,List.nil_append]
 obtain ⟨ex_z,happ_z,hall_z,hph_z⟩ :=
   hw_z.shifted_print hT (v:=v_sp) (by simp [v_sp,hy_ne]) (p_cur:=k1+34)
     (by simpa [show k1+33+1=k1+34 by omega] using hph_sp) (by omega)
 set v_z:=v_sp++_j1 p.t z
 have hok_z : _x0 p.d p.t W v_z:=_x9 hd hok_sp hvsp_drop hw_z
 have hKsp_le : K_dist p.t v_sp ≤ (_j4 p.d (T_out p.t W v_sp)).length:=by
   change _j4 p.d (T_out p.t W (y++List.replicate (p.t - 1) .r))=_j4 p.d (T_out p.t W y)++ex_sp at happ_sp
   rw [show v_sp=y++List.replicate (p.t - 1) .r from rfl,happ_sp,_k5,_v6,List.length_append]
   have hld:=congrArg List.length hy_drop
   simp only [List.length_drop,List.length_append,List.length_replicate] at hld
   omega
 have hvz_drop : (_j4 p.d (T_out p.t W v_z)).drop (K_dist p.t v_z) =
     remBits++(ex_sp++ex_z):=by
   change _j4 p.d (T_out p.t W (v_sp++_j1 p.t z))=_j4 p.d (T_out p.t W v_sp)++ex_z at happ_z
   rw [show v_z=v_sp++_j1 p.t z from rfl,happ_z,_k5,_j30,
       ← hw_z.length_eq,← List.drop_drop,_j23 hKsp_le,hvsp_drop,
       show coreAfterSplice++(remBits++ex_sp)++ex_z =
         coreAfterSplice++(remBits++(ex_sp++ex_z)) by simp [List.append_assoc],
       List.drop_append,Nat.sub_self,List.drop_zero,List.drop_length,List.nil_append]
 obtain ⟨ex_r,happ_r,hall_r,hph_r⟩ :=
   hw_rem.shifted_print hT (v:=v_z) (by simp [v_z,v_sp,hy_ne]) (p_cur:=k1+34+z.length)
     hph_z (by rw [hlen_z];omega)
 set v_mid:=v_z++_j1 p.t remCmds
 have hok_mid : _x0 p.d p.t W v_mid:=_x9 hd hok_z hvz_drop hw_rem
 have hKmid_eq : K_dist p.t v_mid=(_j4 p.d (T_out p.t W y)).length:=by
   have h1:=congrArg List.length hy_drop
   rw [List.length_drop,List.length_append,List.length_append,List.length_replicate,
       hw_z.length_eq,hw_rem.length_eq] at h1
   calc K_dist p.t v_mid
       = K_dist p.t y+((p.t - 1)+_q8 p.t z+_q8 p.t remCmds):=by
         rw [show v_mid=v_z++_j1 p.t remCmds from rfl,
             show v_z=v_sp++_j1 p.t z from rfl,
             show v_sp=y++List.replicate (p.t - 1) .r from rfl,
             _k5,_k5,_k5,_v6,_j30,_j30]
         simp only [Nat.add_assoc]
     _=K_dist p.t y+((_j4 p.d (T_out p.t W y)).length - K_dist p.t y):=by
         congr 1;rw [h1]
     _=(_j4 p.d (T_out p.t W y)).length:=Nat.add_sub_cancel' hKy_le
 have hmid_sites : _j4 p.d (T_out p.t W v_mid) =
     _j4 p.d (T_out p.t W y)++(ex_sp++ex_z++ex_r):=by
   change _j4 p.d (T_out p.t W (v_z++_j1 p.t remCmds))=_j4 p.d (T_out p.t W v_z)++ex_r at happ_r
   change _j4 p.d (T_out p.t W (v_sp++_j1 p.t z))=_j4 p.d (T_out p.t W v_sp)++ex_z at happ_z
   change _j4 p.d (T_out p.t W (y++List.replicate (p.t - 1) .r))=_j4 p.d (T_out p.t W y)++ex_sp at happ_sp
   rw [show v_mid=v_z++_j1 p.t remCmds from rfl,happ_r,
       show v_z=v_sp++_j1 p.t z from rfl,happ_z,
       show v_sp=y++List.replicate (p.t - 1) .r from rfl,happ_sp]
   simp only [List.append_assoc]
 have hlead_pos : p.d*K_dist p.t v_mid < (T_out p.t W v_mid).length:=by
   have hTy_le : p.d*K_dist p.t v_mid ≤ (T_out p.t W y).length+p.d:=by
     rw [hKmid_eq,_j18]
     unfold _j65
     have hdne : p.d ≠ 0:=by omega
     simp only [hdne,false_or]
     split_ifs with hL
     · simp
     · have h1:=Nat.div_mul_le_self ((T_out p.t W y).length - 2) p.d
       have h2 : p.d*(((T_out p.t W y).length - 2) / p.d+1) =
           ((T_out p.t W y).length - 2) / p.d*p.d+p.d:=by ring
       omega
   have hTmid_ge : (T_out p.t W y).length+p.d < (T_out p.t W v_mid).length:=by
     have h1 : v_mid=y++(List.replicate (p.t - 1) .r++(_j1 p.t z++_j1 p.t remCmds)):=by
       simp [v_mid,v_z,v_sp,List.append_assoc]
     rw [h1,_v7,List.length_append]
     have hrep_pos : p.d < (T_out p.t W (List.replicate (p.t - 1) .r)).length:=by
       have h2 : List.replicate (p.t - 1) Move.r=[.r]++List.replicate (p.t - 2) Move.r:=by
         rw [show p.t - 1=1+(p.t - 2) by omega,List.replicate_add];rfl
       rw [h2,_v7,List.length_append]
       have hTr : (T_out p.t W [.r]).length=(p.t+1)*p.d - 1:=by
         simp only [T_out,List.map_cons,List.map_nil,_q6,List.flatten_cons,List.flatten_nil,
           List.append_nil,List.length_cons,List.length_append,List.length_replicate,hW]
         have : p.t+1 ≤ (p.t+1)*p.d:=Nat.le_mul_of_pos_right _ (by omega)
         omega
       rw [hTr]
       have hdist : (p.t+1)*p.d=p.d+p.t*p.d:=by ring
       have h4 : 4 ≤ p.t*p.d:=Nat.mul_le_mul (by omega : 2 ≤ p.t) hd
       exact Nat.lt_of_lt_of_le (by omega : p.d < (p.t+1)*p.d - 1) (Nat.le_add_right _ _)
     rw [_v7,List.length_append]
     have hsub : (T_out p.t W (List.replicate (p.t - 1) .r)).length ≤
         (T_out p.t W (List.replicate (p.t - 1) .r++(_j1 p.t z++_j1 p.t remCmds))).length:=by
       rw [_v7,List.length_append];exact Nat.le_add_right _ _
     have hy_len : (T_out p.t W y).length=(T_out p.t W v1).length +
         (T_out p.t W (_j1 p.t (_j0 (.pulse L.target :: Q_rest)))).length +
         (T_out p.t W (_j1 p.t (List.replicate 33 .Y))).length:=by
       simp only [y,v_q,_v7,List.length_append]
     rw [← hy_len]
     have hrhs : (T_out p.t W (y++(List.replicate (p.t - 1) .r++(_j1 p.t z++_j1 p.t remCmds)))).length =
         (T_out p.t W y).length+(T_out p.t W (List.replicate (p.t - 1) .r++(_j1 p.t z++_j1 p.t remCmds))).length:=by
       rw [_v7,List.length_append]
     exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hrep_pos _) (hrhs ▸ Nat.add_le_add_left hsub _)
   omega
 set lam:=(T_out p.t W v_mid).length - p.d*K_dist p.t v_mid
 have hlam_dvd : p.t ∣ lam:=by
   have ht_dvd_d : p.t ∣ p.d:=⟨p.D,rfl⟩
   have hrc_dvd : p.t ∣ rCount v_mid:=by
     have h1:=congrArg (· % p.t) hph_r
     change (rCount v_mid+p.t*sCount v_mid) % (p.t*p.D) % p.t =
       (p.t*(k1+34+z.length+remCmds.length)) % (p.t*p.D) % p.t at h1
     rw [Nat.mod_mod_of_dvd _ (dvd_mul_right p.t p.D),Nat.mod_mod_of_dvd _ (dvd_mul_right p.t p.D),
         Nat.mul_mod_right,Nat.add_mul_mod_self_left] at h1
     exact Nat.dvd_of_mod_eq_zero h1
   have hlen_eq:=_j183 hW hd (by omega) v_mid
   have hT_dvd : p.t ∣ (T_out p.t W v_mid).length:=by
     have hsum_dvd : p.t ∣ ((T_out p.t W v_mid).length+(rCount v_mid+p.t*sCount v_mid)):=by
       rw [show (T_out p.t W v_mid).length+(rCount v_mid+p.t*sCount v_mid) =
           p.t*((p.t+1)*p.D*v_mid.length) by
         rw [← Nat.add_assoc,hlen_eq,show p.d=p.t*p.D from rfl];ring]
       exact dvd_mul_right p.t _
     have hr_s_dvd : p.t ∣ (rCount v_mid+p.t*sCount v_mid):=dvd_add hrc_dvd (dvd_mul_right p.t _)
     exact (Nat.dvd_add_left hr_s_dvd).mp hsum_dvd
   exact Nat.dvd_sub hT_dvd (dvd_mul_of_dvd_left ht_dvd_d _)
 set m:=lam / p.t
 have hmt : m*p.t=lam:=Nat.div_mul_cancel hlam_dvd
 obtain ⟨ex_dr,happ_dr,hall_dr,hlen_dr,hK_dr⟩ :=
   _j244 hT (v:=v_mid) (by simp [v_mid,v_z,v_sp,hy_ne]) (p_cur:=k1+34+z.length+remCmds.length) m hph_r
 set v_final:=v_mid++List.replicate m .s
 refine ⟨v_final,?_,?_,?_⟩
 ·
   have h1 : v_final.head?=v1.head?:=by
     simp only [v_final,v_mid,v_z,v_sp,y,v_q]
     repeat rw [List.head?_append_of_ne_nil _ (by simp [hst1.hvne])]
   rw [h1,hv1_hd]
 ·
   rw [hK_dr]
   have h1 : p.d*(K_dist p.t v_mid+m*(p.t+1))=p.d*K_dist p.t v_mid+m*((p.t+1)*p.d):=by ring
   rw [h1]
   have hle : p.d*K_dist p.t v_mid ≤ (T_out p.t W v_mid).length:=le_of_lt hlead_pos
   have hstep : (T_out p.t W v_final).length+lam=(T_out p.t W v_mid).length+m*((p.t+1)*p.d):=by
     have:=hlen_dr;rwa [hmt] at this
   have hTm : (T_out p.t W v_mid).length=p.d*K_dist p.t v_mid+lam:=(Nat.add_sub_cancel' hle).symm
   rw [hTm] at hstep;linarith
 ·
   intro q1 q2 hq hqne
   by_cases hshort : q1.length ≤ v_mid.length
   · have htake : v_mid=q1++v_mid.drop q1.length:=by
       have h1:=congrArg (List.take q1.length) hq
       rw [List.take_left,List.take_append_of_le_length hshort] at h1
       rw [← h1,List.length_take_of_le hshort,List.take_append_drop]
     have hland:=hok_mid q1 (v_mid.drop q1.length) htake hqne
     have hlt : 1+(K_dist p.t q1 - 1)*p.d < (T_out p.t W v_mid).length:=by
       by_contra hge;rw [List.getElem?_eq_none (by omega)] at hland;simp at hland
     rw [show v_final=v_mid++List.replicate m .s from rfl,_v7,List.getElem?_append_left hlt]
     exact hland
   ·
     have htake : q1.take v_mid.length=v_mid:=by
       have h1:=congrArg (List.take v_mid.length) hq
       rw [List.take_left,List.take_append_of_le_length (by omega)] at h1;exact h1.symm
     set q1':=q1.drop v_mid.length
     have hq1_eq : q1=v_mid++q1':=by rw [← htake,List.take_append_drop]
     have hq1'_ne : q1' ≠ []:=by intro h;have:=congrArg List.length hq1_eq;simp [h] at this;omega
     have hKq1'_pos : 1 ≤ K_dist p.t q1':=by
       cases hq1' : q1' with
       | nil => exact absurd hq1' hq1'_ne
       | cons mv _ => simp only [K_dist];cases mv <;> simp [_k1] <;> omega
     have hK_ge : K_dist p.t v_mid ≤ K_dist p.t q1 - 1:=by
       have hq1k : K_dist p.t q1=K_dist p.t v_mid+K_dist p.t q1':=by
         rw [hq1_eq,_k5]
       have hlt : K_dist p.t v_mid < K_dist p.t q1:=by
         rw [hq1k];exact Nat.lt_add_of_pos_right hKq1'_pos
       exact Nat.le_sub_one_of_lt hlt
     have hK_lt : K_dist p.t q1 - 1 < K_dist p.t v_final:=by
       have : K_dist p.t v_final=K_dist p.t q1+K_dist p.t q2:=by rw [hq,_k5]
       have : 1 ≤ K_dist p.t q1:=by rw [hq1_eq,_k5];omega
       omega
     have hlen_vf : (T_out p.t W v_final).length=p.d*K_dist p.t v_final:=by
       rw [hK_dr]
       have h1 : p.d*(K_dist p.t v_mid+m*(p.t+1))=p.d*K_dist p.t v_mid+m*((p.t+1)*p.d):=by ring
       rw [h1]
       have hle : p.d*K_dist p.t v_mid ≤ (T_out p.t W v_mid).length:=le_of_lt hlead_pos
       have hstep : (T_out p.t W v_final).length+lam=(T_out p.t W v_mid).length+m*((p.t+1)*p.d):=by
         have:=hlen_dr;rwa [hmt] at this
       have hTm : (T_out p.t W v_mid).length=p.d*K_dist p.t v_mid+lam:=(Nat.add_sub_cancel' hle).symm
       rw [hTm] at hstep;linarith
     have hlen_sites_vf : (_j4 p.d (T_out p.t W v_final)).length=K_dist p.t v_final:=by
       rw [_j18,hlen_vf]
       unfold _j65
       have hdne : p.d ≠ 0:=by omega
       have hKpos : 1 ≤ K_dist p.t v_final:=by omega
       have h2 : ¬ p.d*K_dist p.t v_final ≤ 1:=by
         have : 2 ≤ p.d*K_dist p.t v_final:=Nat.le_trans hd (Nat.le_mul_of_pos_right p.d hKpos)
         omega
       simp only [hdne,h2,or_self,↓reduceIte]
       have hsub : p.d*K_dist p.t v_final - 2=p.d*(K_dist p.t v_final - 1)+(p.d - 2):=by
         have : p.d*(K_dist p.t v_final - 1)+p.d=p.d*K_dist p.t v_final:=by
           calc p.d*(K_dist p.t v_final - 1)+p.d=p.d*(K_dist p.t v_final - 1+1):=by ring
             _=p.d*K_dist p.t v_final:=by rw [Nat.sub_add_cancel hKpos]
         omega
       rw [hsub,Nat.mul_add_div hd0,Nat.div_eq_of_lt (by omega),add_zero,Nat.sub_add_cancel hKpos]
     have hvf_sites : _j4 p.d (T_out p.t W v_final) =
         _j4 p.d (T_out p.t W y)++(ex_sp++ex_z++ex_r++ex_dr):=by
       change _j4 p.d (T_out p.t W (v_mid++List.replicate m .s))=_j4 p.d (T_out p.t W v_mid)++ex_dr at happ_dr
       rw [show v_final=v_mid++List.replicate m .s from rfl,happ_dr,hmid_sites,List.append_assoc]
     rw [← _z4? hd0]
     have hidx_lt : K_dist p.t q1 - 1 < (_j4 p.d (T_out p.t W v_final)).length:=by omega
     rw [List.getElem?_eq_getElem hidx_lt]
     congr 1
     have hmem : (_j4 p.d (T_out p.t W v_final))[K_dist p.t q1 - 1]'hidx_lt ∈
         (ex_sp++ex_z++ex_r++ex_dr):=by
       have hget : (_j4 p.d (T_out p.t W v_final))[K_dist p.t q1 - 1]? =
           (ex_sp++ex_z++ex_r++ex_dr)[K_dist p.t q1 - 1 - K_dist p.t v_mid]?:=by
         rw [hvf_sites,List.getElem?_append_right (by omega),← hKmid_eq]
       rw [List.getElem?_eq_getElem hidx_lt] at hget
       have hlt_ex : K_dist p.t q1 - 1 - K_dist p.t v_mid < (ex_sp++ex_z++ex_r++ex_dr).length:=by
         by_contra hge;rw [List.getElem?_eq_none (by omega)] at hget;simp at hget
       rw [List.getElem?_eq_getElem hlt_ex,Option.some.injEq] at hget
       rw [hget]
       exact List.getElem_mem hlt_ex
     simp only [List.mem_append] at hmem
     rcases hmem with ((h | h) | h) | h
     · exact hall_sp _ h
     · exact hall_z _ h
     · exact hall_r _ h
     · exact hall_dr _ h
theorem _j204 (L : _x6) (seed : List ℕ) (hseed : ∀ u ∈ seed,u < L.P) :
   let p:=dimOf L seed
   LHits L 0 seed ↔ ∃ v,_j14 p.d p.t (buildW p.D p.t (_q1 L seed)) v :=
 ⟨_j157 L seed hseed,_j154 L seed hseed⟩
theorem primrec_list_replicate {α : Type} [Primcodable α] :
   Primrec₂ (@List.replicate α):=by
 have heq : ∀ (n : ℕ) (a : α),List.replicate n a=(List.range n).map (fun _ => a):=by
   intro n a
   induction n with
   | zero => rfl
   | succ n ih =>
     rw [List.range_succ,List.map_append,List.map_singleton,← ih,List.replicate_succ']
 have hfn : (fun p : ℕ × α => List.replicate p.1 p.2) =
     fun p : ℕ × α => (List.range p.1).map (fun _ => p.2):=by
   funext ⟨n,a⟩;exact heq n a
 change Primrec fun p : ℕ × α => List.replicate p.1 p.2
 rw [hfn]
 exact Primrec.list_map (Primrec.list_range.comp Primrec.fst) (Primrec.snd.comp Primrec.fst)
theorem primrec_nat_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ):=by
 have hfn : (fun p : ℕ × ℕ => p.1 ^ p.2) =
     fun p : ℕ × ℕ => Nat.rec (motive:=fun _ => ℕ) 1 (fun _ ih => ih*p.1) p.2:=by
   funext ⟨a,b⟩
   induction b with
   | zero => rfl
   | succ b ih => simp [pow_succ,ih]
 change Primrec fun p : ℕ × ℕ => p.1 ^ p.2
 rw [hfn]
 exact Primrec.nat_rec' Primrec.snd (Primrec.const 1)
   (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.fst)).to₂
theorem primrec_max : Primrec₂ (max : ℕ → ℕ → ℕ):=by
 have hfn : (fun p : ℕ × ℕ => max p.1 p.2)=fun p => if p.1 ≤ p.2 then p.2 else p.1:=by
   funext ⟨a,b⟩;exact max_def a b
 change Primrec fun p : ℕ × ℕ => max p.1 p.2
 rw [hfn]
 exact Primrec.ite Primrec.nat_le Primrec.snd Primrec.fst
theorem primrec_min : Primrec₂ (min : ℕ → ℕ → ℕ):=by
 have hfn : (fun p : ℕ × ℕ => min p.1 p.2)=fun p => if p.1 ≤ p.2 then p.1 else p.2:=by
   funext ⟨a,b⟩;exact min_def a b
 change Primrec fun p : ℕ × ℕ => min p.1 p.2
 rw [hfn]
 exact Primrec.ite Primrec.nat_le Primrec.fst Primrec.snd
theorem _j68 {α : Type} [Primcodable α] {p : α → Prop} [DecidablePred p]
   (hp : PrimrecPred p) : Primrec fun a => decide (p a):=by
 have hfn : (fun a => decide (p a))=fun a => if p a then true else false:=by
   funext a;by_cases h : p a <;> simp [h]
 rw [hfn]
 exact Primrec.ite hp (Primrec.const true) (Primrec.const false)
theorem primrec_repList {α : Type} [Primcodable α] :
   Primrec₂ (fun (n : ℕ) (w : List α) => (List.replicate n w).flatten) :=
 Primrec.list_flatten.comp primrec_list_replicate
def _j174 (r : ℕ) : List Bool :=
 (List.range qConst).map fun idx =>
   decide (r ≤ idx ∧ idx < 131041+r ∧ (idx - r) % 32=0)
def _j128 : List Bool :=
 _j174 11++(List.replicate 4099 (_j174 7)).flatten
def _j230 : List Bool :=
 [false,false,true]++List.replicate 15 false++[true] ++
   (List.replicate 382 (List.replicate 31 false++[true])).flatten
def _j110 (D pos : ℕ) (ps : List ℕ) : List Bool :=
 (ps.foldl (fun (st : ℕ × List Bool) (u : ℕ) =>
   let wait:=64+(qConst*u+D - (st.1+64) % D) % D
   (st.1+wait+NConst,st.2++List.replicate wait false++_j128)) (pos,[])).2
theorem _j193 (D : ℕ) : Primrec₂ (_j110 D):=by
 unfold _j110
 let step : (ℕ × List ℕ) → (ℕ × List Bool) × ℕ → ℕ × List Bool :=
   fun _ sb =>
     let wait:=64+(qConst*sb.2+D - (sb.1.1+64) % D) % D
     (sb.1.1+wait+NConst,sb.1.2++List.replicate wait false++_j128)
 have hpos : Primrec fun z : (ℕ × List ℕ) × (ℕ × List Bool) × ℕ => z.2.1.1 :=
   Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
 have hacc : Primrec fun z : (ℕ × List ℕ) × (ℕ × List Bool) × ℕ => z.2.1.2 :=
   Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
 have hu : Primrec fun z : (ℕ × List ℕ) × (ℕ × List Bool) × ℕ => z.2.2 :=
   Primrec.snd.comp Primrec.snd
 have hwait : Primrec fun z : (ℕ × List ℕ) × (ℕ × List Bool) × ℕ =>
     64+(qConst*z.2.2+D - (z.2.1.1+64) % D) % D :=
   Primrec.nat_add.comp (Primrec.const 64)
     (Primrec.nat_mod.comp
       (Primrec.nat_sub.comp
         (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const qConst) hu) (Primrec.const D))
         (Primrec.nat_mod.comp (Primrec.nat_add.comp hpos (Primrec.const 64)) (Primrec.const D)))
       (Primrec.const D))
 have hstep : Primrec₂ step :=
   ((Primrec.nat_add.comp (Primrec.nat_add.comp hpos hwait) (Primrec.const NConst)).pair
     (Primrec.list_append.comp
       (Primrec.list_append.comp hacc (primrec_list_replicate.comp hwait (Primrec.const false)))
       (Primrec.const _j128))).to₂
 exact Primrec.snd.comp (Primrec.list_foldl (h:=step) Primrec.snd (Primrec.fst.pair (Primrec.const [])) hstep)
def _j111 (pos k : ℕ) : List Bool :=
 (Nat.rec (motive:=fun _ => ℕ × List Bool) (pos,([] : List Bool)) (fun _ (st : ℕ × List Bool) =>
   let r:=(3+32 - st.1 % 32) % 32
   let wait:=if r=0 then 32 else r
   (st.1+wait+1,st.2++List.replicate wait false++[true])) k).2
theorem primrec_emitDummiesB : Primrec₂ _j111:=by
 unfold _j111
 let step : (ℕ × ℕ) → ℕ × (ℕ × List Bool) → ℕ × List Bool :=
   fun _ nst =>
     let r:=(3+32 - nst.2.1 % 32) % 32
     let wait:=if r=0 then 32 else r
     (nst.2.1+wait+1,nst.2.2++List.replicate wait false++[true])
 have hpos : Primrec fun z : (ℕ × ℕ) × ℕ × (ℕ × List Bool) => z.2.2.1 :=
   Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
 have hacc : Primrec fun z : (ℕ × ℕ) × ℕ × (ℕ × List Bool) => z.2.2.2 :=
   Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
 have hr : Primrec fun z : (ℕ × ℕ) × ℕ × (ℕ × List Bool) =>
     (3+32 - z.2.2.1 % 32) % 32 :=
   Primrec.nat_mod.comp
     (Primrec.nat_sub.comp (Primrec.const 35)
       (Primrec.nat_mod.comp hpos (Primrec.const 32)))
     (Primrec.const 32)
 have hwait : Primrec fun z : (ℕ × ℕ) × ℕ × (ℕ × List Bool) =>
     if (3+32 - z.2.2.1 % 32) % 32=0 then 32 else (3+32 - z.2.2.1 % 32) % 32 :=
   Primrec.ite (Primrec.eq.comp hr (Primrec.const 0)) (Primrec.const 32) hr
 have hstep : Primrec₂ step :=
   ((Primrec.nat_add.comp (Primrec.nat_add.comp hpos hwait) (Primrec.const 1)).pair
     (Primrec.list_append.comp
       (Primrec.list_append.comp hacc (primrec_list_replicate.comp hwait (Primrec.const false)))
       (Primrec.const [true]))).to₂
 exact Primrec.snd.comp (Primrec.nat_rec' (h:=step) Primrec.snd (Primrec.fst.pair (Primrec.const [])) hstep)
def _j175 (bs : List Bool) : ℕ :=
 bs.foldl (fun acc b => if b then acc+1 else acc) 0
theorem primrec_countTrue : Primrec _j175:=by
 unfold _j175
 have hacc : Primrec fun z : List Bool × ℕ × Bool => z.2.1:=Primrec.fst.comp Primrec.snd
 have hb : Primrec fun z : List Bool × ℕ × Bool => z.2.2:=Primrec.snd.comp Primrec.snd
 have hstep : Primrec₂ fun (_ : List Bool) (p : ℕ × Bool) => if p.2=true then p.1+1 else p.1 :=
   (Primrec.ite (Primrec.eq.comp hb (Primrec.const true))
     (Primrec.nat_add.comp hacc (Primrec.const 1)) hacc).to₂
 exact Primrec.list_foldl (Primrec.id : Primrec fun bs : List Bool => bs) (Primrec.const 0) hstep
def _j105 (t : ℕ) (cs : List Bool) : List Bool :=
 (cs.map fun c => if c then List.replicate t true else List.replicate t false++[true]).flatten
theorem primrec_renderRestB : Primrec₂ _j105:=by
 unfold _j105
 have hht : Primrec fun z : (ℕ × List Bool) × Bool => z.1.1:=Primrec.fst.comp Primrec.fst
 have hhc : Primrec fun z : (ℕ × List Bool) × Bool => z.2:=Primrec.snd
 have hstep : Primrec₂ fun (p : ℕ × List Bool) (c : Bool) =>
     if c then List.replicate p.1 true else List.replicate p.1 false++[true] :=
   (Primrec.ite (Primrec.eq.comp hhc (Primrec.const true))
     (primrec_list_replicate.comp hht (Primrec.const true))
     (Primrec.list_append.comp (primrec_list_replicate.comp hht (Primrec.const false))
       (Primrec.const [true]))).to₂
 exact Primrec.list_flatten.comp
   (Primrec.list_map (Primrec.snd : Primrec fun p : ℕ × List Bool => p.2) hstep)
def _j36 (t A B' : ℕ) (cs : List Bool) : List Bool :=
 match cs with
 | [] => List.replicate B' false
 | _ :: csRest =>
   List.replicate (t - A) false++[true]++_j105 t csRest++List.replicate B' false
theorem primrec_renderStencilB :
   Primrec fun p : (ℕ × ℕ × ℕ) × List Bool => _j36 p.1.1 p.1.2.1 p.1.2.2 p.2:=by
 have ht : Primrec fun p : (ℕ × ℕ × ℕ) × List Bool => p.1.1:=Primrec.fst.comp Primrec.fst
 have hA : Primrec fun p : (ℕ × ℕ × ℕ) × List Bool => p.1.2.1:=Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
 have hB : Primrec fun p : (ℕ × ℕ × ℕ) × List Bool => p.1.2.2:=Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
 let hcons : ((ℕ × ℕ × ℕ) × List Bool) → Bool × List Bool → List Bool :=
   fun p bl => List.replicate (p.1.1 - p.1.2.1) false++[true]++_j105 p.1.1 bl.2 ++
     List.replicate p.1.2.2 false
 have hfn : (fun p : (ℕ × ℕ × ℕ) × List Bool => _j36 p.1.1 p.1.2.1 p.1.2.2 p.2) =
     fun p => List.casesOn p.2 (List.replicate p.1.2.2 false) fun b l => hcons p (b,l):=by
   funext ⟨⟨t,A,B'⟩,cs⟩;cases cs <;> rfl
 rw [hfn]
 have ht' : Primrec fun z : ((ℕ × ℕ × ℕ) × List Bool) × Bool × List Bool => z.1.1.1 :=
   ht.comp Primrec.fst
 have hA' : Primrec fun z : ((ℕ × ℕ × ℕ) × List Bool) × Bool × List Bool => z.1.1.2.1 :=
   hA.comp Primrec.fst
 have hB' : Primrec fun z : ((ℕ × ℕ × ℕ) × List Bool) × Bool × List Bool => z.1.1.2.2 :=
   hB.comp Primrec.fst
 have hrest : Primrec fun z : ((ℕ × ℕ × ℕ) × List Bool) × Bool × List Bool => z.2.2 :=
   Primrec.snd.comp Primrec.snd
 have hh : Primrec₂ hcons :=
   (Primrec.list_append.comp
     (Primrec.list_append.comp
       (Primrec.list_append.comp
         (primrec_list_replicate.comp (Primrec.nat_sub.comp ht' hA') (Primrec.const false))
         (Primrec.const [true]))
       (primrec_renderRestB.comp ht' hrest))
     (primrec_list_replicate.comp hB' (Primrec.const false))).to₂
 exact Primrec.list_casesOn (h:=hcons) Primrec.snd (primrec_list_replicate.comp hB (Primrec.const false)) hh
def _z9 (t : ℕ) (bs : List Bool) : List Bool :=
 (List.range bs.length).map fun idx =>
   if idx % (t+1)=0 then true else bs.getD idx false
theorem primrec_applyStartupOverrideB : Primrec₂ _z9:=by
 unfold _z9
 refine Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp Primrec.snd)) ?_
 have ht : Primrec fun z : (ℕ × List Bool) × ℕ => z.1.1:=Primrec.fst.comp Primrec.fst
 have hbs : Primrec fun z : (ℕ × List Bool) × ℕ => z.1.2:=Primrec.snd.comp Primrec.fst
 have hidx : Primrec fun z : (ℕ × List Bool) × ℕ => z.2:=Primrec.snd
 exact (Primrec.ite
   (Primrec.eq.comp (Primrec.nat_mod.comp hidx (Primrec.nat_add.comp ht (Primrec.const 1))) (Primrec.const 0))
   (Primrec.const true)
   ((Primrec.list_getD false).comp hbs hidx)).to₂
def meshB (t : ℕ) : List Bool :=
 (List.range (t+1)).map fun x => decide (x ≠ 0 ∧ x ≠ t - 2 ∧ x ≠ t - 1)
theorem primrec_meshB : Primrec meshB:=by
 unfold meshB
 refine Primrec.list_map (Primrec.list_range.comp (Primrec.nat_add.comp Primrec.id (Primrec.const 1))) ?_
 have ht : Primrec fun z : ℕ × ℕ => z.1:=Primrec.fst
 have hx : Primrec fun z : ℕ × ℕ => z.2:=Primrec.snd
 have hp : PrimrecPred fun z : ℕ × ℕ => z.2 ≠ 0 ∧ z.2 ≠ z.1 - 2 ∧ z.2 ≠ z.1 - 1 :=
   PrimrecPred.and (PrimrecPred.not (Primrec.eq.comp hx (Primrec.const 0)))
     (PrimrecPred.and
       (PrimrecPred.not (Primrec.eq.comp hx (Primrec.nat_sub.comp ht (Primrec.const 2))))
       (PrimrecPred.not (Primrec.eq.comp hx (Primrec.nat_sub.comp ht (Primrec.const 1)))))
 exact (_j68 hp).to₂
def buildWB (D t : ℕ) (tbl : ℕ → ℕ → ℕ → Bool) : List Bool :=
 let d:=t*D
 (List.range ((t+1)*d - t - 1)).map fun y =>
   let w:=(y+t - 2) % d
   tbl (w / t) (1+w % t) ((y+t) / d)
def wordBB (d : ℕ) : List Bool:=List.replicate (d - 1) false++[true]
def _j229 (d : ℕ) : List Bool:=true :: List.replicate (d - 1) false
def wordJB (d t : ℕ) : List Bool :=
 List.replicate ((t+1)*d - 1) false++[true]++(List.replicate (t - 1) (wordBB d)).flatten
def _j196 (d t : ℕ) : List Bool :=
 true :: List.replicate ((t+1)*d - 1) false++[true] ++
   (List.replicate (t - 2) (wordBB d)).flatten++List.replicate (d - 1) false
def _j134 (d t : ℕ) (w : List Bool) : List Bool :=
 (w.map fun b => if b then wordBB d else wordJB d t).flatten
def _j231 (d t : ℕ) (W : List Bool) :
   (List Bool × List Bool) × (List Bool × List Bool) × (List Bool × List Bool) :=
 ((_j229 d,[false]),
  (_j196 d t,[false]),
  (_j229 d,true :: (List.replicate (t - 1) (wordBB d)).flatten++_j134 d t W))
theorem primrec_wordBB : Primrec wordBB :=
 Primrec.list_append.comp
   (primrec_list_replicate.comp (Primrec.nat_sub.comp Primrec.id (Primrec.const 1)) (Primrec.const false))
   (Primrec.const [true])
theorem primrec_wordBhatB : Primrec _j229 :=
 Primrec.list_cons.comp (Primrec.const true)
   (primrec_list_replicate.comp (Primrec.nat_sub.comp Primrec.id (Primrec.const 1)) (Primrec.const false))
theorem primrec_wordJB : Primrec₂ wordJB:=by
 unfold wordJB
 have hd : Primrec fun p : ℕ × ℕ => p.1:=Primrec.fst
 have ht : Primrec fun p : ℕ × ℕ => p.2:=Primrec.snd
 exact Primrec.list_append.comp
   (Primrec.list_append.comp
     (primrec_list_replicate.comp
       (Primrec.nat_sub.comp (Primrec.nat_mul.comp (Primrec.nat_add.comp ht (Primrec.const 1)) hd) (Primrec.const 1))
       (Primrec.const false))
     (Primrec.const [true]))
   (primrec_repList.comp (Primrec.nat_sub.comp ht (Primrec.const 1)) (primrec_wordBB.comp hd))
theorem primrec_wordJhatB : Primrec₂ _j196:=by
 unfold _j196
 have hd : Primrec fun p : ℕ × ℕ => p.1:=Primrec.fst
 have ht : Primrec fun p : ℕ × ℕ => p.2:=Primrec.snd
 exact Primrec.list_append.comp
   (Primrec.list_append.comp
     (Primrec.list_append.comp
       (Primrec.list_cons.comp (Primrec.const true)
         (primrec_list_replicate.comp
           (Primrec.nat_sub.comp (Primrec.nat_mul.comp (Primrec.nat_add.comp ht (Primrec.const 1)) hd) (Primrec.const 1))
           (Primrec.const false)))
       (Primrec.const [true]))
     (primrec_repList.comp (Primrec.nat_sub.comp ht (Primrec.const 2)) (primrec_wordBB.comp hd)))
   (primrec_list_replicate.comp (Primrec.nat_sub.comp hd (Primrec.const 1)) (Primrec.const false))
theorem primrec_makePCP3B :
   Primrec fun p : (ℕ × ℕ) × List Bool => _j231 p.1.1 p.1.2 p.2:=by
 have hd : Primrec fun p : (ℕ × ℕ) × List Bool => p.1.1:=Primrec.fst.comp Primrec.fst
 have ht : Primrec fun p : (ℕ × ℕ) × List Bool => p.1.2:=Primrec.snd.comp Primrec.fst
 have hW : Primrec fun p : (ℕ × ℕ) × List Bool => p.2:=Primrec.snd
 have henc : Primrec fun p : (ℕ × ℕ) × List Bool => _j134 p.1.1 p.1.2 p.2:=by
   unfold _j134
   refine Primrec.list_flatten.comp (Primrec.list_map hW ?_)
   have hd' : Primrec fun z : ((ℕ × ℕ) × List Bool) × Bool => z.1.1.1:=hd.comp Primrec.fst
   have ht' : Primrec fun z : ((ℕ × ℕ) × List Bool) × Bool => z.1.1.2:=ht.comp Primrec.fst
   exact (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const true))
     (primrec_wordBB.comp hd') (primrec_wordJB.comp hd' ht')).to₂
 have hp0:=(primrec_wordBhatB.comp hd).pair (Primrec.const [false])
 have hp1:=(primrec_wordJhatB.comp hd ht).pair (Primrec.const [false])
 have hp2:=(primrec_wordBhatB.comp hd).pair
   (Primrec.list_append.comp
     (Primrec.list_cons.comp (Primrec.const true)
       (primrec_repList.comp (Primrec.nat_sub.comp ht (Primrec.const 1)) (primrec_wordBB.comp hd)))
     henc)
 exact hp0.pair (hp1.pair hp2)
theorem _j113
   {P : (List Bool × List Bool) × (List Bool × List Bool) × (List Bool × List Bool) → Prop}
   {F : ℕ → (List Bool × List Bool) × (List Bool × List Bool) × (List Bool × List Bool)}
   (hF : Computable F)
   (hiff : ∀ c : Nat.Partrec.Code,P (F (Encodable.encode c)) ↔ (c.eval 0).Dom) :
   ¬ ComputablePred P:=by
 intro hP
 obtain ⟨dec,hcomp⟩:=hP
 have hcomp1 : Computable fun c : Nat.Partrec.Code => @decide (P (F (Encodable.encode c))) (dec _) :=
   hcomp.comp (hF.comp Primrec.encode.to_comp)
 have hpred : ComputablePred fun c : Nat.Partrec.Code => (c.eval 0).Dom:=by
   refine ⟨fun c => decidable_of_iff (P (F (Encodable.encode c))) (hiff c),?_⟩
   convert hcomp1 using 1
   funext c
   exact decide_eq_decide.mpr (hiff c).symm
 exact ComputablePred.halting_problem 0 hpred
def _j265 (R t c ell : ℕ) : ℕ :=
 if ell=0 then 0 else if ell < 128*c then (2*ell+1)*R else c*(t+1)
def _j235 (c ell : ℕ) : ℕ:=min c (ell / 128)
def _j171 (R t c ell : ℕ) : ℕ:=_j265 R t c ell - _j235 c ell*(t+1)
def _j248 (R t c ell : ℕ) : ℕ:=_j265 R t c (ell+1) - _j265 R t c ell
def _j249 (t c ell : ℕ) : ℕ:=t - 2+_j235 c (ell+1) - _j235 c ell
theorem _j122 (c : ℕ) :
   Primrec fun p : (ℕ × ℕ) × ℕ => _j265 p.1.1 p.1.2 c p.2:=by
 have hR : Primrec fun p : (ℕ × ℕ) × ℕ => p.1.1:=Primrec.fst.comp Primrec.fst
 have ht : Primrec fun p : (ℕ × ℕ) × ℕ => p.1.2:=Primrec.snd.comp Primrec.fst
 have hell : Primrec fun p : (ℕ × ℕ) × ℕ => p.2:=Primrec.snd
 unfold _j265
 refine Primrec.ite (Primrec.eq.comp hell (Primrec.const 0)) (Primrec.const 0) ?_
 refine Primrec.ite (Primrec.nat_lt.comp hell (Primrec.const (128*c))) ?_ ?_
 · exact Primrec.nat_mul.comp
     (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hell) (Primrec.const 1)) hR
 · exact Primrec.nat_mul.comp (Primrec.const c) (Primrec.nat_add.comp ht (Primrec.const 1))
theorem _j64 (c : ℕ) : Primrec (_j235 c) :=
 primrec_min.comp (Primrec.const c) (Primrec.nat_div.comp Primrec.id (Primrec.const 128))
theorem _j181 (c : ℕ) :
   Primrec fun p : (ℕ × ℕ) × ℕ => _j171 p.1.1 p.1.2 c p.2 :=
 Primrec.nat_sub.comp (_j122 c)
   (Primrec.nat_mul.comp ((_j64 c).comp Primrec.snd)
     (Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst) (Primrec.const 1)))
theorem _j239 (c : ℕ) :
   Primrec fun p : (ℕ × ℕ) × ℕ => _j248 p.1.1 p.1.2 c p.2 :=
 Primrec.nat_sub.comp
   ((_j122 c).comp (Primrec.fst.pair (Primrec.nat_add.comp Primrec.snd (Primrec.const 1))))
   (_j122 c)
theorem _j240 (c : ℕ) :
   Primrec₂ (fun t ell => _j249 t c ell) :=
 Primrec.nat_sub.comp
   (Primrec.nat_add.comp (Primrec.nat_sub.comp Primrec.fst (Primrec.const 2))
     ((_j64 c).comp (Primrec.nat_add.comp Primrec.snd (Primrec.const 1))))
   ((_j64 c).comp Primrec.snd)
def _j21 (D nomStart : ℕ) (pref : List Bool) (pay : List ℕ)
   (targetX totalLen : ℕ) : List Bool :=
 if targetX=0 then List.replicate totalLen false
 else
   let p2:=_j110 D (nomStart+pref.length) pay
   let p3:=List.replicate 64 false
   let usedX:=_j175 pref+_j175 p2
   let p4:=_j111 (nomStart+pref.length+p2.length+64) (targetX - usedX)
   let body:=pref++p2++p3++p4
   body++List.replicate (totalLen - body.length) false
theorem _j141 (D : ℕ) :
   Primrec fun p : ((ℕ × List Bool) × (List ℕ × ℕ)) × ℕ =>
     _j21 D p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2:=by
 have hnom : Primrec fun p : ((ℕ × List Bool) × (List ℕ × ℕ)) × ℕ => p.1.1.1 :=
   Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
 have hpref : Primrec fun p : ((ℕ × List Bool) × (List ℕ × ℕ)) × ℕ => p.1.1.2 :=
   Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
 have hpay : Primrec fun p : ((ℕ × List Bool) × (List ℕ × ℕ)) × ℕ => p.1.2.1 :=
   Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
 have htX : Primrec fun p : ((ℕ × List Bool) × (List ℕ × ℕ)) × ℕ => p.1.2.2 :=
   Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
 have htot : Primrec fun p : ((ℕ × List Bool) × (List ℕ × ℕ)) × ℕ => p.2:=Primrec.snd
 have hp2:=(_j193 D).comp
   (Primrec.nat_add.comp hnom (Primrec.list_length.comp hpref)) hpay
 have hused:=Primrec.nat_add.comp (primrec_countTrue.comp hpref) (primrec_countTrue.comp hp2)
 have hp4:=primrec_emitDummiesB.comp
   (Primrec.nat_add.comp
     (Primrec.nat_add.comp (Primrec.nat_add.comp hnom (Primrec.list_length.comp hpref))
       (Primrec.list_length.comp hp2)) (Primrec.const 64))
   (Primrec.nat_sub.comp htX hused)
 have hbody:=Primrec.list_append.comp
   (Primrec.list_append.comp (Primrec.list_append.comp hpref hp2) (Primrec.const (List.replicate 64 false)))
   hp4
 unfold _j21
 exact Primrec.ite (Primrec.eq.comp htX (Primrec.const 0))
   (primrec_list_replicate.comp htot (Primrec.const false))
   (Primrec.list_append.comp hbody
     (primrec_list_replicate.comp (Primrec.nat_sub.comp htot (Primrec.list_length.comp hbody)) (Primrec.const false)))
def _j142 (r : ℕ) : Bool:=decide (r=5 ∨ r=9 ∨ r=13 ∨ r=21)
def isSB (r : ℕ) : Bool:=decide (r=3 ∨ r=7 ∨ r=11 ∨ r=19)
def isHB (r : ℕ) : Bool:=decide (r=4 ∨ r=8 ∨ r=12 ∨ r=20)
def _j270 (i : ℕ) : Bool:=decide (i=0) || isSB (i % 32) || _j142 (i % 32)
theorem primrec_bool_or : Primrec₂ (· || ·):=by
 have hfn : (fun p : Bool × Bool => p.1 || p.2)=fun p => if p.1=true then true else p.2:=by
   funext ⟨a,b⟩;cases a <;> rfl
 change Primrec fun p : Bool × Bool => p.1 || p.2
 rw [hfn]
 exact Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const true)) (Primrec.const true) Primrec.snd
theorem primrec_isEplusB : Primrec _j142:=by
 unfold _j142
 exact _j68 (PrimrecPred.or (Primrec.eq.comp Primrec.id (Primrec.const 5))
   (PrimrecPred.or (Primrec.eq.comp Primrec.id (Primrec.const 9))
     (PrimrecPred.or (Primrec.eq.comp Primrec.id (Primrec.const 13))
       (Primrec.eq.comp Primrec.id (Primrec.const 21)))))
theorem primrec_isSB : Primrec isSB:=by
 unfold isSB
 exact _j68 (PrimrecPred.or (Primrec.eq.comp Primrec.id (Primrec.const 3))
   (PrimrecPred.or (Primrec.eq.comp Primrec.id (Primrec.const 7))
     (PrimrecPred.or (Primrec.eq.comp Primrec.id (Primrec.const 11))
       (Primrec.eq.comp Primrec.id (Primrec.const 19)))))
theorem primrec_isHB : Primrec isHB:=by
 unfold isHB
 exact _j68 (PrimrecPred.or (Primrec.eq.comp Primrec.id (Primrec.const 4))
   (PrimrecPred.or (Primrec.eq.comp Primrec.id (Primrec.const 8))
     (PrimrecPred.or (Primrec.eq.comp Primrec.id (Primrec.const 12))
       (Primrec.eq.comp Primrec.id (Primrec.const 20)))))
theorem primrec_isLiveB : Primrec _j270 :=
 primrec_bool_or.comp
   (primrec_bool_or.comp (_j68 (Primrec.eq.comp Primrec.id (Primrec.const 0)))
     (primrec_isSB.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 32))))
   (primrec_isEplusB.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 32)))
def _j133 (P target : ℕ) (tableList : List (List ℕ)) (seed : List ℕ) (a i0 : ℕ) : List Bool :=
 let D:=qConst*P
 let R:=256*D*(a+2)*(NConst+D+qConst)
 let t:=256*R+1
 let h:=t+1
 if i0=0 then
   let cs:=_j21 D 1 _j230 seed (_j248 R t 3 0) (_j249 t 3 0)
   _z9 t (_j36 t (_j171 R t 3 0) (_j171 R t 3 1) cs)
 else if i0 % 32=3 then
   (List.replicate (t - 2) (meshB t)).flatten
 else if i0 % 32=11 then
   let v:=i0 / qConst
   if v=target then
     List.replicate ((t - 2)*h) true
   else
     let ell:=(i0 % qConst) / 32
     let nomStart:=i0+4+_j235 32 ell
     let pref:=if ell=0 then List.replicate 22 false else [false]
     let pay:=if ell=0 then tableList.getD v [] else []
     let cs:=_j21 D nomStart pref pay (_j248 R t 32 ell) (_j249 t 32 ell)
     _j36 t (_j171 R t 32 ell) (_j171 R t 32 (ell+1)) cs
 else if i0 % 32=7 then
   let ell:=(i0 % qConst) / 32
   let nomStart:=i0+4+_j235 32 ell
   let cs:=_j21 D nomStart [false] [] (_j248 R t 32 ell) (_j249 t 32 ell)
   _j36 t (_j171 R t 32 ell) (_j171 R t 32 (ell+1)) cs
 else if i0 % 32=19 then
   let ell:=1+i0 / 32
   let nomStart:=i0+1+_j235 3 ell
   let cs:=_j21 D nomStart [false] [] (_j248 R t 3 ell) (_j249 t 3 ell)
   _j36 t (_j171 R t 3 ell) (_j171 R t 3 (ell+1)) cs
 else if _j142 (i0 % 32)=true then
   List.replicate ((t - 2)*h) true
 else
   List.replicate ((t - 2)*h) false
theorem _j202 (P target : ℕ) (tableList : List (List ℕ)) :
   Primrec fun p : (List ℕ × ℕ) × ℕ => _j133 P target tableList p.1.1 p.1.2 p.2:=by
 set D:=qConst*P
 have hseed : Primrec fun p : (List ℕ × ℕ) × ℕ => p.1.1:=Primrec.fst.comp Primrec.fst
 have ha : Primrec fun p : (List ℕ × ℕ) × ℕ => p.1.2:=Primrec.snd.comp Primrec.fst
 have hi0 : Primrec fun p : (List ℕ × ℕ) × ℕ => p.2:=Primrec.snd
 have hR : Primrec fun p : (List ℕ × ℕ) × ℕ => 256*D*(p.1.2+2)*(NConst+D+qConst) :=
   Primrec.nat_mul.comp
     (Primrec.nat_mul.comp (Primrec.const (256*D)) (Primrec.nat_add.comp ha (Primrec.const 2)))
     (Primrec.const (NConst+D+qConst))
 have ht : Primrec fun p : (List ℕ × ℕ) × ℕ => 256*(256*D*(p.1.2+2)*(NConst+D+qConst))+1 :=
   Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 256) hR) (Primrec.const 1)
 have hh:=Primrec.nat_add.comp ht (Primrec.const 1)
 have hRt:=hR.pair ht
 have hi32:=Primrec.nat_mod.comp hi0 (Primrec.const 32)
 have hv:=Primrec.nat_div.comp hi0 (Primrec.const qConst)
 have hell_q:=Primrec.nat_div.comp (Primrec.nat_mod.comp hi0 (Primrec.const qConst)) (Primrec.const 32)
 have hell_19:=Primrec.nat_add.comp (Primrec.const 1) (Primrec.nat_div.comp hi0 (Primrec.const 32))
 have hth:=Primrec.nat_mul.comp (Primrec.nat_sub.comp ht (Primrec.const 2)) hh
 have hmkWriter : ∀ (c : ℕ)
     (hell : (List ℕ × ℕ) × ℕ → ℕ) (hnom : (List ℕ × ℕ) × ℕ → ℕ)
     (hpref : (List ℕ × ℕ) × ℕ → List Bool) (hpay : (List ℕ × ℕ) × ℕ → List ℕ),
     Primrec hell → Primrec hnom → Primrec hpref → Primrec hpay →
     Primrec fun p : (List ℕ × ℕ) × ℕ =>
       let R:=256*D*(p.1.2+2)*(NConst+D+qConst)
       let t:=256*R+1
       _j36 t (_j171 R t c (hell p)) (_j171 R t c (hell p+1))
         (_j21 D (hnom p) (hpref p) (hpay p) (_j248 R t c (hell p)) (_j249 t c (hell p))):=by
   intro c hell hnom hpref hpay h1 h2 h3 h4
   have hA1:=(_j181 c).comp (hRt.pair h1)
   have hA2:=(_j181 c).comp (hRt.pair (Primrec.nat_add.comp h1 (Primrec.const 1)))
   have hN:=(_j239 c).comp (hRt.pair h1)
   have hM:=(_j240 c).comp ht h1
   have hcs:=(_j141 D).comp (((h2.pair h3).pair (h4.pair hN)).pair hM)
   exact primrec_renderStencilB.comp ((ht.pair (hA1.pair hA2)).pair hcs)
 unfold _j133
 refine Primrec.ite (Primrec.eq.comp hi0 (Primrec.const 0)) ?_ ?_
 · exact primrec_applyStartupOverrideB.comp ht
     (hmkWriter 3 _ _ _ _ (Primrec.const 0) (Primrec.const 1) (Primrec.const _j230) hseed)
 refine Primrec.ite (Primrec.eq.comp hi32 (Primrec.const 3)) ?_ ?_
 · exact primrec_repList.comp (Primrec.nat_sub.comp ht (Primrec.const 2)) (primrec_meshB.comp ht)
 refine Primrec.ite (Primrec.eq.comp hi32 (Primrec.const 11)) ?_ ?_
 · refine Primrec.ite (Primrec.eq.comp hv (Primrec.const target)) ?_ ?_
   · exact primrec_list_replicate.comp hth (Primrec.const true)
   · exact hmkWriter 32 _ _ _ _ hell_q
       (Primrec.nat_add.comp (Primrec.nat_add.comp hi0 (Primrec.const 4)) ((_j64 32).comp hell_q))
       (Primrec.ite (Primrec.eq.comp hell_q (Primrec.const 0))
         (Primrec.const (List.replicate 22 false)) (Primrec.const [false]))
       (Primrec.ite (Primrec.eq.comp hell_q (Primrec.const 0))
         ((Primrec.list_getD []).comp (Primrec.const tableList) hv) (Primrec.const []))
 refine Primrec.ite (Primrec.eq.comp hi32 (Primrec.const 7)) ?_ ?_
 · exact hmkWriter 32 _ _ _ _ hell_q
     (Primrec.nat_add.comp (Primrec.nat_add.comp hi0 (Primrec.const 4)) ((_j64 32).comp hell_q))
     (Primrec.const [false]) (Primrec.const [])
 refine Primrec.ite (Primrec.eq.comp hi32 (Primrec.const 19)) ?_ ?_
 · exact hmkWriter 3 _ _ _ _ hell_19
     (Primrec.nat_add.comp (Primrec.nat_add.comp hi0 (Primrec.const 1)) ((_j64 3).comp hell_19))
     (Primrec.const [false]) (Primrec.const [])
 refine Primrec.ite (Primrec.eq.comp (primrec_isEplusB.comp hi32) (Primrec.const true)) ?_ ?_
 · exact primrec_list_replicate.comp hth (Primrec.const true)
 · exact primrec_list_replicate.comp hth (Primrec.const false)
def _j131 (P target : ℕ) (tableList : List (List ℕ)) (seed : List ℕ) (a i j x : ℕ) : Bool :=
 let D:=qConst*P
 let R:=256*D*(a+2)*(NConst+D+qConst)
 let t:=256*R+1
 let h:=t+1
 if j=t - 1 then true
 else if j=t then
   if i=D - 1 ∨ isHB (i % 32)=true then true
   else decide (x ≠ 0 ∧ x ≠ t - 2 ∧ x ≠ t - 1)
 else if _j142 (i % 32)=true then true
 else if _j270 i=false then false
 else (_j133 P target tableList seed a i).getD ((j - 1)*h+x) false
theorem _j211 (P target : ℕ) (tableList : List (List ℕ)) :
   Primrec fun p : (List ℕ × ℕ) × (ℕ × ℕ × ℕ) =>
     _j131 P target tableList p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2:=by
 set D:=qConst*P
 have hseed : Primrec fun p : (List ℕ × ℕ) × (ℕ × ℕ × ℕ) => p.1.1:=Primrec.fst.comp Primrec.fst
 have ha : Primrec fun p : (List ℕ × ℕ) × (ℕ × ℕ × ℕ) => p.1.2:=Primrec.snd.comp Primrec.fst
 have hi : Primrec fun p : (List ℕ × ℕ) × (ℕ × ℕ × ℕ) => p.2.1:=Primrec.fst.comp Primrec.snd
 have hj : Primrec fun p : (List ℕ × ℕ) × (ℕ × ℕ × ℕ) => p.2.2.1:=Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
 have hx : Primrec fun p : (List ℕ × ℕ) × (ℕ × ℕ × ℕ) => p.2.2.2:=Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
 have hR : Primrec fun p : (List ℕ × ℕ) × (ℕ × ℕ × ℕ) => 256*D*(p.1.2+2)*(NConst+D+qConst) :=
   Primrec.nat_mul.comp
     (Primrec.nat_mul.comp (Primrec.const (256*D)) (Primrec.nat_add.comp ha (Primrec.const 2)))
     (Primrec.const (NConst+D+qConst))
 have ht:=Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 256) hR) (Primrec.const 1)
 have hh:=Primrec.nat_add.comp ht (Primrec.const 1)
 have hi32:=Primrec.nat_mod.comp hi (Primrec.const 32)
 unfold _j131
 refine Primrec.ite (Primrec.eq.comp hj (Primrec.nat_sub.comp ht (Primrec.const 1))) (Primrec.const true) ?_
 refine Primrec.ite (Primrec.eq.comp hj ht) ?_ ?_
 · refine Primrec.ite
     (PrimrecPred.or (Primrec.eq.comp hi (Primrec.const (D - 1)))
       (Primrec.eq.comp (primrec_isHB.comp hi32) (Primrec.const true)))
     (Primrec.const true) ?_
   exact _j68 (PrimrecPred.and (PrimrecPred.not (Primrec.eq.comp hx (Primrec.const 0)))
     (PrimrecPred.and
       (PrimrecPred.not (Primrec.eq.comp hx (Primrec.nat_sub.comp ht (Primrec.const 2))))
       (PrimrecPred.not (Primrec.eq.comp hx (Primrec.nat_sub.comp ht (Primrec.const 1))))))
 refine Primrec.ite (Primrec.eq.comp (primrec_isEplusB.comp hi32) (Primrec.const true)) (Primrec.const true) ?_
 refine Primrec.ite (Primrec.eq.comp (primrec_isLiveB.comp hi) (Primrec.const false)) (Primrec.const false) ?_
 exact (Primrec.list_getD false).comp
   ((_j202 P target tableList).comp ((hseed.pair ha).pair hi))
   (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.nat_sub.comp hj (Primrec.const 1)) hh) hx)
def _j138 (P target : ℕ) (tableList : List (List ℕ)) (seed : List ℕ) (a : ℕ) : List Bool :=
 let D:=qConst*P
 let R:=256*D*(a+2)*(NConst+D+qConst)
 let t:=256*R+1
 let d:=t*D
 (List.range ((t+1)*d - t - 1)).map fun y =>
   let w:=(y+t - 2) % d
   _j131 P target tableList seed a (w / t) (1+w % t) ((y+t) / d)
theorem _j203 (P target : ℕ) (tableList : List (List ℕ)) :
   Primrec fun p : List ℕ × ℕ => _j138 P target tableList p.1 p.2:=by
 set D:=qConst*P
 have ha : Primrec fun p : List ℕ × ℕ => p.2:=Primrec.snd
 have hR : Primrec fun p : List ℕ × ℕ => 256*D*(p.2+2)*(NConst+D+qConst) :=
   Primrec.nat_mul.comp
     (Primrec.nat_mul.comp (Primrec.const (256*D)) (Primrec.nat_add.comp ha (Primrec.const 2)))
     (Primrec.const (NConst+D+qConst))
 have ht:=Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 256) hR) (Primrec.const 1)
 have hd:=Primrec.nat_mul.comp ht (Primrec.const D)
 have hlen:=Primrec.nat_sub.comp
   (Primrec.nat_sub.comp (Primrec.nat_mul.comp (Primrec.nat_add.comp ht (Primrec.const 1)) hd) ht)
   (Primrec.const 1)
 unfold _j138
 have hp : Primrec fun z : (List ℕ × ℕ) × ℕ => z.1:=Primrec.fst
 have ht':=ht.comp hp
 have hd':=hd.comp hp
 have hy : Primrec fun z : (List ℕ × ℕ) × ℕ => z.2:=Primrec.snd
 have hw:=Primrec.nat_mod.comp (Primrec.nat_sub.comp (Primrec.nat_add.comp hy ht') (Primrec.const 2)) hd'
 have hi:=Primrec.nat_div.comp hw ht'
 have hj:=Primrec.nat_add.comp (Primrec.const 1) (Primrec.nat_mod.comp hw ht')
 have hx:=Primrec.nat_div.comp (Primrec.nat_add.comp hy ht') hd'
 have hbody : Primrec₂ fun (p : List ℕ × ℕ) (y : ℕ) =>
     let R:=256*D*(p.2+2)*(NConst+D+qConst)
     let t:=256*R+1
     let d:=t*D
     let w:=(y+t - 2) % d
     _j131 P target tableList p.1 p.2 (w / t) (1+w % t) ((y+t) / d) :=
   ((_j211 P target tableList).comp (hp.pair (hi.pair (hj.pair hx)))).to₂
 exact Primrec.list_map (Primrec.list_range.comp hlen) hbody
def _j246 (K x : ℕ) : List ℕ :=
 let z:=K*2 ^ x+1
 let tagBits:=(List.replicate z [true,false,false,false,false]).flatten++[false,true,false,false,false]
 (tagBits.map fun b => if b then [1,0,0] else [0,0,0]).flatten
theorem _j238 (K : ℕ) : Primrec (_j246 K):=by
 unfold _j246
 have hz : Primrec fun x : ℕ => K*2 ^ x+1 :=
   Primrec.nat_add.comp
     (Primrec.nat_mul.comp (Primrec.const K) (primrec_nat_pow.comp (Primrec.const 2) Primrec.id))
     (Primrec.const 1)
 have htag : Primrec fun x : ℕ =>
     (List.replicate (K*2 ^ x+1) [true,false,false,false,false]).flatten ++
       [false,true,false,false,false] :=
   Primrec.list_append.comp
     (primrec_repList.comp hz (Primrec.const [true,false,false,false,false]))
     (Primrec.const [false,true,false,false,false])
 have hstep : Primrec₂ fun (_ : ℕ) (b : Bool) =>
     if b then ([1,0,0] : List ℕ) else [0,0,0] :=
   (Primrec.ite (Primrec.eq.comp (Primrec.snd : Primrec fun p : ℕ × Bool => p.2) (Primrec.const true))
     (Primrec.const ([1,0,0] : List ℕ)) (Primrec.const ([0,0,0] : List ℕ))).to₂
 exact Primrec.list_flatten.comp (Primrec.list_map htag hstep)
def _j145 (K P target cMax : ℕ) (tableList : List (List ℕ)) (x : ℕ) :
   (List Bool × List Bool) × (List Bool × List Bool) × (List Bool × List Bool) :=
 let seed:=_j246 K x
 let a:=max seed.length cMax
 let D:=qConst*P
 let R:=256*D*(a+2)*(NConst+D+qConst)
 let t:=256*R+1
 let d:=t*D
 _j231 d t (_j138 P target tableList seed a)
theorem _j194 (K P target cMax : ℕ) (tableList : List (List ℕ)) :
   Primrec (_j145 K P target cMax tableList):=by
 set D:=qConst*P
 have hseed:=_j238 K
 have ha:=primrec_max.comp (Primrec.list_length.comp hseed) (Primrec.const cMax)
 have hR:=Primrec.nat_mul.comp
   (Primrec.nat_mul.comp (Primrec.const (256*D)) (Primrec.nat_add.comp ha (Primrec.const 2)))
   (Primrec.const (NConst+D+qConst))
 have ht:=Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 256) hR) (Primrec.const 1)
 have hd:=Primrec.nat_mul.comp ht (Primrec.const D)
 have hW:=(_j203 P target tableList).comp (hseed.pair ha)
 unfold _j145
 exact primrec_makePCP3B.comp ((hd.pair ht).pair hW)
def _j12 : Cmd → Bool
 | .X => true
 | .Y => false
theorem _j140 (r : ℕ) : (_x5 r).map _j12=_j174 r:=by
 unfold _x5 _j174
 apply List.ext_getElem?
 intro idx
 by_cases h : idx < qConst
 · rw [List.getElem?_eq_getElem (by simp;exact h),List.getElem?_eq_getElem (by simp;exact h)]
   simp only [List.getElem_map,List.getElem_ofFn,List.getElem_range,Option.some.injEq]
   split_ifs with hc <;> simp [_j12,hc]
 · rw [List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by simp;omega)]
theorem _j19 {α : Type} (n : ℕ) (w : List α) :
   _j6 n w=(List.replicate n w).flatten:=by
 induction n with
 | zero => rfl
 | succ n ih =>
   rw [show _j6 (n+1) w=w++_j6 n w from rfl,ih,
       List.replicate_succ,List.flatten_cons]
theorem _j247 {α β : Type} (f : α → β) (n : ℕ) (w : List α) :
   (_j6 n w).map f=(List.replicate n (w.map f)).flatten:=by
 induction n with
 | zero => rfl
 | succ n ih =>
   rw [show _j6 (n+1) w=w++_j6 n w from rfl,List.map_append,ih,
       List.replicate_succ,List.flatten_cons]
theorem _j156 : pulseCmds.map _j12=_j128:=by
 simp only [pulseCmds,_j128,List.map_append,headerSector,bodySector,
   _j140,_j247]
theorem _j164 : startupU.map _j12=_j230:=by
 simp only [startupU,_j230,List.map_append,List.map_cons,List.map_nil,
   List.map_replicate,_j12,_j247]
theorem _j135 (D pos : ℕ) (ps : List ℕ) :
   (_x8 D pos ps).map _j12=_j110 D pos ps:=by
 unfold _j110
 suffices ∀ (acc : List Bool) (pos : ℕ) (ps : List ℕ),
     acc++(_x8 D pos ps).map _j12 =
     (ps.foldl (fun (st : ℕ × List Bool) (u : ℕ) =>
       let wait:=64+(qConst*u+D - (st.1+64) % D) % D
       (st.1+wait+NConst,st.2++List.replicate wait false++_j128)) (pos,acc)).2 by
   simpa using this [] pos ps
 intro acc pos ps
 induction ps generalizing acc pos with
 | nil => simp [_x8]
 | cons u us ih =>
   simp only [_x8,List.foldl_cons,List.map_append,List.map_replicate,_j12,
     _j156]
   rw [← List.append_assoc,← List.append_assoc]
   exact ih _ _
theorem _j137 (pos k : ℕ) :
   (_z7 pos k).map _j12=_j111 pos k:=by
 unfold _j111
 suffices ∀ (k pos : ℕ) (acc : List Bool),
     acc++(_z7 pos k).map _j12 =
     (Nat.rec (motive:=fun _ => ℕ × List Bool) (pos,acc) (fun _ (st : ℕ × List Bool) =>
       let r:=(3+32 - st.1 % 32) % 32
       let wait:=if r=0 then 32 else r
       (st.1+wait+1,st.2++List.replicate wait false++[true])) k).2 by
   simpa using this k pos []
 intro k
 induction k with
 | zero => intro pos acc;simp [_z7]
 | succ k ih =>
   have hrec_shift : ∀ (n : ℕ) (f : ℕ × List Bool → ℕ × List Bool) (s : ℕ × List Bool),
       Nat.rec (motive:=fun _ => ℕ × List Bool) (f s) (fun _ st => f st) n =
         f (Nat.rec (motive:=fun _ => ℕ × List Bool) s (fun _ st => f st) n):=by
     intro n f s
     induction n with
     | zero => rfl
     | succ n ihn => exact congrArg f ihn
   intro pos acc
   simp only [_z7,List.map_append,List.map_replicate,List.map_cons,List.map_nil,_j12]
   rw [← List.append_assoc,← List.append_assoc]
   have h1:=ih (pos+(if (3+32 - pos % 32) % 32=0 then 32 else (3+32 - pos % 32) % 32)+1)
     (acc++List.replicate (if (3+32 - pos % 32) % 32=0 then 32 else (3+32 - pos % 32) % 32) false++[true])
   rw [h1]
   set step : ℕ × List Bool → ℕ × List Bool:=fun st =>
     let r:=(3+32 - st.1 % 32) % 32
     let wait:=if r=0 then 32 else r
     (st.1+wait+1,st.2++List.replicate wait false++[true])
   exact congrArg Prod.snd (hrec_shift k step (pos,acc))
theorem _j158 (cs : List Cmd) : _j175 (cs.map _j12)=cs.count .X:=by
 unfold _j175
 suffices ∀ (acc : ℕ) (cs : List Cmd),
     (cs.map _j12).foldl (fun a b => if b then a+1 else a) acc=acc+cs.count .X by
   simpa using this 0 cs
 intro acc cs
 induction cs generalizing acc with
 | nil => simp
 | cons c cs ih =>
   cases c <;> simp [_j12,List.count_cons,ih] <;> omega
theorem _j251 (t : ℕ) (cs : List Cmd) :
   _j105 t (cs.map _j12)=_j20 t cs:=by
 induction cs with
 | nil => rfl
 | cons c cs ih =>
   cases c <;> simp [_j105,_j20,_j12] at ih ⊢ <;> rw [ih]
theorem _j61 (t A B' : ℕ) (cs : List Cmd) :
   _j36 t A B' (cs.map _j12)=_q5 t A B' cs:=by
 cases cs with
 | nil => rfl
 | cons c cs => simp [_j36,_q5,_j251]
theorem _j146 (t : ℕ) (bs : List Bool) :
   _z9 t bs=_v2 t bs:=by
 apply List.ext_getElem?
 intro idx
 by_cases h : idx < bs.length
 · rw [List.getElem?_eq_getElem (by simp [_z9];exact h),
       List.getElem?_eq_getElem (by simp [_v2];exact h)]
   simp only [_z9,_v2,List.getElem_map,List.getElem_range,
     List.getElem_ofFn,Option.some.injEq]
   split_ifs
   · rfl
   · exact List.getD_eq_getElem _ _ h
 · rw [List.getElem?_eq_none (by simp [_z9];omega),
       List.getElem?_eq_none (by simp [_v2];omega)]
theorem _j272 (t : ℕ) : meshB t=mesh t:=by
 apply List.ext_getElem?
 intro idx
 by_cases h : idx < t+1
 · rw [List.getElem?_eq_getElem (by simp only [meshB,List.length_map,List.length_range];exact h),
       List.getElem?_eq_getElem (by rw [_j16];exact h)]
   simp only [meshB,mesh,List.getElem_map,List.getElem_range,List.getElem_ofFn,Option.some.injEq]
 · rw [List.getElem?_eq_none (by simp [meshB];omega),
       List.getElem?_eq_none (by rw [_j16];omega)]
theorem _j46 (D nomStart : ℕ) (pref : List Cmd) (pay : List ℕ) (targetX totalLen : ℕ) :
   _j21 D nomStart (pref.map _j12) pay targetX totalLen =
   (_k2 D nomStart pref pay targetX totalLen).map _j12:=by
 unfold _j21 _k2
 split_ifs with h0
 · simp [_j12]
 · simp only [List.length_map,← _j135,_j158,
     ← _j137,List.map_append,List.map_replicate,_j12,List.length_append,
     List.length_replicate]
theorem _j228 (L : _x6) (seed : List ℕ) :
   _j67 L seed=max seed.length ((List.range L.P).foldl (fun acc v => max acc (L.table v).length) 0):=by
 unfold _j67
 suffices ∀ (xs : List ℕ) (init : ℕ),
     xs.foldl (fun acc v => max acc (L.table v).length) init =
     max init (xs.foldl (fun acc v => max acc (L.table v).length) 0) from this _ _
 intro xs
 induction xs with
 | nil => intro init;simp
 | cons x xs ih =>
   intro init
   simp only [List.foldl_cons,Nat.zero_max]
   rw [ih (max init (L.table x).length),ih (L.table x).length,max_assoc]
theorem _j252 (L : _x6) (seed : List ℕ) {i0 : ℕ}
   (hi0 : i0 < (dimOf L seed).D) :
   let tableList:=(List.range L.P).map L.table
   _j133 L.P L.target tableList seed (_j67 L seed) i0=_q9 L seed i0:=by
 intro tableList
 have htab : ∀ v < L.P,tableList.getD v []=L.table v:=by
   intro v hv
   rw [List.getD_eq_getElem _ _ (by simp [tableList];exact hv)]
   simp [tableList]
 have hv_lt : i0 / qConst < L.P:=(Nat.div_lt_iff_lt_mul (by unfold qConst;omega)).mpr (by
   simpa [dimOf,DimParams.D,mul_comm] using hi0)
 have hEeq : ∀ r,_j142 r=_j34 r:=by
   intro r;apply Bool.eq_iff_iff.mpr;simp [_j142,_j34];tauto
 unfold _j133 _q9
 dsimp only [dimOf,DimParams.D,DimParams.R,DimParams.t,DimParams.h]
 simp only [hEeq]
 by_cases h0 : i0=0
 · simp only [h0,↓reduceIte]
   rw [_j146,← _j164,_j46,_j61]
   rfl
 simp only [h0,↓reduceIte]
 by_cases h3 : i0 % 32=3
 · simp only [h3,↓reduceIte]
   rw [_j272,← _j19]
 simp only [h3,↓reduceIte]
 by_cases h11 : i0 % 32=11
 · simp only [h11,↓reduceIte]
   by_cases htar : i0 / qConst=L.target
   · simp only [htar,↓reduceIte]
   · simp only [htar,↓reduceIte]
     by_cases hell0 : i0 % qConst / 32=0
     · simp only [hell0,↓reduceIte]
       rw [htab _ hv_lt,show List.replicate 22 false=(List.replicate 22 Cmd.Y).map _j12 by simp [_j12],
           _j46,_j61]
       rfl
     · simp only [hell0,↓reduceIte]
       rw [show [false]=([Cmd.Y]).map _j12 by rfl,_j46,_j61]
       rfl
 simp only [h11,↓reduceIte]
 by_cases h7 : i0 % 32=7
 · simp only [h7,↓reduceIte]
   rw [show [false]=([Cmd.Y]).map _j12 by rfl,_j46,_j61]
   rfl
 simp only [h7,↓reduceIte]
 by_cases h19 : i0 % 32=19
 · simp only [h19,↓reduceIte]
   rw [show [false]=([Cmd.Y]).map _j12 by rfl,_j46,_j61]
   rfl
 simp only [h19,↓reduceIte]
theorem _j262 (L : _x6) (seed : List ℕ) {i j x : ℕ}
   (hi : i < (dimOf L seed).D) :
   let tableList:=(List.range L.P).map L.table
   _j131 L.P L.target tableList seed (_j67 L seed) i j x=_q1 L seed i j x:=by
 intro tableList
 have hHeq : ∀ r,isHB r=isH r:=by intro r;apply Bool.eq_iff_iff.mpr;simp [isHB,isH];tauto
 have hEeq : ∀ r,_j142 r=_j34 r:=by intro r;apply Bool.eq_iff_iff.mpr;simp [_j142,_j34];tauto
 have hSeq : ∀ r,isSB r=isS r:=by intro r;apply Bool.eq_iff_iff.mpr;simp [isSB,isS];tauto
 have hLeq : ∀ n,_j270 n=isLive n:=by
   intro n;apply Bool.eq_iff_iff.mpr;simp [_j270,isLive,hSeq,hEeq]
 have hfr:=_j252 L seed hi
 unfold _j131 _q1
 dsimp only [dimOf,DimParams.D,DimParams.R,DimParams.t,DimParams.h]
 simp only [hHeq,hEeq,hLeq]
 split_ifs <;> first | rfl | (rw [show tableList=(List.range L.P).map L.table from rfl,hfr])
theorem _j255 (L : _x6) (seed : List ℕ) :
   let p:=dimOf L seed
   let tableList:=(List.range L.P).map L.table
   _j138 L.P L.target tableList seed (_j67 L seed)=buildW p.D p.t (_q1 L seed):=by
 intro p tableList
 have ht:=p.t_ge10
 have hD:=p.D_ge32
 have hd_pos : 0 < p.t*p.D:=by nlinarith
 unfold _j138 buildW
 apply List.ext_getElem?
 intro y
 by_cases hy : y < (p.t+1)*(p.t*p.D) - p.t - 1
 · rw [List.getElem?_eq_getElem (by
         simp only [List.length_map,List.length_range]
         change y < (p.t+1)*(p.t*p.D) - p.t - 1
         exact hy),
       List.getElem?_eq_getElem (by simp only [List.length_ofFn];exact hy)]
   simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn,Option.some.injEq]
   have hi_lt : ((y+p.t - 2) % (p.t*p.D)) / p.t < p.D :=
     (Nat.div_lt_iff_lt_mul (by omega)).mpr (by simpa [mul_comm] using Nat.mod_lt (y+p.t - 2) hd_pos)
   exact _j262 L seed hi_lt
 · rw [List.getElem?_eq_none (by
         simp only [List.length_map,List.length_range]
         change (p.t+1)*(p.t*p.D) - p.t - 1 ≤ y
         omega),
       List.getElem?_eq_none (by simp only [List.length_ofFn];omega)]
theorem _j268 (d t : ℕ) (W : List Bool) : _j231 d t W=_j33 d t W:=by
 have hB : wordBB d=wordB d:=rfl
 have hBh : _j229 d=_j186 d:=rfl
 have hJ : wordJB d t=wordJ d t:=by
   simp only [wordJB,wordJ,hB,← _j19]
 have hJh : _j196 d t=_j209 d t:=by
   simp only [_j196,_j209,hB,← _j19]
 have henc : _j134 d t W=_j8 d t W:=by
   unfold _j134 _j8 _z3
   simp only [hB,hJ]
 simp only [_j231,_j33,hBh,hJh,hB,← _j19,henc]
theorem _j205 (M_lbl : _j80) :
   let L : _x6:=⟨M_lbl.P,M_lbl.hP,M_lbl.table,M_lbl.target,M_lbl.htarget,M_lbl.hbound⟩
   ∀ j q,(∀ u ∈ q,u < M_lbl.P) → (LabelHits M_lbl j q ↔ LHits L j q):=by
 intro L j q hq
 constructor
 · intro h
   induction h with
   | @hit j' v' q' htar =>
     have hv_lt : v' < M_lbl.P:=hq v' (by simp)
     rw [Nat.mod_eq_of_lt hv_lt] at htar
     subst htar
     exact LHits.hit
   | @step j' v' q' hne _ ih =>
     refine LHits.step hne (ih fun u hu => ?_)
     rcases List.mem_append.mp hu with hu1 | hu2
     · exact hq u (by simp [hu1])
     · obtain ⟨x,_,rfl⟩:=List.mem_map.mp hu2
       exact Nat.mod_lt _ M_lbl.hP
 · intro h
   induction h with
   | hit => exact LabelHits.hit (Nat.mod_eq_of_lt M_lbl.htarget)
   | step hne _ ih =>
     refine LabelHits.step hne (ih fun u hu => ?_)
     rcases List.mem_append.mp hu with hu1 | hu2
     · exact hq u (by simp [hu1])
     · obtain ⟨x,_,rfl⟩:=List.mem_map.mp hu2
       exact Nat.mod_lt _ M_lbl.hP
theorem not_computable_pcp3 : ¬ ComputablePred OMA.S_pcp_three_pairs.HasSolution:=by
 obtain ⟨M,K,hK,hM_iff⟩:=_j144
 let T:=_v3 M
 let M_lbl:=_x1 T
 let L : _x6:=⟨M_lbl.P,M_lbl.hP,M_lbl.table,M_lbl.target,M_lbl.htarget,M_lbl.hbound⟩
 let cMax:=(List.range L.P).foldl (fun acc v => max acc (L.table v).length) 0
 let tableList:=(List.range L.P).map L.table
 let F:=_j145 K L.P L.target cMax tableList
 have hF_comp : Computable F:=(_j194 K L.P L.target cMax tableList).to_comp
 refine _j113 hF_comp fun c => ?_
 set x:=Encodable.encode c
 set z:=K*2 ^ x+1
 set seed:=_j246 K x
 have hseed_eq : seed=_q4 (_j6 z blockF++blockZ):=by
   have hF : blockF=[true,false,false,false,false]:=by decide
   have hZ : blockZ=[false,true,false,false,false]:=by decide
   have henc : ∀ bs : List Bool,
       _q4 bs=(bs.map fun b => if b then [1,0,0] else [0,0,0]).flatten:=by
     intro bs;induction bs with
     | nil => rfl
     | cons b bs ih => cases b <;> simp [_q4,ih]
   rw [hF,hZ,henc]
   rfl
 have hseed_lt : ∀ u ∈ seed,u < M_lbl.P:=by
   have hP3 : 3 ≤ M_lbl.P:=by
     change 3 ≤ 3*(5*M.m);have:=M.hm;omega
   intro u hu
   simp only [seed,_j246,List.mem_flatten,List.mem_map] at hu
   obtain ⟨l,⟨b,_,rfl⟩,hul⟩:=hu
   cases b <;> simp at hul <;> rcases hul with rfl | rfl <;> omega
 have hF_eq : F x =
     _j33 (dimOf L seed).d (dimOf L seed).t
       (buildW (dimOf L seed).D (dimOf L seed).t (_q1 L seed)):=by
   simp only [F,_j145]
   have ha_eq : max seed.length cMax=_j67 L seed:=(_j228 L seed).symm
   rw [show _j246 K x=seed from rfl,ha_eq,_j255 L seed,_j268]
   rfl
 rw [hF_eq]
 have hd2 : 2 ≤ (dimOf L seed).d:=by
   have:=(dimOf L seed).t_ge10;have:=(dimOf L seed).D_ge32;unfold DimParams.d;nlinarith
 have ht2 : 2 ≤ (dimOf L seed).t:=by have:=(dimOf L seed).t_ge10;omega
 calc OMA.S_pcp_three_pairs.HasSolution
         (_j33 (dimOf L seed).d (dimOf L seed).t
           (buildW (dimOf L seed).D (dimOf L seed).t (_q1 L seed)))
     ↔ ∃ v,_j14 (dimOf L seed).d (dimOf L seed).t
         (buildW (dimOf L seed).D (dimOf L seed).t (_q1 L seed)) v :=
       _j212 hd2 ht2 _
   _ ↔ LHits L 0 seed:=(_j204 L seed hseed_lt).symm
   _ ↔ LabelHits M_lbl 0 seed:=(_j205 M_lbl 0 seed hseed_lt).symm
   _ ↔ TagFires T 0 (_j6 z blockF++blockZ):=by
       rw [hseed_eq];exact (_j162 T _).symm
   _ ↔ AffineStops M z:=by
       have hinit : TagFires T 0 (blockI M.m++_j6 z blockF) ↔
           TagFires T 0 (_j6 z blockF++blockZ):=by
         have h1:=_j10 T 0 (blockI M.m) (_j6 z blockF)
         rw [_j182 M] at h1
         simp only [Bool.false_eq_true,false_or,zero_add] at h1
         have hlenI : (blockI M.m).length=5*M.m:=_j11 (5*M.m) 4
         rw [hlenI] at h1
         rw [h1]
         apply _j31 T
         change (5*M.m) % (5*M.m)=0 % (5*M.m)
         simp
       exact hinit.symm.trans (_j147 M z).symm
   _ ↔ (c.eval 0).Dom:=hM_iff c
end PCP3Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_pcp_three_pairs.main) :=
  PCP3Disproof.not_computable_pcp3
