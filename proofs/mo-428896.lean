import OMAStatements.S_mo_428896
namespace Mo428896Proof
open OMA.S_mo_428896
noncomputable section Core
private theorem cb(a b:Nat)(h:a≠b:=by omega):a≠b:=h
variable {U:Type} {R:U->U->Prop}
private abbrev aa:=Formula.mem
private abbrev ad:=Formula.eq
private abbrev ae:=Formula.imp
private abbrev af:=Formula.all
private abbrev ah:=Formula
private abbrev ai:=@fIsOrdPair
private abbrev aj:=@fIsSet
private abbrev ak:=@fIsSucc
private abbrev al:=@fand
private abbrev an:=@fex
private abbrev aq:=@IsSet
private abbrev au:=@MapsTo
private abbrev ay:=@IsFunc
private abbrev az:=@Classical.choose_spec
private abbrev aA:=@Classical.choose
private abbrev aB:=@Classical.byContradiction
private abbrev aD:=@False.elim
private abbrev aE:=@IsOrdinal
private abbrev aF:=@IsIntFormula
private abbrev aG:=@and_congr_right
private abbrev aH:=@imp_congr_right
private abbrev aI:=@forall_congr'
private abbrev aJ:=@exists_congr
private abbrev aK:=@OccursFree
private abbrev aL:=@IsOrdPair
private abbrev aM:=@IsSingleton
private abbrev aN:=@FormulaOccursFree
private abbrev aO:=@Nat.le_trans
private abbrev aP:=@Nat.le_max_right
private abbrev aQ:=@Iff.rfl
private abbrev aR:=@Or.inl
private abbrev aU:=@Or.inr
private def ic(d:U):Nat->U:=fun _=>d
private def bp(d:U):List U->Nat->U
 | [],_=>d
 | a :: _,0=>a
 | _ :: as,k+1=>bp d as k
private def gk{α:Type}(P:Prop)(t:P->α)(e: ¬P->α):α:= @dite α P (Classical.propDecidable P) t e
private theorem bG{α:Type}{P:Prop}{t:P->α}{e: ¬P->α}(h:P):
 gk P t e=t h:= @dif_pos P (Classical.propDecidable P) h α t e
private theorem e6{α:Type}(N:Nat->α)(i:Nat)(a:α):updateEnv N i a i=a:=if_pos rfl
private theorem d4{α:Type}(N:Nat->α){i j:Nat}(a:α)(h:j≠i):updateEnv N i a j=N j:=if_neg h
private def gX:ah->Nat
 | Formula.mem i j=>max i j+1
 | Formula.eq i j=>max i j+1
 | Formula.bot=>0
 | Formula.imp Z ψ=>max (gX Z) (gX ψ)
 | Formula.all i Z=>max (i+1) (gX Z)
private theorem hN: ∀ (Z:ah) {v:Nat},gX Z≤v → ¬aN v Z
 | Formula.mem i j,v,h,hf=>by
  dsimp [gX]at h;rcases hf with rfl|rfl<;> omega
 | Formula.eq i j,v,h,hf=>by
  dsimp [gX]at h;rcases hf with rfl|rfl<;> omega
 | Formula.bot,_,_,hf=>hf
 | Formula.imp Z ψ,v,h,hf=>by
  dsimp [gX]at h;rcases hf with h1|h2
  · exact hN Z (aO (Nat.le_max_left _ _) h) h1
  · exact hN ψ (aO (aP _ _) h) h2
 | Formula.all i Z,v,h,hf=>by
  dsimp [gX]at h;exact hN Z (aO (aP _ _) h) hf.2
private theorem gL(Z ψ:ah)(N:Nat->U):
 EvalFormula R (for_ Z ψ) N↔ (EvalFormula R Z N∨EvalFormula R ψ N):=by
 dsimp [for_,fnot,EvalFormula];constructor
 · intro h
   by_cases hp:EvalFormula R Z N
   · exact aR hp
   · exact aU (h hp)
 · intro h y6;exact h.elim (fun hp=>aD (y6 hp)) id
private theorem aZ(Z ψ:ah)(N:Nat->U):
 EvalFormula R (al Z ψ) N↔ (EvalFormula R Z N∧EvalFormula R ψ N):=by
 dsimp [al,fand,fnot,EvalFormula];constructor
 · intro h;exact⟨aB (fun h1=>h (fun hp=>aD (h1 hp))),aB (fun h2=>h (fun _=>h2))⟩
 · exact fun⟨h1,h2⟩ h=>h h1 h2
private theorem d9(Z ψ:ah)(N:Nat->U):
 EvalFormula R (fiff Z ψ) N↔ (EvalFormula R Z N↔EvalFormula R ψ N):=by
 rw [fiff,aZ];exact⟨fun⟨h1,h2⟩=> ⟨h1,h2⟩,fun h=> ⟨h.mp,h.mpr⟩⟩
private theorem a9(i:Nat)(Z:ah)(N:Nat->U):
 EvalFormula R (an i Z) N↔ ∃a:U,EvalFormula R Z (updateEnv N i a):=by
 dsimp [an,fex,fnot,EvalFormula];constructor
 · intro h;exact aB (fun p3=>h (fun a ha=>p3 ⟨a,ha⟩))
 · exact fun⟨a,ha⟩ h=>h a ha
private theorem ct{x w:Nat}{N:Nat->U}(h:w≠x:=by omega):EvalFormula R (aj x w) N↔aq R (N x):=by
 rw [aj,fIsSet,a9];constructor
 · rintro⟨a,ha⟩;dsimp [EvalFormula]at ha;rw [e6,d4 _ _ h.symm]at ha;exact⟨a,ha⟩
 · rintro⟨a,ha⟩;refine⟨a,?_⟩
   dsimp [EvalFormula];rw [e6,d4 _ _ h.symm];exact ha
private theorem kC{e z:Nat}{N:Nat->U}(h:z≠e:=by omega):
 EvalFormula R (fIsEmpty e z) N↔IsEmpty R (N e):=by
 dsimp [fIsEmpty,IsEmpty,fnot,EvalFormula];constructor
 · intro he a;have ha:=he a;rw [e6,d4 _ _ h.symm]at ha;exact ha
 · intro he a;rw [e6,d4 _ _ h.symm];exact he a
private theorem fH{a b p z:Nat}(hza:z≠a) (hzb:z≠b) (hzp:z≠p) (N:Nat->U):
 EvalFormula R (fIsUnordPair a b p z) N↔IsUnordPair R (N a) (N b) (N p):=by
 dsimp [fIsUnordPair,IsUnordPair,EvalFormula];constructor
 · intro h u;have hu:=h u;rw [d9,gL]at hu;dsimp [EvalFormula]at hu
   rw [e6,d4 _ _ hzp.symm,d4 _ _ hza.symm,d4 _ _ hzb.symm]at hu;exact hu
 · intro h u;rw [d9,gL];dsimp [EvalFormula];rw [e6,d4 _ _ hzp.symm,d4 _ _ hza.symm,d4 _ _ hzb.symm]
   exact h u
private theorem fy(a s:U):IsUnordPair R a a s↔aM R a s:=
 ⟨fun h z=> (h z).trans ⟨fun h=>h.elim id id,fun h=>aR h⟩,fun h z=> (h z).trans ⟨fun h=>aR h,fun
   h=>h.elim id id⟩⟩
private theorem bv{a b p s t z:Nat}{N:Nat->U}
 (hsa:s≠a:=by omega) (hsb:s≠b:=by omega) (hsp:s≠p:=by omega)
 (hta:t≠a:=by omega) (htb:t≠b:=by omega) (htp:t≠p:=by omega)
 (hts:t≠s:=by omega) (hza:z≠a:=by omega) (hzb:z≠b:=by omega)
 (hzp:z≠p:=by omega) (rf:z≠s:=by omega) (y7:z≠t:=by omega):
 EvalFormula R (ai a b p s t z) N↔aL R (N a) (N b) (N p):=by
 rw [ai,fIsOrdPair,a9];constructor
 · rintro⟨us,Bn⟩;rw [a9]at Bn;obtain⟨ut,hut⟩:=Bn
   rw [aZ,aZ,fH hza hza rf,fH hza hzb y7,fH rf y7 hzp]at hut
   rw [d4 _ _ hta.symm,d4 _ _ hsa.symm,d4 _ _ hts.symm,e6]at hut
   rw [d4 _ _ htb.symm,d4 _ _ hsb.symm,e6,d4 _ _ htp.symm,d4 _ _ hsp.symm]at hut
   exact⟨us,ut,(fy _ _).mp hut.1,hut.2.1,hut.2.2⟩
 · rintro⟨us,ut,h1,h2,h3⟩;refine⟨us,?_⟩
   rw [a9];refine⟨ut,?_⟩
   rw [aZ,aZ,fH hza hza rf,fH hza hzb y7,fH rf y7 hzp]
   rw [d4 _ _ hta.symm,d4 _ _ hsa.symm,d4 _ _ hts.symm,e6,d4 _ _ htb.symm,d4 _ _ hsb.symm,
    e6,d4 _ _ htp.symm,d4 _ _ hsp.symm]
   exact⟨(fy _ _).mpr h1,h2,h3⟩
private theorem cL{x y z:Nat}{N:Nat->U}(hzx:z≠x:=by omega) (hzy:z≠y:=by omega):
 EvalFormula R (ak x y z) N↔IsSucc R (N x) (N y):=by
 dsimp [ak,fIsSucc,IsSucc,EvalFormula];constructor
 · intro h u;have hu:=h u;rw [d9,gL]at hu;dsimp [EvalFormula]at hu
   rw [e6,d4 _ _ hzy.symm,d4 _ _ hzx.symm]at hu;exact hu
 · intro h u;rw [d9,gL];dsimp [EvalFormula];rw [e6,d4 _ _ hzy.symm,d4 _ _ hzx.symm];exact h u
private theorem jv: ∀ (Z:ah) {qG qJ:Nat->U},(∀v,aN v Z->qG v=qJ v) →
 (EvalFormula R Z qG↔EvalFormula R Z qJ)
 | Formula.mem i j,qG,qJ,h=>by
  dsimp [EvalFormula];rw [h i (aR rfl),h j (aU rfl)]
 | Formula.eq i j,qG,qJ,h=>by
  dsimp [EvalFormula];rw [h i (aR rfl),h j (aU rfl)]
 | Formula.bot,_,_,_=>aQ
 | Formula.imp Z ψ,qG,qJ,h=>by
  dsimp [EvalFormula];rw [jv Z (fun v hv=>h v (aR hv)),jv ψ (fun v hv=>h v (aU hv))]
 | Formula.all i Z,qG,qJ,h=>by
  dsimp [EvalFormula];refine⟨fun h1 a=>?_,fun h2 a=>?_⟩
  · exact(jv Z (fun v hv=>by
     by_cases y8:v=i
     · subst y8;simp [updateEnv]
     · simp [updateEnv,y8,h v ⟨y8,hv⟩])).mp (h1 a)
  · exact(jv Z (fun v hv=>by
     by_cases y8:v=i
     · subst y8;simp [updateEnv]
     · simp [updateEnv,y8,h v ⟨y8,hv⟩])).mpr (h2 a)
private theorem eJ(hMK:ModelsMK R)(ψ:ah)(N:Nat->U):
 ∃C:U, ∀z:U,R z C↔ (aq R z∧EvalFormula R ψ (updateEnv N 0 z)):=by
 let c:Nat:=max 1 (gX ψ);let w:Nat:=c+1
 have Ih:c≠0:=Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.zero_lt_one) (Nat.le_max_left _ _))
 have hxw: (0:Nat)≠w:=Ne.symm (Nat.succ_ne_zero c);have J7:c≠w:=Nat.ne_of_lt (Nat.lt_succ_self c)
 have Ii: ¬aN c ψ:=hN ψ (aP _ _);have h:=hMK.2 ψ c 0 w N Ih hxw J7 Ii;rw [fComp,a9]at h
 obtain⟨C,hC⟩:=h;refine⟨C,fun z=>?_⟩
 have hz:=hC z;rw [d9,aZ,ct hxw.symm]at hz;dsimp [EvalFormula]at hz;rw [e6,d4 _ _ Ih,e6]at hz
 have qF:EvalFormula R ψ (updateEnv (updateEnv N c C) 0 z)↔EvalFormula R ψ (updateEnv N 0 z):=by
  refine jv ψ (fun v hv=>?_)
  by_cases Ij:v=0
  · subst Ij;simp [updateEnv]
  · have J8:v≠c:=fun he=>Ii (he ▸ hv);simp [updateEnv,Ij,J8]
 exact hz.trans (aG (fun _=>qF))
private theorem pe(hMK:ModelsMK R){X Y:U}(h: ∀z,R z X↔R z Y):X=Y:=by
 have rQ:=hMK.1 axExt (by simp [finiteMKAxioms]) (ic X) X Y;dsimp [EvalFormula]at rQ
 rw [d4 _ _ (by omega: (0:Nat)≠1),e6,e6]at rQ;apply rQ;intro z;rw [d9];dsimp [EvalFormula]
 simp [updateEnv];exact h z
private theorem pg(hMK:ModelsMK R){X:U}(p3: ∃z,R z X): ∃z,R z X∧ ∀w,R w z → ¬R w X:=by
 have rQ:=hMK.1 axReg (by simp [finiteMKAxioms]) (ic X) X;dsimp [EvalFormula]at rQ
 have h1:EvalFormula R (an 1 (aa 1 0)) (updateEnv (ic X) 0 X):=by
  rw [a9];obtain⟨z,hz⟩:=p3;refine⟨z,?_⟩
  dsimp [EvalFormula];simp [updateEnv];exact hz
 have h2:=rQ h1;rw [a9]at h2;obtain⟨z,hz⟩:=h2;rw [aZ]at hz;refine⟨z,?_,?_⟩
 · have Ey:=hz.1;dsimp [EvalFormula]at Ey;simp [updateEnv]at Ey;exact Ey
 · intro w hw;have Ez:=hz.2 w;dsimp [fnot,EvalFormula]at Ez;simp [updateEnv]at Ez;exact Ez hw
private theorem nq(hMK:ModelsMK R){a b:U}(ha:aq R a) (hb:aq R b): ∃p,aq R p∧IsUnordPair R a b p:=by
 have rQ:=hMK.1 axPair (by simp [finiteMKAxioms]) (ic a) a b;dsimp [EvalFormula]at rQ
 have qh:EvalFormula R (aj 0 4) (updateEnv (updateEnv (ic a) 0 a) 1 b):=by
  rw [ct];simp [updateEnv];exact ha
 have rL:EvalFormula R (aj 1 4) (updateEnv (updateEnv (ic a) 0 a) 1 b):=by
  rw [ct];simp [updateEnv];exact hb
 have hp:=rQ qh rL;rw [a9]at hp;obtain⟨p,hp⟩:=hp
 rw [aZ,ct,fH (by omega) (by omega) (by omega)]at hp;simp [updateEnv]at hp;exact⟨p,hp.1,hp.2⟩
private theorem n5(hMK:ModelsMK R){a:U}(ha:aq R a): ∃u,aq R u∧ ∀z,R z u↔ ∃y,R y a∧R z y:=by
 have rQ:=hMK.1 axUnion (by simp [finiteMKAxioms]) (ic a) a;dsimp [EvalFormula]at rQ
 have qh:EvalFormula R (aj 0 4) (updateEnv (ic a) 0 a):=by rw [ct];simp [updateEnv];exact ha
 have hu:=rQ qh;rw [a9]at hu;obtain⟨u,hu⟩:=hu;rw [aZ,ct]at hu
 refine⟨u,by simpa [updateEnv] using hu.1,fun z=>?_⟩
 have hz:=hu.2 z;rw [d9,a9]at hz;refine⟨fun h=>?_,fun⟨y,v9,hzy⟩=>?_⟩
 · have h':=hz.mp (by simpa [EvalFormula,updateEnv] using h);obtain⟨y,hy⟩:=h';rw [aZ]at hy
   dsimp [EvalFormula]at hy;simp [updateEnv]at hy;exact⟨y,hy.1,hy.2⟩
 · have h':=hz.mpr ⟨y,by
    rw [aZ];dsimp [EvalFormula];simp [updateEnv];exact⟨v9,hzy⟩⟩
   simpa [EvalFormula,updateEnv] using h'
private theorem oT(hMK:ModelsMK R){a:U}(ha:aq R a):
 ∃p,aq R p∧ ∀z,R z p↔ (aq R z∧ ∀w,R w z->R w a):=by
 have rQ:=hMK.1 axPow (by simp [finiteMKAxioms]) (ic a) a;dsimp [EvalFormula]at rQ
 have qh:EvalFormula R (aj 0 4) (updateEnv (ic a) 0 a):=by rw [ct];simp [updateEnv];exact ha
 have hp:=rQ qh;rw [a9]at hp;obtain⟨p,hp⟩:=hp;rw [aZ,ct]at hp
 refine⟨p,by simpa [updateEnv] using hp.1,fun z=>?_⟩
 have hz:=hp.2 z;rw [d9,aZ,ct]at hz;dsimp [EvalFormula]at hz;simp [updateEnv]at hz;exact hz
private theorem nS(hMK:ModelsMK R)(d:U): ∃w,aq R w∧IsInductive R w:=by
 have rQ:=hMK.1 axInf (by simp [finiteMKAxioms]) (ic d);rw [axInf,a9]at rQ;obtain⟨w,hw⟩:=rQ
 rw [aZ,ct,aZ,a9]at hw;obtain⟨yv,⟨e,he⟩,hstep⟩:=hw;rw [aZ,kC]at he
 dsimp [EvalFormula]at he;simp [updateEnv]at yv he;refine⟨w,yv,⟨e,he.1,he.2⟩,fun x hx=>?_⟩
 have h1:=hstep x;dsimp [EvalFormula]at h1;have h2:=h1 (by simpa [updateEnv] using hx);rw [a9]at h2
 obtain⟨y,hy⟩:=h2;rw [aZ,cL]at hy;dsimp [EvalFormula]at hy;simp [updateEnv]at hy;exact⟨y,hy.1,hy.2⟩
private theorem oA(hMK:ModelsMK R)(F a:U)(ha:aq R a)
 (xq: ∀x pF pG qa qb,R x a->aL R x pF qa->R qa F → aL R x pG qb->R qb F->pF=pG): ∃b,aq R b∧
  ∀y,R y b↔ (aq R y∧ ∃x p,R x a∧aL R x y p∧R p F):=by
 have rQ:=hMK.1 axRepl (by simp [finiteMKAxioms]) (ic a) F a;dsimp [EvalFormula]at rQ
 have qh:EvalFormula R (aj 1 10) (updateEnv (updateEnv (ic a) 0 F) 1 a):=by
  rw [ct];simp [updateEnv];exact ha
 have EA:=fun x pF pG qa qb
  (hx:R (updateEnv (updateEnv (updateEnv (updateEnv (updateEnv
   (updateEnv (updateEnv (ic a) 0 F) 1 a) 2 x) 3 pF) 4 pG) 5 qa) 6 qb 2)
   (updateEnv (updateEnv (updateEnv (updateEnv (updateEnv
    (updateEnv (updateEnv (ic a) 0 F) 1 a) 2 x) 3 pF) 4 pG) 5 qa) 6 qb 1))
  (qK:EvalFormula R (ai 2 3 5 7 8 9) (updateEnv (updateEnv (updateEnv (updateEnv (updateEnv
    (updateEnv (updateEnv (ic a) 0 F) 1 a) 2 x) 3 pF) 4 pG) 5 qa) 6 qb))
  (h1:R (updateEnv (updateEnv (updateEnv (updateEnv (updateEnv
   (updateEnv (updateEnv (ic a) 0 F) 1 a) 2 x) 3 pF) 4 pG) 5 qa) 6 qb 5)
   (updateEnv (updateEnv (updateEnv (updateEnv (updateEnv
    (updateEnv (updateEnv (ic a) 0 F) 1 a) 2 x) 3 pF) 4 pG) 5 qa) 6 qb 0))
  (tj:EvalFormula R (ai 2 4 6 7 8 9) (updateEnv (updateEnv (updateEnv (updateEnv (updateEnv
    (updateEnv (updateEnv (ic a) 0 F) 1 a) 2 x) 3 pF) 4 pG) 5 qa) 6 qb))
  (h2:R (updateEnv (updateEnv (updateEnv (updateEnv (updateEnv
   (updateEnv (updateEnv (ic a) 0 F) 1 a) 2 x) 3 pF) 4 pG) 5 qa) 6 qb 6)
   (updateEnv (updateEnv (updateEnv (updateEnv (updateEnv
    (updateEnv (updateEnv (ic a) 0 F) 1 a) 2 x) 3 pF) 4 pG) 5 qa) 6 qb 0))=>by
  rw [bv]at qK tj;simp [updateEnv]at hx qK h1 tj h2 ⊢;exact xq x pF pG qa qb hx qK h1 tj h2
 have hb:=rQ qh EA;rw [a9]at hb;obtain⟨b,hb⟩:=hb;rw [aZ,ct]at hb
 refine⟨b,by simpa [updateEnv] using hb.1,fun y=>?_⟩
 have hy:=hb.2 y;rw [d9,aZ,ct,a9]at hy;refine⟨fun h=>?_,fun⟨rh,x,p,p9,pL,sZ⟩=>?_⟩
 · have h':=hy.mp (by simpa [EvalFormula,updateEnv] using h)
   refine⟨by simpa [updateEnv] using h'.1,?_⟩
   obtain⟨x,hx⟩:=h'.2;rw [a9]at hx;obtain⟨p,hp⟩:=hx;rw [aZ,aZ,bv]at hp
   dsimp [EvalFormula]at hp;simp [updateEnv]at hp;exact⟨x,p,hp.1,hp.2.1,hp.2.2⟩
 · have y9:=hy.mpr (by
    refine⟨by simpa [updateEnv] using rh,x,?_⟩
    rw [a9];refine⟨p,?_⟩
    rw [aZ,aZ,bv];dsimp [EvalFormula];simp [updateEnv];exact⟨p9,pL,sZ⟩)
   simpa [EvalFormula,updateEnv] using y9
private theorem nK(hMK:ModelsMK R)(d:U): ∃C, ∀x,aq R x->(∃y,R y x) →
  ∃y,R y x∧ ∀z p,aL R x z p->(R p C↔z=y):=by
 have rQ:=hMK.1 axChoice (by simp [finiteMKAxioms]) (ic d);rw [axChoice,a9]at rQ;obtain⟨C,hC⟩:=rQ
 refine⟨C,fun x sV p3=>?_⟩
 have h1:=hC x;dsimp [EvalFormula]at h1
 have hprem:EvalFormula R (al (aj 1 8) (an 2 (aa 2 1)))
  (updateEnv (updateEnv (ic d) 0 C) 1 x):=by
  rw [aZ,ct,a9];obtain⟨y,hy⟩:=p3;refine⟨by simpa [updateEnv] using sV,y,?_⟩
  dsimp [EvalFormula];simp [updateEnv];exact hy
 have h2:=h1 hprem;rw [a9]at h2;obtain⟨y,hy⟩:=h2;rw [aZ]at hy
 refine⟨y,by simpa [EvalFormula,updateEnv] using hy.1,fun z p pL=>?_⟩
 have h3:=hy.2 z p;dsimp [EvalFormula]at h3
 have hp':EvalFormula R (ai 1 3 4 5 6 7)
  (updateEnv (updateEnv (updateEnv (updateEnv (updateEnv (ic d) 0 C) 1 x) 2 y) 3 z) 4 p):=by
  rw [bv];simpa [updateEnv] using pL
 have h4:=h3 hp';rw [d9]at h4;dsimp [EvalFormula]at h4;simp [updateEnv]at h4;exact h4
private theorem nT(hMK:ModelsMK R)(a C:U)(ha:aq R a): ∃b,aq R b∧ ∀z,R z b↔ (R z a∧R z C):=by
 have hF: ∃F, ∀p,R p F↔(aq R p∧ ∃x,R x C∧aL R x x p):=by
  let ψ:ah:=an 2 (al (aa 2 1) (ai 2 2 0 3 4 5));obtain⟨F,hF⟩:=eJ hMK ψ (bp a [a,C])
  refine⟨F,fun p=> (hF p).trans (aG fun _=>?_)⟩
  rw [a9];constructor
  · rintro⟨x,hx⟩;rw [aZ,bv]at hx;dsimp [EvalFormula]at hx;simp [updateEnv,bp]at hx
    exact⟨x,hx.1,hx.2⟩
  · rintro⟨x,Bo,pL⟩;refine⟨x,?_⟩
    rw [aZ,bv];dsimp [EvalFormula];simp [updateEnv,bp];exact⟨Bo,pL⟩
 obtain⟨F,hF⟩:=hF
 have sng_eq: ∀u v s,aM R u s->aM R v s->u=v:=fun u v s hu hv=> (hv u).mp ((hu u).mpr rfl)
 have tk: ∀pH qS pD p,aL R pH qS p->aL R pD pD p →
  pH=pD∧qS=pD:=by
  rintro pH qS pD p ⟨qi,s5,rj,s9,qu⟩ ⟨rq,tl,tJ,tK,qv⟩
  have zb:s5=rq∨s5=tl:= (qv s5).mp ((qu s5).mpr (aU rfl))
  have zc:qi=rq∨qi=tl:= (qv qi).mp ((qu qi).mpr (aR rfl));have wa:aM R pD tl:= (fy _ _).mp tK
  have hu:pH=pD:=by
   rcases zc with rfl|rfl
   · exact sng_eq pH pD qi rj tJ
   · exact sng_eq pH pD qi rj wa
  have hv:qS=pD:=by
   rcases zb with rfl|rfl
   · exact(tJ qS).mp ((s9 qS).mpr (aU rfl))
   · exact(wa qS).mp ((s9 qS).mpr (aU rfl))
  exact⟨hu,hv⟩
 have xq: ∀x pF pG qa qb,R x a->aL R x pF qa->R qa F →
  aL R x pG qb->R qb F->pF=pG:=by
  intro x pF pG qa qb _ qK h1 tj h2;obtain⟨_,pH,_,EB⟩:= (hF qa).mp h1
  obtain⟨_,pD,_,J9⟩:= (hF qb).mp h2;obtain⟨h1a,rfl⟩:=tk x pF pH qa qK EB
  obtain⟨Ka,rfl⟩:=tk x pG pD qb tj J9;exact h1a.symm.trans Ka
 obtain⟨b,qW,hb⟩:=oA hMK F a ha xq;refine⟨b,qW,fun z=> (hb z).trans ?_⟩
 constructor
 · rintro⟨_,x,p,p9,pL,sZ⟩;obtain⟨_,u,Kb,qm⟩:= (hF p).mp sZ;obtain⟨rfl,rfl⟩:=tk x z u p pL qm
   exact⟨p9,Kb⟩
 · rintro⟨p9,Bo⟩;have sV:aq R z:= ⟨a,p9⟩;obtain⟨s,Il,hs⟩:=nq hMK sV sV
   obtain⟨p,qT,hp⟩:=nq hMK Il Il;have Io:aL R z z p:=⟨s,s,(fy _ _).mp hs,hs,hp⟩
   exact⟨sV,z,p,p9,Io,(hF p).mpr ⟨qT,z,Bo,Io⟩⟩
private def bi(U:Type)(R:U->U->Prop):Type:=Subtype (fun _ :U=>ModelsMK R)
variable (M:bi U R)
private theorem jK(M:bi U R){X Y:U}(h: ∀z,R z X↔R z Y):X=Y:=pe M.2 h
private theorem nH(M:bi U R){X:U}(p3: ∃z,R z X): ∃z,R z X∧ ∀w,R w z → ¬R w X:=pg M.2 p3
private def gr(a b:U):U:=gk (aq R a∧aq R b) (fun h=>aA (nq M.2 h.1 h.2)) (fun _=>M.1)
private theorem kR{a b:U}(ha:aq R a)(hb:aq R b):aq R (gr M a b)∧IsUnordPair R a b (gr M a b):=by
 have h:aq R a∧aq R b:= ⟨ha,hb⟩;simpa [gr,bG h] using az (nq M.2 ha hb)
private theorem dv{a b:U}(ha:aq R a)(hb:aq R b):aq R (gr M a b):= (kR M ha hb).1
private theorem bX{a b z:U}(ha:aq R a)(hb:aq R b):R z (gr M a b)↔ (z=a∨z=b):= (kR M ha hb).2 z
private def lQ(a:U):U:=gr M a a
private theorem cT{a:U}(ha:aq R a):aq R (lQ M a):=dv M ha ha
private theorem dq{a z:U}(ha:aq R a):
 R z (lQ M a)↔z=a:= (bX M ha ha).trans ⟨fun h=>h.elim id id,fun h=>aR h⟩
private theorem oU{a:U}(ha:aq R a):aM R a (lQ M a):=fun _=>dq M ha
private theorem ch(M:bi U R)(x:U): ¬R x x:=by
 intro h;have hs:aq R x:= ⟨x,h⟩;obtain⟨z,hz,xH⟩:=nH M ⟨x,(dq M hs).mpr rfl⟩
 have hzx:z=x:= (dq M hs).mp hz;subst hzx;exact xH z h ((dq M hs).mpr rfl)
private theorem fY(M:bi U R){x y:U}(h1:R x y)(h2:R y x):False:=by
 have hx:aq R x:= ⟨y,h1⟩;have hy:aq R y:= ⟨x,h2⟩
 obtain⟨z,hz,xH⟩:=nH M ⟨x,(bX M hx hy).mpr (aR rfl)⟩;rcases(bX M hx hy).mp hz with rfl|rfl
 · exact xH y h2 ((bX M hx hy).mpr (aU rfl))
 · exact xH x h1 ((bX M hx hy).mpr (aR rfl))
private def dc(a b:U):U:=gr M (lQ M a) (gr M a b)
private theorem bt{a b:U}(ha:aq R a)(hb:aq R b):aq R (dc M a b):=dv M (cT M ha) (dv M ha hb)
private theorem a8{a b:U}(ha:aq R a)(hb:aq R b):aL R a b (dc M a b):=
 ⟨lQ M a,gr M a b,oU M ha,(kR M ha hb).2,(kR M (cT M ha) (dv M ha hb)).2⟩
private theorem b5{a b p:U}(h:aL R a b p):aq R a∧aq R b:=by
 obtain⟨s,t,hs,ht,_⟩:=h;exact⟨⟨s,(hs a).mpr rfl⟩,⟨t,(ht b).mpr (aU rfl)⟩⟩
private theorem bB{a b p:U}(h:aL R a b p):p=dc M a b:=by
 obtain⟨ha,hb⟩:=b5 h;obtain⟨s,t,hs,ht,hp⟩:=h
 have hs':s=lQ M a:=jK M (fun z=> (hs z).trans (dq M ha).symm)
 have ht':t=gr M a b:=jK M (fun z=> (ht z).trans (bX M ha hb).symm);subst hs';subst ht'
 exact jK M (fun z=> (hp z).trans (bX M (cT M ha) (dv M ha hb)).symm)
private theorem bo(M:bi U R){pM qd pP qj p:U}(h1:aL R pM qd p) (h2:aL R pP qj p):pM=pP∧qd=qj:=by
 obtain⟨qi,s5,rj,s9,qu⟩:=h1;obtain⟨rq,tl,tJ,tK,qv⟩:=h2
 have EC:qi=rq∨qi=tl:= (qv qi).mp ((qu qi).mpr (aR rfl))
 have ha:pM=pP:=by
  rcases EC with rfl|rfl
  · exact(tJ pM).mp ((rj pM).mpr rfl)
  · have h21:pP=pM:= (rj pP).mp ((tK pP).mpr (aR rfl));exact h21.symm
 subst ha;have hs_eq:qi=rq:=jK M (fun z=> (rj z).trans (tJ z).symm);subst hs_eq
 by_cases qr:qd=pM
 · subst qr
   have ED:s5=qi:=jK M (fun z=> (s9 z).trans
    ((Iff.intro (fun h=>h.elim id id) (fun h=>aR h)).trans (rj z).symm))
   have EE:tl=qi:=by
    rcases(qu tl).mp ((qv tl).mpr (aU rfl)) with h|h
    · exact h
    · exact h.trans ED
   exact⟨rfl,((rj qj).mp (EE ▸ (tK qj).mpr (aU rfl))).symm⟩
 · have ht1_ne:s5≠qi:=fun he=>qr ((rj qd).mp (he ▸ (s9 qd).mpr (aU rfl)))
   have EF:s5=tl:=by
    rcases(qv s5).mp ((qu s5).mpr (aU rfl)) with h|h
    · exact aD (ht1_ne h)
    · exact h
   subst EF;rcases(tK qd).mp ((s9 qd).mpr (aU rfl)) with h|h
   · exact aD (qr h)
   · exact⟨rfl,h⟩
private theorem fZ{pM qd pP qj:U}(ta:aq R pM) (uY:aq R qd) (tb:aq R pP) (uZ:aq R qj)
 (h:dc M pM qd=dc M pP qj):pM=pP∧qd=qj:=bo M (a8 M ta uY) (h ▸ a8 M tb uZ)
private def bg:U:=aA (az (nS M.2 M.1)).2.1
private theorem jc:IsEmpty R (bg M)∧aq R (bg M):=by
 let hw:=az (nS M.2 M.1);have he:=az hw.2.1;exact⟨he.1,⟨aA (nS M.2 M.1),he.2⟩⟩
private theorem bn:aq R (bg M):= (jc M).2
private theorem bE(z:U): ¬R z (bg M):= (jc M).1 z
private theorem di(e:U):IsEmpty R e↔e=bg M:=⟨fun h=>jK M (fun z=> ⟨fun hz=>aD (h z hz),
  fun hz=>aD (bE M z hz)⟩),fun h=>h ▸ (jc M).1⟩
private def f9(a:U):U:=gk (aq R a) (fun h=>aA (n5 M.2 h)) (fun _=>bg M)
private theorem mV{a:U}(ha:aq R a):aq R (f9 M a)∧ ∀z,R z (f9 M a)↔ ∃y,R y a∧R z y:=by
 simpa [f9,bG ha] using az (n5 M.2 ha)
private theorem dN{a:U}(ha:aq R a):aq R (f9 M a):=(mV M ha).1
private theorem db{a z:U}(ha:aq R a):R z (f9 M a)↔ ∃y,R y a∧R z y:= (mV M ha).2 z
private def ga(a b:U):U:=f9 M (gr M a b)
private theorem cD{a b:U}(ha:aq R a)(hb:aq R b):aq R (ga M a b):=dN M (dv M ha hb)
private theorem cC{a b z:U}(ha:aq R a)(hb:aq R b):R z (ga M a b)↔ (R z a∨R z b):=by
 rw [ga,db M (dv M ha hb)];constructor
 · rintro⟨y,hy,hz⟩;rcases(bX M ha hb).mp hy with rfl|rfl
   · exact aR hz
   · exact aU hz
 · rintro(hz|hz)
   · exact⟨a,(bX M ha hb).mpr (aR rfl),hz⟩
   · exact⟨b,(bX M ha hb).mpr (aU rfl),hz⟩
private def bf(x:U):U:=ga M x (lQ M x)
private theorem cp{x:U}(hx:aq R x):aq R (bf M x):=cD M hx (cT M hx)
private theorem a5{x z:U}(hx:aq R x):R z (bf M x)↔ (R z x∨z=x):=
 (cC M hx (cT M hx)).trans (or_congr_right (dq M hx))
private theorem bN{x y:U}(hx:aq R x):IsSucc R x y↔y=bf M x:=
 ⟨fun h=>jK M (fun z=> (h z).trans (a5 M hx).symm),fun h _=>h ▸ a5 M hx⟩
private def dk(a:U):U:=gk (aq R a) (fun h=>aA (oT M.2 h)) (fun _=>bg M)
private theorem mY{a:U}(ha:aq R a):aq R (dk M a)∧ ∀z,R z (dk M a)↔ (aq R z∧ ∀w,R w z->R w a):=by
 simpa [dk,bG ha] using az (oT M.2 ha)
private theorem cQ{a:U}(ha:aq R a):aq R (dk M a):=(mY M ha).1
private theorem cc{a z:U}(ha:aq R a):R z (dk M a)↔ (aq R z∧ ∀w,R w z->R w a):= (mY M ha).2 z
private def ja(a C:U):U:=gk (aq R a) (fun h=>aA (nT M.2 a C h)) (fun _=>bg M)
private theorem fJ{a:U}(C:U)(ha:aq R a):aq R (ja M a C):=by
 have:=az (nT M.2 a C ha);simpa [ja,bG ha] using this.1
private theorem dd{a C z:U}(ha:aq R a):R z (ja M a C)↔ (R z a∧R z C):=by
 have:=az (nT M.2 a C ha);simpa [ja,bG ha] using this.2 z
private theorem lb(M:bi U R){a b:U}(hb:aq R b)(h: ∀z,R z a->R z b):aq R a:=by
 have rH:a=ja M b a:=jK M (fun z=> ⟨fun hz=> (dd M hb).mpr ⟨h z hz,hz⟩,
   fun hz=> ((dd M hb).mp hz).2⟩)
 exact rH ▸ fJ M a hb
private theorem dx(M:bi U R){a:U}(ha:aq R a)(ψ:ah)(N:Nat->U):
 ∃b,aq R b∧ ∀z,R z b↔ (R z a∧EvalFormula R ψ (updateEnv N 0 z)):=by
 obtain⟨C,hC⟩:=eJ M.2 ψ N;refine⟨ja M a C,fJ M C ha,fun z=> (dd M ha).trans ?_⟩
 exact⟨fun⟨hza,hzC⟩=> ⟨hza,((hC z).mp hzC).2⟩,fun⟨hza,qF⟩=> ⟨hza,(hC z).mpr ⟨⟨a,hza⟩,qF⟩⟩⟩
private def nL(a b:U):U:=aA (eJ M.2 (al (aa 0 1) (fnot (aa 0 2))) (bp M.1 [M.1,a,b]))
private theorem fz{a b z:U}:R z (nL M a b)↔ (R z a∧ ¬R z b):=by
 have h:=az
  (eJ M.2 (al (aa 0 1) (fnot (aa 0 2))) (bp M.1 [M.1,a,b])) z
 rw [aZ]at h;dsimp [fnot,EvalFormula]at h;simp [updateEnv,bp]at h
 exact⟨fun hz=> (h.mp hz).2,fun⟨h1,h2⟩=>h.mpr ⟨⟨a,h1⟩,h1,h2⟩⟩
private theorem lk{a:U}(b:U)(ha:aq R a):aq R (nL M a b):=lb M ha (fun _ hz=> ((fz M).mp hz).1)
private theorem jd{a b x y:U}(ha:aq R a) (hb:aq R b) (hx:R x a) (hy:R y b):
 R (dc M x y) (dk M (dk M (ga M a b))):=by
 have sV:aq R x:= ⟨a,hx⟩;have rh:aq R y:= ⟨b,hy⟩;have Ip:=cD M ha hb;rw [cc M (cQ M Ip)]
 refine⟨bt M sV rh,fun w hw=>?_⟩
 rw [cc M Ip];rcases(bX M (cT M sV) (dv M sV rh)).mp hw with rfl|rfl
 · refine⟨cT M sV,fun z hz=>?_⟩
   rw [dq M sV]at hz;subst hz;exact(cC M ha hb).mpr (aR hx)
 · refine⟨dv M sV rh,fun z hz=>?_⟩
   rcases(bX M sV rh).mp hz with rfl|rfl
   · exact(cC M ha hb).mpr (aR hx)
   · exact(cC M ha hb).mpr (aU hy)
private def il(a b:U):U:=gk (aq R a∧aq R b) (fun h=>aA (dx M (cQ M (cQ M (cD M h.1 h.2)))
   (an 3 (an 4 (al (aa 3 1) (al (aa 4 2) (ai 3 4 0 5 6 7))))) (bp M.1 [M.1,a,b]))) (fun _=>bg M)
private theorem mZ{a b:U}(ha:aq R a)(hb:aq R b):aq R (il M a b)∧
  ∀p,R p (il M a b)↔ ∃x y,R x a∧R y b∧p=dc M x y:=by
 have h:aq R a∧aq R b:= ⟨ha,hb⟩
 have hs:=az
  (dx M (cQ M (cQ M (cD M ha hb))) (an 3 (an 4 (al (aa 3 1) (al (aa 4 2) (ai 3 4 0 5 6 7)))))
   (bp M.1 [M.1,a,b]))
 have rH:il M a b=aA
  (dx M (cQ M (cQ M (cD M ha hb))) (an 3 (an 4 (al (aa 3 1) (al (aa 4 2) (ai 3 4 0 5 6 7)))))
   (bp M.1 [M.1,a,b])):=bG h
 rw [rH];refine⟨hs.1,fun p=> (hs.2 p).trans ?_⟩
 constructor
 · rintro⟨_,hp⟩;rw [a9]at hp;obtain⟨x,hx⟩:=hp;rw [a9]at hx;obtain⟨y,hy⟩:=hx;rw [aZ,aZ,bv]at hy
   dsimp [EvalFormula]at hy;simp [updateEnv,bp]at hy;exact⟨x,y,hy.1,hy.2.1,bB M hy.2.2⟩
 · rintro⟨x,y,hx,hy,rfl⟩;refine⟨jd M ha hb hx hy,?_⟩
   rw [a9];refine⟨x,?_⟩
   rw [a9];refine⟨y,?_⟩
   rw [aZ,aZ,bv];dsimp [EvalFormula];simp [updateEnv,bp];exact⟨hx,hy,a8 M ⟨a,hx⟩ ⟨b,hy⟩⟩
private theorem b9{a b:U}(ha:aq R a)(hb:aq R b):aq R (il M a b):= (mZ M ha hb).1
private theorem bS{a b p:U}(ha:aq R a)(hb:aq R b):R p (il M a b)↔ ∃x y,R x a∧R y b∧p=dc M x y:=
 (mZ M ha hb).2 p
private theorem dg{f x y:U}(hx:aq R x)(hy:aq R y):au R f x y↔R (dc M x y) f:=
 ⟨fun⟨_,hp,hpf⟩=> (bB M hp) ▸ hpf,fun h=> ⟨dc M x y,a8 M hx hy,h⟩⟩
private theorem m5{f x y:U}(h:au R f x y):aq R x∧aq R y:=by obtain⟨_,hp,_⟩:=h;exact b5 hp
private theorem d7{f a b x pF pG:U}(hf:ay R f a b)
 (hx:R x a) (h1:au R f x pF) (h2:au R f x pG):pF=pG:=by
 obtain⟨y,_,_,hu⟩:=hf.2.2 x hx;exact(hu pF h1).trans (hu pG h2).symm
private def aY(f x:U):U:=gk (∃y,au R f x y∧ ∀y',au R f x y'->y'=y) (fun h=>aA h) (fun _=>bg M)
private theorem m6{f x y:U}(hm:au R f x y)(hu: ∀y',au R f x y'->y'=y):aY M f x=y:=by
 have h: ∃y,au R f x y∧ ∀y',au R f x y'->y'=y:= ⟨y,hm,hu⟩;have hc:=az h;rw [aY,bG h]
 exact hu _ hc.1
private theorem aV{f a b x:U}(hf:ay R f a b)(hx:R x a):R (aY M f x) b∧au R f x (aY M f x):=by
 obtain⟨y,qL,hm,hu⟩:=hf.2.2 x hx;have he:aY M f x=y:=m6 M hm hu;exact⟨he ▸ qL,he ▸ hm⟩
private theorem aW{f a b x y:U}(hf:ay R f a b)(hx:R x a):au R f x y↔y=aY M f x:=by
 obtain⟨_,hm⟩:=aV M hf hx;exact⟨fun h=>d7 hf hx h hm,fun h=>h ▸ hm⟩
private theorem nr{f g a qd qj:U}(hf:ay R f a qd)(hg:ay R g a qj)
 (h: ∀x,R x a->aY M f x=aY M g x):f=g:=by
 apply jK M;intro p;constructor
 · intro hpf;obtain⟨x,y,p9,_,pL⟩:=hf.2.1 p hpf;have hm:au R f x y:= ⟨p,pL,hpf⟩
   have hy:y=aY M f x:= (aW M hf p9).mp hm;rw [hy,h x p9]at pL;obtain⟨p',hp',EG⟩:= (aV M hg p9).2
   have yx:p=p':= (bB M pL).trans (bB M hp').symm;exact yx ▸ EG
 · intro rp;obtain⟨x,y,p9,_,pL⟩:=hg.2.1 p rp;have hm:au R g x y:= ⟨p,pL,rp⟩
   have hy:y=aY M g x:= (aW M hg p9).mp hm;rw [hy, ← h x p9]at pL
   obtain⟨p',hp',EH⟩:= (aV M hf p9).2;have yx:p=p':= (bB M pL).trans (bB M hp').symm;exact yx ▸ EH
private theorem g4(M:bi U R){a F:U}(ha:aq R a)
 (xq: ∀x pF pG,R x a->au R F x pF->au R F x pG->pF=pG):
 ∃b,aq R b∧ ∀y,R y b↔ (aq R y∧ ∃x,R x a∧au R F x y):=by
 rcases oA M.2 F a ha (fun x pF pG qa qb hx qK h1 tj h2=>xq x pF pG hx ⟨qa,qK,h1⟩ ⟨qb,tj,h2⟩)
  with⟨b,qW,hb⟩
 exact⟨b,qW,fun y=> (hb y).trans (aG fun _=> ⟨fun⟨x,p,p9,pL,sZ⟩=> ⟨x,p9,p,pL,sZ⟩,
   fun⟨x,p9,p,pL,sZ⟩=> ⟨x,p,p9,pL,sZ⟩⟩)⟩
private def fU(f:U):U:=gk (aq R f) (fun hf=>aA (dx M (dN M (dN M hf))
   (an 2 (an 3 (al (ai 0 2 3 4 5 6) (aa 3 1)))) (bp M.1 [M.1,f]))) (fun _=>bg M)
private theorem cv{f:U}(hf:aq R f):aq R (fU M f)∧ ∀x,R x (fU M f)↔ ∃y,au R f x y:=by
 have hs:=az (dx M (dN M (dN M hf)) (an 2 (an 3 (al (ai 0 2 3 4 5 6) (aa 3 1)))) (bp M.1 [M.1,f]))
 dsimp [fU];rw [bG hf];refine⟨hs.1,fun x=> (hs.2 x).trans ?_⟩
 constructor
 · rintro⟨_,h⟩;rw [a9]at h;obtain⟨y,hy⟩:=h;rw [a9]at hy;obtain⟨p,hp⟩:=hy;rw [aZ,bv]at hp
   dsimp [EvalFormula]at hp;simp [updateEnv,bp]at hp;exact⟨y,p,hp.1,hp.2⟩
 · rintro⟨y,p,pL,hpf⟩;obtain⟨s,t,hs,ht,hp⟩:=pL
   have EI:R x (f9 M (f9 M f)):=(db M (dN M hf)).mpr
     ⟨s,(db M hf).mpr ⟨p,hpf,(hp s).mpr (aR rfl)⟩,(hs x).mpr rfl⟩
   refine⟨EI,?_⟩
   rw [a9];refine⟨y,?_⟩
   rw [a9];refine⟨p,?_⟩
   rw [aZ,bv];dsimp [EvalFormula];simp [updateEnv,bp];exact⟨⟨s,t,hs,ht,hp⟩,hpf⟩
private def g5(f:U):U:=gk (aq R f) (fun hf=>aA (dx M (dN M (dN M hf))
   (an 2 (an 3 (al (ai 2 0 3 4 5 6) (aa 3 1)))) (bp M.1 [M.1,f]))) (fun _=>bg M)
private theorem dy{f:U}(hf:aq R f):aq R (g5 M f)∧ ∀y,R y (g5 M f)↔ ∃x,au R f x y:=by
 have hs:=az (dx M (dN M (dN M hf)) (an 2 (an 3 (al (ai 2 0 3 4 5 6) (aa 3 1)))) (bp M.1 [M.1,f]))
 dsimp [g5];rw [bG hf];refine⟨hs.1,fun y=> (hs.2 y).trans ?_⟩
 constructor
 · rintro⟨_,h⟩;rw [a9]at h;obtain⟨x,hx⟩:=h;rw [a9]at hx;obtain⟨p,hp⟩:=hx;rw [aZ,bv]at hp
   dsimp [EvalFormula]at hp;simp [updateEnv,bp]at hp;exact⟨x,p,hp.1,hp.2⟩
 · rintro⟨x,p,pL,hpf⟩;obtain⟨s,t,hs,ht,hp⟩:=pL
   have EJ:R y (f9 M (f9 M f)):=(db M (dN M hf)).mpr
     ⟨t,(db M hf).mpr ⟨p,hpf,(hp t).mpr (aU rfl)⟩,(ht y).mpr (aU rfl)⟩
   refine⟨EJ,?_⟩
   rw [a9];refine⟨x,?_⟩
   rw [a9];refine⟨p,?_⟩
   rw [aZ,bv];dsimp [EvalFormula];simp [updateEnv,bp];exact⟨⟨s,t,hs,ht,hp⟩,hpf⟩
private theorem bq{f a b:U}(hf:ay R f a b):fU M f=a:=by
 apply jK M;intro x;rw [(cv M hf.1).2];constructor
 · rintro⟨y,p,pL,hpf⟩;obtain⟨x',y',hx',_,uc⟩:=hf.2.1 p hpf;exact(bo M pL uc).1 ▸ hx'
 · intro hx;exact⟨aY M f x,(aV M hf hx).2⟩
private theorem dh{f a b y:U}(hf:ay R f a b):R y (g5 M f)↔ ∃x,R x a∧aY M f x=y:=by
 rw [(dy M hf.1).2];constructor
 · rintro⟨x,p,pL,hpf⟩;obtain⟨x',y',hx',_,uc⟩:=hf.2.1 p hpf;obtain⟨rfl,rfl⟩:=bo M pL uc
   exact⟨x,hx',((aW M hf hx').mp ⟨p,pL,hpf⟩).symm⟩
 · rintro⟨x,hx,rfl⟩;exact⟨x,(aV M hf hx).2⟩
private def df(R:U->U->Prop)(f:U):Prop:=aq R f∧(∀p,R p f → ∃x y,aL R x y p)∧
 ∀x pF pG,au R f x pF->au R f x pG->pF=pG
private theorem bP(M:bi U R){f a b:U}(hf:ay R f a b):df R f:=by
 refine⟨hf.1,fun p hp=>?_,fun x pF pG h1 h2=>?_⟩
 · obtain⟨x,y,_,_,pL⟩:=hf.2.1 p hp;exact⟨x,y,pL⟩
 · obtain⟨p,pL,hpf⟩:=h1;obtain⟨x',_,hx',_,uc⟩:=hf.2.1 p hpf;have Bp:x=x':= (bo M pL uc).1;subst Bp
   exact d7 hf hx' ⟨p,pL,hpf⟩ h2
private theorem ke{f:U}(hf:df R f):ay R f (fU M f) (g5 M f):=by
 refine⟨hf.1,fun p hpf=>?_,fun x hx=>?_⟩
 · obtain⟨x,y,pL⟩:=hf.2.1 p hpf
   exact⟨x,y,((cv M hf.1).2 x).mpr ⟨y,p,pL,hpf⟩,((dy M hf.1).2 y).mpr ⟨x,p,pL,hpf⟩,pL⟩
 · obtain⟨y,hm⟩:= ((cv M hf.1).2 x).mp hx
   exact⟨y,((dy M hf.1).2 y).mpr ⟨x,hm⟩,hm,fun y' xI=>hf.2.2 x y' y xI hm⟩
private theorem dV{f g:U}(hf:df R f)(hg:df R g)(hd:fU M f=fU M g)
 (hv: ∀x,R x (fU M f)->aY M f x=aY M g x):f=g:=nr M (ke M hf) (hd ▸ ke M hg) hv
private theorem kD{f a b b':U}(hf:ay R f a b)(hsub: ∀x,R x a->R (aY M f x) b'):ay R f a b':=by
 refine⟨hf.1,fun p hpf=>?_,fun x hx=>?_⟩
 · obtain⟨x,y,hx,_,pL⟩:=hf.2.1 p hpf;have hy:y=aY M f x:= (aW M hf hx).mp ⟨p,pL,hpf⟩
   exact⟨x,y,hx,hy ▸ hsub x hx,pL⟩
 · exact⟨aY M f x,hsub x hx,(aV M hf hx).2,fun y' hy'=> (aW M hf hx).mp hy'⟩
private def cg(f x y p s t z:Nat):ah:=an p (al (ai x y p s t z) (aa p f))
private def iI(f a b k:Nat):ah:=al (aj f k) (al (af k (ae (aa k f) (an (k+1) (an (k+2)
     (al (aa (k+1) a) (al (aa (k+2) b) (ai (k+1) (k+2) k (k+3) (k+4) (k+5))))))))
   (af k (ae (aa k a) (an (k+1) (al (aa (k+1) b) (al (cg f k (k+1) (k+3) (k+4) (k+5) (k+6))
      (af (k+2) (ae (cg f k (k+2) (k+3) (k+4) (k+5) (k+6)) (ad (k+2) (k+1))))))))))
private theorem a7{f x y p s t z:Nat}{N:Nat->U}
 (hpf:p≠f:=by omega) (hpx:p≠x:=by omega) (hpy:p≠y:=by omega)
 (Iq:s≠x:=by omega) (Ir:s≠y:=by omega) (hsp:s≠p:=by omega)
 (Iu:t≠x:=by omega) (Iv:t≠y:=by omega) (htp:t≠p:=by omega)
 (hts:t≠s:=by omega) (hzx:z≠x:=by omega) (hzy:z≠y:=by omega)
 (hzp:z≠p:=by omega) (rf:z≠s:=by omega) (y7:z≠t:=by omega):
 EvalFormula R (cg f x y p s t z) N↔au R (N f) (N x) (N y):=by
 rw [cg,a9];constructor
 · rintro⟨up,hp⟩;rw [aZ,bv Iq Ir hsp Iu Iv htp hts hzx hzy hzp rf y7]at hp;dsimp [EvalFormula]at hp
   rw [d4 _ _ hpx.symm,d4 _ _ hpy.symm,e6,d4 _ _ hpf.symm]at hp;exact⟨up,hp.1,hp.2⟩
 · rintro⟨up,h1,h2⟩;refine⟨up,?_⟩
   rw [aZ,bv Iq Ir hsp Iu Iv htp hts hzx hzy hzp rf y7];dsimp [EvalFormula]
   rw [d4 _ _ hpx.symm,d4 _ _ hpy.symm,e6,d4 _ _ hpf.symm];exact⟨h1,h2⟩
private theorem dj{f a b k:Nat}{N:Nat->U}(hf:f<k:=by omega) (ha:a<k:=by omega) (hb:b<k:=by omega):
 EvalFormula R (iI f a b k) N↔ay R (N f) (N a) (N b):=by
 rw [iI,aZ,ct,aZ];refine aG fun _=>and_congr ?_ ?_
 · dsimp [EvalFormula];constructor
   · intro h p hpf;have h1:=h p (by simpa [e6,d4 _ _ (by omega:f≠k)] using hpf)
     rw [a9]at h1;obtain⟨x,hx⟩:=h1;rw [a9]at hx;obtain⟨y,hy⟩:=hx;rw [aZ,aZ,bv]at hy
     dsimp [EvalFormula]at hy
     simp [updateEnv,cb a (k+2),cb a (k+1),cb a k,cb b (k+2),cb b (k+1),cb b k]at hy
     exact⟨x,y,hy.1,hy.2.1,hy.2.2⟩
   · intro h p hpf;have EK:R p (N f):=by simpa [e6,d4 _ _ (by omega:f≠k)] using hpf
     obtain⟨x,y,p9,qL,pL⟩:=h p EK;rw [a9];refine⟨x,?_⟩
     rw [a9];refine⟨y,?_⟩
     rw [aZ,aZ,bv];dsimp [EvalFormula]
     simp [updateEnv,cb a (k+2),cb a (k+1),cb a k,cb b (k+2),cb b (k+1),cb b k];exact⟨p9,qL,pL⟩
 · dsimp [EvalFormula];constructor
   · intro h x p9;have h1:=h x (by simpa [e6,d4 _ _ (by omega:a≠k)] using p9)
     rw [a9]at h1;obtain⟨y,hy⟩:=h1;rw [aZ,aZ,a7]at hy
     refine⟨y,by simpa [EvalFormula,updateEnv,cb b (k+1),cb b k] using hy.1,
      by simpa [updateEnv,cb f (k+1),cb f k] using hy.2.1,fun y' xI=>?_⟩
     have h2:=hy.2.2 y';dsimp [EvalFormula]at h2;rw [a7]at h2
     simpa [updateEnv,cb f (k+2),cb f (k+1),cb f k] using h2 (by
      simpa [updateEnv,cb f (k+2),cb f (k+1),cb f k] using xI)
   · intro h x p9;have EL:R x (N a):=by simpa [e6,d4 _ _ (by omega:a≠k)] using p9
     obtain⟨y,qL,hm,hu⟩:=h x EL;rw [a9];refine⟨y,?_⟩
     rw [aZ,aZ,a7]
     refine⟨by simpa [EvalFormula,updateEnv,cb b (k+1),cb b k] using qL,
      by simpa [updateEnv,cb f (k+1),cb f k] using hm,fun y'=>?_⟩
     dsimp [EvalFormula];rw [a7];simp [updateEnv,cb f (k+2),cb f (k+1),cb f k];exact hu y'
private def bV(a b:U):U:=gk (aq R a∧aq R b) (fun h=>aA (dx M (cQ M (b9 M h.1 h.2))
   (iI 0 1 2 3) (bp M.1 [M.1,a,b]))) (fun _=>bg M)
private theorem ll{a b:U}(ha:aq R a)(hb:aq R b):aq R (bV M a b)∧ ∀f,R f (bV M a b)↔ay R f a b:=by
 have h:aq R a∧aq R b:= ⟨ha,hb⟩
 have hs:=az (dx M (cQ M (b9 M ha hb)) (iI 0 1 2 3) (bp M.1 [M.1,a,b]));dsimp [bV];rw [bG h]
 refine⟨hs.1,fun f=> (hs.2 f).trans ?_⟩
 rw [dj];simp [updateEnv,bp];intro hf;rw [cc M (b9 M ha hb)];refine⟨hf.1,fun p hpf=>?_⟩
 obtain⟨x,y,p9,qL,pL⟩:=hf.2.1 p hpf;exact(bS M ha hb).mpr ⟨x,y,p9,qL,bB M pL⟩
private theorem cU{a b:U}(ha:aq R a)(hb:aq R b):aq R (bV M a b):= (ll M ha hb).1
private theorem bl{a b f:U}(ha:aq R a)(hb:aq R b):R f (bV M a b)↔ay R f a b:= (ll M ha hb).2 f
private theorem kS(b:U):ay R (bg M) (bg M) b:=⟨bn M,fun _ h=>aD (bE M _ h),fun _ h=>aD (bE M _ h)⟩
private def gC(f W:U):U:=gk (aq R f) (fun hf=>aA (dx M hf
   (an 3 (an 4 (al (aa 3 2) (ai 3 4 0 5 6 7)))) (bp M.1 [M.1,f,W]))) (fun _=>bg M)
private theorem jE{f:U}(W:U)(hf:aq R f):IsFuncRestrict R f W (gC M f W):=by
 have hs:=az (dx M hf (an 3 (an 4 (al (aa 3 2) (ai 3 4 0 5 6 7)))) (bp M.1 [M.1,f,W]))
 dsimp [gC];rw [bG hf];refine⟨hs.1,fun p rp=>?_,fun x y Kc hm=>?_⟩
 · obtain⟨hpf,h⟩:= (hs.2 p).mp rp;rw [a9]at h;obtain⟨x,hx⟩:=h;rw [a9]at hx;obtain⟨y,hy⟩:=hx
   rw [aZ,bv]at hy;dsimp [EvalFormula]at hy;simp [updateEnv,bp]at hy;exact⟨x,y,hy.1,hy.2,hpf⟩
 · obtain⟨p,pL,hpf⟩:=hm;refine⟨p,pL,(hs.2 p).mpr ⟨hpf,?_⟩⟩
   rw [a9];refine⟨x,?_⟩
   rw [a9];refine⟨y,?_⟩
   rw [aZ,bv];dsimp [EvalFormula];simp [updateEnv,bp];exact⟨Kc,pL⟩
private theorem jZ(M:bi U R){f g:U}(h:IsFuncRestrict R f (bg M) g):g=bg M:=by
 apply jK M;intro p;refine⟨fun hp=>?_,fun hp=>aD (bE M p hp)⟩
 obtain⟨x,_,hx,_,_⟩:=h.2.1 p hp;exact aD (bE M x hx)
private theorem js:aE R (bg M):=⟨bn M,fun _ _ h=>aD (bE M _ h),fun _ h=>aD (bE M _ h)⟩
private theorem bk{α β:U}(hα:aE R α)(h:R β α):aE R β:=
 ⟨⟨α,h⟩,hα.2.2 β h,fun y hy=>hα.2.2 y (hα.2.1 β y h hy)⟩
private theorem bR{α:U}(hα:aE R α):aE R (bf M α):=by
 refine⟨cp M hα.1,fun y z hy hz=>?_,fun y hy=>?_⟩
 · rw [a5 M hα.1]at hy ⊢;rcases hy with hy|rfl
   · exact aR (hα.2.1 y z hy hz)
   · exact aR hz
 · rcases(a5 M hα.1).mp hy with hy|rfl
   · exact hα.2.2 y hy
   · exact hα.2.1
private theorem kI{A:U}(hA:aq R A)(h: ∀α,R α A->aE R α):aE R (f9 M A):=by
 refine⟨dN M hA,fun y z hy hz=>?_,fun y hy=>?_⟩
 · obtain⟨α,xJ,zd⟩:= (db M hA).mp hy;exact(db M hA).mpr ⟨α,xJ,(h α xJ).2.1 y z zd hz⟩
 · obtain⟨α,xJ,zd⟩:= (db M hA).mp hy;exact(h α xJ).2.2 y zd
private def fK:U:=let A4 (v a b:Nat):ah:=af a (af b (ae (aa a v) (ae (aa b a) (aa b v))))
 aA (eJ M.2 (al (A4 0 1 2) (af 1 (ae (aa 1 0) (A4 1 2 3)))) (ic M.1))
private theorem co(α:U):R α (fK M)↔aE R α:=by
 let A4 (v a b:Nat):ah:=af a (af b (ae (aa a v) (ae (aa b a) (aa b v))))
 have h:=az (eJ M.2 (al (A4 0 1 2) (af 1 (ae (aa 1 0) (A4 1 2 3)))) (ic M.1)) α;rw [aZ]at h
 dsimp [A4,EvalFormula,aE,IsOrdinal,IsTransitive]at h
 simpa [fK,aE,IsOrdinal,IsTransitive,updateEnv,ic] using h
private theorem nI: ¬aq R (fK M):=by
 intro hs
 have ho:aE R (fK M):=⟨hs,fun y z hy hz=> (co M z).mpr (bk ((co M y).mp hy) hz),
   fun y hy=> ((co M y).mp hy).2.1⟩
 exact ch M (fK M) ((co M _).mpr ho)
private theorem b6(M:bi U R){α β:U}(hα:aE R α)(hβ:aE R β):R α β∨α=β∨R β α:=by
 let Bq (a b:Nat):ah:=for_ (aa a b) (for_ (ad a b) (aa b a))
 let Kd:ah:=al (aa 0 1)
  (an 2 (al (aa 2 1) (fnot (Bq 0 2))))
 obtain⟨C1,Ke⟩:=eJ M.2 Kd (bp M.1 [M.1,fK M])
 have wb: ∀x,R x C1↔ (aE R x∧ ∃y,aE R y∧ ¬ (R x y∨x=y∨R y x)):=by
  intro x;rw [Ke,aZ,a9];refine⟨fun⟨_,hx,y,hy⟩=>?_,fun⟨hx,y,hy,hn⟩=>?_⟩
  · rw [aZ]at hy;dsimp [fnot,EvalFormula]at hx hy;rw [gL,gL]at hy;dsimp [EvalFormula]at hy
    simp [updateEnv,bp,co]at hx hy
    exact⟨hx,y,hy.1,fun hc=>hc.elim hy.2.1 (fun hc2=>hc2.elim hy.2.2.1 hy.2.2.2)⟩
  · refine⟨hx.1,by simpa [EvalFormula,updateEnv,bp,co] using hx,y,?_⟩
    rw [aZ];dsimp [fnot,EvalFormula];rw [gL,gL];dsimp [EvalFormula];simp [updateEnv,bp,co]
    exact⟨hy,fun h=>hn (aR h),fun h=>hn (aU (aR h)),fun h=>hn (aU (aU h))⟩
 apply aB;intro vq;obtain⟨p6,rZ,Br⟩:=nH M ⟨α,(wb α).mpr ⟨hα,β,hβ,vq⟩⟩
 obtain⟨hoα₀,yy,xK,tL⟩:= (wb p6).mp rZ;let ze:ah:=al (aa 0 1) (fnot (Bq 2 0))
 obtain⟨C2,Kf⟩:=eJ M.2 ze (bp M.1 [M.1,fK M,p6])
 have wc: ∀y,R y C2↔ (aE R y∧ ¬ (R p6 y∨p6=y∨R y p6)):=by
  intro y;rw [Kf,aZ];dsimp [fnot,EvalFormula];rw [gL,gL];dsimp [EvalFormula];simp [updateEnv,bp,co]
  exact fun h _ _ _=>h.1
 obtain⟨qX,ud,Bs⟩:=nH M ⟨yy,(wc yy).mpr ⟨xK,tL⟩⟩;obtain⟨hoβ₀,tM⟩:= (wc qX).mp ud
 have h1: ∀z,R z p6->R z qX:=by
  intro z hz;have zf:R z qX∨z=qX∨R qX z:=aB fun zg=>Br z hz ((wb z).mpr ⟨bk hoα₀ hz,qX,hoβ₀,zg⟩)
  rcases zf with h|rfl|h
  · exact h
  · exact aD (tM (aU (aU hz)))
  · exact aD (tM (aU (aU (hoα₀.2.1 z qX hz h))))
 have h2: ∀z,R z qX->R z p6:=by
  intro z hz;have zf:R p6 z∨p6=z∨R z p6:=aB fun zg=>Bs z hz ((wc z).mpr ⟨bk hoβ₀ hz,zg⟩)
  rcases zf with h|rfl|h
  · exact aD (tM (aR (hoβ₀.2.1 z p6 hz h)))
  · exact aD (tM (aR hz))
  · exact h
 exact tM (aU (aR (jK M fun z=> ⟨h1 z,h2 z⟩)))
end Core
noncomputable section Sec2
variable {U:Type} {R:U->U->Prop}
private theorem kt(M:bi U R){α β:U}(hα:aE R α) (hβ:aE R β):(R α β∨α=β)↔ ¬R β α:=by
 refine⟨?_,fun hn=>?_⟩
 · rintro(h|rfl)
   · exact fun h2=>fY M h h2
   · exact ch M α
 · rcases b6 M hα hβ with h|h|h
   · exact aR h
   · exact aU h
   · exact aD (hn h)
private theorem jT(M:bi U R){α β:U}(hα:aE R α) (hβ:aE R β)(h: ∀z,R z α->R z β):R α β∨α=β:=
 (kt M hα hβ).mpr (fun xr=>ch M β (h β xr))
private theorem iB{α β:U}(hβ:aE R β)(h:R α β∨α=β): ∀z,R z α->R z β:=by
 intro z hz;rcases h with xL|rfl
 · exact hβ.2.1 α z xL hz
 · exact hz
private theorem gY(M:bi U R){α β:U}(hα:aE R α) (hβ:aE R β) (h:R α β):R (bf M α) β∨bf M α=β:=by
 apply jT M (bR M hα) hβ;intro z hz;rcases(a5 M hα.1).mp hz with hza|rfl
 · exact hβ.2.1 α z h hza
 · exact h
private theorem jF(M:bi U R){α β:U}(hα:aE R α) (hβ:aE R β)(h:R (bf M α) (bf M β)):R α β:=by
 rcases(a5 M hβ.1).mp h with h1|he
 · exact hβ.2.1 _ _ h1 ((a5 M hα.1).mpr (aU rfl))
 · subst he;exact(a5 M hα.1).mpr (aU rfl)
private theorem ku(M:bi U R){α:U}(hα:aE R α):R (bg M) α∨bg M=α:=
 jT M (js M) hα (fun z hz=>aD (bE M z hz))
private theorem lR(M:bi U R){α:U}(hα:aE R α) (h:α≠bg M):R (bg M) α:=
 (ku M hα).elim id (fun he=>aD (h he.symm))
private def dL(_M:bi U R)(α β:U):U:=gk (R α β) (fun _=>β) (fun _=>α)
private theorem bQ{α:Type}{P:Prop}{t:P->α}{e: ¬P->α}(h: ¬P):
 gk P t e=e h:= @dif_neg P (Classical.propDecidable P) h α t e
private theorem eE(M:bi U R){α β:U}(hα:aE R α) (hβ:aE R β):aE R (dL M α β)∧
 (R α (dL M α β)∨α=dL M α β)∧(R β (dL M α β)∨β=dL M α β):=by
 by_cases h:R α β
 · dsimp [dL];rw [bG h];exact⟨hβ,aR h,aU rfl⟩
 · dsimp [dL];rw [bQ h];refine⟨hα,aU rfl,?_⟩
   rcases(kt M hβ hα).mpr h with h1|h1
   · exact aR h1
   · exact aU h1
private def dn(M:bi U R)(po:U):Prop:=aE R po∧R (bg M) po∧ ∀α,R α po->R (bf M α) po
private theorem gM(M:bi U R){po:U}(ho:aE R po) (p3:po≠bg M)(rS: ∀δ,R δ po->po≠bf M δ):dn M po:=by
 refine⟨ho,lR M ho p3,fun α hα=>?_⟩
 rcases gY M (bk ho hα) ho hα with h|he
 · exact h
 · exact aD (rS α hα he.symm)
private def kT(w k:Nat):ah:=al (an k (al (fIsEmpty k (k+2)) (aa k w))) (af k (ae (aa k w)
   (an (k+1) (al (ak k (k+1) (k+2)) (aa (k+1) w)))))
private theorem kv{w k:Nat}(hw:w<k)(N:Nat->U):EvalFormula R (kT w k) N↔IsInductive R (N w):=by
 rw [kT,aZ,a9];refine and_congr ?_ ?_
 · constructor
   · rintro⟨e,he⟩;rw [aZ,kC]at he;dsimp [EvalFormula]at he;simp [updateEnv,cb w k]at he
     exact⟨e,he.1,he.2⟩
   · rintro⟨e,EN,EO⟩;refine⟨e,?_⟩
     rw [aZ,kC];dsimp [EvalFormula];simp [updateEnv,cb w k];exact⟨EN,EO⟩
 · dsimp [EvalFormula];constructor
   · intro h x hx;have h1:=h x (by simpa [updateEnv,cb w k] using hx);rw [a9]at h1;obtain⟨y,hy⟩:=h1
     rw [aZ,cL]at hy;dsimp [EvalFormula]at hy;simp [updateEnv,cb w (k+1),cb w k]at hy
     exact⟨y,hy.1,hy.2⟩
   · intro h x hx;obtain⟨y,hy1,Bt⟩:=h x (by simpa [updateEnv,cb w k] using hx);rw [a9];refine⟨y,?_⟩
     rw [aZ,cL];dsimp [EvalFormula];simp [updateEnv,cb w (k+1),cb w k];exact⟨hy1,Bt⟩
private theorem lZ(M:bi U R): ∃w,IsOmega R w:=by
 obtain⟨EP,wd,zh⟩:=nS M.2 M.1
 let ψ:ah:=af 1
  (ae (al (aj 1 2) (kT 1 3)) (aa 0 1))
 obtain⟨w,yv,hw⟩:=dx M wd ψ (ic M.1)
 have rN: ∀z,R z w↔ ∀w',aq R w'->IsInductive R w'->R z w':=by
  intro z;rw [hw];dsimp [ψ,EvalFormula];constructor
  · rintro⟨_,h⟩ w' wg zi;have h1:=h w';rw [aZ,ct,kv (by omega)]at h1
    simpa [updateEnv] using h1 ⟨by simpa [updateEnv] using wg,by simpa [updateEnv] using zi⟩
  · intro h;refine⟨h EP wd zh,fun w' hprem=>?_⟩
    rw [aZ,ct,kv (by omega)]at hprem;simp [updateEnv]at hprem ⊢;exact h w' hprem.1 hprem.2
 refine⟨w,yv,⟨⟨bg M,(jc M).1,(rN _).mpr fun w' _ hi=>by
  obtain⟨e,he,ER⟩:=hi.1;rwa [(di M e).mp he]at ER⟩,fun x hx=> ⟨bf M x,(bN M ⟨w,hx⟩).mpr rfl,
   (rN _).mpr fun w' wg hi=>by
    obtain⟨y,hy,ES⟩:=hi.2 x ((rN x).mp hx w' wg hi)
    rwa [(bN M ⟨w,hx⟩).mp hy]at ES⟩⟩,fun w' wg zi z Kg=> (rN z).mp Kg w' wg zi⟩
private def a4(M:bi U R):U:=aA (lZ M)
private theorem gh(M:bi U R):IsOmega R (a4 M):=az (lZ M)
private theorem bK(M:bi U R):aq R (a4 M):=(gh M).1
private theorem ie(M:bi U R)(w:U):IsOmega R w↔w=a4 M:=by
 have ho:=gh M
 refine⟨fun hw=>jK M fun z=> ⟨hw.2.2 _ ho.1 ho.2.1 z,ho.2.2 _ hw.1 hw.2.1 z⟩,fun h=>h ▸ ho⟩
private theorem bM(M:bi U R)(n:U):IsNat R n↔R n (a4 M):=⟨fun⟨w,hw,hn⟩=> (ie M w).mp hw ▸ hn,
  fun hn=> ⟨a4 M,gh M,hn⟩⟩
private theorem bF(M:bi U R):R (bg M) (a4 M):=by
 obtain⟨e,he,ER⟩:= (gh M).2.1.1;exact(di M e).mp he ▸ ER
private theorem br(M:bi U R){n:U}(hn:R n (a4 M)):R (bf M n) (a4 M):=by
 obtain⟨y,hy,ES⟩:= (gh M).2.1.2 n hn;exact(bN M ⟨a4 M,hn⟩).mp hy ▸ ES
private theorem j8(M:bi U R){C:U}(h0:R (bg M) C)(hs: ∀n,R n (a4 M)->R n C->R (bf M n) C):
 ∀n,R n (a4 M)->R n C:=by
 have hw:=bK M;let I:=ja M (a4 M) C;have Kh:aq R I:=fJ M C hw
 have Ki:IsInductive R I:=by
  refine⟨⟨bg M,(jc M).1,(dd M hw).mpr ⟨bF M,h0⟩⟩,fun x hx=>?_⟩
  obtain⟨hxw,Bo⟩:= (dd M hw).mp hx
  exact⟨bf M x,(bN M ⟨a4 M,hxw⟩).mpr rfl,(dd M hw).mpr ⟨br M hxw,hs x hxw Bo⟩⟩
 exact fun n hn=> ((dd M hw).mp ((gh M).2.2 I Kh Ki n hn)).2
private theorem eK(M:bi U R)(ψ:ah)(N:Nat->U)(h0:EvalFormula R ψ (updateEnv N 0 (bg M)))
 (hs: ∀n,R n (a4 M)->EvalFormula R ψ (updateEnv N 0 n) → EvalFormula R ψ (updateEnv N 0 (bf M n))):
 ∀n,R n (a4 M)->EvalFormula R ψ (updateEnv N 0 n):=by
 obtain⟨C,hC⟩:=eJ M.2 ψ N;intro n hn
 exact((hC n).mp (j8 M ((hC _).mpr ⟨bn M,h0⟩) (fun k hk Kj=> (hC _).mpr
   ⟨cp M ⟨a4 M,hk⟩,hs k hk ((hC k).mp Kj).2⟩) n hn)).2
private theorem bA(M:bi U R){n:U}(hn:R n (a4 M)):aE R n:=(co M n).mp <|j8 M ((co M _).mpr (js M))
  (fun k _ hk=> (co M _).mpr (bR M ((co M k).mp hk))) n hn
private theorem jB(M:bi U R){n:U}(hn:R n (a4 M)):n=bg M∨ ∃k,R k (a4 M)∧n=bf M k:=by
 let ψ:ah:=for_ (ad 0 1)
  (an 3 (al (aa 3 2) (ak 3 0 4)))
 let N:=bp M.1 [M.1,bg M,a4 M]
 have hiff: ∀z,aq R z->(EvalFormula R ψ (updateEnv N 0 z)↔(z=bg M∨ ∃k,R k (a4 M)∧z=bf M k)):=by
  intro z _;rw [gL,a9];refine or_congr (by dsimp [EvalFormula];simp [updateEnv,N,bp]) ?_
  constructor
  · rintro⟨k,hk⟩;rw [aZ,cL]at hk;dsimp [EvalFormula]at hk;simp [updateEnv,N,bp]at hk
    exact⟨k,hk.1,(bN M ⟨a4 M,hk.1⟩).mp hk.2⟩
  · rintro⟨k,DI,rfl⟩;refine⟨k,?_⟩
    rw [aZ,cL];dsimp [EvalFormula];simp [updateEnv,N,bp];exact⟨DI,(bN M ⟨a4 M,DI⟩).mpr rfl⟩
 exact(hiff n ⟨a4 M,hn⟩).mp <|eK M ψ N ((hiff _ (bn M)).mpr (aR rfl))
  (fun k hk _=> (hiff _ (cp M ⟨a4 M,hk⟩)).mpr (aU ⟨k,hk,rfl⟩)) n hn
private theorem cH(M:bi U R):IsTransitive R (a4 M):=by
 let ψ:ah:=af 2 (ae (aa 2 0) (aa 2 1));let N:=bp M.1 [M.1,a4 M]
 have qU:=eK M ψ N
  (by dsimp [ψ,EvalFormula];simp [updateEnv,N,bp];exact fun z hz=>aD (bE M z hz))
  (fun k hk ih=>by
   dsimp [ψ,EvalFormula]at ih ⊢;simp [updateEnv,N,bp]at ih ⊢;intro z hz
   rcases(a5 M ⟨a4 M,hk⟩).mp hz with Kk|rfl
   · exact ih z Kk
   · exact hk)
 intro n y hn hy;have h:=qU n hn;dsimp [ψ,EvalFormula]at h;simp [updateEnv,N,bp]at h;exact h y hy
private theorem d1(M:bi U R):aE R (a4 M):=⟨bK M,cH M,fun _ hy=> (bA M hy).2.1⟩
private def be(M:bi U R):Nat->U
 | 0=>bg M
 | k+1=>bf M (be M k)
private theorem bm(M:bi U R): ∀k:Nat,R (be M k) (a4 M)
 | 0=>bF M
 | k+1=>br M (bm M k)
private theorem bb(M:bi U R)(k:Nat):aq R (be M k):=⟨a4 M,bm M k⟩
private theorem dC(M:bi U R): ∀ (k:Nat) (x:U),IsNum R k x↔x=be M k
 | 0,x=>di M x
 | k+1,x=>by
  dsimp [IsNum,be];refine⟨fun⟨y,hy,hs⟩=>?_,fun h=>?_⟩
  · rw [(dC M k y).mp hy]at hs;exact(bN M (bb M k)).mp hs
  · subst h;exact⟨be M k,(dC M k _).mpr rfl,(bN M (bb M k)).mpr rfl⟩
private theorem cJ(M:bi U R){a b:Nat}(h:a<b:=by omega):R (be M a) (be M b):=by
 induction h with
 | refl=>exact(a5 M (bb M a)).mpr (aU rfl)
 | @step m _ ih=>exact(a5 M (bb M m)).mpr (aR ih)
private theorem g6(M:bi U R){a b:Nat}(h:be M a=be M b):a=b:=by
 by_cases xL:a<b
 · have hlt:=cJ M xL;rw [← h]at hlt;exact aD (ch M _ hlt)
 · by_cases xr:b<a
   · have hlt:=cJ M xr;rw [h]at hlt;exact aD (ch M _ hlt)
   · omega
private theorem fl(M:bi U R): ∀ (k:Nat) (x:U),R x (be M k)↔ ∃j:Nat,j<k∧x=be M j
 | 0,x=> ⟨fun h=>aD (bE M x h),fun⟨_,hj,_⟩=>by omega⟩
 | k+1,x=>by
  dsimp [be];rw [a5 M (bb M k),fl M k x];constructor
  · rintro(⟨j,hj,rfl⟩|rfl)
    · exact⟨j,by omega,rfl⟩
    · exact⟨k,by omega,rfl⟩
  · rintro⟨j,hj,rfl⟩
    by_cases Kl:j<k
    · exact aR ⟨j,Kl,rfl⟩
    · have he:j=k:=by omega
      exact aU (he ▸ rfl)
private def fm(M:bi U R)(k:Nat)(a:U):U:=dc M (be M k) a
private def eV(M:bi U R)(k:Nat)(a b:U):U:=fm M k (dc M a b)
private theorem eL(M:bi U R)(k:Nat){a:U}(ha:aq R a):aq R (fm M k a):=bt M (bb M k) ha
private theorem gI(M:bi U R)(k:Nat){a b:U}(ha:aq R a) (hb:aq R b):aq R (eV M k a b):=
 eL M k (bt M ha hb)
private theorem dP(M:bi U R)(k:Nat){a t:U}(ha:aq R a):IsTagged R k a t↔t=fm M k a:=
 ⟨fun⟨nk,ET,hp⟩=>bB M ((dC M k nk).mp ET ▸ hp),fun h=>h ▸ ⟨be M k,(dC M k _).mpr rfl,
   a8 M (bb M k) ha⟩⟩
private theorem lm(M:bi U R)(k:Nat){a t:U}(h:IsTagged R k a t):aq R a∧t=fm M k a:=by
 obtain⟨nk,ET,hp⟩:=h;rw [(dC M k nk).mp ET]at hp;exact⟨(b5 hp).2,bB M hp⟩
private theorem bh(M:bi U R)(k:Nat){a b t:U}
 (ha:aq R a) (hb:aq R b):IsTagged2 R k a b t↔t=eV M k a b:=
 ⟨fun⟨_,hp,ht⟩=> (lm M k ((bB M hp) ▸ ht)).2,fun h=>h ▸ ⟨dc M a b,a8 M ha hb,
   (dP M k (bt M ha hb)).mpr rfl⟩⟩
private theorem nU(M:bi U R)(k:Nat){a b t:U}(h:IsTagged2 R k a b t):aq R a∧aq R b∧t=eV M k a b:=by
 obtain⟨p,hp,ht⟩:=h;obtain⟨ha,hb⟩:=b5 hp;exact⟨ha,hb,(lm M k ((bB M hp) ▸ ht)).2⟩
private theorem kU(M:bi U R){qZ q3:Nat}{pM pP:U}(ta:aq R pM) (tb:aq R pP)
 (h:fm M qZ pM=fm M q3 pP):qZ=q3∧pM=pP:=by
 obtain⟨hk,ha⟩:=fZ M (bb M qZ) ta (bb M q3) tb h;exact⟨g6 M hk,ha⟩
private theorem dI(M:bi U R){qZ q3:Nat}{pM qd pP qj:U}
 (ta:aq R pM) (uY:aq R qd) (tb:aq R pP) (uZ:aq R qj)
 (h:eV M qZ pM qd=eV M q3 pP qj):qZ=q3∧pM=pP∧qd=qj:=by
 obtain⟨hk,hp⟩:=kU M (bt M ta uY) (bt M tb uZ) h;exact⟨hk,fZ M ta uY tb uZ hp⟩
private def cY(M:bi U R)(f x y:U):U:=ga M (ja M f (aA (eJ M.2
   (an 2 (an 3 (al (fnot (ad 2 1)) (ai 2 3 0 4 5 6)))) (bp M.1 [M.1,x])))) (lQ M (dc M x y))
private theorem l3(M:bi U R){f a b x y:U}(hf:ay R f a b) (hx:aq R x) (hy:aq R y):aq R (cY M f x y)∧
 (∀p,R p (cY M f x y)↔((R p f∧ ∀u v,aL R u v p->u≠x)∨p=dc M x y)):=by
 let ψ:ah:=an 2 (an 3 (al (fnot (ad 2 1)) (ai 2 3 0 4 5 6)));let C:=aA (eJ M.2 ψ (bp M.1 [M.1,x]))
 have hC: ∀p,R p C↔ (aq R p∧ ∃u v,u≠x∧aL R u v p):=by
  intro p;have h:=az (eJ M.2 ψ (bp M.1 [M.1,x])) p;refine h.trans (aG fun _=>?_)
  rw [a9];constructor
  · rintro⟨u,hu⟩;rw [a9]at hu;obtain⟨v,hv⟩:=hu;rw [aZ,bv]at hv
    dsimp [fnot,EvalFormula]at hv;simp [updateEnv,bp]at hv;exact⟨u,v,hv.1,hv.2⟩
  · rintro⟨u,v,p3,hp⟩;refine⟨u,?_⟩;rw [a9];refine⟨v,?_⟩
    rw [aZ,bv];dsimp [fnot,EvalFormula];simp [updateEnv,bp];exact⟨p3,hp⟩
 have DJ:=fJ M C hf.1;have hs2:=cT M (bt M hx hy);refine⟨cD M DJ hs2,fun p=>?_⟩
 change R p (ga M (ja M f C) (lQ M (dc M x y)))↔_;rw [cC M DJ hs2,dd M hf.1,dq M (bt M hx hy)]
 refine or_congr ?_ aQ
 constructor
 · rintro⟨hpf,hpC⟩;obtain⟨_,u,v,p3,qm⟩:= (hC p).mp hpC
   exact⟨hpf,fun u' v' ue=> (bo M ue qm).1 ▸ p3⟩
 · rintro⟨hpf,qU⟩;obtain⟨u,v,_,_,qm⟩:=hf.2.1 p hpf;exact⟨hpf,(hC p).mpr ⟨⟨f,hpf⟩,u,v,qU u v qm,qm⟩⟩
private theorem fS(M:bi U R){f a b x y:U}(hf:ay R f a b) (hx:R x a) (hy:R y b):
 ay R (cY M f x y) a b∧aY M (cY M f x y) x=y∧ ∀z,R z a->z≠x->aY M (cY M f x y) z=aY M f z:=by
 have sV:aq R x:= ⟨a,hx⟩;have rh:aq R y:= ⟨b,hy⟩;obtain⟨vT,hg⟩:=l3 M hf sV rh
 have p4: ∀u v,au R (cY M f x y) u v↔((u≠x∧au R f u v)∨ (u=x∧v=y)):=by
  intro u v;constructor
  · rintro⟨p,qm,rp⟩;rcases(hg p).mp rp with⟨hpf,p3⟩|rfl
    · exact aR ⟨p3 u v qm,p,qm,hpf⟩
    · exact aU (bo M qm (a8 M sV rh))
  · rintro(⟨p3,p,qm,hpf⟩| ⟨rfl,rfl⟩)
    · exact⟨p,qm,(hg p).mpr (aR ⟨hpf,fun u' v' ue=>(bo M ue qm).1 ▸ p3⟩)⟩
    · exact⟨dc M u v,a8 M sV rh,(hg _).mpr (aU rfl)⟩
 have hgf:ay R (cY M f x y) a b:=by
  refine⟨vT,fun p rp=>?_,fun u vU=>?_⟩
  · rcases(hg p).mp rp with⟨hpf,_⟩|rfl
    · exact hf.2.1 p hpf
    · exact⟨x,y,hx,hy,a8 M sV rh⟩
  · by_cases EU:u=x
    · subst EU;refine⟨y,hy,(p4 u y).mpr (aU ⟨rfl,rfl⟩),fun v hv=>?_⟩
      rcases(p4 u v).mp hv with⟨p3,_⟩| ⟨_,rfl⟩
      · exact aD (p3 rfl)
      · rfl
    · refine⟨aY M f u,(aV M hf vU).1,(p4 u _).mpr (aR ⟨EU,(aV M hf vU).2⟩),fun v hv=>?_⟩
      rcases(p4 u v).mp hv with⟨_,hm⟩| ⟨he,_⟩
      · exact(aW M hf vU).mp hm
      · exact aD (EU he)
 refine⟨hgf,((aW M hgf hx).mp ((p4 x y).mpr (aU ⟨rfl,rfl⟩))).symm,fun z hza p3=> ((aW M hgf hza).mp
   ((p4 z _).mpr (aR ⟨p3,(aV M hf hza).2⟩))).symm⟩
private theorem gZ(M:bi U R){f a b y:U}(hf:ay R f a b) (ha:aq R a) (DK: ¬R a a) (hy:R y b):
 ay R (cY M f a y) (bf M a) b∧aY M (cY M f a y) a=y∧ ∀z,R z a->aY M (cY M f a y) z=aY M f z:=by
 have rh:aq R y:= ⟨b,hy⟩;obtain⟨vT,hg⟩:=l3 M hf ha rh
 have p4: ∀u v,au R (cY M f a y) u v↔((u≠a∧au R f u v)∨ (u=a∧v=y)):=by
  intro u v;constructor
  · rintro⟨p,qm,rp⟩;rcases(hg p).mp rp with⟨hpf,p3⟩|rfl
    · exact aR ⟨p3 u v qm,p,qm,hpf⟩
    · exact aU (bo M qm (a8 M ha rh))
  · rintro(⟨p3,p,qm,hpf⟩| ⟨rfl,rfl⟩)
    · exact⟨p,qm,(hg p).mpr (aR ⟨hpf,fun u' v' ue=>(bo M ue qm).1 ▸ p3⟩)⟩
    · exact⟨dc M u v,a8 M ha rh,(hg _).mpr (aU rfl)⟩
 have hgf:ay R (cY M f a y) (bf M a) b:=by
  refine⟨vT,fun p rp=>?_,fun u hu=>?_⟩
  · rcases(hg p).mp rp with⟨hpf,_⟩|rfl
    · obtain⟨u,v,vU,Km,qm⟩:=hf.2.1 p hpf;exact⟨u,v,(a5 M ha).mpr (aR vU),Km,qm⟩
    · exact⟨a,y,(a5 M ha).mpr (aU rfl),hy,a8 M ha rh⟩
  · rcases(a5 M ha).mp hu with vU|rfl
    · have p3:u≠a:=fun he=>DK (he ▸ vU)
      refine⟨aY M f u,(aV M hf vU).1,(p4 u _).mpr (aR ⟨p3,(aV M hf vU).2⟩),fun v hv=>?_⟩
      rcases(p4 u v).mp hv with⟨_,hm⟩| ⟨he,_⟩
      · exact(aW M hf vU).mp hm
      · exact aD (p3 he)
    · refine⟨y,hy,(p4 u y).mpr (aU ⟨rfl,rfl⟩),fun v hv=>?_⟩
      rcases(p4 u v).mp hv with⟨p3,_⟩| ⟨_,rfl⟩
      · exact aD (p3 rfl)
      · rfl
 refine⟨hgf,((aW M hgf ((a5 M ha).mpr (aU rfl))).mp ((p4 a y).mpr (aU ⟨rfl,rfl⟩))).symm,
  fun z hza=>?_⟩
 have p3:z≠a:=fun he=>DK (he ▸ hza)
 exact((aW M hgf ((a5 M ha).mpr (aR hza))).mp ((p4 z _).mpr (aR ⟨p3,(aV M hf hza).2⟩))).symm
private theorem nM(M:bi U R)(G pW:U)(u4:aq R pW)(wh: ∀x,aq R x → ∃y,aq R y∧au R G x y∧
  ∀y',au R G x y'->y'=y): ∃f p5,aq R p5∧ay R f (a4 M) p5∧aY M f (bg M)=pW∧
  ∀n,R n (a4 M)->au R G (aY M f n) (aY M f (bf M n)):=by
 let qw (n g:U):Prop:= ∃b,aq R b∧ay R g (bf M n) b∧au R g (bg M) pW∧
   ∀k u v,R k n->au R g k u->au R g (bf M k) v->au R G u v
 let rT:ah:=an 5 (al (aj 5 6) (al (an 6 (al (ak 0 6 7) (iI 1 6 5 8))) (al (cg 1 4 2 6 7 8 9)
     (af 6 (af 7 (af 8 (ae (aa 6 0) (ae (cg 1 6 7 10 11 12 13) (ae
         (an 9 (al (ak 6 9 10) (cg 1 9 8 10 11 12 13)))
         (cg 3 7 8 10 11 12 13))))))))))
 have r4: ∀n g,R n (a4 M) →
  (EvalFormula R rT (bp M.1 [n,g,pW,G,bg M])↔qw n g):=by
  intro n g hn;have rS:aq R n:= ⟨a4 M,hn⟩;rw [a9];constructor
  · rintro⟨b,hb⟩;rw [aZ,ct,aZ,a9,aZ,a7]at hb;obtain⟨qW,⟨sn,hsn⟩,sW,hst⟩:=hb;rw [aZ,cL,dj]at hsn
    simp [updateEnv,bp]at qW hsn sW;have EV:sn=bf M n:= (bN M rS).mp hsn.1;subst EV
    refine⟨b,qW,hsn.2,sW,fun k u v uf zj EW=>?_⟩
    have t9:aq R k:= ⟨n,uf⟩;have h1:=hst k u v;dsimp [EvalFormula]at h1;rw [a7,a9,a7]at h1
    simp [updateEnv,bp]at h1;apply h1 uf zj (bf M k);rw [aZ,cL,a7];simp [updateEnv,bp]
    exact⟨(bN M t9).mpr rfl,EW⟩
  · rintro⟨b,qW,hgf,sW,hst⟩;refine⟨b,?_⟩
    rw [aZ,ct,aZ,a9,aZ,a7]
    refine⟨by simpa [updateEnv,bp] using qW,⟨bf M n,?_⟩,
     by simpa [updateEnv,bp] using sW,fun k u v=>?_⟩
    · rw [aZ,cL,dj];simp [updateEnv,bp];exact⟨(bN M rS).mpr rfl,hgf⟩
    · dsimp [EvalFormula];rw [a7,a9,a7];simp [updateEnv,bp];intro uf zj sk hsk;rw [aZ,cL,a7]at hsk
      simp [updateEnv,bp]at hsk;rw [(bN M ⟨n,uf⟩).mp hsk.1]at hsk;exact hst k u v uf zj hsk.2
 have ri: ∀n,R n (a4 M) → ∃g,qw n g:=by
  let Bu:ah:=an 1 rT;let Bv:=bp M.1 [M.1,M.1,pW,G,bg M]
  have hiff: ∀n,R n (a4 M) →
   (EvalFormula R Bu (updateEnv Bv 0 n)↔ ∃g,qw n g):=by
   intro n hn;rw [a9];refine⟨fun⟨g,hg⟩=> ⟨g,(r4 n g hn).mp ?_⟩,fun⟨g,hg⟩=> ⟨g,?_⟩⟩
   · exact(jv rT fun v _=>by
      cases v with
      | zero=>rfl
      | succ v=>cases v<;> rfl).mp hg
   · exact(jv rT fun v _=>by
      cases v with
      | zero=>rfl
      | succ v=>cases v<;> rfl).mpr ((r4 n g hn).mpr hg)
  have qU:=eK M Bu Bv
   ((hiff _ (bF M)).mpr (by
    have hb:aq R (lQ M pW):=cT M u4;have hy:R pW (lQ M pW):= (dq M u4).mpr rfl
    obtain⟨hf,ha,_⟩:=gZ M (kS M (lQ M pW)) (bn M) (ch M _) hy
    have Iw:= (aV M hf ((a5 M (bn M)).mpr (aU rfl))).2;rw [ha]at Iw
    exact⟨_,lQ M pW,hb,hf,Iw,fun _ _ _ hk=>aD (bE M _ hk)⟩))
   (fun n hn ih=> (hiff _ (br M hn)).mpr (by
    obtain⟨g,b,qW,hgf,sW,hst⟩:= (hiff n hn).mp ih;have rS:aq R n:= ⟨a4 M,hn⟩
    have hsn:R n (bf M n):= (a5 M rS).mpr (aU rfl);have Kn:R (aY M g n) b:= (aV M hgf hsn).1
    obtain⟨yn,xM,Ko,_⟩:=wh (aY M g n) ⟨b,Kn⟩;let b':=ga M b (lQ M yn)
    have EY:aq R b':=cD M qW (cT M xM)
    have zl:ay R g (bf M n) b':=kD M hgf
     (fun x hx=> (cC M qW (cT M xM)).mpr (aR (aV M hgf hx).1))
    have EZ:R yn b':= (cC M qW (cT M xM)).mpr
     (aU ((dq M xM).mpr rfl))
    obtain⟨vt,tn,q4⟩:=gZ M zl (cp M rS) (ch M _) EZ
    have zn:R (bg M) (bf M n):=(a5 M rS).mpr (match ku M (bA M hn) with
      | Or.inl h=>aR h|Or.inr h=>aU h)
    have hg0_eq:aY M g (bg M)=pW:=((aW M hgf zn).mp sW).symm
    have Bw:au R (cY M g (bf M n) yn) (bg M) pW:=by
     rw [aW M vt ((a5 M (cp M rS)).mpr (aR zn)),q4 _ zn,hg0_eq]
    refine⟨_,b',EY,vt,Bw,fun k u v hk hu hv=>?_⟩
    have wi:R k (bf M n):=hk
    have hu_eq:u=aY M g k:=by rw [(aW M vt ((a5 M (cp M rS)).mpr (aR wi))).mp hu,q4 k wi]
    rcases(a5 M rS).mp hk with uf|rfl
    · have zo:R (bf M k) (bf M n):=(a5 M rS).mpr (gY M (bA M (cH M _ _ hn uf)) (bA M hn) uf)
      have hv_eq:v=aY M g (bf M k):=by rw [(aW M vt ((a5 M (cp M rS)).mpr (aR zo))).mp hv,q4 _ zo]
      exact hst k u v uf (hu_eq ▸ (aV M hgf wi).2) (hv_eq ▸ (aV M hgf zo).2)
    · have hv_eq:v=yn:=by rw [(aW M vt ((a5 M (cp M rS)).mpr (aU rfl))).mp hv,tn]
      rw [hu_eq,hv_eq];exact Ko))
  exact fun n hn=> (hiff n hn).mp (qU n hn)
 have Bx: ∀r5 tp pX p7,R r5 (a4 M)->R tp (a4 M) →
  qw r5 pX->qw tp p7 →
  ∀k pH pD,R k (bf M r5)->R k (bf M tp) → au R pX k pH->au R p7 k pD->pH=pD:=by
  intro r5 tp pX p7 tL yz Bz BA;obtain⟨qd,_,tq,zq,zr⟩:=Bz;obtain⟨qj,_,q5,ug,ts⟩:=BA
  let BB:ah:=ae (aa 0 1) (ae (aa 0 2) (af 5 (af 6 (ae (cg 3 0 5 7 8 9 10)
     (ae (cg 4 0 6 7 8 9 10) (ad 5 6))))))
  let A5:=bp M.1 [M.1,bf M r5,bf M tp,pX,p7]
  have u5: ∀k,EvalFormula R BB (updateEnv A5 0 k)↔(R k (bf M r5)->R k (bf M tp) →
    ∀pH pD,au R pX k pH->au R p7 k pD->pH=pD):=by
   intro k;dsimp [BB,EvalFormula];refine⟨fun h h1 h2 pH pD hm1 hm2=>?_,fun h h1 h2 pH pD=>?_⟩
   · have h':=h (by simpa [updateEnv,A5,bp] using h1)
      (by simpa [updateEnv,A5,bp] using h2) pH pD
     rw [a7,a7]at h';simp [updateEnv,A5,bp]at h';exact h' hm1 hm2
   · rw [a7,a7];simp [updateEnv,A5,bp]at h1 h2 ⊢;exact h h1 h2 pH pD
  have qU:=eK M BB A5
   ((u5 _).mpr fun h1 h2 pH pD hm1 hm2=>(d7 tq h1 hm1 zq).trans (d7 q5 h2 ug hm2))
   (fun k hk ih=> (u5 _).mpr fun DJ hs2 qS uh hm1 hm2=>by
    have wj:=jF M (bA M hk) (bA M tL) DJ;have wl:=jF M (bA M hk) (bA M yz) hs2
    have wi:R k (bf M r5):= (a5 M ⟨a4 M,tL⟩).mpr (aR wj)
    have BC:R k (bf M tp):= (a5 M ⟨a4 M,yz⟩).mpr (aR wl)
    have rH:= (u5 k).mp ih wi BC _ _
     (aV M tq wi).2 (aV M q5 BC).2
    have Kp:=zr k _ qS wj (aV M tq wi).2 hm1;have Kq:=rH ▸ ts k _ uh wl (aV M q5 BC).2 hm2
    obtain⟨_,_,_,hu⟩:=wh (aY M pX k) ⟨qd,(aV M tq wi).1⟩;exact(hu qS Kp).trans (hu uh Kq).symm)
  intro k pH pD wi BC hm1 hm2;have DI:=cH M _ _ (br M tL) wi
  exact(u5 k).mp (qU k DI) wi BC pH pD hm1 hm2
 let Kr:ah:=an 5 (an 6 (al (aa 5 1) (al (ai 5 6 0 7 8 9) (an 10 (al (an 11 (al (aj 11 12)
     (al (an 12 (al (ak 5 12 13) (iI 10 12 11 14))) (al (cg 10 4 2 12 13 14 15)
       (af 12 (af 13 (af 14 (ae (aa 12 5) (ae (cg 10 12 13 16 17 18 19) (ae
           (an 15 (al (ak 12 15 16) (cg 10 15 14 16 17 18 19)))
           (cg 3 13 14 16 17 18 19)))))))))))
    (cg 10 5 6 11 12 13 14))))))
 obtain⟨F,hF⟩:=eJ M.2 Kr (bp M.1 [M.1,a4 M,pW,G,bg M])
 have tc: ∀n y,R n (a4 M) →
  (au R F n y↔ ∃g,qw n g∧au R g n y):=by
  intro n y hn;have rS:aq R n:= ⟨a4 M,hn⟩;constructor
  · rintro⟨p,y6,sZ⟩;obtain⟨_,h⟩:= (hF p).mp sZ;rw [a9]at h;obtain⟨n',Ix⟩:=h
    rw [a9]at Ix;obtain⟨y',hy'⟩:=Ix;rw [aZ,aZ,bv,a9]at hy';obtain⟨E0,hp',g,hg⟩:=hy'
    simp [EvalFormula,updateEnv,bp]at E0 hp';obtain⟨rfl,rfl⟩:=bo M y6 hp';rw [aZ,a9,a7]at hg
    obtain⟨⟨b,hb⟩,hgn⟩:=hg;simp [updateEnv]at hgn;rw [aZ,ct,aZ,a9,aZ,a7]at hb
    obtain⟨qW,⟨sn,hsn⟩,sW,hst⟩:=hb;rw [aZ,cL,dj]at hsn;simp [updateEnv,bp]at qW hsn sW
    rw [(bN M rS).mp hsn.1]at hsn;refine⟨g,⟨b,qW,hsn.2,sW,fun k u v uf zj EW=>?_⟩,hgn⟩
    have h1:=hst k u v;dsimp [EvalFormula]at h1;rw [a7,a9,a7]at h1;simp [updateEnv,bp]at h1
    apply h1 uf zj (bf M k);rw [aZ,cL,a7];simp [updateEnv];exact⟨(bN M ⟨n,uf⟩).mpr rfl,EW⟩
  · rintro⟨g,⟨b,qW,hgf,sW,hst⟩,hgn⟩;have rh:aq R y:= (m5 hgn).2
    refine⟨dc M n y,a8 M rS rh,(hF _).mpr ⟨bt M rS rh,?_⟩⟩
    rw [a9];refine⟨n,?_⟩
    rw [a9];refine⟨y,?_⟩
    rw [aZ,aZ,bv,a9]
    refine⟨by simpa [EvalFormula,updateEnv,bp] using hn,
     by simpa [updateEnv,bp] using a8 M rS rh,g,?_⟩
    rw [aZ,a9,a7];refine⟨⟨b,?_⟩,by simpa [updateEnv,bp] using hgn⟩
    rw [aZ,ct,aZ,a9,aZ,a7]
    refine⟨by simpa [updateEnv,bp] using qW,⟨bf M n,?_⟩,
     by simpa [updateEnv,bp] using sW,fun k u v=>?_⟩
    · rw [aZ,cL,dj];simp [updateEnv];exact⟨(bN M rS).mpr rfl,hgf⟩
    · dsimp [EvalFormula];rw [a7,a9,a7];simp [updateEnv,bp];intro uf zj sk hsk;rw [aZ,cL,a7]at hsk
      simp [updateEnv]at hsk;rw [(bN M ⟨n,uf⟩).mp hsk.1]at hsk;exact hst k u v uf zj hsk.2
 have BD: ∀n pF pG,R n (a4 M)->au R F n pF->au R F n pG->pF=pG:=by
  intro n pF pG hn h1 h2;obtain⟨pX,Bz,hm1⟩:= (tc n pF hn).mp h1
  obtain⟨p7,BA,hm2⟩:= (tc n pG hn).mp h2;have BE:= (a5 M ⟨a4 M,hn⟩).mpr (aU rfl)
  exact Bx n n pX p7 hn hn Bz BA n pF pG BE BE hm1 hm2
 obtain⟨p5,pU,hrng⟩:=g4 M (bK M) BD;let f:=ja M (il M (a4 M) p5) F
 have hf:ay R f (a4 M) p5:=by
  have qT:=b9 M (bK M) pU;refine⟨fJ M F qT,fun p hpf=>?_,fun n hn=>?_⟩
  · rcases(bS M (bK M) pU).mp ((dd M qT).mp hpf).1 with⟨x,y,hx,hy,rfl⟩
    exact⟨x,y,hx,hy,a8 M ⟨a4 M,hx⟩ ⟨p5,hy⟩⟩
  · obtain⟨g,hag⟩:=ri n hn;obtain⟨b,qW,hgf,sW,hst⟩:=hag;have BE:= (a5 M ⟨a4 M,hn⟩).mpr (aU rfl)
    let y:=aY M g n;have rh:aq R y:= ⟨b,(aV M hgf BE).1⟩
    have E2:au R F n y:=(tc n y hn).mpr ⟨g,⟨b,qW,hgf,sW,hst⟩,(aV M hgf BE).2⟩
    have tN:R y p5:= (hrng y).mpr ⟨rh,n,hn,E2⟩
    have qA:au R f n y:= (dg M ⟨a4 M,hn⟩ rh).mpr
     ((dd M qT).mpr ⟨(bS M (bK M) pU).mpr ⟨n,y,hn,tN,rfl⟩,(dg M ⟨a4 M,hn⟩ rh).mp E2⟩)
    refine⟨y,tN,qA,fun y' xI=>?_⟩
    obtain⟨p,y6,hpf⟩:=xI;exact BD n y' y hn ⟨p,y6,((dd M qT).mp hpf).2⟩ E2
 have E3: ∀n,R n (a4 M)->au R F n (aY M f n):=by
  intro n hn;obtain⟨p,y6,hpf⟩:= (aV M hf hn).2;exact⟨p,y6,((dd M (b9 M (bK M) pU)).mp hpf).2⟩
 refine⟨f,p5,pU,hf,?_,fun n hn=>?_⟩
 · obtain⟨g,ha,hm⟩:= (tc _ _ (bF M)).mp (E3 _ (bF M));obtain⟨_,_,hgf,sW,_⟩:=ha
   exact d7 hgf ((a5 M (bn M)).mpr (aU rfl)) hm sW
 · have hsn:=br M hn;obtain⟨pX,Bz,hm1⟩:= (tc _ _ hn).mp (E3 _ hn)
   obtain⟨p7,BA,hm2⟩:= (tc _ _ hsn).mp (E3 _ hsn);have rS:aq R n:= ⟨a4 M,hn⟩
   have BF:R n (bf M n):= (a5 M rS).mpr (aU rfl)
   have BG:R n (bf M (bf M n)):=(a5 M (cp M rS)).mpr (aR BF)
   have Ks:R (bf M n) (bf M (bf M n)):=(a5 M (cp M rS)).mpr (aU rfl);obtain⟨qj,zs,q5,ug,ts⟩:=BA
   have rH:=Bx n (bf M n) pX p7 hn hsn Bz ⟨qj,zs,q5,ug,ts⟩
    n _ _ BF BG hm1 (aV M q5 BG).2
   rw [rH];exact ts n _ _ BF (aV M q5 BG).2 hm2
private theorem mL(M:bi U R): ∃G, ∀x y,aq R x->(au R G x y↔y=bf M x):=by
 let ψ:ah:=an 1 (an 2 (al (aj 1 3) (al (ak 1 2 3) (ai 1 2 0 3 4 5))))
 obtain⟨G,hG⟩:=eJ M.2 ψ (ic M.1);refine⟨G,fun x y hx=>?_⟩
 constructor
 · rintro⟨p,pL,hpG⟩;obtain⟨_,h⟩:= (hG p).mp hpG;rw [a9]at h;obtain⟨x',hx'⟩:=h
   rw [a9]at hx';obtain⟨y',hy'⟩:=hx';rw [aZ,ct,aZ,cL,bv]at hy';simp [updateEnv]at hy'
   obtain⟨rfl,rfl⟩:=bo M pL hy'.2.2;exact(bN M hx).mp hy'.2.1
 · rintro rfl;have rh:=cp M hx;refine⟨dc M x (bf M x),a8 M hx rh,(hG _).mpr ⟨bt M hx rh,?_⟩⟩
   rw [a9];refine⟨x,?_⟩
   rw [a9];refine⟨bf M x,?_⟩
   rw [aZ,ct,aZ,cL,bv];simp [updateEnv];exact⟨hx,(bN M hx).mpr rfl,a8 M hx rh⟩
private def jO(M:bi U R)(α β:U):Prop:= ∃f p5,aq R p5∧ay R f (a4 M) p5∧aY M f (bg M)=α∧
  (∀n,R n (a4 M)->aY M f (bf M n)=bf M (aY M f n))∧β=f9 M (g5 M f)
private theorem lc(M:bi U R){α:U}(hα:aE R α): ∃β,jO M α β:=by
 obtain⟨G,hG⟩:=mL M
 rcases nM M G α hα.1 (fun x hx=> ⟨bf M x,cp M hx,
  (hG x _ hx).mpr rfl,fun y' hy'=> (hG x y' hx).mp hy'⟩)
  with⟨f,p5,pU,hf,hf0,td⟩
 exact⟨f9 M (g5 M f),f,p5,pU,hf,hf0,fun n hn=> (hG _ _ ⟨p5,(aV M hf hn).1⟩).mp (td n hn),rfl⟩
private theorem jP(M:bi U R){α β:U}(hα:aE R α) (h:jO M α β):dn M β∧R α β∧(∀u6,jO M α u6->u6=β)∧
 (∀po,dn M po->R α po->(R β po∨β=po)):=by
 obtain⟨f,p5,_,hf,hf0,td,rfl⟩:=h
 have rU: ∀n,R n (a4 M)->aE R (aY M f n):=by
  let ψ:ah:=an 3 (al (cg 1 0 3 4 5 6 7) (aa 3 2));let N:=bp M.1 [M.1,f,fK M]
  have hiff: ∀n,R n (a4 M) →
   (EvalFormula R ψ (updateEnv N 0 n)↔aE R (aY M f n)):=by
   intro n hn;rw [a9];constructor
   · rintro⟨y,hy⟩;rw [aZ,a7]at hy;dsimp [EvalFormula]at hy;simp [updateEnv,N,bp,co]at hy
     have he:= (aW M hf hn).mp hy.1;rw [← he];exact hy.2
   · intro ho;refine⟨aY M f n,?_⟩
     rw [aZ,a7];dsimp [EvalFormula];simp [updateEnv,N,bp,co];exact⟨(aV M hf hn).2,ho⟩
  intro n hn
  exact(hiff n hn).mp <|eK M ψ N ((hiff _ (bF M)).mpr (hf0 ▸ hα))
   (fun k hk ih=> (hiff _ (br M hk)).mpr (td k hk ▸ bR M ((hiff k hk).mp ih))) n hn
 let β:=f9 M (g5 M f);have uj:aq R (g5 M f):= (dy M hf.1).1
 have hβo:aE R β:=kI M uj (fun y hy=>by
  obtain⟨n,hn,rfl⟩:= (dh M hf).mp hy;exact rU n hn)
 have u7: ∀n,R n (a4 M)->R (aY M f n) β:=by
  intro n hn;refine(db M uj).mpr ⟨aY M f (bf M n),(dh M hf).mpr ⟨bf M n,br M hn,rfl⟩,?_⟩
  rw [td n hn];exact(a5 M (rU n hn).1).mpr (aU rfl)
 have wm:R α β:=hf0 ▸ u7 _ (bF M)
 have zt:dn M β:=by
  refine⟨hβo,?_,fun γ pJ=>?_⟩
  · rcases ku M hα with h0|h0
    · exact hβo.2.1 α _ wm h0
    · exact h0 ▸ wm
  · obtain⟨y,hy,BH⟩:= (db M uj).mp pJ;obtain⟨n,hn,rfl⟩:= (dh M hf).mp hy
    have h1:=gY M (bk (rU n hn) BH) (rU n hn) BH;have h2:=u7 n hn;rcases h1 with hlt|rH
    · exact hβo.2.1 _ _ h2 hlt
    · exact rH ▸ h2
 have BI: ∀u6,jO M α u6->u6=β:=by
  rintro u6 ⟨f',_,_,hf',hf0',hfs',rfl⟩
  have rH:f'=f:=by
   let ψ:ah:=an 3 (al (cg 1 0 3 4 5 6 7) (cg 2 0 3 4 5 6 7));let N:=bp M.1 [M.1,f',f]
   have hiff: ∀n,R n (a4 M) →
    (EvalFormula R ψ (updateEnv N 0 n)↔aY M f' n=aY M f n):=by
    intro n hn;rw [a9];constructor
    · rintro⟨y,hy⟩;rw [aZ,a7,a7]at hy;simp [updateEnv,N,bp]at hy
      exact((aW M hf' hn).mp hy.1).symm.trans ((aW M hf hn).mp hy.2)
    · intro he;refine⟨aY M f n,?_⟩
      rw [aZ,a7,a7];simp [updateEnv,N,bp];exact⟨he ▸ (aV M hf' hn).2,(aV M hf hn).2⟩
   exact nr M hf' hf fun n hn=> (hiff n hn).mp <|eK M ψ N
    ((hiff _ (bF M)).mpr (hf0'.trans hf0.symm))
    (fun k hk ih=> (hiff _ (br M hk)).mpr
     ((hfs' k hk).trans (((hiff k hk).mp ih) ▸ (td k hk).symm))) n hn
  rw [rH]
 have r6: ∀po,dn M po->R α po->(R β po∨β=po):=by
  intro po hlam xN;apply jT M hβo hlam.1;intro z hz;obtain⟨y,hy,hzy⟩:= (db M uj).mp hz
  obtain⟨n,hn,rfl⟩:= (dh M hf).mp hy;let ψ:ah:=an 3 (al (cg 1 0 3 4 5 6 7) (aa 3 2))
  let N:=bp M.1 [M.1,f,po]
  have hiff: ∀k,R k (a4 M) →
   (EvalFormula R ψ (updateEnv N 0 k)↔R (aY M f k) po):=by
   intro k hk;rw [a9];constructor
   · rintro⟨u,hu⟩;rw [aZ,a7]at hu;dsimp [EvalFormula]at hu;simp [updateEnv,N,bp]at hu
     have he:= (aW M hf hk).mp hu.1;rw [← he];exact hu.2
   · intro hl;refine⟨aY M f k,?_⟩
     rw [aZ,a7];dsimp [EvalFormula];simp [updateEnv,N,bp];exact⟨(aV M hf hk).2,hl⟩
  have Kt:R (aY M f n) po:= (hiff n hn).mp <|eK M ψ N
   ((hiff _ (bF M)).mpr (hf0 ▸ xN))
   (fun k hk ih=> (hiff _ (br M hk)).mpr (td k hk ▸ hlam.2.2 _ ((hiff k hk).mp ih))) n hn
  exact hlam.1.2.1 _ _ Kt hzy
 exact⟨zt,wm,BI,r6⟩
private def cP(M:bi U R)(α:U):U:=gk (aE R α) (fun h=>aA (lc M h)) (fun _=>bg M)
private theorem jU(M:bi U R){α:U}(hα:aE R α):jO M α (cP M α):=by
 dsimp [cP];rw [bG hα];exact az (lc M hα)
private theorem ln(M:bi U R){α β:U}(hα:aE R α):jO M α β↔β=cP M α:=
 ⟨(jP M hα (jU M hα)).2.2.1 β,fun h=>h ▸ jU M hα⟩
private theorem cq(M:bi U R){α:U}(hα:aE R α):dn M (cP M α):= (jP M hα (jU M hα)).1
private theorem e8(M:bi U R){α:U}(hα:aE R α):R α (cP M α):= (jP M hα (jU M hα)).2.1
private def kf(M:bi U R)(po g:U):Prop:=aE R po∧(∃p5,aq R p5∧ay R g po p5)∧
 ∀γ,R γ po → ∀z,R z (aY M g γ)↔(aq R z∧ ∃δ,R δ γ∧ ∀w,R w z->R w (aY M g δ))
private def kV(po g k:Nat):ah:=al (an k (al (aj k (k+1)) (iI g po k (k+2)))) (af k (ae (aa k po)
   (af (k+1) (ae (cg g k (k+1) (k+4) (k+5) (k+6) (k+7)) (af (k+2) (fiff (aa (k+2) (k+1))
      (al (aj (k+2) (k+4)) (an (k+3) (al (aa (k+3) k) (an (k+4) (al
         (cg g (k+3) (k+4) (k+5) (k+6) (k+7) (k+8)) (af (k+5) (ae (aa (k+5) (k+2))
           (aa (k+5) (k+4)))))))))))))))
private theorem gi(M:bi U R){po g k:Nat}{N:Nat->U}
 (ho:aE R (N po)) (hl:po<k:=by omega) (hg:g<k:=by omega):
 EvalFormula R (kV po g k) N↔kf M (N po) (N g):=by
 rw [kV,aZ,a9];constructor
 · rintro⟨⟨p5,hrng⟩,hrec⟩;rw [aZ,ct,dj]at hrng;simp [updateEnv,cb g k,cb po k]at hrng
   refine⟨ho,⟨p5,hrng.1,hrng.2⟩,fun γ pJ z=>?_⟩
   have h1:=hrec γ (by simpa [EvalFormula,updateEnv,cb po k] using pJ)
    (aY M (N g) γ)
   dsimp [EvalFormula]at h1;rw [a7]at h1
   have h2:=h1 (by simpa [updateEnv,cb g (k+1),cb g k]
    using(aV M hrng.2 pJ).2) z
   rw [d9,aZ,ct,a9]at h2;refine⟨fun hz=>?_,fun⟨rf,δ,pC,hsub⟩=>?_⟩
   · have h3:=h2.mp (by simpa [EvalFormula,updateEnv] using hz)
     refine⟨by simpa [updateEnv] using h3.1,?_⟩
     obtain⟨δ,py⟩:=h3.2;rw [aZ,a9]at py;obtain⟨pC,Ku,hvδ⟩:=py;rw [aZ,a7]at hvδ
     dsimp [EvalFormula]at pC hvδ
     simp [updateEnv,cb g (k+4),cb g (k+3),cb g (k+2),cb g (k+1),cb g k]at pC hvδ
     have E4:R δ (N po):=ho.2.1 γ δ pJ pC;rw [(aW M hrng.2 E4).mp hvδ.1]at hvδ;exact⟨δ,pC,hvδ.2⟩
   · have h3:EvalFormula R _ _:=h2.mpr ⟨by simpa [updateEnv] using rf,δ,by
      rw [aZ,a9];refine⟨by simpa [EvalFormula,updateEnv] using pC,aY M (N g) δ,?_⟩
      rw [aZ,a7];dsimp [EvalFormula]
      simp [updateEnv,cb g (k+4),cb g (k+3),cb g (k+2),cb g (k+1),cb g k]
      exact⟨(aV M hrng.2 (ho.2.1 γ δ pJ pC)).2,hsub⟩⟩
     simpa [EvalFormula,updateEnv] using h3
 · rintro⟨_,⟨p5,pU,hgf⟩,hrec⟩;refine⟨⟨p5,?_⟩,fun γ pJ E5=>?_⟩
   · rw [aZ,ct,dj];simp [updateEnv,cb g k,cb po k];exact⟨pU,hgf⟩
   · have wq:R γ (N po):=by simpa [EvalFormula,updateEnv,cb po k] using pJ
     dsimp [EvalFormula];rw [a7];intro hm z
     have hv:E5=aY M (N g) γ:= (aW M hgf wq).mp
      (by simpa [updateEnv,cb g (k+1),cb g k] using hm)
     subst hv;rw [d9,aZ,ct,a9];refine⟨fun hz=>?_,fun⟨rf,δ,py⟩=>?_⟩
     · have zv:= (hrec γ wq z).mp (by simpa [EvalFormula,updateEnv] using hz)
       obtain⟨rf,δ,pC,hsub⟩:=zv;refine⟨by simpa [updateEnv] using rf,δ,?_⟩
       rw [aZ,a9];refine⟨by simpa [EvalFormula,updateEnv] using pC,aY M (N g) δ,?_⟩
       rw [aZ,a7];dsimp [EvalFormula]
       simp [updateEnv,cb g (k+4),cb g (k+3),cb g (k+2),cb g (k+1),cb g k]
       exact⟨(aV M hgf (ho.2.1 γ δ wq pC)).2,hsub⟩
     · rw [aZ,a9]at py;obtain⟨pC,Ku,hvδ⟩:=py;rw [aZ,a7]at hvδ;dsimp [EvalFormula]at pC hvδ
       simp [updateEnv,cb g (k+4),cb g (k+3),cb g (k+2),cb g (k+1),cb g k]at pC hvδ
       rw [(aW M hgf (ho.2.1 γ δ wq pC)).mp hvδ.1]at hvδ
       have y9:= (hrec γ wq z).mpr ⟨by simpa [updateEnv] using rf,δ,pC,hvδ.2⟩
       simpa [EvalFormula,updateEnv] using y9
private theorem kW(M:bi U R){l₁ l₂ pX p7:U}(h1:kf M l₁ pX) (h2:kf M l₂ p7):
 ∀γ,R γ l₁->R γ l₂->aY M pX γ=aY M p7 γ:=by
 obtain⟨_,_,hf₁⟩:=h1.2.1;obtain⟨_,_,hf₂⟩:=h2.2.1
 let ψ:ah:=al (aa 0 1) (al (aa 0 2) (fnot (an 5 (al (cg 3 0 5 6 7 8 9) (cg 4 0 5 6 7 8 9)))))
 obtain⟨D,hD⟩:=eJ M.2 ψ (bp M.1 [M.1,l₁,l₂,pX,p7])
 have qM: ∀γ,R γ D↔ (R γ l₁∧R γ l₂∧aY M pX γ≠aY M p7 γ):=by
  intro γ;rw [hD,aZ,aZ];dsimp [fnot,EvalFormula];rw [a9];simp [updateEnv,bp];constructor
  · rintro⟨_,ha,hb,hn⟩;refine⟨ha,hb,fun he=>hn (aY M pX γ) ?_⟩
    rw [aZ,a7,a7];simp [updateEnv,bp]
    exact⟨(aV M h1.2.1.choose_spec.2 ha).2,he ▸ (aV M h2.2.1.choose_spec.2 hb).2⟩
  · rintro⟨ha,hb,p3⟩;refine⟨⟨l₁,ha⟩,ha,hb,fun v hv=>p3 ?_⟩
    rw [aZ,a7,a7]at hv;simp [updateEnv,bp]at hv
    exact((aW M h1.2.1.choose_spec.2 ha).mp hv.1).symm.trans
     ((aW M h2.2.1.choose_spec.2 hb).mp hv.2)
 intro γ E6 E7;apply aB;intro p3;obtain⟨te,uk,qe⟩:=nH M ⟨γ,(qM γ).mpr ⟨E6,E7,p3⟩⟩
 obtain⟨ha,hb,q6⟩:= (qM te).mp uk;apply q6;apply jK M;intro z;rw [h1.2.2 te ha z,h2.2.2 te hb z]
 refine aG fun _=> ⟨fun⟨δ,py,hs⟩=> ⟨δ,py,fun w hw=>?_⟩,fun⟨δ,py,hs⟩=> ⟨δ,py,fun w hw=>?_⟩⟩
 · have he:aY M pX δ=aY M p7 δ:=aB fun h=>
    qe δ py ((qM δ).mpr ⟨h1.1.2.1 _ _ ha py,h2.1.2.1 _ _ hb py,h⟩)
   exact he ▸ hs w hw
 · have he:aY M pX δ=aY M p7 δ:=aB fun h=>
    qe δ py ((qM δ).mpr ⟨h1.1.2.1 _ _ ha py,h2.1.2.1 _ _ hb py,h⟩)
   exact he.symm ▸ hs w hw
private theorem fT(M:bi U R){po:U}(hlam:aE R po): ∃g,kf M po g:=by
 let BJ:ah:=al (aa 0 1) (fnot (an 2 (kV 0 2 3)));obtain⟨E8,zz⟩:=eJ M.2 BJ (bp M.1 [M.1,fK M])
 have qN: ∀α,R α E8↔ (aE R α∧ ¬ ∃g,kf M α g):=by
  intro α;rw [zz,aZ];dsimp [fnot,EvalFormula];rw [a9];constructor
  · rintro⟨_,ho,hn⟩;have ho':aE R α:=by simpa [updateEnv,bp,co] using ho
    refine⟨ho',fun⟨g,hg⟩=>hn ⟨g,?_⟩⟩
    exact(gi M (by simpa [updateEnv,bp] using ho')).mpr (by simpa [updateEnv,bp] using hg)
  · rintro⟨ho,hn⟩;refine⟨ho.1,by simpa [updateEnv,bp,co] using ho,fun⟨g,hg⟩=>hn ⟨g,?_⟩⟩
    have tP:= (gi M (by simpa [updateEnv,bp] using ho)).mp hg;simpa [updateEnv,bp] using tP
 apply aB;intro E9;obtain⟨μ,hμ,qe⟩:=nH M ⟨po,(qN po).mpr ⟨hlam,E9⟩⟩;obtain⟨hμo,tQ⟩:= (qN μ).mp hμ
 have ih: ∀α,R α μ → ∃g,kf M (bf M α) g:=by
  intro α hα
  by_cases hs:R (bf M α) μ
  · exact aB fun hn=>qe _ hs ((qN _).mpr ⟨bR M (bk hμo hα),hn⟩)
  · have Kv:bf M α=μ:= (gY M (bk hμo hα) hμo hα).resolve_left hs
    have wr: ∃g,kf M α g:=aB fun hn=>qe α hα ((qN α).mpr ⟨bk hμo hα,hn⟩);obtain⟨g,hg⟩:=wr
    obtain⟨p5,pU,hgf⟩:=hg.2.1
    let Kw:ah:=an 2 (an 3 (al (ai 2 3 0 4 5 6) (an 4 (al (cg 1 2 4 5 6 7 8) (af 5 (fiff (aa 5 3)
       (al (aj 5 6) (af 6 (ae (aa 6 5) (aa 6 4))))))))))
    obtain⟨FP,Iy⟩:=eJ M.2 Kw (bp M.1 [M.1,g])
    have tt: ∀δ p,R δ α->(au R FP δ p↔p=dk M (aY M g δ)):=by
     intro δ p py;have zA:aq R δ:= ⟨α,py⟩;have ws:aq R (aY M g δ):= ⟨p5,(aV M hgf py).1⟩
     constructor
     · rintro⟨q,hq,hqF⟩;obtain⟨_,h⟩:= (Iy q).mp hqF;rw [a9]at h;obtain⟨DL,wt⟩:=h
       rw [a9]at wt;obtain⟨p',hp'⟩:=wt;rw [aZ,bv,a9]at hp';obtain⟨DM,v,hv⟩:=hp'
       simp [updateEnv]at DM;obtain⟨rfl,rfl⟩:=bo M hq DM;rw [aZ,a7]at hv;simp [updateEnv,bp]at hv
       have wu:v=aY M g δ:= (aW M hgf py).mp hv.1;subst wu;apply jK M;intro z;have hz:=hv.2 z
       rw [d9,aZ,ct]at hz;dsimp [EvalFormula]at hz;simp [updateEnv]at hz
       exact hz.trans (cc M ws).symm
     · rintro rfl;have qT:=cQ M ws;refine⟨dc M δ _,a8 M zA qT,(Iy _).mpr ⟨bt M zA qT,?_⟩⟩
       rw [a9];refine⟨δ,?_⟩
       rw [a9];refine⟨dk M (aY M g δ),?_⟩
       rw [aZ,bv,a9];refine⟨by simpa [updateEnv,bp] using a8 M zA qT,aY M g δ,?_⟩
       rw [aZ,a7];refine⟨by simpa [updateEnv,bp] using(aV M hgf py).2,fun z=>?_⟩
       rw [d9,aZ,ct];dsimp [EvalFormula];simp [updateEnv];exact cc M ws
    rcases g4 M hg.1.1 (fun δ qa qb py h1 h2=>
     ((tt δ qa py).mp h1).trans ((tt δ qb py).mp h2).symm) with⟨ps,BK,qT⟩
    let A6:=f9 M ps;have u8:aq R A6:=dN M BK;let zB:=ga M p5 (lQ M A6)
    have zC:aq R zB:=cD M pU (cT M u8)
    have zl:ay R g α zB:=kD M hgf (fun δ py=>(cC M pU (cT M u8)).mpr (aR (aV M hgf py).1))
    obtain⟨tu,tn,q4⟩:=gZ M zl hg.1.1 (ch M α) ((cC M pU (cT M u8)).mpr (aU ((dq M u8).mpr rfl)))
    refine⟨cY M g α A6,bR M hg.1,⟨zB,zC,tu⟩,fun γ pJ z=>?_⟩
    rcases(a5 M hg.1.1).mp pJ with u9|rfl
    · rw [q4 γ u9,hg.2.2 γ u9 z]
      exact aG fun _=> ⟨fun⟨δ,py,hs⟩=>⟨δ,py,fun w hw=> (q4 δ (hg.1.2.1 γ δ u9 py)).symm ▸ hs w hw⟩,
       fun⟨δ,py,hs⟩=>⟨δ,py,fun w hw=> (q4 δ (hg.1.2.1 γ δ u9 py)) ▸ hs w hw⟩⟩
    · rw [tn,db M BK];constructor
      · rintro⟨p,hp,hzp⟩;obtain⟨_,δ,py,hm⟩:= (qT p).mp hp
        rw [(tt δ p py).mp hm,cc M ⟨p5,(aV M hgf py).1⟩]at hzp
        exact⟨hzp.1,δ,py,fun w hw=> (q4 δ py).symm ▸ hzp.2 w hw⟩
      · rintro⟨rf,δ,py,hs⟩
        refine⟨dk M (aY M g δ),(qT _).mpr ⟨cQ M ⟨p5,(aV M hgf py).1⟩,δ,py,(tt δ _ py).mpr rfl⟩,
         (cc M ⟨p5,(aV M hgf py).1⟩).mpr ⟨rf,fun w hw=> (q4 δ py) ▸ hs w hw⟩⟩
 let Kx:ah:=an 2 (an 3 (al (aa 2 1) (al (ai 2 3 0 4 5 6) (an 4 (an 5 (al (ak 2 4 6)
    (al (kV 4 5 6) (cg 5 2 3 6 7 8 9))))))))
 obtain⟨FV,Iz⟩:=eJ M.2 Kx (bp M.1 [M.1,μ])
 have tw: ∀α v,R α μ →
  (au R FV α v↔ ∃g,kf M (bf M α) g∧aY M g α=v):=by
  intro α v hα;have hαo:=bk hμo hα;have tf:=bR M hαo
  have qx:R α (bf M α):= (a5 M hαo.1).mpr (aU rfl);constructor
  · rintro⟨p,hp,sZ⟩;obtain⟨_,h⟩:= (Iz p).mp sZ;rw [a9]at h;obtain⟨ul,tS⟩:=h
    rw [a9]at tS;obtain⟨v',s6⟩:=tS;rw [aZ,aZ,bv,a9]at s6;obtain⟨zD,hp',BL,tT⟩:=s6
    simp [EvalFormula,updateEnv,bp]at zD hp';obtain⟨rfl,rfl⟩:=bo M hp hp'
    rw [a9]at tT;obtain⟨g,hg⟩:=tT;rw [aZ,cL,aZ]at hg
    have BM:BL=bf M α:= (bN M hαo.1).mp (by simpa [updateEnv,bp] using hg.1);subst BM
    rw [gi M (by simpa [updateEnv,bp] using tf),a7]at hg;simp [updateEnv]at hg
    obtain⟨_,_,hgf⟩:=hg.2.1.2.1;exact⟨g,hg.2.1,((aW M hgf qx).mp hg.2.2).symm⟩
  · rintro⟨g,hg,rfl⟩;obtain⟨p5,pU,hgf⟩:=hg.2.1;have hvs:aq R (aY M g α):= ⟨p5,(aV M hgf qx).1⟩
    refine⟨dc M α _,a8 M hαo.1 hvs,(Iz _).mpr ⟨bt M hαo.1 hvs,?_⟩⟩
    rw [a9];refine⟨α,?_⟩
    rw [a9];refine⟨aY M g α,?_⟩
    rw [aZ,aZ,bv,a9]
    refine⟨by simpa [EvalFormula,updateEnv,bp] using hα,
     by simpa [updateEnv,bp] using a8 M hαo.1 hvs,bf M α,?_⟩
    rw [a9];refine⟨g,?_⟩
    rw [aZ,cL,aZ,gi M (by simpa [updateEnv,bp] using tf),a7];simp [updateEnv]
    exact⟨(bN M hαo.1).mpr rfl,⟨tf,⟨p5,pU,hgf⟩,hg.2.2⟩,(aV M hgf qx).2⟩
 have wv: ∀α qS uh,R α μ->au R FV α qS->au R FV α uh->qS=uh:=by
  intro α qS uh hα h1 h2;obtain⟨pX,hg₁,rfl⟩:= (tw α qS hα).mp h1
  obtain⟨p7,hg₂,rfl⟩:= (tw α uh hα).mp h2;have qx:= (a5 M ⟨μ,hα⟩).mpr (aU rfl)
  exact kW M hg₁ hg₂ α qx qx
 obtain⟨p5,pU,hrng⟩:=g4 M hμo.1 wv;let yA:=ja M (il M μ p5) FV;have qT:=b9 M hμo.1 pU
 have r7:ay R yA μ p5:=by
  refine⟨fJ M FV qT,fun p hp=>?_,fun α hα=>?_⟩
  · obtain⟨x,y,hx,hy,rfl⟩:= (bS M hμo.1 pU).mp ((dd M qT).mp hp).1
    exact⟨x,y,hx,hy,a8 M ⟨μ,hx⟩ ⟨p5,hy⟩⟩
  · obtain⟨g,hg⟩:=ih α hα;obtain⟨r1,A7,hgf⟩:=hg.2.1;have qx:= (a5 M ⟨μ,hα⟩).mpr (aU rfl)
    let v:=aY M g α;have hvs:aq R v:= ⟨r1,(aV M hgf qx).1⟩
    have hm:au R FV α v:=(tw α v hα).mpr ⟨g,⟨hg.1,⟨r1,A7,hgf⟩,hg.2.2⟩,rfl⟩
    have IA:R v p5:= (hrng v).mpr ⟨hvs,α,hα,hm⟩
    refine⟨v,IA,(dg M ⟨μ,hα⟩ hvs).mpr ((dd M qT).mpr ⟨(bS M hμo.1 pU).mpr ⟨α,v,hα,IA,rfl⟩,
      (dg M ⟨μ,hα⟩ hvs).mp hm⟩),fun v' s6=>?_⟩
    obtain⟨p,hp,rp⟩:=s6;exact wv α v' v hα ⟨p,hp,((dd M qT).mp rp).2⟩ hm
 have hgμ_eq: ∀α g,R α μ->kf M (bf M α) g->aY M yA α=aY M g α:=by
  intro α g hα hg;obtain⟨p,hp,rp⟩:= (aV M r7 hα).2
  exact wv α _ _ hα ⟨p,hp,((dd M qT).mp rp).2⟩ ((tw α _ hα).mpr ⟨g,hg,rfl⟩)
 refine tQ ⟨yA,hμo,⟨p5,pU,r7⟩,fun γ pJ z=>?_⟩
 obtain⟨g,hg⟩:=ih γ pJ;have rr:= (a5 M ⟨μ,pJ⟩).mpr (aU rfl);rw [hgμ_eq γ g pJ hg,hg.2.2 γ rr z]
 refine aG fun _=> ⟨fun⟨δ,pC,hs⟩=> ⟨δ,pC,fun w hw=>?_⟩,fun⟨δ,pC,hs⟩=> ⟨δ,pC,fun w hw=>?_⟩⟩
 · have qk:=hμo.2.1 γ δ pJ pC;obtain⟨g',tP⟩:=ih δ qk
   rw [hgμ_eq δ g' qk tP, ← kW M hg tP δ ((a5 M ⟨μ,pJ⟩).mpr (aR pC)) ((a5 M ⟨μ,qk⟩).mpr (aU rfl))]
   exact hs w hw
 · have qk:=hμo.2.1 γ δ pJ pC;obtain⟨g',tP⟩:=ih δ qk
   rw [kW M hg tP δ ((a5 M ⟨μ,pJ⟩).mpr (aR pC)) ((a5 M ⟨μ,qk⟩).mpr (aU rfl)), ← hgμ_eq δ g' qk tP]
   exact hs w hw
private def cG(M:bi U R)(α:U):U:=gk (aE R α) (fun h=>aY M (aA (fT M (bR M h))) α) (fun _=>bg M)
private theorem dW(M:bi U R){po g α:U}(hg:kf M po g) (hα:R α po):aY M g α=cG M α:=by
 have hαo:=bk hg.1 hα;dsimp [cG];rw [bG hαo]
 exact kW M hg (az (fT M (bR M hαo))) α hα ((a5 M hαo.1).mpr (aU rfl))
private theorem cs(M:bi U R){α:U}(hα:aE R α):aq R (cG M α):=by
 have hg:=az (fT M (bR M hα));obtain⟨p5,_,hgf⟩:=hg.2.1;rw [← dW M hg ((a5 M hα.1).mpr (aU rfl))]
 exact⟨p5,(aV M hgf ((a5 M hα.1).mpr (aU rfl))).1⟩
private theorem g0(M:bi U R){α z:U}(hα:aE R α):
 R z (cG M α)↔ (aq R z∧ ∃δ,R δ α∧ ∀w,R w z->R w (cG M δ)):=by
 have hg:=az (fT M (bR M hα));have qx:= (a5 M hα.1).mpr (aU rfl);rw [← dW M hg qx,hg.2.2 α qx z]
 refine aG fun _=> ⟨fun⟨δ,py,hs⟩=>⟨δ,py,fun w hw=>dW M hg ((a5 M hα.1).mpr (aR py)) ▸ hs w hw⟩,
  fun⟨δ,py,hs⟩=>⟨δ,py,fun w hw=> (dW M hg ((a5 M hα.1).mpr (aR py))).symm ▸ hs w hw⟩⟩
private theorem oI(M:bi U R):cG M (bg M)=bg M:=by
 apply jK M;intro z;rw [g0 M (js M)];exact⟨fun⟨_,δ,py,_⟩=>aD (bE M δ py),fun h=>aD (bE M z h)⟩
private theorem cz(M:bi U R){α:U}(hα:aE R α):IsTransitive R (cG M α):=by
 intro y z hy hz;obtain⟨_,δ,va,hsub⟩:= (g0 M hα).mp hy;have Fa:=hsub z hz
 obtain⟨rf,η,BN,BO⟩:= (g0 M (bk hα va)).mp Fa;exact(g0 M hα).mpr ⟨rf,η,hα.2.1 δ η va BN,BO⟩
private theorem fQ(M:bi U R){α β:U}(hβ:aE R β)(h:R α β∨α=β): ∀z,R z (cG M α)->R z (cG M β):=by
 rcases h with xL|rfl
 · intro z hz;obtain⟨rf,δ,va,hs⟩:= (g0 M (bk hβ xL)).mp hz
   exact(g0 M hβ).mpr ⟨rf,δ,hβ.2.1 α δ xL va,hs⟩
 · exact fun _ h=>h
private theorem gV(M:bi U R){α:U}(hα:aE R α):cG M (bf M α)=dk M (cG M α):=by
 apply jK M;intro z;rw [g0 M (bR M hα),cc M (cs M hα)]
 refine aG fun _=> ⟨fun⟨δ,py,hs⟩ w hw=>fQ M hα ((a5 M hα.1).mp py) w (hs w hw),
  fun hs=> ⟨α,(a5 M hα.1).mpr (aU rfl),hs⟩⟩
private theorem dR(M:bi U R){po z:U}(hl:dn M po):R z (cG M po)↔ ∃α,R α po∧R z (cG M α):=by
 rw [g0 M hl.1];constructor
 · rintro⟨rf,δ,py,hs⟩;refine⟨bf M δ,hl.2.2 δ py,?_⟩
   rw [gV M (bk hl.1 py),cc M (cs M (bk hl.1 py))];exact⟨rf,hs⟩
 · rintro⟨α,hα,hz⟩;obtain⟨rf,δ,py,hs⟩:= (g0 M (bk hl.1 hα)).mp hz;exact⟨rf,δ,hl.1.2.1 α δ hα py,hs⟩
private theorem lM(M:bi U R){α β:U}(hβ:aE R β)(h:R α β):R (cG M α) (cG M β):=by
 have hα:=bk hβ h;exact(g0 M hβ).mpr ⟨cs M hα,α,h,fun _ hw=>hw⟩
private theorem da(M:bi U R){α β:U}(hβ:aE R β)(h:R α β):R α (cG M β):=by
 let ze:ah:=al (aa 0 1)
  (an 2 (al (aa 2 0) (an 3 (an 4 (al (ak 0 3 5) (al (kV 3 4 5)
    (an 5 (al (cg 4 0 5 6 7 8 9) (fnot (aa 2 5))))))))))
 obtain⟨D,hD⟩:=eJ M.2 ze (bp M.1 [M.1,fK M])
 have qM: ∀γ,R γ D↔ (aE R γ∧ ∃δ,R δ γ∧ ¬R δ (cG M γ)):=by
  intro γ;rw [hD,aZ,a9];constructor
  · rintro⟨_,ho,δ,py⟩;have ho':aE R γ:=by simpa [EvalFormula,updateEnv,bp,co] using ho
    have r8:=bR M ho';rw [aZ,a9]at py;obtain⟨pC,Fb,wx⟩:=py;simp [EvalFormula,updateEnv]at pC
    rw [a9]at wx;obtain⟨g,hg⟩:=wx;rw [aZ,cL,aZ]at hg
    have wz:Fb=bf M γ:= (bN M ho'.1).mp (by simpa [updateEnv,bp] using hg.1);subst wz
    rw [gi M (by simpa [updateEnv,bp] using r8),a9]at hg
    obtain⟨hgv,E5,hvγ⟩:=hg.2;simp [updateEnv]at hgv;rw [aZ,a7]at hvγ
    dsimp [fnot,EvalFormula]at hvγ;simp [updateEnv]at hvγ;obtain⟨_,_,hgf⟩:=hgv.2.1
    have rr:= (a5 M ho'.1).mpr (aU rfl);have wu:= ((aW M hgf rr).mp hvγ.1).trans (dW M hgv rr)
    exact⟨ho',δ,pC,wu ▸ hvγ.2⟩
  · rintro⟨ho,δ,pC,vq⟩;have r8:=bR M ho;obtain⟨g,hgv⟩:=fT M r8;obtain⟨p5,pU,hgf⟩:=hgv.2.1
    have rr:= (a5 M ho.1).mpr (aU rfl);have wu:=dW M hgv rr
    refine⟨ho.1,by simpa [EvalFormula,updateEnv,bp,co] using ho,δ,?_⟩
    rw [aZ,a9];refine⟨by simpa [EvalFormula,updateEnv,bp] using pC,bf M γ,?_⟩
    rw [a9];refine⟨g,?_⟩
    rw [aZ,cL,aZ,gi M (by simpa [updateEnv,bp] using r8),a9]
    refine⟨by simpa [updateEnv,bp] using(bN M ho.1).mpr rfl,
     ⟨by simpa [updateEnv,bp] using⟨r8,⟨p5,pU,hgf⟩,hgv.2.2⟩,cG M γ,?_⟩⟩
    rw [aZ,a7];dsimp [fnot,EvalFormula];simp [updateEnv];exact⟨wu ▸ (aV M hgf rr).2,vq⟩
 apply aB;intro DK;obtain⟨te,uk,qe⟩:=nH M ⟨β,(qM β).mpr ⟨hβ,α,h,DK⟩⟩
 obtain⟨rl,δ,pC,Ky⟩:= (qM te).mp uk;apply Ky;refine(g0 M rl).mpr ⟨⟨te,pC⟩,δ,pC,fun w hw=>?_⟩
 apply aB;intro Kz;exact qe δ pC ((qM δ).mpr ⟨bk rl pC,w,hw,Kz⟩)
private theorem jM(M:bi U R){α:U}(hα:aE R α): ¬R α (cG M α):=by
 let ψ:ah:=al (aa 0 1)
  (an 2 (an 3 (al (ak 0 2 4) (al (kV 2 3 4) (an 4 (al (cg 3 0 4 5 6 7 8) (aa 0 4)))))))
 obtain⟨C,hC⟩:=eJ M.2 ψ (bp M.1 [M.1,fK M])
 have um: ∀γ,R γ C↔ (aE R γ∧R γ (cG M γ)):=by
  intro γ;rw [hC,aZ,a9];constructor
  · rintro⟨_,ho,Fb,wx⟩;have ho':aE R γ:=by simpa [EvalFormula,updateEnv,bp,co] using ho
    have r8:=bR M ho';rw [a9]at wx;obtain⟨g,hg⟩:=wx;rw [aZ,cL,aZ]at hg
    have wz:Fb=bf M γ:= (bN M ho'.1).mp (by simpa [updateEnv,bp] using hg.1);subst wz
    rw [gi M (by simpa [updateEnv,bp] using r8),a9]at hg
    obtain⟨hgv,E5,hvγ⟩:=hg.2;simp [updateEnv]at hgv;rw [aZ,a7]at hvγ
    dsimp [EvalFormula]at hvγ;simp [updateEnv]at hvγ;obtain⟨_,_,hgf⟩:=hgv.2.1
    have rr:= (a5 M ho'.1).mpr (aU rfl)
    exact⟨ho',(((aW M hgf rr).mp hvγ.1).trans (dW M hgv rr)) ▸ hvγ.2⟩
  · rintro⟨ho,rN⟩;have r8:=bR M ho;obtain⟨g,hgv⟩:=fT M r8;obtain⟨p5,pU,hgf⟩:=hgv.2.1
    have rr:= (a5 M ho.1).mpr (aU rfl)
    refine⟨ho.1,by simpa [EvalFormula,updateEnv,bp,co] using ho,bf M γ,?_⟩
    rw [a9];refine⟨g,?_⟩
    rw [aZ,cL,aZ,gi M (by simpa [updateEnv,bp] using r8),a9]
    refine⟨by simpa [updateEnv,bp] using(bN M ho.1).mpr rfl,
     ⟨by simpa [updateEnv,bp] using⟨r8,⟨p5,pU,hgf⟩,hgv.2.2⟩,cG M γ,?_⟩⟩
    rw [aZ,a7];dsimp [EvalFormula];simp [updateEnv];exact⟨(dW M hgv rr) ▸ (aV M hgf rr).2,rN⟩
 intro h;obtain⟨γ,pJ,qe⟩:=nH M ⟨α,(um α).mpr ⟨hα,h⟩⟩;obtain⟨rl,Fc⟩:= (um γ).mp pJ
 obtain⟨_,δ,pC,hsub⟩:= (g0 M rl).mp Fc;exact qe δ pC ((um δ).mpr ⟨bk rl pC,hsub δ pC⟩)
private theorem i3(M:bi U R){α β:U}(hα:aE R α) (hβ:aE R β):R α (cG M β)↔R α β:=by
 refine⟨fun h=>?_,da M hβ⟩
 rcases b6 M hα hβ with hlt|rfl|vv
 · exact hlt
 · exact aD (jM M hα h)
 · exact aD (jM M hα (fQ M hα (aR vv) α h))
private def kg(x α k:Nat):ah:=an k (an (k+1) (al (ak α k (k+2)) (al (kV k (k+1) (k+2))
   (an (k+2) (al (cg (k+1) α (k+2) (k+3) (k+4) (k+5) (k+6)) (aa x (k+2)))))))
private theorem fG(M:bi U R){x α k:Nat}{N:Nat->U}
 (ho:aE R (N α)) (hx:x<k:=by omega) (hα:α<k:=by omega):
 EvalFormula R (kg x α k) N↔R (N x) (cG M (N α)):=by
 have r8:=bR M ho;have qx:= (a5 M ho.1).mpr (aU rfl);rw [kg,a9];constructor
 · rintro⟨BL,tT⟩;rw [a9]at tT;obtain⟨g,hg⟩:=tT;rw [aZ,cL,aZ]at hg
   have wz:BL=bf M (N α):=
    (bN M ho.1).mp (by simpa [updateEnv,show α≠k+1 by omega,show α≠k by omega] using hg.1)
   subst wz;rw [gi M (by simpa [updateEnv] using r8),a9]at hg
   obtain⟨hgv,v,hv⟩:=hg.2;simp [updateEnv]at hgv;rw [aZ,a7]at hv;dsimp [EvalFormula]at hv
   simp [updateEnv,show α≠k+2 by omega,show α≠k+1 by omega,show α≠k by omega,
    cb x (k+2),cb x (k+1),cb x k]at hv
   obtain⟨_,_,hgf⟩:=hgv.2.1;have EN:= (aW M hgf qx).mp hv.1;have EO:=dW M hgv qx
   rw [← EO, ← EN];exact hv.2
 · intro rN;obtain⟨g,hgv⟩:=fT M r8;obtain⟨p5,pU,hgf⟩:=hgv.2.1
   refine⟨bf M (N α),?_⟩;rw [a9];refine⟨g,?_⟩
   rw [aZ,cL,aZ,gi M (by simpa [updateEnv] using r8),a9]
   refine⟨by simpa [updateEnv,show α≠k+1 by omega,show α≠k by omega] using(bN M ho.1).mpr rfl,
    ⟨by simpa [updateEnv] using r8,⟨p5,pU,by simpa [updateEnv] using hgf⟩,
     by simpa [updateEnv] using hgv.2.2⟩,cG M (N α),?_⟩
   rw [aZ,a7];dsimp [EvalFormula]
   simp [updateEnv,show α≠k+2 by omega,show α≠k+1 by omega,show α≠k by omega,
    cb x (k+2),cb x (k+1),cb x k]
   exact⟨dW M hgv qx ▸ (aV M hgf qx).2,rN⟩
private theorem ld(M:bi U R){x:U}(hx:aq R x): ∃α,aE R α∧R x (cG M α)∧ ∀β,R β α → ¬R x (cG M β):=by
 have ri: ∀z,aq R z → ∃α,aE R α∧R z (cG M α):=by
  let ψ:ah:=fnot (an 2 (al (aa 2 1) (kg 0 2 3)));obtain⟨C,hC⟩:=eJ M.2 ψ (bp M.1 [M.1,fK M])
  have um: ∀z,R z C↔ (aq R z∧ ¬ ∃α,aE R α∧R z (cG M α)):=by
   intro z;rw [hC];refine aG fun _=>?_
   dsimp [ψ,fnot,EvalFormula];rw [a9];refine⟨fun hn ⟨α,ho,hm⟩=>hn ⟨α,?_⟩,fun hn ⟨α,hα⟩=>hn ⟨α,?_⟩⟩
   · rw [aZ,fG M (by simpa [updateEnv,bp] using ho)]
     simpa [EvalFormula,updateEnv,bp,co] using⟨ho,hm⟩
   · rw [aZ]at hα;have ho:aE R α:=by simpa [EvalFormula,updateEnv,bp,co] using hα.1
     rw [fG M (by simpa [updateEnv,bp] using ho)]at hα;exact⟨ho,by simpa [updateEnv,bp] using hα.2⟩
  intro z rf;apply aB;intro E9;obtain⟨u,hu,qe⟩:=nH M ⟨z,(um z).mpr ⟨rf,E9⟩⟩
  obtain⟨Bn,Fd⟩:= (um u).mp hu
  let zE (w α:Nat):ah:=al (aa α 1)
   (al (kg w α 5) (af 4 (ae (aa 4 α) (fnot (kg w 4 5)))))
  let Fe:ah:=an 2 (an 3 (al (ai 2 3 0 4 5 6) (zE 2 3)))
  obtain⟨FR,BP⟩:=eJ M.2 Fe (bp M.1 [M.1,fK M])
  have tx: ∀w α,aq R w →
   (au R FR w α↔(aE R α∧R w (cG M α)∧ ∀β,R β α → ¬R w (cG M β))):=by
   intro w α yv;constructor
   · rintro⟨p,hp,sZ⟩;obtain⟨_,h⟩:= (BP p).mp sZ;rw [a9]at h;obtain⟨w',IB⟩:=h
     rw [a9]at IB;obtain⟨ul,tS⟩:=IB;rw [aZ,bv,aZ,aZ]at tS;obtain⟨hp',ho,hm,hlt⟩:=tS
     simp [EvalFormula,updateEnv,bp,co]at hp' ho;obtain⟨rfl,rfl⟩:=bo M hp hp'
     rw [fG M (by simpa [updateEnv,bp] using ho)]at hm
     refine⟨ho,by simpa [updateEnv,bp] using hm,fun β hβ=>?_⟩
     have hb:=hlt β (by simpa [EvalFormula,updateEnv,bp] using hβ);dsimp [fnot,EvalFormula]at hb
     rw [fG M (by simpa [updateEnv,bp] using bk ho hβ)]at hb;simpa [updateEnv,bp] using hb
   · rintro⟨ho,hm,hlt⟩;refine⟨dc M w α,a8 M yv ho.1,(BP _).mpr ⟨bt M yv ho.1,?_⟩⟩
     rw [a9];refine⟨w,?_⟩;rw [a9];refine⟨α,?_⟩
     rw [aZ,bv,aZ,aZ,fG M (by simpa [updateEnv,bp] using ho)]
     refine⟨by simpa [updateEnv,bp] using a8 M yv ho.1,
      by simpa [EvalFormula,updateEnv,bp,co] using ho,
      by simpa [updateEnv,bp] using hm,fun β hβ=>?_⟩
     have wA:R β α:=by simpa [EvalFormula,updateEnv,bp] using hβ
     dsimp [fnot,EvalFormula];rw [fG M (by simpa [updateEnv,bp] using bk ho wA)]
     simpa [updateEnv,bp] using hlt β wA
  have BQ: ∀w pp pz,R w u->au R FR w pp->au R FR w pz->pp=pz:=by
   intro w pp pz xO h1 h2;obtain⟨ho₁,ql,BR⟩:= (tx w pp ⟨u,xO⟩).mp h1
   obtain⟨ho₂,qo,BS⟩:= (tx w pz ⟨u,xO⟩).mp h2;rcases b6 M ho₁ ho₂ with h|h|h
   · exact aD (BS pp h ql)
   · exact h
   · exact aD (BR pz h qo)
  obtain⟨B,IC,hB⟩:=g4 M Bn BQ
  have BT:aE R (f9 M B):=kI M IC fun α hα=>by
   obtain⟨_,w,xO,hm⟩:= (hB α).mp hα;exact((tx w α ⟨u,xO⟩).mp hm).1
  refine Fd ⟨bf M (f9 M B),bR M BT,?_⟩
  rw [gV M BT,cc M (cs M BT)];refine⟨Bn,fun w xO=>?_⟩
  have Ff: ∃α,aE R α∧R w (cG M α):=aB fun hn=>qe w xO ((um w).mpr ⟨⟨u,xO⟩,hn⟩)
  rcases eJ M.2 (al (aa 0 1) (kg 2 0 3)) (bp M.1 [M.1,fK M,w]) with⟨Cw,KA⟩
  have wB: ∀α,R α Cw↔ (aE R α∧R w (cG M α)):=by
   intro α;rw [KA,aZ];constructor
   · rintro⟨_,ho,hm⟩;have ho':aE R α:=by simpa [EvalFormula,updateEnv,bp,co] using ho
     rw [fG M (by simpa [updateEnv,bp] using ho')]at hm;exact⟨ho',by simpa [updateEnv,bp] using hm⟩
   · rintro⟨ho,hm⟩;refine⟨ho.1,by simpa [EvalFormula,updateEnv,bp,co] using ho,?_⟩
     rw [fG M (by simpa [updateEnv,bp] using ho)];simpa [updateEnv,bp] using hm
  obtain⟨pp,rm,tz⟩:=Ff;obtain⟨p6,rZ,BU⟩:=nH M ⟨pp,(wB pp).mpr ⟨rm,tz⟩⟩
  obtain⟨hα₀o,vb⟩:= (wB p6).mp rZ
  have xP:R p6 B:= (hB p6).mpr ⟨hα₀o.1,w,xO,(tx w p6 ⟨u,xO⟩).mpr
   ⟨hα₀o,vb,fun β hβ zF=>BU β hβ ((wB β).mpr ⟨bk hα₀o hβ,zF⟩)⟩⟩
  exact fQ M BT (jT M hα₀o BT (fun z hz=> (db M IC).mpr ⟨p6,xP,hz⟩)) w vb
 obtain⟨pp,rm,tz⟩:=ri x hx;rcases eJ M.2 (al (aa 0 1) (kg 2 0 3)) (bp M.1 [M.1,fK M,x]) with⟨Cx,KB⟩
 have wC: ∀α,R α Cx↔ (aE R α∧R x (cG M α)):=by
  intro α;rw [KB,aZ];constructor
  · rintro⟨_,ho,hm⟩;have ho':aE R α:=by simpa [EvalFormula,updateEnv,bp,co] using ho
    rw [fG M (by simpa [updateEnv,bp] using ho')]at hm;exact⟨ho',by simpa [updateEnv,bp] using hm⟩
  · rintro⟨ho,hm⟩;refine⟨ho.1,by simpa [EvalFormula,updateEnv,bp,co] using ho,?_⟩
    rw [fG M (by simpa [updateEnv,bp] using ho)];simpa [updateEnv,bp] using hm
 obtain⟨p6,rZ,qe⟩:=nH M ⟨pp,(wC pp).mpr ⟨rm,tz⟩⟩;obtain⟨ho,hm⟩:= (wC p6).mp rZ
 exact⟨p6,ho,hm,fun β hβ zF=>qe β hβ ((wC β).mpr ⟨bk ho hβ,zF⟩)⟩
private def eY(M:bi U R)(x:U):U:=gk (aq R x) (fun h=>aA (ld M h)) (fun _=>bg M)
private theorem dZ(M:bi U R){x:U}(hx:aq R x):aE R (eY M x)∧R x (cG M (eY M x))∧
 ∀β,R β (eY M x) → ¬R x (cG M β):=by dsimp [eY];rw [bG hx];exact az (ld M hx)
private theorem gK(M:bi U R){po a b:U}(hl:dn M po)
 (ha:R a (cG M po)) (hb:R b (cG M po)):R (gr M a b) (cG M po):=by
 obtain⟨α,hα,tB⟩:= (dR M hl).mp ha;obtain⟨β,hβ,Fg⟩:= (dR M hl).mp hb
 have pJ:R (dL M α β) po:=by
  by_cases h:R α β
  · dsimp [dL];rwa [bG h]
  · dsimp [dL];rwa [bQ h]
 obtain⟨rl,BV,BW⟩:=eE M (bk hl.1 hα) (bk hl.1 hβ)
 refine(dR M hl).mpr ⟨bf M (dL M α β),hl.2.2 _ pJ,?_⟩
 rw [gV M rl,cc M (cs M rl)];refine⟨dv M ⟨_,ha⟩ ⟨_,hb⟩,fun w hw=>?_⟩
 rcases(bX M ⟨_,ha⟩ ⟨_,hb⟩).mp hw with rfl|rfl
 · exact fQ M rl BV w tB
 · exact fQ M rl BW w Fg
private theorem kh(M:bi U R){po a:U}(hl:dn M po)(ha:R a (cG M po)):R (lQ M a) (cG M po):=
 gK M hl ha ha
private theorem eh(M:bi U R){po a b:U}(hl:dn M po)
 (ha:R a (cG M po)) (hb:R b (cG M po)):R (dc M a b) (cG M po):=gK M hl (kh M hl ha) (gK M hl ha hb)
private theorem iK(M:bi U R){po a b:U}(hl:dn M po)
 (hp:R (dc M a b) (cG M po)) (ha:aq R a) (hb:aq R b):R a (cG M po)∧R b (cG M po):=by
 have ht:=cz M hl.1
 have xL:R (gr M a b) (cG M po):=ht _ _ hp ((bX M (cT M ha) (dv M ha hb)).mpr (aU rfl))
 exact⟨ht _ _ xL ((bX M ha hb).mpr (aR rfl)),ht _ _ xL ((bX M ha hb).mpr (aU rfl))⟩
private theorem lo(M:bi U R){po a x:U}(hl:dn M po)
 (hx:aq R x) (ha:R a (cG M po)) (hsub: ∀z,R z x->R z a):R x (cG M po):=by
 obtain⟨α,hα,tB⟩:= (dR M hl).mp ha;have hαo:=bk hl.1 hα;refine(dR M hl).mpr ⟨bf M α,hl.2.2 α hα,?_⟩
 rw [gV M hαo,cc M (cs M hαo)];exact⟨hx,fun z hz=>cz M hαo a z tB (hsub z hz)⟩
private theorem jG(M:bi U R){po a:U}(hl:dn M po)(ha:R a (cG M po)):R (dk M a) (cG M po):=by
 obtain⟨α,hα,tB⟩:= (dR M hl).mp ha;have hαo:=bk hl.1 hα;have tf:=bR M hαo
 refine(dR M hl).mpr ⟨bf M (bf M α),hl.2.2 _ (hl.2.2 α hα),?_⟩
 rw [gV M tf,cc M (cs M tf)];refine⟨cQ M ⟨_,ha⟩,fun z hz=>?_⟩
 obtain⟨rf,hza⟩:= (cc M ⟨_,ha⟩).mp hz;rw [gV M hαo,cc M (cs M hαo)]
 exact⟨rf,fun w hw=>cz M hαo a w tB (hza w hw)⟩
private theorem fL(M:bi U R){po a:U}(hl:dn M po)(ha:R a (cG M po)):R (f9 M a) (cG M po):=by
 obtain⟨α,hα,tB⟩:= (dR M hl).mp ha;have hαo:=bk hl.1 hα;refine(dR M hl).mpr ⟨bf M α,hl.2.2 α hα,?_⟩
 rw [gV M hαo,cc M (cs M hαo)];refine⟨dN M ⟨_,ha⟩,fun z hz=>?_⟩
 obtain⟨y,v9,hzy⟩:= (db M ⟨_,ha⟩).mp hz;exact cz M hαo y z (cz M hαo a y tB v9) hzy
private theorem lf(M:bi U R){po a:U}(hl:dn M po)(ha:R a (cG M po)):R (bf M a) (cG M po):=
 fL M hl (gK M hl ha (kh M hl ha))
private theorem gb(M:bi U R){po:U}(hl:dn M po):R (bg M) (cG M po):=da M hl.1 hl.2.1
private theorem ns(M:bi U R){po f:U}(hl:dn M po)(hf:R f (cG M po)):R (fU M f) (cG M po):=by
 have td:aq R f:= ⟨_,hf⟩
 exact lo M hl (cv M td).1 (fL M hl (fL M hl hf)) fun x hx=>by
   obtain⟨_,p,⟨s,_,hs,_,hp⟩,hpf⟩:= ((cv M td).2 x).mp hx
   exact(db M (dN M td)).mpr ⟨s,(db M td).mpr ⟨p,hpf,(hp s).mpr (aR rfl)⟩,(hs x).mpr rfl⟩
private theorem lp(M:bi U R){po f:U}(hl:dn M po)(hf:R f (cG M po)):R (g5 M f) (cG M po):=by
 have td:aq R f:= ⟨_,hf⟩
 exact lo M hl (dy M td).1 (fL M hl (fL M hl hf)) fun y hy=>by
   obtain⟨_,p,⟨_,t,_,ht,hp⟩,hpf⟩:= ((dy M td).2 y).mp hy
   exact(db M (dN M td)).mpr ⟨t,(db M td).mpr ⟨p,hpf,(hp t).mpr (aU rfl)⟩,(ht y).mpr (aU rfl)⟩
end Sec2
noncomputable section Sec2b
variable {U:Type} {R:U->U->Prop}
private def i4(M:bi U R):U:=aA (nK M.2 M.1)
private theorem l5(M:bi U R){x:U}(hx:aq R x)(p3: ∃y,R y x):
 ∃y,R y x∧ ∀z,aq R z->(R (dc M x z) (i4 M)↔z=y):=by
 obtain⟨y,hy,hu⟩:=az (nK M.2 M.1) x hx p3;exact⟨y,hy,fun z hz=>hu z (dc M x z) (a8 M hx hz)⟩
private def lg(M:bi U R)(x:U):U:=gk (aq R x∧ ∃y,R y x) (fun h=>aA (l5 M h.1 h.2)) (fun _=>bg M)
private theorem jy(M:bi U R){x:U}(hx:aq R x)(p3: ∃y,R y x):
 R (lg M x) x∧ ∀z,aq R z->(R (dc M x z) (i4 M)↔z=lg M x):=by
 have h:aq R x∧ ∃y,R y x:= ⟨hx,p3⟩;dsimp [lg];rw [bG h];exact az (l5 M hx p3)
private def jH(M:bi U R)(a α g:U):Prop:=aE R α∧ay R g α a∧ ∀ξ,R ξ α → ∃rV,aq R rV∧
  (∀z,R z rV↔ (R z a∧ ¬ ∃η,R η ξ∧au R g η z))∧R (dc M rV (aY M g ξ)) (i4 M)∧R (aY M g ξ) rV
private def lq(a α g gc k:Nat):ah:=al (iI g α a k) (af k (ae (aa k α)
   (an (k+1) (al (aj (k+1) (k+2)) (al (af (k+2) (fiff (aa (k+2) (k+1)) (al (aa (k+2) a)
       (fnot (an (k+3) (al (aa (k+3) k) (cg g (k+3) (k+2) (k+4) (k+5) (k+6) (k+7))))))))
     (an (k+2) (al (cg g k (k+2) (k+4) (k+5) (k+6) (k+7)) (al (aa (k+2) (k+1)) (an (k+3) (al
        (ai (k+1) (k+2) (k+3) (k+4) (k+5) (k+6)) (aa (k+3) gc)))))))))))
private theorem iC(M:bi U R){a α g gc k:Nat}{N:Nat->U}(ho:aE R (N α)) (BX:N gc=i4 M)
 (ha:a<k:=by omega) (hα:α<k:=by omega) (hg:g<k:=by omega) (Fh:gc<k:=by omega):
 EvalFormula R (lq a α g gc k) N↔jH M (N a) (N α) (N g):=by
 rw [lq,aZ,dj];constructor
 · rintro⟨hgf,qU⟩;refine⟨ho,hgf,fun ξ hξ=>?_⟩
   have h1:=qU ξ (by simpa [EvalFormula,updateEnv,show α≠k by omega] using hξ)
   rw [a9]at h1;obtain⟨rV,hr⟩:=h1;rw [aZ,ct,aZ]at hr;obtain⟨uj,rN,ri⟩:=hr;simp [updateEnv]at uj
   have BZ: ∀z,R z rV↔ (R z (N a)∧ ¬ ∃η,R η ξ∧au R (N g) η z):=by
    intro z;have hz:=rN z;rw [d9,aZ]at hz;dsimp [fnot,EvalFormula]at hz;rw [a9]at hz
    refine⟨fun h=>?_,fun⟨hza,hn⟩=>?_⟩
    · have h':=hz.mp (by simpa [updateEnv] using h)
      refine⟨by
       simpa [updateEnv,cb a (k+2),cb a (k+1),cb a k] using h'.1,
       fun⟨η,hη,hm⟩=>h'.2 ⟨η,?_⟩⟩
      rw [aZ,a7];simpa [EvalFormula,updateEnv,cb g (k+3),cb g (k+2),cb g (k+1),cb g k] using⟨hη,hm⟩
    · have Fi:R z (updateEnv (updateEnv (updateEnv N k ξ) (k+1) rV) (k+2) z a):=by
       have Fj:a≠k+2:=by omega
       have Fk:a≠k+1:=by omega
       have Fl:a≠k:=by omega
       simpa [updateEnv,Fj,Fk,Fl] using hza
      have Fo:R (updateEnv (updateEnv (updateEnv N k ξ) (k+1) rV) (k+2) z (k+2))
       (updateEnv (updateEnv (updateEnv N k ξ) (k+1) rV) (k+2) z a):=by simpa [updateEnv] using Fi
      have h':=hz.mpr ⟨Fo,fun⟨η,hη⟩=>hn ⟨η,by
       rw [aZ,a7]at hη;have DN:g≠k+3:=by omega
       have tu:g≠k+2:=by omega
       have vV:g≠k+1:=by omega
       have sW:g≠k:=by omega
       simpa [EvalFormula,updateEnv,DN,tu,vV,sW] using hη⟩⟩
      simpa [updateEnv] using h'
   rw [a9]at ri;obtain⟨y,hy⟩:=ri;rw [aZ,a7,aZ,a9]at hy;obtain⟨hm,tN,p,hp⟩:=hy;rw [aZ,bv]at hp
   dsimp [EvalFormula]at tN hp
   simp [updateEnv,cb g (k+2),cb g (k+1),cb g k,cb gc (k+3),cb gc (k+2),cb gc (k+1),
    cb gc k]at hm tN hp
   have A8:y=aY M (N g) ξ:= (aW M hgf hξ).mp hm;subst A8;rw [bB M hp.1,BX]at hp
   exact⟨rV,uj,BZ,hp.2,tN⟩
 · rintro⟨_,hgf,qU⟩;refine⟨hgf,fun ξ hξ=>?_⟩
   have wD:R ξ (N α):=by simpa [EvalFormula,updateEnv,show α≠k by omega] using hξ
   obtain⟨rV,uj,rN,xQ,tN⟩:=qU ξ wD;rw [a9];refine⟨rV,?_⟩
   rw [aZ,ct,aZ];refine⟨by simpa [updateEnv] using uj,fun z=>?_,?_⟩
   · rw [d9,aZ];dsimp [fnot,EvalFormula];rw [a9];simp [updateEnv,cb a (k+2),cb a (k+1),cb a k]
     have DN:g≠k+3:=by omega
     have tu:g≠k+2:=by omega
     have vV:g≠k+1:=by omega
     have sW:g≠k:=by omega
     refine(rN z).trans (aG fun _=>⟨fun hn η hη=>hn ⟨η,by
       rw [aZ,a7]at hη
       exact⟨by simpa [EvalFormula,updateEnv] using hη.1,
        by simpa [updateEnv,DN,tu,vV,sW] using hη.2⟩⟩,fun hn ⟨η,hη,hm⟩=>hn η (by
        rw [aZ,a7]
        exact⟨by simpa [EvalFormula,updateEnv] using hη,
         by simpa [updateEnv,DN,tu,vV,sW] using hm⟩)⟩)
   · rw [a9];refine⟨aY M (N g) ξ,?_⟩
     rw [aZ,a7,aZ,a9]
     refine⟨by simpa [updateEnv,cb g (k+2),cb g (k+1),cb g k] using(aV M hgf wD).2,
      by simpa [EvalFormula,updateEnv] using tN,dc M rV (aY M (N g) ξ),?_⟩
     rw [aZ,bv];dsimp [EvalFormula];simp [updateEnv,cb gc (k+3),cb gc (k+2),cb gc (k+1),cb gc k,BX]
     exact⟨a8 M uj ⟨rV,tN⟩,xQ⟩
private theorem mM(M:bi U R){a α g:U}(h:jH M a α g):IsInjFunc R g α a:=by
 refine⟨h.2.1,fun px pw y pB pE ql qo=>?_⟩
 have h1:y=aY M g px:= (aW M h.2.1 pB).mp ql;have h2:y=aY M g pw:= (aW M h.2.1 pE).mp qo
 rcases b6 M (bk h.1 pB) (bk h.1 pE) with hlt|he|vv
 · obtain⟨rV,_,ux,_,tN⟩:=h.2.2 pw pE;exact aD (((ux _).mp tN).2 ⟨px,hlt,h2 ▸ ql⟩)
 · exact he
 · obtain⟨rV,_,ux,_,tN⟩:=h.2.2 px pB;exact aD (((ux _).mp tN).2 ⟨pw,vv,h1 ▸ qo⟩)
private theorem j4(M:bi U R){a pp pz pX p7:U}(h1:jH M a pp pX) (h2:jH M a pz p7):
 ∀ξ,R ξ pp->R ξ pz->aY M pX ξ=aY M p7 ξ:=by
 let ψ:ah:=al (aa 0 1) (al (aa 0 2) (fnot (an 5 (al (cg 3 0 5 6 7 8 9) (cg 4 0 5 6 7 8 9)))))
 obtain⟨D,hD⟩:=eJ M.2 ψ (bp M.1 [M.1,pp,pz,pX,p7])
 have qM: ∀ξ,R ξ D↔ (R ξ pp∧R ξ pz∧aY M pX ξ≠aY M p7 ξ):=by
  intro ξ;rw [hD,aZ,aZ];dsimp [fnot,EvalFormula];rw [a9];simp [updateEnv,bp]
  refine⟨fun hh=> ⟨hh.2.1,hh.2.2.1,fun he=>hh.2.2.2 (aY M pX ξ) (by
   rw [aZ,a7,a7];simp [updateEnv,bp];exact⟨(aV M h1.2.1 hh.2.1).2,he ▸ (aV M h2.2.1 hh.2.2.1).2⟩)⟩,
   fun⟨ha,hb,p3⟩=> ⟨⟨pp,ha⟩,ha,hb,fun v hv=>p3 (by
    rw [aZ,a7,a7]at hv;simp [updateEnv,bp]at hv
    exact((aW M h1.2.1 ha).mp hv.1).symm.trans ((aW M h2.2.1 hb).mp hv.2))⟩⟩
 intro ξ Fp Fq;apply aB;intro p3;obtain⟨wE,zG,qe⟩:=nH M ⟨ξ,(qM ξ).mpr ⟨Fp,Fq,p3⟩⟩
 obtain⟨ha,hb,q6⟩:= (qM wE).mp zG;obtain⟨uD,zH,xR,zI,wG⟩:=h1.2.2 wE ha
 obtain⟨zJ,_,xS,zK,zL⟩:=h2.2.2 wE hb
 have KC:uD=zJ:=jK M fun z=> (xR z).trans (by
  rw [xS z];refine aG fun _=>⟨fun hn ⟨η,hη,hm⟩=>hn ⟨η,hη,?_⟩,fun hn ⟨η,hη,hm⟩=>hn ⟨η,hη,?_⟩⟩
  · have wH:=h1.1.2.1 _ _ ha hη;have wI:=h2.1.2.1 _ _ hb hη
    have he:aY M pX η=aY M p7 η:=aB fun h=>qe η hη ((qM η).mpr ⟨wH,wI,h⟩)
    rw [aW M h1.2.1 wH,he, ← aW M h2.2.1 wI];exact hm
  · have wH:=h1.1.2.1 _ _ ha hη;have wI:=h2.1.2.1 _ _ hb hη
    have he:aY M pX η=aY M p7 η:=aB fun h=>qe η hη ((qM η).mpr ⟨wH,wI,h⟩)
    rw [aW M h2.2.1 wI, ← he, ← aW M h1.2.1 wH];exact hm)
 subst KC;have Fh:= (jy M zH ⟨_,wG⟩).2
 exact q6 (((Fh _ ⟨uD,wG⟩).mp zI).trans ((Fh _ ⟨uD,zL⟩).mp zK).symm)
private theorem je(M:bi U R){a:U}(ha:aq R a): ∃κ f,IsCardinal R κ∧IsBijFunc R f κ a:=by
 have xT: ∃α f,aE R α∧IsBijFunc R f α a:=by
  let Fr:ah:=al (aa 0 1) (fnot (an 4 (lq 2 0 4 3 5)))
  obtain⟨No,KD⟩:=eJ M.2 Fr (bp M.1 [M.1,fK M,a,i4 M])
  have vd: ∀α,R α No↔ (aE R α∧ ¬ ∃g,jH M a α g):=by
   intro α;rw [KD,aZ];dsimp [fnot,EvalFormula];rw [a9];constructor
   · rintro⟨_,ho,hn⟩;have ho':aE R α:=by simpa [EvalFormula,updateEnv,bp,co] using ho
     exact⟨ho',fun⟨g,hg⟩=>hn ⟨g,(iC M (by simpa [updateEnv,bp] using ho')
      (by simp [updateEnv,bp])).mpr (by simpa [updateEnv,bp] using hg)⟩⟩
   · rintro⟨ho,hn⟩
     refine⟨ho.1,by simpa [EvalFormula,updateEnv,bp,co] using ho,fun⟨g,hg⟩=>hn ⟨g,?_⟩⟩
     have tP:= (iC M (by simpa [updateEnv,bp] using ho) (by simp [updateEnv,bp])).mp hg
     simpa [updateEnv,bp] using tP
  have hNo_ne: ∃α,R α No:=by
   apply aB;intro Fs
   have qU: ∀α,aE R α → ∃g,jH M a (bf M α) g:=fun α hα=>aB fun hn=>
     Fs ⟨bf M α,(vd _).mpr ⟨bR M hα,hn⟩⟩
   let KE:ah:=an 4 (an 5 (al (aa 5 1) (al (ai 4 5 0 6 7 8) (an 6 (an 7 (al (ak 5 6 8)
      (al (lq 2 6 7 3 8) (cg 7 5 4 8 9 10 11))))))))
   obtain⟨FH,IE⟩:=eJ M.2 KE (bp M.1 [M.1,fK M,a,i4 M])
   have uF: ∀x α,R x a →
    (au R FH x α↔ (aE R α∧ ∃g,jH M a (bf M α) g∧aY M g α=x)):=by
    intro x α p9;constructor
    · rintro⟨p,hp,sZ⟩;obtain⟨_,h⟩:= (IE p).mp sZ;rw [a9]at h;obtain⟨x',hx'⟩:=h
      rw [a9]at hx';obtain⟨ul,tS⟩:=hx';rw [aZ,aZ,bv,a9]at tS;obtain⟨ho,hp',BL,tT⟩:=tS
      simp [EvalFormula,updateEnv,bp,co]at ho hp';obtain⟨rfl,rfl⟩:=bo M hp hp';have r8:=bR M ho
      rw [a9]at tT;obtain⟨g,hg⟩:=tT;rw [aZ,cL,aZ]at hg
      have wz:BL=bf M α:= (bN M ho.1).mp (by simpa [updateEnv,bp] using hg.1);subst wz
      rw [iC M (by simpa [updateEnv,bp] using r8) (by simp [updateEnv,bp]),a7]at hg
      simp [updateEnv,bp]at hg
      exact⟨ho,g,hg.2.1,((aW M hg.2.1.2.1 ((a5 M ho.1).mpr (aU rfl))).mp hg.2.2).symm⟩
    · rintro⟨ho,g,hg,rfl⟩;have r8:=bR M ho;have qx:= (a5 M ho.1).mpr (aU rfl)
      have sV:aq R (aY M g α):= ⟨a,p9⟩;refine⟨dc M _ α,a8 M sV ho.1,(IE _).mpr ⟨bt M sV ho.1,?_⟩⟩
      rw [a9];refine⟨aY M g α,?_⟩;rw [a9];refine⟨α,?_⟩
      rw [aZ,aZ,bv,a9]
      refine⟨by simpa [EvalFormula,updateEnv,bp,co] using ho,
       by simpa [updateEnv,bp] using a8 M sV ho.1,bf M α,?_⟩
      rw [a9];refine⟨g,?_⟩
      rw [aZ,cL,aZ,iC M (by simpa [updateEnv,bp] using r8) (by simp [updateEnv,bp]),a7]
      simp [updateEnv,bp];exact⟨(bN M ho.1).mpr rfl,hg,(aV M hg.2.1 qx).2⟩
   have B0: ∀x pp pz,R x a->au R FH x pp->au R FH x pz->pp=pz:=by
    intro x pp pz p9 h1 h2;obtain⟨ho₁,pX,hg₁,he₁⟩:= (uF x pp p9).mp h1
    obtain⟨ho₂,p7,hg₂,he₂⟩:= (uF x pz p9).mp h2;have Ft:= (a5 M ho₁.1).mpr (aU rfl)
    have Fu:= (a5 M ho₂.1).mpr (aU rfl);rcases b6 M ho₁ ho₂ with hlt|he|vv
    · have Fv:= (a5 M ho₂.1).mpr (aR hlt);have hag:=j4 M hg₁ hg₂ pp Ft Fv
      exact(mM M hg₂).2 pp pz x Fv Fu ((aW M hg₂.2.1 Fv).mpr (he₁.symm.trans hag))
       ((aW M hg₂.2.1 Fu).mpr he₂.symm)
    · exact he
    · have h21:= (a5 M ho₁.1).mpr (aR vv);have hag:=j4 M hg₁ hg₂ pz h21 Fu
      exact((mM M hg₁).2 pz pp x h21 Ft ((aW M hg₁.2.1 h21).mpr (he₂.symm.trans hag.symm))
       ((aW M hg₁.2.1 Ft).mpr he₁.symm)).symm
   obtain⟨O,KF,hO⟩:=g4 M ha B0;refine nI M (lb M KF fun α hα=>?_)
   have ho:= (co M α).mp hα;obtain⟨g,hg⟩:=qU α ho;have qx:= (a5 M ho.1).mpr (aU rfl)
   have p9:= (aV M hg.2.1 qx).1;exact(hO α).mpr ⟨ho.1,aY M g α,p9,(uF _ α p9).mpr ⟨ho,g,hg,rfl⟩⟩
  obtain⟨μ,hμ,qe⟩:=nH M hNo_ne;obtain⟨hμo,tQ⟩:= (vd μ).mp hμ
  have xU:μ≠bg M:=fun he=>tQ (by
   rw [he];exact⟨bg M,js M,kS M a,fun _ h=>aD (bE M _ h)⟩)
  by_cases yB: ∃α,R α μ∧μ=bf M α
  · obtain⟨α,yC,B3⟩:=yB;have hαo:=bk hμo yC
    have wr: ∃g,jH M a α g:=aB fun hn=>qe α yC ((vd α).mpr ⟨hαo,hn⟩);obtain⟨g,hg⟩:=wr
    refine⟨α,g,hαo,mM M hg,fun y v9=>?_⟩
    apply aB;intro KG
    rcases dx M ha (fnot (an 2 (al (aa 2 1) (cg 3 2 0 4 5 6 7))))
     (bp M.1 [M.1,α,M.1,g]) with⟨rV,uj,ux⟩
    have wJ: ∀z,R z rV↔ (R z a∧ ¬ ∃η,R η α∧au R g η z):=by
     intro z;rw [ux];dsimp [fnot,EvalFormula];rw [a9]
     refine aG fun _=> ⟨fun hn ⟨η,hη,hm⟩=>hn ⟨η,?_⟩,fun hn ⟨η,hη⟩=>hn ⟨η,?_⟩⟩
     · rw [aZ,a7];simpa [EvalFormula,updateEnv,bp] using⟨hη,hm⟩
     · rw [aZ,a7]at hη;simpa [EvalFormula,updateEnv,bp] using hη
    have B4:R y rV:= (wJ y).mpr ⟨v9,KG⟩;obtain⟨vf,tC⟩:=jy M uj ⟨y,B4⟩
    have DP:R (lg M rV) a:= ((wJ _).mp vf).1;obtain⟨tu,tn,q4⟩:=gZ M hg.2.1 hαo.1 (ch M α) DP
    apply tQ;rw [B3];refine⟨_,bR M hαo,tu,fun ξ hξ=>?_⟩
    rcases(a5 M hαo.1).mp hξ with vh|rfl
    · obtain⟨r1,Fw,A7,xQ,tN⟩:=hg.2.2 ξ vh;rw [q4 ξ vh]
      refine⟨r1,Fw,fun z=> (A7 z).trans (aG fun _=>
       ⟨fun hn ⟨η,hη,hm⟩=>hn ⟨η,hη,?_⟩,fun hn ⟨η,hη,hm⟩=>hn ⟨η,hη,?_⟩⟩),xQ,tN⟩
      · have r9:=hαo.2.1 ξ η vh hη;rw [aW M hg.2.1 r9, ← q4 η r9]
        exact(aW M tu ((a5 M hαo.1).mpr (aR r9))).mp hm
      · have r9:=hαo.2.1 ξ η vh hη;rw [aW M tu ((a5 M hαo.1).mpr (aR r9)),q4 η r9]
        exact(aW M hg.2.1 r9).mp hm
    · rw [tn]
      refine⟨rV,uj,fun z=> (wJ z).trans (aG fun _=>
       ⟨fun hn ⟨η,hη,hm⟩=>hn ⟨η,hη,?_⟩,fun hn ⟨η,hη,hm⟩=>hn ⟨η,hη,?_⟩⟩),(tC _ ⟨rV,vf⟩).mpr rfl,vf⟩
      · rw [aW M hg.2.1 hη, ← q4 η hη];exact(aW M tu ((a5 M hαo.1).mpr (aR hη))).mp hm
      · rw [aW M tu ((a5 M hαo.1).mpr (aR hη)),q4 η hη];exact(aW M hg.2.1 hη).mp hm
  ·
   have hlim:=gM M hμo xU (fun δ py he=>yB ⟨δ,py,he⟩)
   have ih: ∀ξ,R ξ μ → ∃g,jH M a (bf M ξ) g:=fun ξ hξ=>aB fun hn=>
     qe _ (hlim.2.2 ξ hξ) ((vd _).mpr ⟨bR M (bk hμo hξ),hn⟩)
   let KH:ah:=an 4 (an 5 (al (aa 4 1) (al (ai 4 5 0 6 7 8) (an 6 (an 7 (al (ak 4 6 8)
      (al (lq 2 6 7 3 8) (cg 7 4 5 8 9 10 11))))))))
   rcases dx M (b9 M hμo.1 ha) KH (bp M.1 [M.1,μ,a,i4 M]) with⟨yA,B5,B6⟩
   have zM: ∀ξ y,R ξ μ->aq R y →
    (R (dc M ξ y) yA↔ ∃g,jH M a (bf M ξ) g∧aY M g ξ=y):=by
    intro ξ y hξ rh;have hξo:=bk hμo hξ;have r8:=bR M hξo;have rt:= (a5 M hξo.1).mpr (aU rfl)
    rw [B6];constructor
    · rintro⟨_,h⟩;rw [a9]at h;obtain⟨KI,wD⟩:=h;rw [a9]at wD;obtain⟨y',hy'⟩:=wD
      rw [aZ,aZ,bv,a9]at hy';obtain⟨_,hp',Fx,B7⟩:=hy';simp [updateEnv]at hp'
      rw [a9]at B7;obtain⟨g,hg⟩:=B7;rw [aZ,cL,aZ]at hg;obtain⟨Fy,A8⟩:=bo M (a8 M hξo.1 rh) hp'
      subst Fy;subst A8;have wz:Fx=bf M ξ:= (bN M hξo.1).mp (by simpa [updateEnv,bp] using hg.1)
      subst wz;rw [iC M (by simpa [updateEnv,bp] using r8) (by simp [updateEnv,bp]),a7]at hg
      simp [updateEnv,bp]at hg;exact⟨g,hg.2.1,((aW M hg.2.1.2.1 rt).mp hg.2.2).symm⟩
    · rintro⟨g,hg,rfl⟩;have v9:R (aY M g ξ) a:= (aV M hg.2.1 rt).1
      refine⟨(bS M hμo.1 ha).mpr ⟨ξ,_,hξ,v9,rfl⟩,?_⟩
      rw [a9];refine⟨ξ,?_⟩;rw [a9];refine⟨aY M g ξ,?_⟩
      rw [aZ,aZ,bv,a9]
      refine⟨by simpa [EvalFormula,updateEnv,bp] using hξ,
       by simpa [updateEnv,bp] using a8 M hξo.1 ⟨a,v9⟩,bf M ξ,?_⟩
      rw [a9];refine⟨g,?_⟩
      rw [aZ,cL,aZ,iC M (by simpa [updateEnv,bp] using r8) (by simp [updateEnv,bp]),a7]
      simp [updateEnv,bp];exact⟨(bN M hξo.1).mpr rfl,hg,(aV M hg.2.1 rt).2⟩
   have r7:ay R yA μ a:=by
    refine⟨B5,fun p hp=>?_,fun ξ hξ=>?_⟩
    · obtain⟨u,v,hu,hv,rfl⟩:= (bS M hμo.1 ha).mp ((B6 p).mp hp).1
      exact⟨u,v,hu,hv,a8 M ⟨μ,hu⟩ ⟨a,hv⟩⟩
    · obtain⟨g,hg⟩:=ih ξ hξ;have rt:= (a5 M ⟨μ,hξ⟩).mpr (aU rfl);have v9:= (aV M hg.2.1 rt).1
      refine⟨aY M g ξ,v9,(dg M ⟨μ,hξ⟩ ⟨a,v9⟩).mpr
       ((zM ξ _ hξ ⟨a,(aV M hg.2.1 rt).1⟩).mpr ⟨g,hg,rfl⟩),fun y' hy'=>?_⟩
      have B8:= (m5 hy').2;obtain⟨g',tP,rfl⟩:= (zM ξ y' hξ B8).mp ((dg M ⟨μ,hξ⟩ B8).mp hy')
      exact j4 M tP hg ξ rt rt
   have vy: ∀ξ g,R ξ μ->jH M a (bf M ξ) g->aY M yA ξ=aY M g ξ:=by
    intro ξ g hξ hg;have rt:= (a5 M ⟨μ,hξ⟩).mpr (aU rfl)
    exact((aW M r7 hξ).mp ((dg M ⟨μ,hξ⟩
     ⟨a,(aV M hg.2.1 rt).1⟩).mpr ((zM ξ _ hξ ⟨a,(aV M hg.2.1 rt).1⟩).mpr ⟨g,hg,rfl⟩))).symm
   apply aD;apply tQ;refine⟨yA,hμo,r7,fun ξ hξ=>?_⟩
   obtain⟨g,hg⟩:=ih ξ hξ;have rt:= (a5 M ⟨μ,hξ⟩).mpr (aU rfl);obtain⟨rV,uj,ux,xQ,tN⟩:=hg.2.2 ξ rt
   rw [vy ξ g hξ hg]
   refine⟨rV,uj,fun z=> (ux z).trans (aG fun _=>
    ⟨fun hn ⟨η,hη,hm⟩=>hn ⟨η,hη,?_⟩,fun hn ⟨η,hη,hm⟩=>hn ⟨η,hη,?_⟩⟩),xQ,tN⟩
   · have rn:=hμo.2.1 ξ η hξ hη;obtain⟨g',tP⟩:=ih η rn;have h1:= (a5 M ⟨μ,hξ⟩).mpr (aR hη)
     rw [aW M hg.2.1 h1,j4 M hg tP η h1 ((a5 M ⟨μ,rn⟩).mpr (aU rfl)), ← vy η g' rn tP]
     exact(aW M r7 rn).mp hm
   · have rn:=hμo.2.1 ξ η hξ hη;obtain⟨g',tP⟩:=ih η rn;have h1:= (a5 M ⟨μ,hξ⟩).mpr (aR hη)
     rw [aW M r7 rn,vy η g' rn tP, ← j4 M hg tP η h1 ((a5 M ⟨μ,rn⟩).mpr (aU rfl))]
     exact(aW M hg.2.1 h1).mp hm
 obtain⟨pp,tD,rm,hf₁⟩:=xT
 let rv (f d c k:Nat):ah:=al (iI f d c k)
  (al (af k (af (k+1) (af (k+2) (ae (aa k d) (ae (aa (k+1) d)
     (ae (cg f k (k+2) (k+3) (k+4) (k+5) (k+6)) (ae (cg f (k+1) (k+2) (k+3) (k+4) (k+5) (k+6))
       (ad k (k+1)))))))))
   (af k (ae (aa k c) (an (k+1) (al (aa (k+1) d) (cg f (k+1) k (k+3) (k+4) (k+5) (k+6)))))))
 rcases eJ M.2 (al (aa 0 1) (an 3 (rv 3 0 2 4))) (bp M.1 [M.1,fK M,a]) with⟨CB,KJ⟩
 have wK: ∀α,R α CB↔ (aE R α∧ ∃f,IsBijFunc R f α a):=by
  intro α;rw [KJ,aZ,a9];constructor
  · rintro⟨_,ho,f,hf⟩;rw [aZ,dj,aZ]at hf;simp [EvalFormula,updateEnv,bp,co]at ho hf
    refine⟨ho,f,⟨hf.1,fun px pw y pB pE ql qo=>?_⟩,fun y hy=>?_⟩
    · have h:=hf.2.1 px pw y;rw [a7,a7]at h;simpa [updateEnv,bp] using h pB pE ql qo
    · have h:=hf.2.2 y;rw [a9]at h;obtain⟨x,hx⟩:=h (by simpa [updateEnv,bp] using hy)
      rw [aZ,a7]at hx
      exact⟨x,by simpa [EvalFormula,updateEnv,bp] using hx.1,by simpa [updateEnv,bp] using hx.2⟩
  · rintro⟨ho,f,⟨hff,rO⟩,tU⟩;refine⟨ho.1,by simpa [EvalFormula,updateEnv,bp,co] using ho,f,?_⟩
    rw [aZ,dj,aZ];refine⟨by simpa [updateEnv,bp] using hff,fun px pw y=>?_,fun y=>?_⟩
    · dsimp [EvalFormula];rw [a7,a7];simp [updateEnv];exact rO px pw y
    · dsimp [EvalFormula];rw [a9];simp [updateEnv,bp];intro hy;obtain⟨x,p9,hm⟩:=tU y hy
      refine⟨x,?_⟩
      rw [aZ,a7];simpa [EvalFormula,updateEnv,bp] using⟨p9,hm⟩
 obtain⟨κ,hκ,qe⟩:=nH M ⟨pp,(wK pp).mpr ⟨rm,tD,hf₁⟩⟩;obtain⟨B9,f,hf⟩:= (wK κ).mp hκ
 refine⟨κ,f,⟨B9,fun β hβ ⟨g,hg⟩=>?_⟩,hf⟩
 rcases dx M (b9 M ⟨κ,hβ⟩ ha) (an 5 (al (ai 5 4 0 6 7 8)
   (an 6 (al (aa 6 1) (al (cg 2 5 6 7 8 9 10) (cg 3 6 4 7 8 9 10))))))
  (bp M.1 [M.1,κ,g,f]) with⟨_,_,_⟩
 let zN:ah:=an 4 (an 5 (al (ai 4 5 0 6 7 8) (an 6 (al (cg 1 4 6 7 8 9 10) (cg 2 6 5 7 8 9 10)))))
 rcases dx M (b9 M ⟨κ,hβ⟩ ha) zN (bp M.1 [M.1,g,f]) with⟨h,zO,hh⟩
 have p4: ∀u v,R u β->R v a →
  (au R h u v↔ ∃z,au R g u z∧au R f z v):=by
  intro u v hu hv;rw [dg M ⟨β,hu⟩ ⟨a,hv⟩,hh];constructor
  · rintro⟨_,hc⟩;rw [a9]at hc;obtain⟨u',ue⟩:=hc;rw [a9]at ue;obtain⟨v',s6⟩:=ue;rw [aZ,bv,a9]at s6
    obtain⟨hp,z,hz⟩:=s6;simp [updateEnv]at hp;obtain⟨rfl,rfl⟩:=bo M (a8 M ⟨β,hu⟩ ⟨a,hv⟩) hp
    rw [aZ,a7,a7]at hz;simpa [updateEnv,bp] using⟨z,hz⟩
  · rintro⟨z,h1,h2⟩;refine⟨(bS M ⟨κ,hβ⟩ ha).mpr ⟨u,v,hu,hv,rfl⟩,?_⟩
    rw [a9];refine⟨u,?_⟩;rw [a9];refine⟨v,?_⟩
    rw [aZ,bv,a9];refine⟨by simpa [updateEnv,bp] using a8 M ⟨β,hu⟩ ⟨a,hv⟩,z,?_⟩
    rw [aZ,a7,a7];simpa [updateEnv,bp] using⟨h1,h2⟩
 have zP:IsBijFunc R h β a:=by
  have tV:ay R h β a:=by
   refine⟨zO,fun p hp=>?_,fun u hu=>?_⟩
   · obtain⟨x,y,hx,hy,rfl⟩:= (bS M ⟨κ,hβ⟩ ha).mp ((hh p).mp hp).1
     exact⟨x,y,hx,hy,a8 M ⟨β,hx⟩ ⟨a,hy⟩⟩
   · obtain⟨Ca,q7⟩:=aV M hg.1.1 hu;obtain⟨Cb,qA⟩:=aV M hf.1.1 Ca
     refine⟨_,Cb,(p4 u _ hu Cb).mpr ⟨_,q7,qA⟩,fun v' s6=>?_⟩
     have Fz:R v' a:=by
      obtain⟨p,qm,uG⟩:=s6;obtain⟨u0,y,se,hy,rfl⟩:= (bS M ⟨κ,hβ⟩ ha).mp ((hh p).mp uG).1
      rw [(bo M qm (a8 M ⟨β,se⟩ ⟨a,hy⟩)).2];exact hy
     obtain⟨z',wL,uH⟩:= (p4 u v' hu Fz).mp s6;have FD:=d7 hg.1.1 hu wL q7
     exact d7 hf.1.1 Ca (FD ▸ uH) qA
  refine⟨⟨tV,fun pH pD v pN pO ql qo=>?_⟩,fun v hv=>?_⟩
  · have Cb:R v a:=by
     obtain⟨p,qm,uG⟩:=ql;obtain⟨u0,y,se,hy,rfl⟩:= (bS M ⟨κ,hβ⟩ ha).mp ((hh p).mp uG).1
     rw [(bo M qm (a8 M ⟨β,se⟩ ⟨a,hy⟩)).2];exact hy
    obtain⟨zQ,vV,hf1⟩:= (p4 pH v pN Cb).mp ql;obtain⟨Cc,tu,vt⟩:= (p4 pD v pO Cb).mp qo
    have KK:R zQ κ:= (aW M hg.1.1 pN).mp vV ▸ (aV M hg.1.1 pN).1
    have KL:R Cc κ:= (aW M hg.1.1 pO).mp tu ▸ (aV M hg.1.1 pO).1
    have FD:=hf.1.2 zQ Cc v KK KL hf1 vt;exact hg.1.2 pH pD zQ pN pO vV (FD ▸ tu)
  · obtain⟨z,hz,qA⟩:=hf.2 v hv;obtain⟨u,hu,q7⟩:=hg.2 z hz;exact⟨u,hu,(p4 u v hu hv).mpr ⟨z,q7,qA⟩⟩
 exact qe β hβ ((wK β).mpr ⟨bk B9 hβ,h,zP⟩)
private theorem iE(M:bi U R){f g a b c:U}(ha:aq R a) (hc:aq R c) (hf:ay R f a b) (hg:ay R g b c):
 ∃h,ay R h a c∧ ∀x,R x a->aY M h x=aY M g (aY M f x):=by
 let ψ:ah:=an 3 (an 4 (al (ai 3 4 0 5 6 7) (an 5 (al (cg 1 3 5 6 7 8 9) (cg 2 5 4 6 7 8 9)))))
 obtain⟨h,zO,hh⟩:=dx M (b9 M ha hc) ψ (bp M.1 [M.1,f,g])
 have p4: ∀x z,R x a->R z c →
  (au R h x z↔ ∃y,au R f x y∧au R g y z):=by
  intro x z hx hz;rw [dg M ⟨a,hx⟩ ⟨c,hz⟩,hh];constructor
  · rintro⟨_,hc'⟩;rw [a9]at hc';obtain⟨x',hx'⟩:=hc';rw [a9]at hx';obtain⟨z',zv⟩:=hx'
    rw [aZ,bv,a9]at zv;obtain⟨hp,y,hy⟩:=zv;simp [updateEnv]at hp
    obtain⟨rfl,rfl⟩:=bo M (a8 M ⟨a,hx⟩ ⟨c,hz⟩) hp;rw [aZ,a7,a7]at hy
    simpa [updateEnv,bp] using⟨y,hy⟩
  · rintro⟨y,h1,h2⟩;refine⟨(bS M ha hc).mpr ⟨x,z,hx,hz,rfl⟩,?_⟩
    rw [a9];refine⟨x,?_⟩;rw [a9];refine⟨z,?_⟩
    rw [aZ,bv,a9];refine⟨by simpa [updateEnv,bp] using a8 M ⟨a,hx⟩ ⟨c,hz⟩,y,?_⟩
    rw [aZ,a7,a7];simpa [updateEnv,bp] using⟨h1,h2⟩
 have tV:ay R h a c:=by
  refine⟨zO,fun p hp=>?_,fun x hx=>?_⟩
  · obtain⟨u,v,hu,hv,rfl⟩:= (bS M ha hc).mp ((hh p).mp hp).1;exact⟨u,v,hu,hv,a8 M ⟨a,hu⟩ ⟨c,hv⟩⟩
  · obtain⟨qL,qA⟩:=aV M hf hx;obtain⟨DQ,q7⟩:=aV M hg qL
    refine⟨_,DQ,(p4 x _ hx DQ).mpr ⟨_,qA,q7⟩,fun z' zv=>?_⟩
    have FE:R z' c:=by
     obtain⟨p,pL,uG⟩:=zv;obtain⟨u0,v,se,hv,rfl⟩:= (bS M ha hc).mp ((hh p).mp uG).1
     rw [(bo M pL (a8 M ⟨a,se⟩ ⟨c,hv⟩)).2];exact hv
    obtain⟨y',h1,h2⟩:= (p4 x z' hx FE).mp zv;exact d7 hg qL ((d7 hf hx h1 qA) ▸ h2) q7
 refine⟨h,tV,fun x hx=>?_⟩
 obtain⟨qL,qA⟩:=aV M hf hx;obtain⟨DQ,q7⟩:=aV M hg qL
 exact((aW M tV hx).mp ((p4 x _ hx DQ).mpr ⟨_,qA,q7⟩)).symm
private theorem gy(M:bi U R){f g a b c:U}
 (ha:aq R a) (hc:aq R c) (hf:IsInjFunc R f a b) (hg:IsInjFunc R g b c): ∃h,IsInjFunc R h a c:=by
 obtain⟨h,tV,vy⟩:=iE M ha hc hf.1 hg.1;refine⟨h,tV,fun px pw z pB pE ql qo=>?_⟩
 have he:aY M g (aY M f px)=aY M g (aY M f pw):=by
  rw [← vy px pB, ← vy pw pE, ← (aW M tV pB).mp ql, ← (aW M tV pE).mp qo]
 have FG:=hg.2 _ _ _ (aV M hf.1 pB).1 (aV M hf.1 pE).1
  (aV M hg.1 (aV M hf.1 pB).1).2
  (he ▸ (aV M hg.1 (aV M hf.1 pE).1).2)
 exact hf.2 _ _ _ pB pE (aV M hf.1 pB).2 (FG ▸ (aV M hf.1 pE).2)
private theorem io(M:bi U R){f a b:U}(ha:aq R a) (hb:aq R b) (hf:IsBijFunc R f a b):
 ∃g,IsBijFunc R g b a∧ (∀x,R x a->aY M g (aY M f x)=x)∧(∀y,R y b->aY M f (aY M g y)=y):=by
 rcases dx M (b9 M hb ha) (an 2 (an 3 (al (ai 2 3 0 4 5 6) (cg 1 3 2 4 5 6 7))))
  (bp M.1 [M.1,f]) with⟨g,vT,hg⟩
 have p4: ∀y x,R y b->R x a->(au R g y x↔au R f x y):=by
  intro y x hy hx;rw [dg M ⟨b,hy⟩ ⟨a,hx⟩,hg];constructor
  · rintro⟨_,h⟩;rw [a9]at h;obtain⟨y',hy'⟩:=h;rw [a9]at hy';obtain⟨x',hx'⟩:=hy';rw [aZ,bv,a7]at hx'
    simp [updateEnv,bp]at hx';obtain⟨rfl,rfl⟩:=bo M (a8 M ⟨b,hy⟩ ⟨a,hx⟩) hx'.1;exact hx'.2
  · intro h;refine⟨(bS M hb ha).mpr ⟨y,x,hy,hx,rfl⟩,?_⟩
    rw [a9];refine⟨y,?_⟩;rw [a9];refine⟨x,?_⟩
    rw [aZ,bv,a7];simpa [updateEnv,bp] using⟨a8 M ⟨b,hy⟩ ⟨a,hx⟩,h⟩
 have hgf:ay R g b a:=by
  refine⟨vT,fun p hp=>?_,fun y hy=>?_⟩
  · obtain⟨u,v,hu,hv,rfl⟩:= (bS M hb ha).mp ((hg p).mp hp).1;exact⟨u,v,hu,hv,a8 M ⟨b,hu⟩ ⟨a,hv⟩⟩
  · obtain⟨x,hx,qA⟩:=hf.2 y hy;refine⟨x,hx,(p4 y x hy hx).mpr qA,fun x' hx'=>?_⟩
    have sl:R x' a:=by
     obtain⟨p,xV,rp⟩:=hx';obtain⟨u0,v,se,hv,rfl⟩:= (bS M hb ha).mp ((hg p).mp rp).1
     rw [(bo M xV (a8 M ⟨b,se⟩ ⟨a,hv⟩)).2];exact hv
    exact hf.1.2 x' x y sl hx ((p4 y x' hy sl).mp hx') qA
 have zP:IsBijFunc R g b a:=by
  refine⟨⟨hgf,fun pF pG x sq wM h1 h2=>?_⟩,fun x hx=>?_⟩
  · have p9:R x a:= (aW M hgf sq).mp h1 ▸ (aV M hgf sq).1
    exact d7 hf.1.1 p9 ((p4 pF x sq p9).mp h1) ((p4 pG x wM p9).mp h2)
  · obtain⟨qL,qA⟩:=aV M hf.1.1 hx;exact⟨_,qL,(p4 _ x qL hx).mpr qA⟩
 refine⟨g,zP,fun x hx=>?_,fun y hy=>?_⟩
 · obtain⟨qL,qA⟩:=aV M hf.1.1 hx;exact((aW M hgf qL).mp ((p4 _ x qL hx).mpr qA)).symm
 · obtain⟨p9,q7⟩:=aV M hgf hy;exact((aW M hf.1.1 p9).mp ((p4 y _ hy p9).mp q7)).symm
private theorem gN(M:bi U R){a b:U}(ha:aq R a) (hb:aq R b) (hsub: ∀x,R x a->R x b):
 ∃f,IsInjFunc R f a b∧ ∀x,R x a->aY M f x=x:=by
 rcases dx M (b9 M ha hb) (an 1 (ai 1 1 0 2 3 4)) (ic M.1) with⟨f,td,hf⟩
 have p4: ∀x y,R x a->(au R f x y↔y=x):=by
  intro q8 y hx₀;constructor
  · rintro⟨p,pL,hpf⟩;obtain⟨_,h⟩:= (hf p).mp hpf;rw [a9]at h;obtain⟨u,hu⟩:=h;rw [bv]at hu
    simp [updateEnv]at hu;obtain⟨h1,h2⟩:=bo M pL hu;exact h2.trans h1.symm
  · intro A8;subst y
    refine⟨dc M q8 q8,a8 M ⟨a,hx₀⟩ ⟨a,hx₀⟩,
     (hf _).mpr ⟨(bS M ha hb).mpr ⟨q8,q8,hx₀,hsub q8 hx₀,rfl⟩,?_⟩⟩
    rw [a9];refine⟨q8,?_⟩
    rw [bv];simpa [updateEnv,ic] using a8 M ⟨a,hx₀⟩ ⟨a,hx₀⟩
 have hff:ay R f a b:= ⟨td,fun p hp=>let⟨u,v,hu,hv,he⟩:= (bS M ha hb).mp ((hf p).mp hp).1
   ⟨u,v,hu,hv,he ▸ a8 M ⟨a,hu⟩ ⟨b,hv⟩⟩,
  fun x hx=> ⟨x,hsub x hx,(p4 x x hx).mpr rfl,fun y' hy'=> (p4 x y' hx).mp hy'⟩⟩
 exact⟨f,⟨hff,fun px pw y pB pE h1 h2=> ((p4 px y pB).mp h1).symm.trans ((p4 pw y pE).mp h2)⟩,
  fun x hx=> ((aW M hff hx).mp ((p4 x x hx).mpr rfl)).symm⟩
private theorem n6(M:bi U R){f a b wN:U}(ha:aq R a) (hb:aq R b) (yD:R wN a) (hf:IsInjFunc R f a b):
 ∃h,ay R h b a∧g5 M h=a:=by
 let ψ:ah:=an 4 (an 5 (al (ai 4 5 0 6 7 8) (for_ (cg 1 5 4 6 7 8 9)
   (al (ad 5 3) (fnot (an 6 (al (aa 6 2) (cg 1 6 4 7 8 9 10))))))))
 obtain⟨h,zO,hh⟩:=dx M (b9 M hb ha) ψ (bp M.1 [M.1,f,a,wN])
 have p4: ∀y x,R y b->R x a →
  (au R h y x↔ (au R f x y∨ (x=wN∧ ¬ ∃x',R x' a∧au R f x' y))):=by
  intro y x hy hx;rw [dg M ⟨b,hy⟩ ⟨a,hx⟩,hh];constructor
  · rintro⟨_,hc⟩;rw [a9]at hc;obtain⟨y',hy'⟩:=hc;rw [a9]at hy';obtain⟨x',hx'⟩:=hy'
    rw [aZ,bv,gL,a7,aZ]at hx';simp [updateEnv,bp]at hx'
    obtain⟨rfl,rfl⟩:=bo M (a8 M ⟨b,hy⟩ ⟨a,hx⟩) hx'.1;rcases hx'.2 with hm| ⟨he,hn⟩
    · exact aR hm
    · refine aU ⟨by simpa [EvalFormula,updateEnv,bp] using he,fun⟨u,vU,xW⟩=>?_⟩
      dsimp [fnot,EvalFormula]at hn;rw [a9]at hn;refine hn ⟨u,?_⟩
      rw [aZ,a7];simpa [EvalFormula,updateEnv,bp] using⟨vU,xW⟩
  · intro Cd;refine⟨(bS M hb ha).mpr ⟨y,x,hy,hx,rfl⟩,?_⟩
    rw [a9];refine⟨y,?_⟩;rw [a9];refine⟨x,?_⟩
    rw [aZ,bv,gL,a7,aZ];refine⟨by simpa [updateEnv,bp] using a8 M ⟨b,hy⟩ ⟨a,hx⟩,?_⟩
    rcases Cd with hm| ⟨rfl,hn⟩
    · exact aR (by simpa [updateEnv,bp] using hm)
    · refine aU ⟨by simp [EvalFormula,updateEnv,bp],?_⟩
      dsimp [fnot,EvalFormula];rw [a9];rintro⟨u,hu⟩;rw [aZ,a7]at hu
      simp [EvalFormula,updateEnv,bp]at hu;exact hn ⟨u,hu⟩
 have tV:ay R h b a:=by
  refine⟨zO,fun p hp=>?_,fun y hy=>?_⟩
  · obtain⟨u,v,hu,hv,rfl⟩:= (bS M hb ha).mp ((hh p).mp hp).1;exact⟨u,v,hu,hv,a8 M ⟨b,hu⟩ ⟨a,hv⟩⟩
  · by_cases ri: ∃x,R x a∧au R f x y
    · obtain⟨x,hx,qA⟩:=ri;refine⟨x,hx,(p4 y x hy hx).mpr (aR qA),fun x' hx'=>?_⟩
      have sl:R x' a:=by
       obtain⟨p,xV,uG⟩:=hx';obtain⟨u0,v,se,hv,rfl⟩:= (bS M hb ha).mp ((hh p).mp uG).1
       rw [(bo M xV (a8 M ⟨b,se⟩ ⟨a,hv⟩)).2];exact hv
      rcases(p4 y x' hy sl).mp hx' with uH| ⟨_,hn⟩
      · exact hf.2 x' x y sl hx uH qA
      · exact aD (hn ⟨x,hx,qA⟩)
    · refine⟨wN,yD,(p4 y wN hy yD).mpr (aU ⟨rfl,ri⟩),fun x' hx'=>?_⟩
      have sl:R x' a:=by
       obtain⟨p,xV,uG⟩:=hx';obtain⟨u0,v,se,hv,rfl⟩:= (bS M hb ha).mp ((hh p).mp uG).1
       rw [(bo M xV (a8 M ⟨b,se⟩ ⟨a,hv⟩)).2];exact hv
      rcases(p4 y x' hy sl).mp hx' with uH| ⟨he,_⟩
      · exact aD (ri ⟨x',sl,uH⟩)
      · exact he
 refine⟨h,tV,jK M fun x=> (dh M tV).trans ⟨fun⟨y,hy,he⟩=>he ▸ (aV M tV hy).1,
   fun hx=> ⟨aY M f x,(aV M hf.1 hx).1,((aW M tV (aV M hf.1 hx).1).mp
     ((p4 _ x (aV M hf.1 hx).1 hx).mpr (aR (aV M hf.1 hx).2))).symm⟩⟩⟩
private theorem n7(M:bi U R){h a b:U}(ha:aq R a) (hb:aq R b) (hh:ay R h a b)
 (tU: ∀y,R y b → ∃x,R x a∧au R h x y): ∃f,IsInjFunc R f b a:=by
 let ψ:ah:=an 4 (an 5 (al (ai 4 5 0 6 7 8) (an 6 (al (aj 6 7) (al (af 7 (fiff (aa 7 6)
    (al (aa 7 1) (cg 2 7 4 8 9 10 11))))
    (al (aa 5 6) (an 7 (al (ai 6 5 7 8 9 10) (aa 7 3)))))))))
 obtain⟨f,td,hf⟩:=dx M (b9 M hb ha) ψ (bp M.1 [M.1,a,h,i4 M])
 have Ce: ∀y,R y b → ∃rX,aq R rX∧ (∀x,R x rX↔ (R x a∧au R h x y))∧
  R (lg M rX) rX∧R (dc M rX (lg M rX)) (i4 M):=by
  intro y hy;obtain⟨rX,qO,xX⟩:=dx M ha (cg 1 0 2 3 4 5 6) (bp M.1 [M.1,h,y])
  have hm: ∀x,R x rX↔ (R x a∧au R h x y):=fun x=> (xX x).trans
   (aG fun _=>by
    rw [a7];simp [updateEnv,bp])
  obtain⟨q8,zR,zS⟩:=tU y hy;obtain⟨vf,tC⟩:=jy M qO ⟨q8,(hm q8).mpr ⟨zR,zS⟩⟩
  exact⟨rX,qO,hm,vf,(tC _ ⟨rX,vf⟩).mpr rfl⟩
 have p4: ∀y x,R y b->R x a →
  (au R f y x↔ ∃rX,aq R rX∧ (∀z,R z rX↔ (R z a∧au R h z y))∧R x rX∧R (dc M rX x) (i4 M)):=by
  intro y x hy hx;rw [dg M ⟨b,hy⟩ ⟨a,hx⟩,hf];constructor
  · rintro⟨_,hc⟩;rw [a9]at hc;obtain⟨y',hy'⟩:=hc;rw [a9]at hy';obtain⟨x',hx'⟩:=hy'
    rw [aZ,bv,a9]at hx';obtain⟨hp,rX,xX⟩:=hx';simp [updateEnv]at hp
    obtain⟨rfl,rfl⟩:=bo M (a8 M ⟨b,hy⟩ ⟨a,hx⟩) hp;rw [aZ,ct,aZ,aZ,a9]at xX
    obtain⟨qO,hm,DR,p,hp'⟩:=xX;rw [aZ,bv]at hp';simp [EvalFormula,updateEnv,bp]at qO DR hp'
    rw [bB M hp'.1]at hp';refine⟨rX,qO,fun z=>?_,DR,hp'.2⟩
    have hz:=hm z;rw [d9,aZ,a7]at hz;simpa [EvalFormula,updateEnv,bp] using hz
  · rintro⟨rX,qO,hm,DR,xQ⟩;refine⟨(bS M hb ha).mpr ⟨y,x,hy,hx,rfl⟩,?_⟩
    rw [a9];refine⟨y,?_⟩;rw [a9];refine⟨x,?_⟩
    rw [aZ,bv,a9];refine⟨by simpa [updateEnv,bp] using a8 M ⟨b,hy⟩ ⟨a,hx⟩,rX,?_⟩
    rw [aZ,ct,aZ,aZ,a9]
    refine⟨by simpa [updateEnv,bp] using qO,fun z=>?_,
     by simpa [EvalFormula,updateEnv,bp] using DR,dc M rX x,?_⟩
    · rw [d9,aZ,a7];simpa [EvalFormula,updateEnv,bp] using hm z
    · rw [aZ,bv];simpa [EvalFormula,updateEnv,bp] using⟨a8 M qO ⟨a,hx⟩,xQ⟩
 have hff:ay R f b a:=by
  refine⟨td,fun p hp=>?_,fun y hy=>?_⟩
  · obtain⟨u,v,hu,hv,rfl⟩:= (bS M hb ha).mp ((hf p).mp hp).1;exact⟨u,v,hu,hv,a8 M ⟨b,hu⟩ ⟨a,hv⟩⟩
  · obtain⟨rX,qO,hm,vf,xQ⟩:=Ce y hy;have DP:= ((hm _).mp vf).1
    refine⟨lg M rX,DP,(p4 y _ hy DP).mpr ⟨rX,qO,hm,vf,xQ⟩,fun x' hx'=>?_⟩
    have sl:R x' a:=by
     obtain⟨p,xV,uG⟩:=hx';obtain⟨u0,v,se,hv,rfl⟩:= (bS M hb ha).mp ((hf p).mp uG).1
     rw [(bo M xV (a8 M ⟨b,se⟩ ⟨a,hv⟩)).2];exact hv
    obtain⟨FI,_,xI,KM,FJ⟩:= (p4 y x' hy sl).mp hx'
    have FG:FI=rX:=jK M fun z=> (xI z).trans (hm z).symm;subst FG
    exact((jy M qO ⟨_,vf⟩).2 x' ⟨a,sl⟩).mp FJ
 refine⟨f,hff,fun pF pG x sq wM h1 h2=>?_⟩
 have p9:R x a:= (aW M hff sq).mp h1 ▸ (aV M hff sq).1;obtain⟨_,_,ql,zT,_⟩:= (p4 pF x sq p9).mp h1
 obtain⟨_,_,qo,zU,_⟩:= (p4 pG x wM p9).mp h2;exact d7 hh p9 ((ql x).mp zT).2 ((qo x).mp zU).2
private theorem lS(M:bi U R){a b:U}(ha:aq R a) (hb:aq R b):
 (∃f,IsInjFunc R f a b)∨ (∃g,IsInjFunc R g b a):=by
 obtain⟨Cf,tD,hκ₁,hf₁⟩:=je M ha;obtain⟨Cg,uI,hκ₂,hf₂⟩:=je M hb
 rcases b6 M hκ₁.1 hκ₂.1 with hlt|rH|vv
 · obtain⟨pX,hg₁,_,_⟩:=io M hκ₁.1.1 ha hf₁
   obtain⟨i,hi,_⟩:=gN M hκ₁.1.1 hκ₂.1.1 (hκ₂.1.2.1 Cf · hlt)
   obtain⟨t,ht⟩:=gy M ha hκ₂.1.1 hg₁.1 hi;obtain⟨u,hu⟩:=gy M ha hb ht hf₂.1;exact aR ⟨u,hu⟩
 · subst rH;obtain⟨pX,hg₁,_,_⟩:=io M hκ₁.1.1 ha hf₁;obtain⟨u,hu⟩:=gy M ha hb hg₁.1 hf₂.1
   exact aR ⟨u,hu⟩
 · obtain⟨p7,hg₂,_,_⟩:=io M hκ₂.1.1 hb hf₂;obtain⟨i,hi,_⟩:=gN M hκ₂.1.1 hκ₁.1.1 (hκ₁.1.2.1 Cg · vv)
   obtain⟨t,ht⟩:=gy M hb hκ₁.1.1 hg₂.1 hi;obtain⟨u,hu⟩:=gy M hb ha ht hf₁.1;exact aU ⟨u,hu⟩
private theorem kj(M:bi U R){a b:U}(ha:aq R a) (hb:aq R b): ¬CardLt R a b↔ ∃g,IsInjFunc R g b a:=by
 refine⟨fun hn=>?_,fun hg hlt=>hlt.2 hg⟩
 rcases lS M ha hb with hf|hg
 · exact aB fun FK=>hn ⟨hf,FK⟩
 · exact hg
private theorem oV(M:bi U R){a b:U}(ha:aq R a) (hb:aq R b)
 (hf: ∃f,IsInjFunc R f a b) (hg: ∃g,IsInjFunc R g b a): ∃h,IsBijFunc R h a b:=by
 obtain⟨f,hf⟩:=hf;obtain⟨g,hg⟩:=hg
 let IG (X:Nat):ah:=al
  (af 4 (ae (aa 4 1) (ae (fnot (an 5 (al (aa 5 2) (cg 3 5 4 6 7 8 9)))) (aa 4 X))))
  (af 4 (af 5 (af 6 (ae (aa 4 X) (ae (cg 10 4 5 7 8 9 11) (ae (cg 3 5 6 7 8 9 11) (aa 6 X)))))))
 let vW:=bp M.1 [M.1,a,b,g,M.1,M.1,M.1,M.1,M.1,M.1,f]
 let xY (X:U):Prop:= (∀z,R z X->R z a)∧(∀z,R z a->(¬ ∃y,R y b∧au R g y z)->R z X)∧
  (∀x y z,R x X->au R f x y->au R g y z->R z X)
 have wO: ∀X,R X (dk M a) →
  (EvalFormula R (IG 0) (updateEnv vW 0 X)↔xY X):=by
  intro X KN;have hsub:= ((cc M ha).mp KN).2;rw [aZ];constructor
  · rintro⟨h1,h2⟩;refine⟨hsub,fun z hza hn=>?_,fun x y z hx qA q7=>?_⟩
    · have hz:=h1 z;dsimp [fnot,EvalFormula]at hz;rw [a9]at hz;simp [updateEnv,vW,bp]at hz
      apply hz hza;intro y hy;apply hn;refine⟨y,?_⟩
      rw [aZ,a7]at hy;simpa [EvalFormula,updateEnv,vW,bp] using hy
    · have hx':=h2 x y z;dsimp [EvalFormula]at hx';rw [a7,a7]at hx'
      simpa [updateEnv,vW,bp] using hx' hx qA q7
  · rintro⟨_,h1,h2⟩;refine⟨fun z=>?_,fun x y z=>?_⟩
    · dsimp [fnot,EvalFormula];rw [a9];simp [updateEnv,vW,bp]
      intro hza hn;refine h1 z hza fun⟨y,qL,q7⟩=>hn y ?_
      rw [aZ,a7];simpa [EvalFormula,updateEnv,vW,bp] using⟨qL,q7⟩
    · dsimp [EvalFormula];rw [a7,a7];simp [updateEnv,vW,bp];exact h2 x y z
 obtain⟨KO,IH,xZ⟩:=dx M (cQ M ha) (IG 0) vW
 rcases dx M ha (af 2 (ae (aa 2 1) (aa 0 2))) (bp M.1 [M.1,KO]) with⟨ry,zV,Ch⟩
 have qR: ∀z,R z ry↔ (R z a∧ ∀X,aq R X->xY X->R z X):=by
  intro z;rw [Ch];dsimp [EvalFormula];simp [updateEnv,bp]
  exact fun _=> ⟨fun h X DS hcl=>h X ((xZ X).mpr ⟨(cc M ha).mpr ⟨DS,hcl.1⟩,
   (wO X ((cc M ha).mpr ⟨DS,hcl.1⟩)).mpr hcl⟩),fun h X FL=>h X ⟨_,((xZ X).mp FL).1⟩
    ((wO X ((xZ X).mp FL).1).mp ((xZ X).mp FL).2)⟩
 have hX₀cl:xY ry:= ⟨fun z hz=> ((qR z).mp hz).1,
  fun z hza hn=> (qR z).mpr ⟨hza,fun _ _ hcl=>hcl.2.1 z hza hn⟩,fun x y z hx qA q7=> (qR z).mpr ⟨by
   have p9:= ((qR x).mp hx).1
   have qL:R y b:=by rw [(aW M hf.1 p9).mp qA];exact(aV M hf.1 p9).1
   rw [(aW M hg.1 qL).mp q7];exact(aV M hg.1 qL).1,
   fun X DS hcl=>hcl.2.2 x y z (((qR x).mp hx).2 X DS hcl) qA q7⟩⟩
 have wP: ∀z,R z ry->(¬ ∃y,R y b∧au R g y z)∨ ∃x y,R x ry∧au R f x y∧au R g y z:=by
  intro z hz;apply aB;intro vq;have KP:=lk M (lQ M z) zV
  have FM:xY (nL M ry (lQ M z)):=by
   refine⟨fun w hw=>hX₀cl.1 w ((fz M).mp hw).1,fun w KQ hn=> (fz M).mpr ⟨hX₀cl.2.1 w KQ hn,fun FO=>
     vq (aR (((dq M ⟨ry,hz⟩).mp FO) ▸ hn))⟩,fun u v w hu qA q7=> (fz M).mpr
     ⟨hX₀cl.2.2 u v w ((fz M).mp hu).1 qA q7,fun FO=>vq (aU ⟨u,v,((fz M).mp hu).1,qA,
       ((dq M ⟨ry,hz⟩).mp FO) ▸ q7⟩)⟩⟩
  exact((fz M).mp (((qR z).mp hz).2 _ KP FM)).2 ((dq M ⟨ry,hz⟩).mpr rfl)
 let KR:ah:=an 4 (an 5 (al (ai 4 5 0 6 7 8) (for_ (al (aa 4 1) (cg 2 4 5 6 7 8 9))
   (al (fnot (aa 4 1)) (cg 3 5 4 6 7 8 9)))))
 obtain⟨h,zO,hh⟩:=dx M (b9 M ha hb) KR (bp M.1 [M.1,ry,f,g])
 have p4: ∀x y,R x a->R y b →
  (au R h x y↔ ((R x ry∧au R f x y)∨ (¬R x ry∧au R g y x))):=by
  intro x y hx hy;rw [dg M ⟨a,hx⟩ ⟨b,hy⟩,hh];constructor
  · rintro⟨_,hc⟩;rw [a9]at hc;obtain⟨x',hx'⟩:=hc;rw [a9]at hx';obtain⟨y',hy'⟩:=hx'
    rw [aZ,bv,gL,aZ,aZ,a7,a7]at hy';dsimp [fnot,EvalFormula]at hy';simp [updateEnv,bp]at hy'
    obtain⟨rfl,rfl⟩:=bo M (a8 M ⟨a,hx⟩ ⟨b,hy⟩) hy'.1;exact hy'.2
  · intro hc;refine⟨(bS M ha hb).mpr ⟨x,y,hx,hy,rfl⟩,?_⟩
    rw [a9];refine⟨x,?_⟩;rw [a9];refine⟨y,?_⟩
    rw [aZ,bv,gL,aZ,aZ,a7,a7]
    dsimp [fnot,EvalFormula];simpa [updateEnv,bp] using⟨a8 M ⟨a,hx⟩ ⟨b,hy⟩,hc⟩
 have tV:ay R h a b:=by
  refine⟨zO,fun p hp=>?_,fun x hx=>?_⟩
  · obtain⟨u,v,hu,hv,rfl⟩:= (bS M ha hb).mp ((hh p).mp hp).1;exact⟨u,v,hu,hv,a8 M ⟨a,hu⟩ ⟨b,hv⟩⟩
  · by_cases wQ:R x ry
    · obtain⟨qL,qA⟩:=aV M hf.1 hx;refine⟨_,qL,(p4 x _ hx qL).mpr (aR ⟨wQ,qA⟩),fun y' hy'=>?_⟩
      have uJ:R y' b:=by
       obtain⟨p,pL,uG⟩:=hy';obtain⟨u0,v,se,hv,rfl⟩:= (bS M ha hb).mp ((hh p).mp uG).1
       rw [(bo M pL (a8 M ⟨a,se⟩ ⟨b,hv⟩)).2];exact hv
      rcases(p4 x y' hx uJ).mp hy' with⟨_,uH⟩| ⟨hn,_⟩
      · exact d7 hf.1 hx uH qA
      · exact aD (hn wQ)
    · have ri: ∃y,R y b∧au R g y x:=aB fun hn=>wQ (hX₀cl.2.1 x hx hn);obtain⟨y,qL,q7⟩:=ri
      refine⟨y,qL,(p4 x y hx qL).mpr (aU ⟨wQ,q7⟩),fun y' hy'=>?_⟩
      have uJ:R y' b:=by
       obtain⟨p,pL,uG⟩:=hy';obtain⟨u0,v,se,hv,rfl⟩:= (bS M ha hb).mp ((hh p).mp uG).1
       rw [(bo M pL (a8 M ⟨a,se⟩ ⟨b,hv⟩)).2];exact hv
      rcases(p4 x y' hx uJ).mp hy' with⟨hX,_⟩| ⟨_,wL⟩
      · exact aD (wQ hX)
      · exact hg.2 y' y x uJ qL wL q7
 refine⟨h,⟨tV,fun px pw y pB pE h1 h2=>?_⟩,fun y hy=>?_⟩
 · have qL:R y b:= (aW M tV pB).mp h1 ▸ (aV M tV pB).1
   rcases(p4 px y pB qL).mp h1 with⟨KS,hf1⟩| ⟨BF,vV⟩
   · rcases(p4 pw y pE qL).mp h2 with⟨_,vt⟩| ⟨BG,tu⟩
     · exact hf.2 px pw y pB pE hf1 vt
     · exact aD (BG (hX₀cl.2.2 px y pw KS hf1 tu))
   · rcases(p4 pw y pE qL).mp h2 with⟨KT,vt⟩| ⟨_,tu⟩
     · exact aD (BF (hX₀cl.2.2 pw y px KT vt vV))
     · exact d7 hg.1 qL vV tu
 · obtain⟨hza,q7⟩:=aV M hg.1 hy
   by_cases II:R (aY M g y) ry
   · rcases wP _ II with hn| ⟨x,y',wQ,qA,wL⟩
     · exact aD (hn ⟨y,hy,q7⟩)
     · have uJ:= (aW M hf.1 (hX₀cl.1 x wQ)).mp qA ▸ (aV M hf.1 (hX₀cl.1 x wQ)).1
       have A8:=hg.2 y' y _ uJ hy wL q7;subst A8
       exact⟨x,hX₀cl.1 x wQ,(p4 x y' (hX₀cl.1 x wQ) uJ).mpr (aR ⟨wQ,qA⟩)⟩
   · exact⟨_,hza,(p4 _ y hza hy).mpr (aU ⟨II,q7⟩)⟩
private theorem ir(M:bi U R){α κ:U}(hκ:IsCardinal R κ) (hα:R α κ):CardLt R α κ:=by
 refine⟨?_,fun⟨g,hg⟩=>?_⟩
 · obtain⟨i,hi,_⟩:=gN M ⟨κ,hα⟩ hκ.1.1 (hκ.1.2.1 α · hα)
   exact⟨i,hi⟩
 · obtain⟨i,hi,_⟩:=gN M ⟨κ,hα⟩ hκ.1.1 (hκ.1.2.1 α · hα)
   exact hκ.2 α hα (oV M ⟨κ,hα⟩ hκ.1.1 ⟨i,hi⟩ ⟨g,hg⟩)
private theorem gW(M:bi U R){a b c:U}(ha:aq R a) (hb:aq R b) (hc:aq R c)
 (h1: ∃f,IsInjFunc R f a b) (h2:CardLt R b c):CardLt R a c:=by
 obtain⟨f,hf⟩:=h1;obtain⟨⟨g,hg⟩,FK⟩:=h2;exact⟨gy M ha hc hf hg,fun⟨k,hk⟩=>FK (gy M hc hb hk hf)⟩
private theorem nt(M:bi U R){n:U}(hn:R n (a4 M)): ¬ ∃f,IsInjFunc R f (bf M n) n:=by
 let sD (f d c k:Nat):ah:=al (iI f d c k)
  (af k (af (k+1) (af (k+2) (ae (aa k d) (ae (aa (k+1) d)
    (ae (cg f k (k+2) (k+3) (k+4) (k+5) (k+6)) (ae (cg f (k+1) (k+2) (k+3) (k+4) (k+5) (k+6))
      (ad k (k+1)))))))))
 let ψ:ah:=fnot (an 1 (an 2 (al (ak 0 1 3) (sD 2 1 0 3))))
 have hiff: ∀m,R m (a4 M) →
  (EvalFormula R ψ (updateEnv (ic M.1) 0 m)↔ ¬ ∃f,IsInjFunc R f (bf M m) m):=by
  intro m hm;dsimp [ψ,fnot,EvalFormula];rw [a9];have zW:aq R m:= ⟨a4 M,hm⟩
  refine⟨fun hn ⟨f,hff,rO⟩=>hn ⟨bf M m,?_⟩,fun hn ⟨sm,hsm⟩=>hn ?_⟩
  · rw [a9];refine⟨f,?_⟩
    rw [aZ,cL,aZ,dj]
    refine⟨by simpa [updateEnv,ic] using(bN M zW).mpr rfl,
     by simpa [updateEnv,ic] using hff,fun px pw y=>?_⟩
    dsimp [EvalFormula];rw [a7,a7];simp [updateEnv];exact rO px pw y
  · rw [a9]at hsm;obtain⟨f,hf⟩:=hsm;rw [aZ,cL,aZ,dj]at hf;simp [updateEnv]at hf
    have wz:= (bN M zW).mp hf.1;subst wz;refine⟨f,hf.2.1,fun px pw y pB pE ql qo=>?_⟩
    have h:=hf.2.2 px pw y;dsimp [EvalFormula]at h;rw [a7,a7]at h
    simpa [updateEnv,ic] using h pB pE ql qo
 refine(hiff n hn).mp (eK M ψ (ic M.1) ((hiff _ (bF M)).mpr fun⟨f,hff,_⟩=>bE M _ (aV M hff
    ((a5 M (bn M)).mpr (aU rfl))).1)
  (fun k hk ih=> (hiff _ (br M hk)).mpr fun⟨f,hff,rO⟩=>by
   have t9:aq R k:= ⟨a4 M,hk⟩;have Ci:=cp M t9
   have tn:R (bf M k) (bf M (bf M k)):=(a5 M Ci).mpr (aU rfl);let s7:=aY M f (bf M k)
   let g:=gC M (gk (∃q8,R q8 (bf M k)∧aY M f q8=k) (fun ri=>cY M f (aA ri) s7) (fun _=>f)) (bf M k)
   have hgi:IsInjFunc R g (bf M k) k:=by
    have hsub: ∀x,R x (bf M k)->R x (bf M (bf M k)):=fun x hx=> (a5 M Ci).mpr (aR hx)
    have tE: ∀x,R x (bf M k)->aY M f x≠s7:=fun x hx he=>by
     have h1:au R f x s7:=he ▸ (aV M hff (hsub x hx)).2
     have FQ:=rO x _ s7 (hsub x hx) tn h1 (aV M hff tn).2;rw [FQ]at hx;exact ch M _ hx
    by_cases ri: ∃q8,R q8 (bf M k)∧aY M f q8=k
    · have hx₀:=az ri
      have Cj:R s7 k:=by
       rcases(a5 M t9).mp (aV M hff tn).1 with h|he
       · exact h
       · exact aD (tE _ hx₀.1 (hx₀.2.trans he.symm))
      obtain⟨hf1,Ck,Cl⟩:=fS M hff (hsub _ hx₀.1) ((a5 M t9).mpr (aR Cj))
      have hr:=jE M (bf M k) hf1.1
      have x3:g=gC M (cY M f (aA ri) s7) (bf M k):=by dsimp [g];rw [bG ri]
      rw [x3]
      have sG: ∀x,R x (bf M k)->R (aY M (cY M f (aA ri) s7) x) k:=by
       intro x hx
       by_cases Bp:x=aA ri
       · subst Bp;rwa [Ck]
       · rw [Cl x (hsub x hx) Bp];rcases(a5 M t9).mp (aV M hff (hsub x hx)).1 with h|he
         · exact h
         · have m1:au R f x k:=he ▸ (aV M hff (hsub x hx)).2
           have m2:= (aV M hff (hsub _ hx₀.1)).2;rw [hx₀.2]at m2
           exact aD (Bp (rO x _ k (hsub x hx) (hsub _ hx₀.1) m1 m2))
      have hgf:ay R (gC M (cY M f (aA ri) s7) (bf M k))
       (bf M k) k:=by
       refine⟨hr.1,fun p hp=>?_,fun x hx=>?_⟩
       · obtain⟨u,v,hu,qm,qK⟩:=hr.2.1 p hp;have hv:v=aY M _ u:= (aW M hf1 (hsub u hu)).mp ⟨p,qm,qK⟩
         exact⟨u,v,hu,hv ▸ sG u hu,qm⟩
       · refine⟨_,sG x hx,hr.2.2 x _ hx (aV M hf1 (hsub x hx)).2,fun v hv=>?_⟩
         obtain⟨p,pL,vz⟩:=hv;obtain⟨u,v',_,qm,qK⟩:=hr.2.1 p vz;obtain⟨rfl,rfl⟩:=bo M pL qm
         exact(aW M hf1 (hsub x hx)).mp ⟨p,pL,qK⟩
      refine⟨hgf,fun px pw y pB pE h1 h2=>?_⟩
      have hm1:aY M (cY M f (aA ri) s7) px=y:=by
       obtain⟨p,pL,vz⟩:=h1;obtain⟨_,_,_,qm,qK⟩:=hr.2.1 p vz;obtain⟨rfl,rfl⟩:=bo M pL qm
       exact((aW M hf1 (hsub px pB)).mp ⟨p,pL,qK⟩).symm
      have hm2:aY M (cY M f (aA ri) s7) pw=y:=by
       obtain⟨p,pL,vz⟩:=h2;obtain⟨_,_,_,qm,qK⟩:=hr.2.1 p vz;obtain⟨rfl,rfl⟩:=bo M pL qm
       exact((aW M hf1 (hsub pw pE)).mp ⟨p,pL,qK⟩).symm
      by_cases h10:px=aA ri
      · by_cases h20:pw=aA ri
        · exact h10.trans h20.symm
        · subst h10;rw [Ck]at hm1;rw [Cl pw (hsub pw pE) h20]at hm2
          exact aD (tE pw pE (hm2.trans hm1.symm))
      · by_cases h20:pw=aA ri
        · subst h20;rw [Ck]at hm2;rw [Cl px (hsub px pB) h10]at hm1
          exact aD (tE px pB (hm1.trans hm2.symm))
        · rw [Cl px (hsub px pB) h10]at hm1;rw [Cl pw (hsub pw pE) h20]at hm2
          exact rO px pw y (hsub px pB) (hsub pw pE) (hm1 ▸ (aV M hff (hsub px pB)).2)
           (hm2 ▸ (aV M hff (hsub pw pE)).2)
    · have x3:g=gC M f (bf M k):=by dsimp [g];rw [bQ ri]
      rw [x3];have hr:=jE M (bf M k) hff.1
      have sG: ∀x,R x (bf M k)->R (aY M f x) k:=fun x hx=>
       ((a5 M t9).mp (aV M hff (hsub x hx)).1).resolve_right fun he=>ri ⟨x,hx,he⟩
      have hgf:ay R (gC M f (bf M k)) (bf M k) k:=by
       refine⟨hr.1,fun p hp=>?_,fun x hx=>?_⟩
       · obtain⟨u,v,hu,qm,qK⟩:=hr.2.1 p hp
         exact⟨u,v,hu,((aW M hff (hsub u hu)).mp ⟨p,qm,qK⟩) ▸ sG u hu,qm⟩
       · refine⟨_,sG x hx,hr.2.2 x _ hx (aV M hff (hsub x hx)).2,fun v ⟨p,pL,vz⟩=>?_⟩
         obtain⟨_,_,_,qm,qK⟩:=hr.2.1 p vz;obtain⟨rfl,rfl⟩:=bo M pL qm
         exact(aW M hff (hsub x hx)).mp ⟨p,pL,qK⟩
      refine⟨hgf,fun px pw y pB pE ⟨qa,qu,hr₁⟩ ⟨qb,qv,hr₂⟩=>?_⟩
      obtain⟨_,_,_,pN,hf₁⟩:=hr.2.1 qa hr₁;obtain⟨_,_,_,pO,hf₂⟩:=hr.2.1 qb hr₂
      obtain⟨rfl,rfl⟩:=bo M qu pN;obtain⟨rfl,rfl⟩:=bo M qv pO
      exact rO px pw y (hsub px pB) (hsub pw pE) ⟨qa,qu,hf₁⟩ ⟨qb,qv,hf₂⟩
   exact(hiff k hk).mp ih ⟨g,hgi⟩) n hn)
private theorem kJ(M:bi U R){n:U}(hn:R n (a4 M)):CardLt R n (a4 M):=by
 obtain⟨i,hi,_⟩:=gN M ⟨a4 M,hn⟩ (bK M) (cH M n · hn)
 refine⟨⟨i,hi⟩,fun⟨g,hg⟩=>?_⟩
 rcases gN M (cp M ⟨a4 M,hn⟩) (bK M) (cH M _ · (br M hn)) with⟨j,hj,_⟩
 exact nt M hn (gy M (cp M ⟨a4 M,hn⟩) ⟨a4 M,hn⟩ hj hg)
private theorem jg(M:bi U R):IsInfiniteCardinal R (a4 M):=⟨⟨d1 M,fun n hn ⟨f,hf⟩=>by
  obtain⟨g,hg,_,_⟩:=io M ⟨a4 M,hn⟩ (bK M) hf;exact(kJ M hn).2 ⟨g,hg.1⟩⟩,a4 M,gh M,aR rfl⟩
private theorem kX(M:bi U R){n f:U}(hn:R n (a4 M)) (hf:ay R f n (a4 M)):
 ∃B,R B (a4 M)∧ ∀i,R i n->R (aY M f i) B:=by
 let ψ:ah:=ae (iI 1 0 2 3)
  (an 3 (al (aa 3 2) (af 4 (af 5 (ae (aa 4 0) (ae (cg 1 4 5 6 7 8 9) (aa 5 3)))))))
 let ze:ah:=af 1 (ae (iI 1 0 2 3) (an 3 (al (aa 3 2) (af 4 (af 5 (ae (aa 4 0)
    (ae (cg 1 4 5 6 7 8 9) (aa 5 3))))))))
 have _:=ψ;let N:=bp M.1 [M.1,M.1,a4 M]
 have hiff: ∀m,R m (a4 M) →
  (EvalFormula R ze (updateEnv N 0 m)↔ ∀g,ay R g m (a4 M) →
    ∃B,R B (a4 M)∧ ∀i,R i m->R (aY M g i) B):=by
  intro m hm;dsimp [ze,EvalFormula];constructor
  · intro h g hg;have h1:=h g;rw [dj,a9]at h1;obtain⟨B,hB⟩:=h1 (by simpa [updateEnv,N,bp] using hg)
    rw [aZ]at hB;refine⟨B,by simpa [EvalFormula,updateEnv,N,bp] using hB.1,fun i hi=>?_⟩
    have h2:=hB.2 i (aY M g i);dsimp [EvalFormula]at h2;rw [a7]at h2
    simpa [updateEnv,N,bp] using h2 hi (aV M hg hi).2
  · intro h g hgf;rw [dj]at hgf;obtain⟨B,FS,hB⟩:=h g (by simpa [updateEnv,N,bp] using hgf)
    rw [a9];refine⟨B,?_⟩;rw [aZ]
    refine⟨by simpa [EvalFormula,updateEnv,N,bp] using FS,fun i v=>?_⟩
    dsimp [EvalFormula];rw [a7];simp [updateEnv,N,bp]at hgf ⊢
    intro hi hm;rw [(aW M hgf hi).mp hm];exact hB i hi
 exact(hiff n hn).mp (eK M ze N ((hiff _ (bF M)).mpr fun _ _=>⟨bg M,bF M,fun _ h=>aD (bE M _ h)⟩)
  (fun k hk ih=> (hiff _ (br M hk)).mpr fun g hg=>by
   have t9:aq R k:= ⟨a4 M,hk⟩;have hr:=jE M k hg.1
   have IJ:ay R (gC M g k) k (a4 M):=by
    refine⟨hr.1,fun p hp=>?_,fun i hi=>?_⟩
    · obtain⟨u,v,hu,qm,rp⟩:=hr.2.1 p hp;have hi':= (a5 M t9).mpr (aR hu)
      exact⟨u,v,hu,(aW M hg hi').mp ⟨p,qm,rp⟩ ▸ (aV M hg hi').1,qm⟩
    · have hi':= (a5 M t9).mpr (aR hi)
      refine⟨aY M g i,(aV M hg hi').1,hr.2.2 i _ hi (aV M hg hi').2,fun v ⟨p,qm,vz⟩=>?_⟩
      obtain⟨_,_,_,FT,rp⟩:=hr.2.1 p vz;obtain⟨rfl,rfl⟩:=bo M qm FT;exact(aW M hg hi').mp ⟨p,qm,rp⟩
   obtain⟨vA,zX,Cm⟩:= (hiff k hk).mp ih _ IJ;let vk:=aY M g k
   have FU:R vk (a4 M):= (aV M hg ((a5 M t9).mpr (aU rfl))).1;let B:=bf M (dL M vA vk)
   have Cn:R (dL M vA vk) (a4 M):=by
    by_cases h:R vA vk
    · dsimp [dL];rwa [bG h]
    · dsimp [dL];rwa [bQ h]
   obtain⟨hmo,hm1,hm2⟩:=eE M (bA M zX) (bA M FU);refine⟨B,br M Cn,fun i hi=>?_⟩
   rcases(a5 M t9).mp hi with zY|rfl
   · have rH:aY M g i=aY M (gC M g k) i:=(aW M IJ zY).mp (hr.2.2 i _ zY (aV M hg hi).2)
     have hlt:R (aY M g i) (dL M vA vk):=iB hmo hm1 _ (rH ▸ Cm i zY);exact(a5 M hmo.1).mpr (aR hlt)
   · exact(a5 M hmo.1).mpr hm2) n hn) f hf
private theorem kK(M:bi U R):IsRegularCardinal R (a4 M):=by
 refine⟨jg M,fun n hn ⟨f,hff,zZ⟩=>?_⟩
 obtain⟨B,FS,hB⟩:=kX M hn hff;obtain⟨ξ,γ,hξ,hm,x4⟩:=zZ B FS
 have pJ:γ=aY M f ξ:= (aW M hff hξ).mp hm;subst pJ;have hlt:=hB ξ hξ;rcases x4 with rfl|vv
 · exact ch M _ hlt
 · exact fY M hlt vv
private theorem lU(M:bi U R){a b:U}(ha:aq R a) (hb:aq R b):CardLt R (gr M a b) (a4 M):=by
 have x5:R (be M 0) (be M 2):=cJ M;have Co:R (be M 1) (be M 2):=cJ M;let f0:=kS M (be M 2)
 obtain⟨f1,Ck,_⟩:=gZ M f0 (bn M) (ch M _) x5;have _:=f1;have _:=Ck
 have rO: ∃f,IsInjFunc R f (gr M a b) (be M 2):=by
  let p1:=dc M a (be M 0);let p2:=gk (b=a) (fun _=>p1) (fun _=>dc M b (be M 1))
  have uK:=bt M ha (bb M 0)
  have uL:aq R p2:=by
   by_cases h:b=a
   · dsimp [p2];rwa [bG h]
   · dsimp [p2];rw [bQ h];exact bt M hb (bb M 1)
  let f:=gr M p1 p2
  have hff:ay R f (gr M a b) (be M 2):=by
   refine⟨dv M uK uL,fun p hp=>?_,fun x hx=>?_⟩
   · rcases(bX M uK uL).mp hp with rfl|rfl
     · exact⟨a,be M 0,(bX M ha hb).mpr (aR rfl),x5,a8 M ha (bb M 0)⟩
     · by_cases h:b=a
       · dsimp [p2];rw [bG h];exact⟨a,be M 0,(bX M ha hb).mpr (aR rfl),x5,a8 M ha (bb M 0)⟩
       · dsimp [p2];rw [bQ h];exact⟨b,be M 1,(bX M ha hb).mpr (aU rfl),Co,a8 M hb (bb M 1)⟩
   · by_cases p9:x=a
     · subst p9
       refine⟨be M 0,x5,⟨p1,a8 M ha (bb M 0),(bX M uK uL).mpr (aR rfl)⟩,fun y ⟨p,pL,hpf⟩=>?_⟩
       rcases(bX M uK uL).mp hpf with rfl|rfl
       · exact(bo M pL (a8 M ha (bb M 0))).2
       · by_cases xr:b=x
         · dsimp [p2]at pL;rw [bG xr]at pL;exact(bo M pL (a8 M ha (bb M 0))).2
         · dsimp [p2]at pL;rw [bQ xr]at pL;exact aD (xr (bo M pL (a8 M hb (bb M 1))).1.symm)
     · have KU:x=b:= ((bX M ha hb).mp hx).resolve_left p9;subst KU
       have Cp:p2=dc M x (be M 1):=by dsimp [p2];rw [bQ p9]
       refine⟨be M 1,Co,⟨p2,Cp ▸ a8 M hb (bb M 1),(bX M uK uL).mpr (aU rfl)⟩,fun y ⟨p,pL,hpf⟩=>?_⟩
       rcases(bX M uK uL).mp hpf with rfl|rfl
       · exact aD (p9 (bo M pL (a8 M ha (bb M 0))).1)
       · rw [Cp]at pL;exact(bo M pL (a8 M hb (bb M 1))).2
  refine⟨f,hff,fun px pw y pB pE ⟨FW,hq₁,hf₁⟩ ⟨q₂,hq₂,hf₂⟩=>?_⟩
  have yE: ∀x q,aL R x y q->R q f →
   (x=a∧y=be M 0)∨ (x=b∧y=be M 1):=by
   intro x q hq A9;rcases(bX M uK uL).mp A9 with rfl|rfl
   · exact aR (bo M hq (a8 M ha (bb M 0)))
   · by_cases xr:b=a
     · dsimp [p2]at hq;rw [bG xr]at hq;exact aR (bo M hq (a8 M ha (bb M 0)))
     · dsimp [p2]at hq;rw [bQ xr]at hq;exact aU (bo M hq (a8 M hb (bb M 1)))
  have _:=pB;have _:=pE
  rcases yE px FW hq₁ hf₁ with⟨rfl,hy1⟩| ⟨rfl,hy1⟩<;>
   rcases yE pw q₂ hq₂ hf₂ with⟨rfl,Bt⟩| ⟨rfl,Bt⟩
  · rfl
  · exact aD (by have:=g6 M (hy1.symm.trans Bt);omega)
  · exact aD (by have:=g6 M (hy1.symm.trans Bt);omega)
  · rfl
 exact gW M (dv M ha hb) (bb M 2) (bK M) rO (kJ M (bm M 2))
private def dr(M:bi U R)(κ:U):Prop:=IsRegularCardinal R κ∧R (a4 M) κ∧ ∀μ,R μ κ->CardLt R (dk M μ) κ
private theorem kL(M:bi U R){κ:U}(hl:dn M κ) (hw:R (a4 M) κ)(Cq: ¬dr M κ):
 (∃μ g,R μ κ∧ay R g μ κ∧f9 M (g5 M g)=κ)∨(∃μ h,R μ κ∧ay R h (dk M μ) κ∧g5 M h=κ):=by
 by_cases yF:IsCardinal R κ
 · have FX:IsInfiniteCardinal R κ:= ⟨yF,a4 M,gh M,aU hw⟩
   by_cases Cr:IsRegularCardinal R κ
   · right
     have FY: ∃μ,R μ κ∧ ¬CardLt R (dk M μ) κ:=aB fun hn=>
       Cq ⟨Cr,hw,fun μ hμ=>aB fun h2=>hn ⟨μ,hμ,h2⟩⟩
     obtain⟨μ,hμ,FZ⟩:=FY;obtain⟨g,hg⟩:= (kj M (cQ M ⟨κ,hμ⟩) hl.1.1).mp FZ
     obtain⟨h,hh,F9⟩:=n6 M hl.1.1 (cQ M ⟨κ,hμ⟩) hl.2.1 hg;exact⟨μ,h,hμ,hh,F9⟩
   · left;have zg: ∃μ,R μ κ∧ ∃g,IsCofinalFunc R g μ κ:=aB fun hn=>Cr ⟨FX,fun μ hμ hg=>hn ⟨μ,hμ,hg⟩⟩
     obtain⟨μ,hμ,g,hgf,zZ⟩:=zg;refine⟨μ,g,hμ,hgf,jK M fun z=> (db M (dy M hgf.1).1).trans ?_⟩
     constructor
     · rintro⟨y,hy,hzy⟩;obtain⟨ξ,hξ,rfl⟩:= (dh M hgf).mp hy;exact hl.1.2.1 _ _ (aV M hgf hξ).1 hzy
     · intro hz;obtain⟨ξ,γ,hξ,hm,x4⟩:=zZ (bf M z) (hl.2.2 z hz)
       refine⟨γ,(dh M hgf).mpr ⟨ξ,hξ,((aW M hgf hξ).mp hm).symm⟩,?_⟩
       have rf:R z (bf M z):= (a5 M ⟨κ,hz⟩).mpr (aU rfl);rcases x4 with he|hlt
       · exact he ▸ rf
       · exact(bk hl.1 ((aW M hgf hξ).mp hm ▸ (aV M hgf hξ).1)).2.1 _ _ hlt rf
 · left;have KV: ∃μ,R μ κ∧ ∃g,IsBijFunc R g μ κ:=aB fun hn=>yF ⟨hl.1,fun μ hμ hg=>hn ⟨μ,hμ,hg⟩⟩
   obtain⟨μ,hμ,g,hg⟩:=KV;refine⟨μ,g,hμ,hg.1.1,jK M fun z=> (db M (dy M hg.1.1.1).1).trans ?_⟩
   constructor
   · rintro⟨y,hy,hzy⟩;obtain⟨ξ,hξ,rfl⟩:= (dh M hg.1.1).mp hy
     exact hl.1.2.1 _ _ (aV M hg.1.1 hξ).1 hzy
   · intro hz;obtain⟨ξ,hξ,hm⟩:=hg.2 (bf M z) (hl.2.2 z hz)
     exact⟨bf M z,(dh M hg.1.1).mpr ⟨ξ,hξ,((aW M hg.1.1 hξ).mp hm).symm⟩,
      (a5 M ⟨κ,hz⟩).mpr (aU rfl)⟩
private def iL(R:U->U->Prop)(m f:U):Prop:=(∃p5,aq R p5∧ay R f m p5)∧
 (∀i y,R i m->au R f i y->aE R y)∧(∀i j u v,R i m->R j m->R i j->au R f i u->au R f j v->R u v)
private theorem hU(M:bi U R){m f i j:U}(hf:iL R m f) (hm:aE R m) (hi:R i m) (hj:R j m)
 (he:aY M f i=aY M f j):i=j:=by
 obtain⟨_,_,hff⟩:=hf.1;rcases b6 M (bk hm hi) (bk hm hj) with h|h|h
 · have mj:au R f j (aY M f i):=he.symm ▸ (aV M hff hj).2
   exact aD (ch M _ (hf.2.2 i j _ _ hi hj h (aV M hff hi).2 mj))
 · exact h
 · have mj:au R f j (aY M f i):=he.symm ▸ (aV M hff hj).2
   exact aD (ch M _ (hf.2.2 j i _ _ hj hi h mj (aV M hff hi).2))
private theorem lK(M:bi U R){m α β po:U}(hm:R m (a4 M)) (hlam:aE R po)
 (hα:iL R m α) (hβ:iL R (bf M m) β) (hα_lt: ∀i,R i m->R (aY M α i) po)
 (wR: ∀γ,R γ po->((∃i,R i (bf M m)∧aY M β i=γ)↔(∃i,R i m∧aY M α i=γ))):
 (∀i,R i m->aY M β i=aY M α i)∧ ¬R (aY M β m) po:=by
 obtain⟨_,_,wS⟩:=hα.1;obtain⟨_,_,wT⟩:=hβ.1;have zW:aq R m:= ⟨a4 M,hm⟩;have hmo:=bA M hm
 have x6:=bR M hmo;have sH: ∀i,R i m->R i (bf M m):=fun i hi=> (a5 M zW).mpr (aR hi)
 have rH: ∀i,R i m->aY M β i=aY M α i:=by
  let ψ:ah:=fnot (an 3 (al (cg 1 0 3 4 5 6 7) (cg 2 0 3 4 5 6 7)))
  obtain⟨D,_,hD⟩:=dx M zW ψ (bp M.1 [M.1,α,β])
  have qM: ∀i,R i D↔ (R i m∧aY M β i≠aY M α i):=by
   intro i;rw [hD];dsimp [ψ,fnot,EvalFormula];rw [a9]
   refine aG fun hi=>⟨fun hn he=>hn ⟨aY M α i,?_⟩,fun p3 ⟨v,hv⟩=>p3 ?_⟩
   · rw [aZ,a7,a7];simp [updateEnv,bp];exact⟨(aV M wS hi).2,he ▸ (aV M wT (sH i hi)).2⟩
   · rw [aZ,a7,a7]at hv;simp [updateEnv,bp]at hv
     exact((aW M wT (sH i hi)).mp hv.2).symm.trans ((aW M wS hi).mp hv.1)
  intro i hi;apply aB;intro p3;obtain⟨qp,Cs,qe⟩:=nH M ⟨i,(qM i).mpr ⟨hi,p3⟩⟩
  obtain⟨pY,q6⟩:= (qM qp).mp Cs
  have wU: ∀k,R k qp->aY M β k=aY M α k:=fun k hk=>
   aB fun h=>qe k hk ((qM k).mpr ⟨hmo.2.1 qp k pY hk,h⟩)
  have xN:=hα_lt qp pY;have hαo:=hα.2.1 qp _ pY (aV M wS pY).2
  have hβo:=hβ.2.1 qp _ (sH qp pY) (aV M wT (sH qp pY)).2;rcases b6 M hβo hαo with hlt|he|vv
  · have Ga:R (aY M β qp) po:=hlam.2.1 _ _ xN hlt;obtain⟨k,xs,hke⟩:= (wR _ Ga).mp ⟨qp,sH qp pY,rfl⟩
    rcases b6 M (bk hmo xs) (bk hmo pY) with Ba|rfl|zY
    · have h1:aY M β k=aY M β qp:= (wU k Ba).trans hke
      exact ch M k (hU M hβ x6 (sH k xs) (sH qp pY) h1 ▸ Ba)
    · exact q6 hke.symm
    · exact fY M hlt (hke ▸ hα.2.2 qp k _ _ pY xs zY (aV M wS pY).2 (aV M wS xs).2)
  · exact q6 he
  · obtain⟨k,t9,hke⟩:= (wR _ xN).mpr ⟨qp,pY,rfl⟩
    rcases b6 M (bk x6 t9) (bk x6 (sH qp pY)) with Ba|rfl|zY
    · have xs:R k m:=hmo.2.1 qp k pY Ba;have h1:aY M α k=aY M α qp:= (wU k Ba).symm.trans hke
      exact ch M k (hU M hα hmo xs pY h1 ▸ Ba)
    · exact q6 hke
    · exact fY M vv (hke ▸ hβ.2.2 qp k _ _ (sH qp pY) t9 zY (aV M wT (sH qp pY)).2 (aV M wT t9).2)
 refine⟨rH,fun KW=>?_⟩
 obtain⟨k,xs,hke⟩:= (wR _ KW).mp ⟨m,(a5 M zW).mpr (aU rfl),rfl⟩
 have h1:aY M β k=aY M β m:= (rH k xs).trans hke
 exact ch M m (hU M hβ x6 (sH k xs) ((a5 M zW).mpr (aU rfl)) h1 ▸ xs)
private theorem jV(M:bi U R){κ:U}(hκ:dr M κ):dn M κ:=by
 have ho:=hκ.1.1.1.1;have h0:R (bg M) κ:=ho.2.1 _ _ hκ.2.1 (bF M);refine⟨ho,h0,fun α hα=>?_⟩
 rcases gY M (bk ho hα) ho hα with h|he
 · exact h
 ·
  have hlt:=hκ.2.2 α hα
  have hsub: ∀ξ,R ξ (bf M α)->R ξ (dk M α):=fun ξ hξ=>(cc M ⟨κ,hα⟩).mpr ⟨⟨κ,he ▸ hξ⟩,
    iB (bk ho hα) ((a5 M ⟨κ,hα⟩).mp hξ)⟩
  obtain⟨i,hi,_⟩:=gN M ho.1 (cQ M ⟨κ,hα⟩) (fun ξ hξ=>hsub ξ (he.symm ▸ hξ));exact aD (hlt.2 ⟨i,hi⟩)
private theorem kM(M:bi U R){κ a:U}(hκ:dr M κ) (ha:aq R a) (h:CardLt R a κ):CardLt R (dk M a) κ:=by
 obtain⟨μ,f,hμ,hf⟩:=je M ha
 have qY:R μ κ:=by
  rcases b6 M hμ.1 hκ.1.1.1.1 with hlt|rfl|vv
  · exact hlt
  · exact aD (h.2 ⟨f,hf.1⟩)
  · obtain⟨i,hi,_⟩:=gN M hκ.1.1.1.1.1 hμ.1.1 (hμ.1.2.1 κ · vv)
    exact aD (h.2 (gy M hκ.1.1.1.1.1 ha hi hf.1))
 let ψ:ah:=an 4 (an 5 (al (ai 4 5 0 6 7 8) (af 6 (fiff (aa 6 5)
   (al (aa 6 1) (an 7 (al (cg 2 6 7 8 9 10 11) (aa 7 4))))))))
 have Ct:=cQ M ha;have wV:=cQ M hμ.1.1;obtain⟨F,Gb,hF⟩:=dx M (b9 M Ct wV) ψ (bp M.1 [M.1,μ,f])
 have p4: ∀S T,R S (dk M a)->R T (dk M μ) →
  (au R F S T↔ ∀ξ,R ξ T↔ (R ξ μ∧R (aY M f ξ) S)):=by
  intro S T hS hT;rw [dg M ⟨_,hS⟩ ⟨_,hT⟩,hF];constructor
  · rintro⟨_,hc⟩;rw [a9]at hc;obtain⟨S',x7⟩:=hc;rw [a9]at x7;obtain⟨T',hT'⟩:=x7;rw [aZ,bv]at hT'
    simp [updateEnv]at hT';obtain⟨rfl,rfl⟩:=bo M (a8 M ⟨_,hS⟩ ⟨_,hT⟩) hT'.1
    intro ξ;have hξ:=hT'.2 ξ;rw [d9,aZ,a9]at hξ;dsimp [EvalFormula]at hξ;simp [updateEnv,bp]at hξ
    refine hξ.trans (aG fun tW=> ⟨fun⟨v,hv⟩=>?_,fun hm=> ⟨aY M f ξ,?_⟩⟩)
    · rw [aZ,a7]at hv;simp [EvalFormula,updateEnv,bp]at hv
      have he:= (aW M hf.1.1 tW).mp hv.1;rw [← he];exact hv.2
    · rw [aZ,a7];simpa [EvalFormula,updateEnv,bp] using⟨(aV M hf.1.1 tW).2,hm⟩
  · intro hiff;refine⟨(bS M Ct wV).mpr ⟨S,T,hS,hT,rfl⟩,?_⟩
    rw [a9];refine⟨S,?_⟩;rw [a9];refine⟨T,?_⟩
    rw [aZ,bv];refine⟨by simpa [updateEnv,bp] using a8 M ⟨_,hS⟩ ⟨_,hT⟩,fun ξ=>?_⟩
    rw [d9,aZ,a9];dsimp [EvalFormula];simp [updateEnv,bp]
    refine(hiff ξ).trans (aG fun tW=>⟨fun hm=> ⟨aY M f ξ,?_⟩,fun⟨v,hv⟩=>?_⟩)
    · rw [aZ,a7];simpa [EvalFormula,updateEnv,bp] using⟨(aV M hf.1.1 tW).2,hm⟩
    · rw [aZ,a7]at hv;simp [EvalFormula,updateEnv,bp]at hv
      have he:= (aW M hf.1.1 tW).mp hv.1;rw [← he];exact hv.2
 have KX:IsInjFunc R F (dk M a) (dk M μ):=by
  have Gc:ay R F (dk M a) (dk M μ):=by
   refine⟨Gb,fun p hp=>?_,fun S hS=>?_⟩
   · obtain⟨u,v,hu,hv,rfl⟩:= (bS M Ct wV).mp ((hF p).mp hp).1;exact⟨u,v,hu,hv,a8 M ⟨_,hu⟩ ⟨_,hv⟩⟩
   · rcases dx M hμ.1.1 (an 3 (al (cg 1 0 3 4 5 6 7) (aa 3 2))) (bp M.1 [M.1,f,S]) with⟨T,KY,hT⟩
     have Gd: ∀ξ,R ξ T↔ (R ξ μ∧R (aY M f ξ) S):=by
      intro ξ;rw [hT,a9];refine aG fun hξ=> ⟨fun⟨v,hv⟩=>?_,fun hm=> ⟨aY M f ξ,?_⟩⟩
      · rw [aZ,a7]at hv;simp [EvalFormula,updateEnv,bp]at hv
        have he:= (aW M hf.1.1 hξ).mp hv.1;rw [← he];exact hv.2
      · rw [aZ,a7];simpa [EvalFormula,updateEnv,bp] using⟨(aV M hf.1.1 hξ).2,hm⟩
     have Cu:R T (dk M μ):= (cc M hμ.1.1).mpr ⟨KY,fun _ hξ=> ((Gd _).mp hξ).1⟩
     refine⟨T,Cu,(p4 S T hS Cu).mpr Gd,fun T' hT'=>?_⟩
     have Gf:R T' (dk M μ):=by
      obtain⟨p,KZ,sZ⟩:=hT';obtain⟨u0,v,se,hv,rfl⟩:= (bS M Ct wV).mp ((hF p).mp sZ).1
      rw [(bo M KZ (a8 M ⟨_,se⟩ ⟨_,hv⟩)).2];exact hv
     exact jK M fun ξ=> ((p4 S T' hS Gf).mp hT' ξ).trans (Gd ξ).symm
  refine⟨Gc,fun qP q9 T vl yG h1 h2=>jK M fun x=>?_⟩
  have Cu:= (aW M Gc vl).mp h1 ▸ (aV M Gc vl).1;have hm1:= (p4 qP T vl Cu).mp h1
  have hm2:= (p4 q9 T yG Cu).mp h2;refine⟨fun DT=>?_,fun IK=>?_⟩
  · obtain⟨ξ,hξ,qA⟩:=hf.2 x (((cc M ha).mp vl).2 x DT);have he:= ((aW M hf.1.1 hξ).mp qA).symm
    exact he ▸ ((hm2 ξ).mp ((hm1 ξ).mpr ⟨hξ,he.symm ▸ DT⟩)).2
  · obtain⟨ξ,hξ,qA⟩:=hf.2 x (((cc M ha).mp yG).2 x IK);have he:= ((aW M hf.1.1 hξ).mp qA).symm
    exact he ▸ ((hm1 ξ).mp ((hm2 ξ).mpr ⟨hξ,he.symm ▸ IK⟩)).2
 exact gW M Ct wV hκ.1.1.1.1.1 ⟨F,KX⟩ (hκ.2.2 μ qY)
private theorem kx(M:bi U R){κ a F:U}(hκ:dr M κ) (ha:aq R a) (hlt:CardLt R a κ)
 (wh: ∀x,R x a → ∃β,R β κ∧au R F x β∧ ∀u6,au R F x u6->u6=β):
 ∃γ,R γ κ∧ ∀x β,R x a->au R F x β->R β γ:=by
 have hl:=jV M hκ;obtain⟨μ,e,hμ,he⟩:=je M ha
 have qY:R μ κ:=by
  rcases b6 M hμ.1 hl.1 with h|rfl|h
  · exact h
  · exact aD (hlt.2 ⟨e,he.1⟩)
  · obtain⟨i,hi,_⟩:=gN M hl.1.1 hμ.1.1 (hμ.1.2.1 κ · h)
    exact aD (hlt.2 (gy M hl.1.1 ha hi he.1))
 let fa:=ja M (il M a κ) F;have qT:=b9 M ha hl.1.1
 have Cv:ay R fa a κ:=by
  refine⟨fJ M F qT,fun p hp=>?_,fun x hx=>?_⟩
  · obtain⟨u,v,hu,hv,rfl⟩:= (bS M ha hl.1.1).mp ((dd M qT).mp hp).1
    exact⟨u,v,hu,hv,a8 M ⟨a,hu⟩ ⟨κ,hv⟩⟩
  · obtain⟨β,hβ,hm,hu⟩:=wh x hx
    refine⟨β,hβ,(dg M ⟨a,hx⟩ ⟨κ,hβ⟩).mpr ((dd M qT).mpr ⟨(bS M ha hl.1.1).mpr ⟨x,β,hx,hβ,rfl⟩,
      (dg M ⟨a,hx⟩ ⟨κ,hβ⟩).mp hm⟩),fun u6 ⟨p,pL,hpf⟩=>hu u6 ⟨p,pL,((dd M qT).mp hpf).2⟩⟩
 obtain⟨g,hgf,Cy⟩:=iE M hμ.1.1 hl.1.1 he.1.1 Cv
 have zg: ¬IsCofinalFunc R g μ κ:=fun hc=>hκ.1.2 μ qY ⟨g,hc⟩
 have ri: ∃γ,R γ κ∧ ∀ξ δ,R ξ μ->au R g ξ δ → ¬ (γ=δ∨R γ δ):=aB fun hn=>zg ⟨hgf,fun γ pJ=>
   aB fun h2=>hn ⟨γ,pJ,fun ξ δ hξ hm x4=>h2 ⟨ξ,δ,hξ,hm,x4⟩⟩⟩
 obtain⟨γ,pJ,Cz⟩:=ri;refine⟨γ,pJ,fun x β hx hm=>?_⟩
 obtain⟨ξ,hξ,K0⟩:=he.2 x hx;have FQ:aY M e ξ=x:= ((aW M he.1.1 hξ).mp K0).symm
 have Gg:aY M fa x=β:=by
  obtain⟨qX,ud,CA,hu⟩:=wh x hx
  have h1:aY M fa x=qX:=by
   obtain⟨p,pL,hpf⟩:= (aV M Cv hx).2;exact hu _ ⟨p,pL,((dd M qT).mp hpf).2⟩
  have _:=ud;have _:=CA;exact h1.trans (hu β hm).symm
 have hgv:aY M g ξ=β:= (Cy ξ hξ).trans (FQ ▸ Gg);have tg:R β κ:=hgv ▸ (aV M hgf hξ).1
 have CC:=Cz ξ β hξ (hgv ▸ (aV M hgf hξ).2);rcases b6 M (bk hl.1 tg) (bk hl.1 pJ) with h|he|h
 · exact h
 · exact aD (CC (aR he.symm))
 · exact aD (CC (aU h))
private theorem l6(M:bi U R){κ α:U}(hκ:dr M κ) (hα:R α κ):CardLt R (cG M α) κ:=by
 have hl:=jV M hκ
 let sD (f d c k:Nat):ah:=al (iI f d c k)
  (af k (af (k+1) (af (k+2) (ae (aa k d) (ae (aa (k+1) d)
    (ae (cg f k (k+2) (k+3) (k+4) (k+5) (k+6)) (ae (cg f (k+1) (k+2) (k+3) (k+4) (k+5) (k+6))
      (ad k (k+1)))))))))
 obtain⟨vs,hvs⟩:=fT M hl.1;obtain⟨_,_,rz⟩:=hvs.2.1
 let ψ:ah:=an 3 (al (cg 2 0 3 4 5 6 7) (an 4 (sD 4 1 3 5)))
 obtain⟨E8,_,zz⟩:=dx M hl.1.1 ψ (bp M.1 [M.1,κ,vs])
 have qN: ∀β,R β E8↔ (R β κ∧ ¬CardLt R (cG M β) κ):=by
  intro β;rw [zz,a9];refine aG fun hβ=>?_
  rw [kj M (cs M (bk hl.1 hβ)) hl.1.1];constructor
  · rintro⟨v,hv⟩;rw [aZ,a7,a9]at hv;obtain⟨hm,g,hg⟩:=hv;simp [updateEnv,bp]at hm
    have wu:v=cG M β:= ((aW M rz hβ).mp hm).trans (dW M hvs hβ);subst wu;rw [aZ,dj]at hg
    refine⟨g,by simpa [updateEnv,bp] using hg.1,fun px pw y pB pE h1 h2=>?_⟩
    have h:=hg.2 px pw y;dsimp [EvalFormula]at h;rw [a7,a7]at h
    simpa [updateEnv,bp] using h pB pE h1 h2
  · rintro⟨g,hgf,rO⟩;refine⟨cG M β,?_⟩
    rw [aZ,a7,a9];refine⟨by simpa [updateEnv,bp] using(dW M hvs hβ) ▸ (aV M rz hβ).2,g,?_⟩
    rw [aZ,dj];refine⟨by simpa [updateEnv,bp] using hgf,fun px pw y=>?_⟩
    dsimp [EvalFormula];rw [a7,a7];simp [updateEnv,bp];exact rO px pw y
 apply aB;intro hn;obtain⟨μ,hμ,qe⟩:=nH M ⟨α,(qN α).mpr ⟨hα,hn⟩⟩;obtain⟨qY,z3⟩:= (qN μ).mp hμ
 have hμo:=bk hl.1 qY
 have ih: ∀δ,R δ μ->CardLt R (cG M δ) κ:=fun δ py=>
  aB fun h=>qe δ py ((qN δ).mpr ⟨hl.1.2.1 μ δ qY py,h⟩)
 by_cases h0:μ=bg M
 · apply z3;rw [h0,oI M];exact ir M hκ.1.1.1 hl.2.1
 · by_cases hs: ∃δ,R δ μ∧μ=bf M δ
   · obtain⟨δ,py,rfl⟩:=hs;exact z3 (gV M (bk hμo py) ▸ kM M hκ (cs M (bk hμo py)) (ih δ py))
   ·
    have Gh:=gM M hμo h0 (fun δ py he=>hs ⟨δ,py,he⟩)
    let rv (f d c k:Nat):ah:=al (iI f d c k)
     (al (af k (af (k+1) (af (k+2) (ae (aa k d) (ae (aa (k+1) d)
        (ae (cg f k (k+2) (k+3) (k+4) (k+5) (k+6)) (ae (cg f (k+1) (k+2) (k+3) (k+4) (k+5) (k+6))
          (ad k (k+1)))))))))
      (af k (ae (aa k c) (an (k+1) (al (aa (k+1) d) (cg f (k+1) k (k+3) (k+4) (k+5) (k+6)))))))
    let BB:ah:=an 4 (an 5 (al (ai 4 5 0 6 7 8) (al (aa 4 1) (al (aa 5 2)
      (an 6 (al (cg 3 4 6 7 8 9 10) (al (an 7 (rv 7 5 6 8)) (af 7 (ae (aa 7 5)
         (fnot (an 8 (rv 8 7 6 9))))))))))))
    rcases dx M (b9 M hμo.1 hl.1.1) BB (bp M.1 [M.1,μ,κ,vs]) with⟨FC,_,IL⟩
    have z4: ∀δ ν,R δ μ->(au R FC δ ν↔ (R ν κ∧IsCardinal R ν∧ ∃f,IsBijFunc R f ν (cG M δ))):=by
     intro δ ν py;have qD:=hl.1.2.1 μ δ qY py;constructor
     · rintro⟨p,hdp,sZ⟩;obtain⟨_,hc⟩:= (IL p).mp sZ;rw [a9]at hc;obtain⟨DL,wt⟩:=hc
       rw [a9]at wt;obtain⟨CD,x8⟩:=wt;rw [aZ,bv,aZ,aZ,a9]at x8;obtain⟨hp',_,qQ,v,hv⟩:=x8
       simp [EvalFormula,updateEnv,bp]at hp' qQ;obtain⟨rfl,rfl⟩:=bo M hdp hp';rw [aZ,a7,aZ,a9]at hv
       obtain⟨hm,⟨f,hf⟩,hminν⟩:=hv;simp [updateEnv,bp]at hm
       have wu:= ((aW M rz qD).mp hm).trans (dW M hvs qD);subst wu
       have tX: ∀ {g d c k:Nat} (yH:Nat->U),g<k->d<k->c<k →
        (EvalFormula R (rv g d c k) yH↔IsBijFunc R (yH g) (yH d) (yH c)):=by
        intro g d c k yH _ _ _;rw [aZ,dj,aZ]
        have K1: ∀ {P Q S:Prop},(P∧Q∧S)↔ ((P∧Q)∧S):=
         fun{_ _ _}=> ⟨fun⟨p,q,s⟩=> ⟨⟨p,q⟩,s⟩,fun⟨⟨p,q⟩,s⟩=> ⟨p,q,s⟩⟩
        refine Iff.trans (aG fun _=>and_congr ?_ ?_) K1
        · dsimp [EvalFormula];constructor
          · intro h pH pD y pN pO h1 h2;have h':=h pH pD y;rw [a7,a7]at h'
            simpa [updateEnv,cb d (k+2),cb d (k+1),cb d k,cb g (k+2),cb g (k+1),cb g k]
             using h' (by simpa [updateEnv,cb d (k+2),cb d (k+1),cb d k] using pN)
              (by simpa [updateEnv,cb d (k+2),cb d (k+1),cb d k] using pO)
              (by simpa [updateEnv,cb g (k+2),cb g (k+1),cb g k] using h1)
              (by simpa [updateEnv,cb g (k+2),cb g (k+1),cb g k] using h2)
          · intro h pH pD y;rw [a7,a7]
            simp [updateEnv,cb d (k+2),cb d (k+1),cb d k,cb g (k+2),cb g (k+1),cb g k]
            exact h pH pD y
        · dsimp [EvalFormula];constructor
          · intro h y hy;have h':=h y;rw [a9]at h'
            obtain⟨u,hu⟩:=h' (by simpa [updateEnv,cb c k] using hy);rw [aZ,a7]at hu
            have K2:d≠k+1:=by omega
            have K3:d≠k:=by omega
            have vV:g≠k+1:=by omega
            have sW:g≠k:=by omega
            exact⟨u,by simpa [EvalFormula,updateEnv,K2,K3] using hu.1,
             by simpa [updateEnv,vV,sW] using hu.2⟩
          · intro h y;rw [a9];intro hy;obtain⟨u,hu,xW⟩:=h y (by simpa [updateEnv,cb c k] using hy)
            refine⟨u,?_⟩
            rw [aZ,a7]
            simpa [EvalFormula,updateEnv,cb d (k+1),cb d k,cb g (k+1),cb g k] using⟨hu,xW⟩
       have hfb:= (tX _ (by omega) (by omega) (by omega)).mp hf;simp [updateEnv]at hfb
       refine⟨qQ,⟨bk hl.1 qQ,fun η hη ⟨g,hgb⟩=>?_⟩,f,hfb⟩
       have h1:=hminν η (by simpa [EvalFormula,updateEnv,bp] using hη)
       dsimp [fnot,EvalFormula]at h1;rw [a9]at h1
       rcases iE M ⟨ν,hη⟩ (cs M (bk hμo py)) hgb.1.1 hfb.1.1 with⟨q,A9,Gi⟩
       have K4:IsBijFunc R q η (cG M δ):= ⟨⟨A9,fun pH pD z pN pO m1 m2=>by
        have e1:= ((aW M A9 pN).mp m1).trans (Gi pH pN)
        have e2:= ((aW M A9 pO).mp m2).trans (Gi pD pO)
        have w1:= (aV M hgb.1.1 pN);have w2:= (aV M hgb.1.1 pO)
        have we:=hfb.1.2 _ _ z w1.1 w2.1
         (e1.symm ▸ (aV M hfb.1.1 w1.1).2)
         (e2.symm ▸ (aV M hfb.1.1 w2.1).2)
        exact hgb.1.2 pH pD _ pN pO w1.2 (we ▸ w2.2)⟩,fun z hz=>by
        obtain⟨w,hw,Cn⟩:=hfb.2 z hz;obtain⟨u,hu,xW⟩:=hgb.2 w hw
        have K5:z=aY M q u:=by
         rw [Gi u hu, ← (aW M hgb.1.1 hu).mp xW];exact(aW M hfb.1.1 hw).mp Cn
        exact⟨u,hu,(aW M A9 hu).mpr K5⟩⟩
       exact h1 ⟨q,(tX _ (by omega) (by omega) (by omega)).mpr (by simpa [updateEnv] using K4)⟩
     · rintro⟨qQ,hνc,f,hfb⟩
       refine⟨dc M δ ν,a8 M ⟨μ,py⟩ ⟨κ,qQ⟩,(IL _).mpr ⟨(bS M hμo.1 hl.1.1).mpr ⟨δ,ν,py,qQ,rfl⟩,?_⟩⟩
       rw [a9];refine⟨δ,?_⟩;rw [a9];refine⟨ν,?_⟩
       rw [aZ,bv,aZ,aZ,a9]
       refine⟨by simpa [updateEnv,bp] using a8 M ⟨μ,py⟩ ⟨κ,qQ⟩,
        by simpa [EvalFormula,updateEnv,bp] using py,
        by simpa [EvalFormula,updateEnv,bp] using qQ,cG M δ,?_⟩
       rw [aZ,a7,aZ,a9]
       refine⟨by simpa [updateEnv,bp] using(dW M hvs qD) ▸ (aV M rz qD).2,⟨f,?_⟩,fun η hη=>?_⟩
       · rw [aZ,dj,aZ];refine⟨by simpa [updateEnv,bp] using hfb.1.1,fun pH pD y=>?_,fun y=>?_⟩
         · dsimp [EvalFormula];rw [a7,a7];simp [updateEnv];exact hfb.1.2 pH pD y
         · dsimp [EvalFormula];rw [a9];simp [updateEnv];intro hy
           obtain⟨u,hu,xW⟩:=hfb.2 y hy;refine⟨u,?_⟩
           rw [aZ,a7];simpa [EvalFormula,updateEnv,bp] using⟨hu,xW⟩
       · have sJ:R η ν:=by simpa [EvalFormula,updateEnv,bp] using hη
         dsimp [fnot,EvalFormula];rw [a9];rintro⟨g,hg⟩;rw [aZ,dj,aZ]at hg;simp [updateEnv]at hg
         have hgb:IsBijFunc R g η (cG M δ):=by
          refine⟨⟨hg.1,fun pH pD y pN pO h1 h2=>?_⟩,fun y hy=>?_⟩
          · have h:=hg.2.1 pH pD y;dsimp [EvalFormula]at h;rw [a7,a7]at h
            simpa [updateEnv,bp] using h pN pO h1 h2
          · have h:=hg.2.2 y;dsimp [EvalFormula]at h;rw [a9]at h
            obtain⟨u,hu⟩:=h (by simpa [updateEnv,bp] using hy);rw [aZ,a7]at hu
            exact⟨u,by simpa [EvalFormula,updateEnv,bp] using hu.1,
             by simpa [updateEnv,bp] using hu.2⟩
         rcases io M (cs M (bk hμo py)) hνc.1.1 (az (io M hνc.1.1 (cs M (bk hμo py)) hfb)).1
          with⟨_,_,_,_⟩
         obtain⟨fi,hfi,_,_⟩:=io M hνc.1.1 (cs M (bk hμo py)) hfb
         obtain⟨q,hq⟩:=gy M ⟨ν,sJ⟩ hνc.1.1 hgb.1 hfi.1
         obtain⟨j,hj,_⟩:=gN M ⟨ν,sJ⟩ hνc.1.1 (hνc.1.2.1 η · sJ)
         obtain⟨c,DU,wW⟩:=iE M ⟨ν,sJ⟩ hνc.1.1 hgb.1.1 hfi.1.1
         have _:=q;have _:=hq;have _:=j;have _:=hj
         refine hνc.2 η sJ ⟨c,⟨DU,fun pH pD z pN pO h1 h2=>?_⟩,fun z hz=>?_⟩
         · have he:aY M fi (aY M g pH)=aY M fi (aY M g pD):=by
            rw [← wW pH pN, ← wW pD pO, ← (aW M DU pN).mp h1, ← (aW M DU pO).mp h2]
           have x3:=hfi.1.2 _ _ _ (aV M hgb.1.1 pN).1
            (aV M hgb.1.1 pO).1
            (aV M hfi.1.1 (aV M hgb.1.1 pN).1).2
            (he ▸ (aV M hfi.1.1 (aV M hgb.1.1 pO).1).2)
           exact hgb.1.2 _ _ _ pN pO (aV M hgb.1.1 pN).2 (x3 ▸ (aV M hgb.1.1 pO).2)
         · obtain⟨w,hw,Cn⟩:=hfi.2 z hz;obtain⟨u,hu,xW⟩:=hgb.2 w hw;refine⟨u,hu,(aW M DU hu).mpr ?_⟩
           rw [wW u hu, ← (aW M hgb.1.1 hu).mp xW, ← (aW M hfi.1.1 hw).mp Cn]
    have yI: ∀δ,R δ μ → ∃ν,R ν κ∧au R FC δ ν∧ ∀CD,au R FC δ CD->CD=ν:=by
     intro δ py;have tZ:=cs M (bk hμo py);obtain⟨ν,f,hν,hf⟩:=je M tZ
     have qQ:R ν κ:=by
      rcases b6 M hν.1 hl.1 with h|rfl|h
      · exact h
      · exact aD ((ih δ py).2 ⟨f,hf.1⟩)
      · obtain⟨i,hi,_⟩:=gN M hl.1.1 hν.1.1 (hν.1.2.1 κ · h)
        exact aD ((ih δ py).2 (gy M hl.1.1 tZ hi hf.1))
     refine⟨ν,qQ,(z4 δ ν py).mpr ⟨qQ,hν,f,hf⟩,fun CD x8=>?_⟩
     obtain⟨_,hν'c,f',hf'⟩:= (z4 δ CD py).mp x8;rcases b6 M hν'c.1 hν.1 with h|h|h
     · obtain⟨fi,hfi,_,_⟩:=io M hν.1.1 tZ hf
       exact aD ((ir M hν h).2 (gy M hν.1.1 hν'c.1.1 hf.1 (az (io M hν'c.1.1 tZ hf')).1.1))
     · exact h
     · exact aD ((ir M hν'c h).2 (gy M hν'c.1.1 hν.1.1 hf'.1 (az (io M hν.1.1 tZ hf)).1.1))
    obtain⟨γ,pJ,Cz⟩:=kx M hκ hμo.1 (ir M hκ.1.1.1 qY) yI;let yJ:=dL M μ γ
    have Gj:R yJ κ:=by
     by_cases h:R μ γ
     · dsimp [yJ,dL];rwa [bG h]
     · dsimp [yJ,dL];rwa [bQ h]
    obtain⟨htauo,Gk,Gl⟩:=eE M hμo (bk hl.1 pJ)
    have CE: ∀p,R p (il M μ γ)->R p (dk M (dk M yJ)):=by
     intro p hp;obtain⟨δ,ξ,py,hξ,rfl⟩:= (bS M hμo.1 ⟨κ,pJ⟩).mp hp;have h1:=iB htauo Gk δ py
     have h2:=iB htauo Gl ξ hξ;have h3:=jd M htauo.1 htauo.1 h1 h2
     have hu:ga M yJ yJ=yJ:=jK M fun z=> (cC M htauo.1 htauo.1).trans
      ⟨fun h=>h.elim id id,fun h=>aR h⟩
     rwa [hu]at h3
    have hP_lt:CardLt R (il M μ γ) κ:=by
     rcases gN M (b9 M hμo.1 ⟨κ,pJ⟩) (cQ M (cQ M htauo.1)) CE with⟨i,hi,_⟩
     exact gW M (b9 M hμo.1 ⟨κ,pJ⟩) (cQ M (cQ M htauo.1)) hl.1.1 ⟨i,hi⟩
      (kM M hκ (cQ M htauo.1) (hκ.2.2 yJ Gj))
    let x9 (δ g:Nat):ah:=an 6 (an 7 (al (aa 6 2) (al (cg 3 4 7 8 9 10 11) (rv g 6 7 8))))
    have _:=x9
    have z5: ∀δ,R δ μ → ∃S,aq R S∧(∀g,R g S↔IsInjFunc R g (cG M δ) γ)∧ ∃g,R g S:=by
     intro δ py;have DV:=cs M (bk hμo py)
     rcases dx M (cU M DV ⟨κ,pJ⟩) (sD 0 1 2 3) (bp M.1 [M.1,cG M δ,γ]) with⟨S,xt,hS⟩
     have hm: ∀g,R g S↔IsInjFunc R g (cG M δ) γ:=by
      intro g;rw [hS,bl M DV ⟨κ,pJ⟩,aZ,dj];simp [updateEnv,bp]
      refine aG fun _=> ⟨fun h pH pD y pN pO h1 h2=>?_,fun h pH pD y=>?_⟩
      · have h':=h pH pD y;dsimp [EvalFormula]at h';rw [a7,a7]at h'
        simpa [updateEnv,bp] using h' pN pO h1 h2
      · dsimp [EvalFormula];rw [a7,a7];simp [updateEnv];exact h pH pD y
     obtain⟨ν,_,Z9,_⟩:=yI δ py;have CF:=Cz δ ν py Z9;obtain⟨_,hνc,f,hf⟩:= (z4 δ ν py).mp Z9
     obtain⟨fi,hfi,_,_⟩:=io M hνc.1.1 DV hf
     obtain⟨j,hj,_⟩:=gN M hνc.1.1 ⟨κ,pJ⟩ ((bk hl.1 pJ).2.1 ν · CF)
     obtain⟨g,hg⟩:=gy M DV ⟨κ,pJ⟩ hfi.1 hj;exact⟨S,xt,hm,g,(hm g).mpr hg⟩
    let K6:ah:=an 5 (an 6 (al (ai 5 6 0 7 8 9) (an 7 (an 8 (al (aa 7 1) (al (aa 8 2)
      (al (ai 7 8 6 9 10 11) (an 9 (al (cg 3 7 9 10 11 12 13) (al (aa 5 9) (al (af 10 (ae (aa 10 7)
           (af 11 (ae (cg 3 10 11 12 13 14 15) (fnot (aa 5 11))))))
          (an 10 (al (aj 10 11) (al (af 11 (fiff (aa 11 10) (sD 11 9 2 12))) (an 11 (al (aa 11 10)
             (al (an 12 (al (ai 10 11 12 13 14 15) (aa 12 4)))
              (cg 11 5 8 12 13 14 15))))))))))))))))))
    have CG:=cs M hμo;have wX:=b9 M hμo.1 ⟨κ,pJ⟩
    rcases dx M (b9 M CG wX) K6 (bp M.1 [M.1,μ,γ,vs,i4 M]) with⟨J,K7,hJ⟩
    let z6 (x δ ξ:U):Prop:=R δ μ∧R ξ γ∧R x (cG M δ)∧(∀η,R η δ → ¬R x (cG M η))∧
     ∃S g,aq R S∧ (∀q,R q S↔IsInjFunc R q (cG M δ) γ)∧R g S∧R (dc M S g) (i4 M)∧au R g x ξ
    have yb: ∀x p,R x (cG M μ)->R p (il M μ γ) →
     (au R J x p↔ ∃δ ξ,p=dc M δ ξ∧z6 x δ ξ):=by
     intro x p hx hp;rw [dg M ⟨_,hx⟩ ⟨_,hp⟩,hJ];constructor
     · rintro⟨_,hc⟩;rw [a9]at hc;obtain⟨x',hx'⟩:=hc;rw [a9]at hx';obtain⟨p',hp'⟩:=hx'
       rw [aZ,bv,a9]at hp';obtain⟨yx,δ,py⟩:=hp';simp [updateEnv]at yx
       obtain⟨rfl,rfl⟩:=bo M (a8 M ⟨_,hx⟩ ⟨_,hp⟩) yx;rw [a9]at py;obtain⟨ξ,hξ⟩:=py
       rw [aZ,aZ,aZ,bv,a9]at hξ;obtain⟨qk,rJ,IP,v,hv⟩:=hξ
       simp [EvalFormula,updateEnv,bp]at qk rJ IP;have qD:=hl.1.2.1 μ δ qY qk
       rw [aZ,a7,aZ,aZ,a9]at hv;obtain⟨Bb,DW,r6,S,hS⟩:=hv;simp [EvalFormula,updateEnv,bp]at Bb DW
       have wu:= ((aW M rz qD).mp Bb).trans (dW M hvs qD);subst wu;rw [aZ,ct,aZ,a9]at hS
       obtain⟨xt,z7,g,hg⟩:=hS;rw [aZ,aZ,a9,a7]at hg;obtain⟨CH,⟨sg,hsg⟩,z8⟩:=hg;rw [aZ,bv]at hsg
       simp [EvalFormula,updateEnv,bp]at xt CH z8 hsg;rw [bB M hsg.1]at hsg
       refine⟨δ,ξ,bB M IP,qk,rJ,DW,fun η hη K8=>?_,S,g,xt,fun q=>?_,CH,hsg.2,z8⟩
       · have rK:=hl.1.2.1 δ η qD hη
         have h1:=r6 η (by simpa [EvalFormula,updateEnv,bp] using hη) (cG M η)
         dsimp [fnot,EvalFormula]at h1;rw [a7]at h1;simp [updateEnv,bp]at h1
         exact h1 (dW M hvs rK ▸ (aV M rz rK).2) K8
       · have hq:=z7 q;rw [d9,aZ,dj]at hq;simp [EvalFormula,updateEnv,bp]at hq
         refine hq.trans (aG fun _=>⟨fun h pH pD y pN pO h1 h2=>?_,fun h pH pD y=>?_⟩)
         · have h':=h pH pD y;rw [a7,a7]at h';simpa [updateEnv,bp] using h' pN pO h1 h2
         ·
          rw [a7,a7];simp [updateEnv];exact h pH pD y
     · rintro⟨δ,ξ,rfl,qk,rJ,DW,r6,S,g,xt,z7,CH,hsg,z8⟩;have qD:=hl.1.2.1 μ δ qY qk
       refine⟨(bS M CG wX).mpr ⟨x,_,hx,hp,rfl⟩,?_⟩
       rw [a9];refine⟨x,?_⟩;rw [a9];refine⟨dc M δ ξ,?_⟩
       rw [aZ,bv,a9];refine⟨by simpa [updateEnv,bp] using a8 M ⟨_,hx⟩ ⟨_,hp⟩,δ,?_⟩
       rw [a9];refine⟨ξ,?_⟩
       rw [aZ,aZ,aZ,bv,a9]
       refine⟨by simpa [EvalFormula,updateEnv,bp] using qk,
        by simpa [EvalFormula,updateEnv,bp] using rJ,
        by simpa [updateEnv,bp] using a8 M ⟨μ,qk⟩ ⟨γ,rJ⟩,cG M δ,?_⟩
       rw [aZ,a7,aZ,aZ,a9]
       refine⟨by simpa [updateEnv,bp] using dW M hvs qD ▸ (aV M rz qD).2,
        by simpa [EvalFormula,updateEnv,bp] using DW,fun η hη v=>?_,S,?_⟩
       · have sJ:R η δ:=by simpa [EvalFormula,updateEnv,bp] using hη
         have rK:=hl.1.2.1 δ η qD sJ;dsimp [fnot,EvalFormula];rw [a7];simp [updateEnv,bp];intro Bb
         rw [((aW M rz rK).mp Bb).trans (dW M hvs rK)];exact r6 η sJ
       · rw [aZ,ct,aZ,a9];refine⟨by simpa [updateEnv,bp] using xt,fun q=>?_,g,?_⟩
         · rw [d9,aZ,dj];simp [EvalFormula,updateEnv,bp]
           refine(z7 q).trans (aG fun _=>⟨fun h pH pD y=>?_,fun h pH pD y pN pO h1 h2=>?_⟩)
           ·
            rw [a7,a7];simp [updateEnv];exact h pH pD y
           · have h':=h pH pD y;rw [a7,a7]at h';simpa [updateEnv,bp] using h' pN pO h1 h2
         · rw [aZ,aZ,a9,a7]
           refine⟨by simpa [EvalFormula,updateEnv,bp] using CH,⟨dc M S g,?_⟩,
            by simpa [updateEnv,bp] using z8⟩
           rw [aZ,bv];simpa [EvalFormula,updateEnv,bp] using⟨a8 M xt ⟨S,CH⟩,hsg⟩
    have K9:IsInjFunc R J (cG M μ) (il M μ γ):=by
     have Gm:ay R J (cG M μ) (il M μ γ):=by
      refine⟨K7,fun p hp=>?_,fun x hx=>?_⟩
      · obtain⟨u,v,hu,hv,rfl⟩:= (bS M CG wX).mp ((hJ p).mp hp).1
        exact⟨u,v,hu,hv,a8 M ⟨_,hu⟩ ⟨_,hv⟩⟩
      · obtain⟨IQ,DX,wY⟩:=dZ M ⟨_,hx⟩;obtain⟨wZ,sK,DT⟩:= (dR M Gh).mp hx
        have z9:R (eY M x) μ:=by
         rcases b6 M IQ (bk hμo sK) with h|rfl|h
         · exact hμo.2.1 wZ _ sK h
         · exact sK
         · exact aD (wY wZ h DT)
        obtain⟨S,xt,z7,Gn,CI⟩:=z5 _ z9;obtain⟨vf,tC⟩:=jy M xt ⟨Gn,CI⟩;have hgi:= (z7 _).mp vf
        obtain⟨rJ,z8⟩:=aV M hgi.1 DX;let p:=dc M (eY M x) (aY M (lg M S) x)
        have hp:R p (il M μ γ):= (bS M hμo.1 ⟨κ,pJ⟩).mpr ⟨_,_,z9,rJ,rfl⟩
        refine⟨p,hp,(yb x p hx hp).mpr ⟨_,_,rfl,z9,rJ,DX,wY,
         S,lg M S,xt,z7,vf,(tC _ ⟨S,vf⟩).mpr rfl,z8⟩,fun p' hp'=>?_⟩
        have Gp:R p' (il M μ γ):=by
         obtain⟨q,La,Lb⟩:=hp';obtain⟨u0,v,se,hv,rfl⟩:= (bS M CG wX).mp ((hJ q).mp Lb).1
         rw [(bo M La (a8 M ⟨_,se⟩ ⟨_,hv⟩)).2];exact hv
        obtain⟨DL,KI,rfl,Aa,_,Gq,hl',S',g',_,Gr,_,Gs,Gu⟩:= (yb x p' hx Gp).mp hp'
        have Lc:DL=eY M x:=by
         rcases b6 M (bk hμo Aa) IQ with h|h|h
         · exact aD (wY DL h Gq)
         · exact h
         · exact aD (hl' _ h DX)
        subst Lc;have hSe:S=S':=jK M fun q=> (z7 q).trans (Gr q).symm
        have Gv:R g' S:=hSe.symm ▸ (by assumption);have x3:g'=lg M S:= (tC g' ⟨S,Gv⟩).mp (hSe ▸ Gs)
        subst x3;exact congrArg (dc M (eY M x)) (d7 hgi.1 DX Gu z8)
     refine⟨Gm,fun px pw p pB pE h1 h2=>?_⟩
     have IR:= (aW M Gm pB).mp h1 ▸ (aV M Gm pB).1
     obtain⟨wZ,CJ,rfl,sK,Ab,Ad,_,qP,pX,Ae,w3,uM,Af,Ah⟩:= (yb px p pB IR).mp h1
     obtain⟨IU,IV,yx,Ai,Aj,Ak,_,q9,p7,_,Al,Am,Ao,Ap⟩:= (yb pw _ pE IR).mp h2
     obtain⟨rfl,rfl⟩:=fZ M ⟨μ,sK⟩ ⟨γ,Ab⟩ ⟨μ,Ai⟩ ⟨γ,Aj⟩ yx
     have hSe:qP=q9:=jK M fun q=> (w3 q).trans (Al q).symm;have tC:= (jy M Ae ⟨pX,uM⟩).2
     have x3:pX=p7:= ((tC pX ⟨qP,uM⟩).mp Af).trans
      ((tC p7 ⟨qP,hSe.symm ▸ Am⟩).mp (hSe ▸ Ao)).symm
     subst x3;exact((w3 pX).mp uM).2 px pw CJ Ad Ak Ah Ap
    exact z3 (gW M CG wX hl.1.1 ⟨J,K9⟩ hP_lt)
private theorem m9(M:bi U R){κ F a:U}(hκ:dr M κ) (ha:R a (cG M κ))
 (xq: ∀x pF pG,R x a->au R F x pF->au R F x pG->pF=pG): ∃b,R b (cG M κ)∧
  ∀y,R y b↔ (R y (cG M κ)∧ ∃x,R x a∧au R F x y):=by
 have hl:=jV M hκ;obtain⟨α,hα,tB⟩:= (dR M hl).mp ha;have hαo:=bk hl.1 hα
 have ha_lt:CardLt R a κ:=by
  obtain⟨i,hi,_⟩:=gN M ⟨_,ha⟩ (cs M hαo) (cz M hαo a · tB)
  exact gW M ⟨_,ha⟩ (cs M hαo) hl.1.1 ⟨i,hi⟩ (l6 M hκ hα)
 obtain⟨Gw,w4,yK⟩:=g4 M ⟨_,ha⟩ xq;let b:=ja M Gw (cG M κ);have qW:aq R b:=fJ M (cG M κ) w4
 have DY: ∀y,R y b↔ (R y (cG M κ)∧ ∃x,R x a∧au R F x y):=fun y=>
  (dd M w4).trans ⟨fun⟨h1,h2⟩=> ⟨h2,((yK y).mp h1).2⟩,fun⟨h2,h1⟩=> ⟨(yK y).mpr ⟨⟨_,h2⟩,h1⟩,h2⟩⟩
 have hb_lt:CardLt R b κ:=by
  let g:=ja M (il M a b) F;have qT:=b9 M ⟨_,ha⟩ qW
  have tU: ∀y,R y b → ∃x,R x a∧au R F x y:=fun y hy=> ((DY y).mp hy).2;have vT:aq R g:=fJ M F qT
  have CK:= (cv M vT).1
  have hgf:ay R g (fU M g) b:=by
   refine⟨vT,fun p hp=>?_,fun x hx=>?_⟩
   · obtain⟨u,v,hu,hv,rfl⟩:= (bS M ⟨_,ha⟩ qW).mp ((dd M qT).mp hp).1
     exact⟨u,v,((cv M vT).2 u).mpr ⟨v,dc M u v,a8 M ⟨a,hu⟩ ⟨b,hv⟩,hp⟩,hv,a8 M ⟨a,hu⟩ ⟨b,hv⟩⟩
   · obtain⟨y,p,pL,rp⟩:= ((cv M vT).2 x).mp hx
     obtain⟨u,v,hu,hv,rfl⟩:= (bS M ⟨_,ha⟩ qW).mp ((dd M qT).mp rp).1
     obtain⟨rfl,rfl⟩:=bo M pL (a8 M ⟨a,hu⟩ ⟨b,hv⟩)
     refine⟨y,hv,⟨_,pL,rp⟩,fun y' ⟨p',uc,hpg'⟩=>xq x y' y hu ⟨p',uc,((dd M qT).mp hpg').2⟩
       ⟨_,pL,((dd M qT).mp rp).2⟩⟩
  have yc: ∀y,R y b → ∃x,R x (fU M g)∧au R g x y:=by
   intro y hy;obtain⟨x,hx,hm⟩:=tU y hy
   have q7:R (dc M x y) g:= (dd M qT).mpr
    ⟨(bS M ⟨_,ha⟩ qW).mpr ⟨x,y,hx,hy,rfl⟩,(dg M ⟨a,hx⟩ ⟨b,hy⟩).mp hm⟩
   exact⟨x,((cv M vT).2 x).mpr ⟨y,(dg M ⟨a,hx⟩ ⟨b,hy⟩).mpr q7⟩,(dg M ⟨a,hx⟩ ⟨b,hy⟩).mpr q7⟩
  obtain⟨j,hj⟩:=n7 M CK qW hgf yc
  rcases gN M CK ⟨_,ha⟩ (fun x hx=>by
   obtain⟨_,p,pL,rp⟩:= ((cv M vT).2 x).mp hx
   obtain⟨u,v,hu,hv,rfl⟩:= (bS M ⟨_,ha⟩ qW).mp ((dd M qT).mp rp).1
   exact(bo M pL (a8 M ⟨a,hu⟩ ⟨b,hv⟩)).1 ▸ hu) with⟨i,hi,_⟩
  exact gW M qW ⟨_,ha⟩ hl.1.1 (gy M qW ⟨_,ha⟩ hj hi) ha_lt
 obtain⟨vs,hvs⟩:=fT M hl.1;obtain⟨_,_,rz⟩:=hvs.2.1
 let Fe:ah:=an 3 (an 4 (al (ai 3 4 0 5 6 7) (al (aa 4 1)
   (al (an 5 (al (cg 2 4 5 6 7 8 9) (aa 3 5))) (af 5 (ae (aa 5 4)
     (af 6 (ae (cg 2 5 6 7 8 9 10) (fnot (aa 3 6))))))))))
 obtain⟨FR,_,BP⟩:=dx M (b9 M qW hl.1.1) Fe (bp M.1 [M.1,κ,vs])
 have Aq: ∀y β,R y b->(au R FR y β↔β=eY M y):=by
  intro y β hy;obtain⟨DZ,Gx,t3⟩:=dZ M ⟨b,hy⟩
  have sL:R (eY M y) κ:=by
   obtain⟨δ,py,Ar⟩:= (dR M hl).mp ((DY y).mp hy).1;rcases b6 M DZ (bk hl.1 py) with h|rfl|h
   · exact hl.1.2.1 δ _ py h
   · exact py
   · exact aD (t3 δ h Ar)
  constructor
  · rintro⟨p,xV,sZ⟩;obtain⟨_,hc⟩:= (BP p).mp sZ;rw [a9]at hc;obtain⟨y',hy'⟩:=hc
    rw [a9]at hy';obtain⟨u6,wA⟩:=hy';rw [aZ,bv,aZ,aZ,a9]at wA;obtain⟨hp',tg,⟨v,hv⟩,hlt⟩:=wA
    simp [EvalFormula,updateEnv,bp]at hp' tg;obtain⟨rfl,rfl⟩:=bo M xV hp';rw [aZ,a7]at hv
    simp [EvalFormula,updateEnv,bp]at hv;rw [((aW M rz tg).mp hv.1).trans (dW M hvs tg)]at hv
    rcases b6 M (bk hl.1 tg) DZ with h|h|h
    · exact aD (t3 β h hv.2)
    · exact h
    · have h1:=hlt (eY M y) (by simpa [EvalFormula,updateEnv,bp] using h)
       (cG M (eY M y))
      dsimp [fnot,EvalFormula]at h1;rw [a7]at h1;simp [updateEnv,bp]at h1
      exact aD (h1 (dW M hvs sL ▸ (aV M rz sL).2) Gx)
  · rintro rfl
    refine⟨dc M y _,a8 M ⟨b,hy⟩ ⟨κ,sL⟩,(BP _).mpr ⟨(bS M qW hl.1.1).mpr ⟨y,_,hy,sL,rfl⟩,?_⟩⟩
    rw [a9];refine⟨y,?_⟩;rw [a9];refine⟨eY M y,?_⟩
    rw [aZ,bv,aZ,aZ,a9]
    refine⟨by simpa [updateEnv,bp] using a8 M ⟨b,hy⟩ ⟨κ,sL⟩,
     by simpa [EvalFormula,updateEnv,bp] using sL,⟨cG M (eY M y),?_⟩,fun η hη v=>?_⟩
    · rw [aZ,a7];simpa [EvalFormula,updateEnv,bp] using⟨dW M hvs sL ▸ (aV M rz sL).2,Gx⟩
    · have sJ:R η (eY M y):=by simpa [EvalFormula,updateEnv,bp] using hη
      have rK:=hl.1.2.1 _ _ sL sJ;dsimp [fnot,EvalFormula];rw [a7];simp [updateEnv,bp];intro Bb
      rw [((aW M rz rK).mp Bb).trans (dW M hvs rK)];exact t3 η sJ
 rcases kx M hκ qW hb_lt (fun y hy=>by
  obtain⟨DZ,Gx,t3⟩:=dZ M ⟨b,hy⟩
  have sL:R (eY M y) κ:=by
   obtain⟨δ,py,Ar⟩:= (dR M hl).mp ((DY y).mp hy).1;rcases b6 M DZ (bk hl.1 py) with h|rfl|h
   · exact hl.1.2.1 δ _ py h
   · exact py
   · exact aD (t3 δ h Ar)
  exact⟨eY M y,sL,(Aq y _ hy).mpr rfl,fun u6 h'=> (Aq y u6 hy).mp h'⟩)
  with⟨γ,pJ,Cz⟩
 have rl:=bk hl.1 pJ;refine⟨b,(dR M hl).mpr ⟨bf M γ,hl.2.2 γ pJ,?_⟩,DY⟩
 rw [gV M rl,cc M (cs M rl)];refine⟨qW,fun y hy=>?_⟩
 have hlt:=Cz y (eY M y) hy ((Aq y _ hy).mpr rfl);exact fQ M rl (aR hlt) y (dZ M ⟨b,hy⟩).2.1
end Sec2b
noncomputable section Sec3
variable {U:Type} {R:U->U->Prop}
private def kb(R:U->U->Prop):ah->(Nat->U)->Prop
 | Formula.mem i j,N=>R (N i) (N j)
 | Formula.eq i j,N=>N i=N j
 | Formula.bot,_=>False
 | Formula.imp Z ψ,N=>kb R Z N->kb R ψ N
 | Formula.all i Z,N=> ∀a,aq R a->kb R Z (updateEnv N i a)
private inductive cW:Type
 | mem:Nat->Nat->cW
 | eq:Nat->Nat->cW
 | bot:cW
 | imp:cW->cW->cW
 | all:Nat->cW->cW
 | sall:Nat->cW->cW
private def iO(R:U->U->Prop):cW->(Nat->U)->Prop
 | cW.mem i j,N=>R (N i) (N j)
 | cW.eq i j,N=>N i=N j
 | cW.bot,_=>False
 | cW.imp Z ψ,N=>iO R Z N->iO R ψ N
 | cW.all i Z,N=> ∀a,iO R Z (updateEnv N i a)
 | cW.sall i Z,N=> ∀a,aq R a->iO R Z (updateEnv N i a)
private def nV:cW->Nat
 | cW.mem i j=>max i j+1
 | cW.eq i j=>max i j+1
 | cW.bot=>0
 | cW.imp Z ψ=>max (nV Z) (nV ψ)
 | cW.all i Z=>max (i+1) (nV Z)
 | cW.sall i Z=>max (i+1) (nV Z)
private def nW:cW->Prop
 | cW.mem _ _=>True
 | cW.eq _ _=>True
 | cW.bot=>True
 | cW.imp Z ψ=>nW Z∧nW ψ
 | cW.all _ _=>False
 | cW.sall _ Z=>nW Z
private def nJ(f:Nat->Nat):cW->cW
 | cW.mem i j=>cW.mem (f i) (f j)
 | cW.eq i j=>cW.eq (f i) (f j)
 | cW.bot=>cW.bot
 | cW.imp Z ψ=>cW.imp (nJ f Z) (nJ f ψ)
 | cW.all i Z=>cW.all (f i) (nJ f Z)
 | cW.sall i Z=>cW.sall (f i) (nJ f Z)
private theorem i5{f:Nat->Nat}(hf: ∀a b,f a=f b->a=b):
 ∀ (Z:cW) (N:Nat->U),iO R (nJ f Z) N↔iO R Z (fun k=>N (f k))
 | cW.mem _ _,_=>aQ
 | cW.eq _ _,_=>aQ
 | cW.bot,_=>aQ
 | cW.imp Z ψ,N=>imp_congr (i5 hf Z N) (i5 hf ψ N)
 | cW.all i Z,N=>aI fun a=> (i5 hf Z _).trans (by
  have he: (fun k=>updateEnv N (f i) a (f k))=updateEnv (fun k=>N (f k)) i a:=by
   funext k;by_cases h:k=i
   · subst h;simp [updateEnv]
   · have h':f k≠f i:=fun e=>h (hf k i e);simp [updateEnv,h,h']
  rw [he])
 | cW.sall i Z,N=>aI fun a=>imp_congr aQ ((i5 hf Z _).trans (by
  have he: (fun k=>updateEnv N (f i) a (f k))=updateEnv (fun k=>N (f k)) i a:=by
   funext k;by_cases h:k=i
   · subst h;simp [updateEnv]
   · have h':f k≠f i:=fun e=>h (hf k i e);simp [updateEnv,h,h']
  rw [he]))
private def oJ(B:Nat):cW->ah
 | cW.mem i j=>aa i j
 | cW.eq i j=>ad i j
 | cW.bot=>Formula.bot
 | cW.imp Z ψ=>ae (oJ B Z) (oJ B ψ)
 | cW.all i Z=>af i (oJ B Z)
 | cW.sall i Z=>af i (ae (aj i B) (oJ (B+1) Z))
private def oW:cW->ah
 | cW.mem i j=>aa i j
 | cW.eq i j=>ad i j
 | cW.bot=>Formula.bot
 | cW.imp Z ψ=>ae (oW Z) (oW ψ)
 | cW.all i Z=>af i (oW Z)
 | cW.sall i Z=>af i (oW Z)
private theorem kN: ∀ (Z:cW) {B:Nat},nV Z≤B → ∀N:Nat->U,EvalFormula R (oJ B Z) N↔iO R Z N
 | cW.mem _ _,_,_,_=>aQ
 | cW.eq _ _,_,_,_=>aQ
 | cW.bot,_,_,_=>aQ
 | cW.imp Z ψ,_,hB,N=>imp_congr (kN Z (aO (Nat.le_max_left _ _) hB) N) (kN ψ (aO (aP _ _) hB) N)
 | cW.all i Z,_,hB,N=>aI fun a=>kN Z (aO (aP _ _) hB) (updateEnv N i a)
 | cW.sall i Z,B,hB,N=>by
  have hi:B≠i:=by dsimp [nV]at hB;omega
  have hφ:nV Z≤B+1:=by dsimp [nV]at hB;omega
  exact aI fun a=>imp_congr ((ct (N:=updateEnv N i a) hi).trans (by simp [updateEnv]))
   (kN Z hφ (updateEnv N i a))
private theorem mN: ∀Z:cW,nW Z → ∀N:Nat->U,kb R (oW Z) N↔iO R Z N
 | cW.mem _ _,_,_=>aQ
 | cW.eq _ _,_,_=>aQ
 | cW.bot,_,_=>aQ
 | cW.imp Z ψ,⟨h1,h2⟩,N=>imp_congr (mN Z h1 N) (mN ψ h2 N)
 | cW.all _ _,h,_=>aD h
 | cW.sall i Z,h,N=>aI fun a=>imp_congr aQ (mN Z h (updateEnv N i a))
private def eP(d:U)(ps:List U)(N:Nat->U)(k:Nat):U:=
 if k<ps.length then ps.getD k d else N (k - ps.length)
private def ca(a:U)(N:Nat->U):Nat->U
 | 0=>a
 | k+1=>N k
private theorem iG{d:U}: ∀ (l₁ l₂:List U) {k:Nat},k<l₁.length->(l₁ ++ l₂).getD k d=l₁.getD k d
 | [],_,_,h=>by simp at h
 | _ :: _,_,0,_=>rfl
 | _ :: l₁,l₂,k+1,h=>iG l₁ l₂ (Nat.lt_of_succ_lt_succ h)
private theorem jI{d:U}: ∀ (l₁ l₂:List U) (k:Nat),(l₁ ++ l₂).getD (l₁.length+k) d=l₂.getD k d
 | [],_,_=>by simp
 | _ :: l₁,l₂,k=>by
  have e:l₁.length+1+k= (l₁.length+k)+1:=by omega
  simpa [List.cons_append,List.length_cons,e] using jI l₁ l₂ k
private def cr(M:bi U R)(P: (Nat->U)->Prop):Prop:=
 ∃ (Z:cW) (ps:List U), ∀N,iO R Z (eP M.1 ps N)↔P N
private theorem ck{M:bi U R}{P Q: (Nat->U)->Prop}(h:cr M P) (he: ∀N,P N↔Q N):cr M Q:=
 let⟨Z,ps,hφ⟩:=h;⟨Z,ps,fun N=> (hφ N).trans (he N)⟩
private theorem ph(M:bi U R):cr M (fun _=>False):=⟨cW.bot,[],fun _=>aQ⟩
private theorem bz{M:bi U R}{P Q: (Nat->U)->Prop}(hP:cr M P) (hQ:cr M Q):cr M (fun N=>P N->Q N):=by
 obtain⟨yL,ps₁,h1⟩:=hP;obtain⟨yM,ps₂,h2⟩:=hQ;let r5:=ps₁.length;let tp:=ps₂.length
 let tD:Nat->Nat:=fun k=>if k<r5 then k else k+tp;let uI:Nat->Nat:=fun k=>r5+k
 have i1: ∀a b,tD a=tD b->a=b:=fun a b e=>by
  dsimp [tD]at e;split at e<;> split at e<;> omega
 have i2: ∀a b,uI a=uI b->a=b:=fun _ _ e=>by dsimp [uI]at e;omega
 refine⟨cW.imp (nJ tD yL) (nJ uI yM),ps₁ ++ ps₂,fun N=>?_⟩
 have e1: (fun k=>eP M.1 (ps₁ ++ ps₂) N (tD k))=eP M.1 ps₁ N:=by
  funext k;dsimp [eP,tD];rw [List.length_append]
  by_cases hk:k<ps₁.length
  · rw [if_pos hk,if_pos (by omega:k<ps₁.length+ps₂.length),if_pos hk];exact iG ps₁ ps₂ hk
  · rw [if_neg hk,if_neg (by omega: ¬k+ps₂.length<ps₁.length+ps₂.length),if_neg hk]
    exact congrArg N (by omega)
 have e2: (fun k=>eP M.1 (ps₁ ++ ps₂) N (uI k))=eP M.1 ps₂ N:=by
  funext k;dsimp [eP,uI,r5];rw [List.length_append]
  by_cases hk:k<ps₂.length
  · rw [if_pos (by omega:ps₁.length+k<ps₁.length+ps₂.length),if_pos hk];exact jI ps₁ ps₂ k
  · rw [if_neg (by omega: ¬ps₁.length+k<ps₁.length+ps₂.length),if_neg hk]
    exact congrArg N (by omega)
 exact imp_congr ((i5 i1 yL _).trans (e1 ▸ h1 N)) ((i5 i2 yM _).trans (e2 ▸ h2 N))
private theorem eG{M:bi U R}{P: (Nat->U)->Prop}(h:cr M P):cr M (fun N=> ¬P N):=bz h (ph M)
private theorem jC{M:bi U R}{P Q: (Nat->U)->Prop}(hP:cr M P) (hQ:cr M Q):cr M (fun N=>P N∨Q N):=
 ck (bz (eG hP) hQ) fun _=>⟨fun h=>Classical.byCases aR (aU ∘ h),fun h n=>h.elim (aD ∘ n) id⟩
private theorem bC{M:bi U R}{P Q: (Nat->U)->Prop}(hP:cr M P) (hQ:cr M Q):cr M (fun N=>P N∧Q N):=
 ck (eG (bz hP (eG hQ))) fun _=>⟨fun h=> ⟨aB fun n=>h fun p _=>n p,aB fun n=>h fun _ q=>n q⟩,
   fun⟨p,q⟩ h=>h p q⟩
private theorem gw{M:bi U R}{P Q: (Nat->U)->Prop}(hP:cr M P) (hQ:cr M Q):cr M (fun N=>P N↔Q N):=
 ck (bC (bz hP hQ) (bz hQ hP)) fun _=>⟨fun⟨a,b⟩=> ⟨a,b⟩,fun⟨a,b⟩=> ⟨a,b⟩⟩
private theorem m7(d:U)(ps:List U)(N:Nat->U)(a:U):
 updateEnv (eP d (ps ++ [d]) N) ps.length a=eP d ps (ca a N):=by
 funext k;by_cases h1:k=ps.length
 · subst h1;simp [updateEnv,eP,ca]
 · rw [d4 _ _ h1];dsimp [eP];rw [List.length_append,List.length_singleton]
   by_cases h2:k<ps.length
   · rw [if_pos (by omega:k<ps.length+1),if_pos h2];exact iG ps [d] h2
   · rw [if_neg (by omega: ¬k<ps.length+1),if_neg h2]
     obtain⟨m,hm⟩: ∃m,k - ps.length=m+1:= ⟨k - ps.length - 1,by omega⟩
     rw [hm,show k - (ps.length+1)=m by omega];rfl
private theorem b7{M:bi U R}{Q: (Nat->U)->Prop}(h:cr M Q):cr M (fun N=> ∀a,Q (ca a N)):=
 let⟨Z,ps,hφ⟩:=h
 ⟨cW.all ps.length Z,ps ++ [M.1],fun N=>aI fun a=>by rw [m7];exact hφ (ca a N)⟩
private theorem fW{M:bi U R}{Q: (Nat->U)->Prop}(h:cr M Q):cr M (fun N=> ∀a,aq R a->Q (ca a N)):=
 let⟨Z,ps,hφ⟩:=h
 ⟨cW.sall ps.length Z,ps ++ [M.1],fun N=>aI fun a=>imp_congr aQ (by rw [m7];exact hφ (ca a N))⟩
private theorem ky{M:bi U R}{Q: (Nat->U)->Prop}(h:cr M Q):cr M (fun N=> ∃a,Q (ca a N)):=
 ck (eG (b7 (eG h))) fun _=>⟨fun H=>aB fun n=>H fun a p=>n ⟨a,p⟩,fun⟨a,p⟩ H=>H a p⟩
private theorem dS{M:bi U R}{Q: (Nat->U)->Prop}(h:cr M Q):cr M (fun N=> ∃a,aq R a∧Q (ca a N)):=
 ck (eG (fW (eG h))) fun _=>⟨fun H=>aB fun n=>H fun a s p=>n ⟨a,s,p⟩,fun⟨a,s,p⟩ H=>H a s p⟩
private def c9(t: (Nat->U)->U):Prop:= (∃i, ∀N,t N=N i)∨ (∃c, ∀N,t N=c)
private theorem a6(i:Nat):c9 (U:=U) (fun N=>N i):=aR ⟨i,fun _=>rfl⟩
private theorem bH(c:U):c9 (fun _ :Nat->U=>c):=aU ⟨c,fun _=>rfl⟩
private theorem b8(M:bi U R){a b: (Nat->U)->U}(ha:c9 a)(hb:c9 b):cr M (fun N=>R (a N) (b N)):=by
 rcases ha with⟨i,hi⟩| ⟨c,hc⟩<;> rcases hb with⟨j,hj⟩| ⟨e,he⟩
 · exact⟨cW.mem i j,[],fun N=>by simp [iO,eP,hi N,hj N]⟩
 · exact⟨cW.mem (i+1) 0,[e],fun N=>by simp [iO,eP,hi N,he N]⟩
 · exact⟨cW.mem 0 (j+1),[c],fun N=>by simp [iO,eP,hc N,hj N]⟩
 · exact⟨cW.mem 0 1,[c,e],fun N=>by simp [iO,eP,hc N,he N]⟩
private theorem dX(M:bi U R){a b: (Nat->U)->U}(ha:c9 a)(hb:c9 b):cr M (fun N=>a N=b N):=by
 rcases ha with⟨i,hi⟩| ⟨c,hc⟩<;> rcases hb with⟨j,hj⟩| ⟨e,he⟩
 · exact⟨cW.eq i j,[],fun N=>by simp [iO,eP,hi N,hj N]⟩
 · exact⟨cW.eq (i+1) 0,[e],fun N=>by simp [iO,eP,hi N,he N]⟩
 · exact⟨cW.eq 0 (j+1),[c],fun N=>by simp [iO,eP,hc N,hj N]⟩
 · exact⟨cW.eq 0 1,[c,e],fun N=>by simp [iO,eP,hc N,he N]⟩
private theorem bO{t: (Nat->U)->U}(h:c9 t):c9 (fun N:Nat->U=>t (fun k=>N (k+1))):=
 h.elim (fun⟨i,hi⟩=>aR ⟨i+1,fun _=>hi _⟩) (fun⟨c,hc⟩=>aU ⟨c,fun _=>hc _⟩)
private theorem ci(M:bi U R){b: (Nat->U)->U}(hb:c9 b){Q: (Nat->U)->Prop} (h:cr M Q):
 cr M (fun N=> ∀a,R a (b N)->Q (ca a N)):=ck (fW (bz (b8 M (a6 0) (bO hb)) h)) fun _=>
  ⟨fun H a m=>H a ⟨_,m⟩ m,fun H a _ m=>H a m⟩
private theorem cX(M:bi U R){b: (Nat->U)->U}(hb:c9 b){Q: (Nat->U)->Prop} (h:cr M Q):
 cr M (fun N=> ∃a,R a (b N)∧Q (ca a N)):=ck (dS (bC (b8 M (a6 0) (bO hb)) h)) fun _=>
  ⟨fun⟨a,_,m,p⟩=> ⟨a,m,p⟩,fun⟨a,m,p⟩=> ⟨a,⟨_,m⟩,m,p⟩⟩
private theorem d8(M:bi U R){a: (Nat->U)->U}(ha:c9 a):cr M (fun N=>aq R (a N)):=
 ky (b8 M (bO ha) (a6 0))
private theorem oX(M:bi U R){a s: (Nat->U)->U}(ha:c9 a)(hs:c9 s):cr M (fun N=>aM R (a N) (s N)):=
 b7 (gw (b8 M (a6 0) (bO hs)) (dX M (a6 0) (bO ha)))
private theorem ny(M:bi U R){a b p: (Nat->U)->U}(ha:c9 a) (hb:c9 b) (hp:c9 p):
 cr M (fun N=>IsUnordPair R (a N) (b N) (p N)):=b7 (gw (b8 M (a6 0) (bO hp))
  (jC (dX M (a6 0) (bO ha)) (dX M (a6 0) (bO hb))))
private theorem dJ(M:bi U R){a b p: (Nat->U)->U}(ha:c9 a) (hb:c9 b) (hp:c9 p):
 cr M (fun N=>aL R (a N) (b N) (p N)):=ck (dS (dS (bC (oX M (bO (bO ha)) (a6 1))
  (bC (ny M (bO (bO ha)) (bO (bO hb)) (a6 0)) (ny M (a6 1) (a6 0) (bO (bO hp))))))) fun _=>
  ⟨fun⟨s,_,t,_,h⟩=> ⟨s,t,h⟩,fun⟨s,t,h1,h2,h3⟩=> ⟨s,⟨_,(h3 s).mpr (aR rfl)⟩,t,
    ⟨_,(h3 t).mpr (aU rfl)⟩,h1,h2,h3⟩⟩
private theorem lD(M:bi U R){x y: (Nat->U)->U}(hx:c9 x)(hy:c9 y):
 cr M (fun N=>IsSucc R (x N) (y N)):=b7 (gw (b8 M (a6 0) (bO hy))
  (jC (b8 M (a6 0) (bO hx)) (dX M (a6 0) (bO hx))))
private theorem mO(M:bi U R)(n:Nat){a t: (Nat->U)->U}
 (ha:c9 a) (ht:c9 t):cr M (fun N=>IsTagged R n (a N) (t N)):=ck (dJ M (bH (be M n)) ha ht) fun _=>
  ⟨fun h=> ⟨_,(dC M n _).mpr rfl,h⟩,fun⟨_,h1,h2⟩=> (dC M n _).mp h1 ▸ h2⟩
private theorem eR(M:bi U R)(n:Nat){a b t: (Nat->U)->U}(ha:c9 a) (hb:c9 b) (ht:c9 t):
 cr M (fun N=>IsTagged2 R n (a N) (b N) (t N)):=ck (dS (bC (dJ M (bO ha) (bO hb) (a6 0))
  (mO M n (a6 0) (bO ht)))) fun _=>⟨fun⟨p,_,h⟩=> ⟨p,h⟩,fun⟨p,h1,h2⟩=> ⟨p,(lm M n h2).1,h1,h2⟩⟩
private theorem bw(M:bi U R){f x y: (Nat->U)->U}(hf:c9 f) (hx:c9 x) (hy:c9 y):
 cr M (fun N=>au R (f N) (x N) (y N)):=ck (dS (bC (dJ M (bO hx) (bO hy) (a6 0))
  (b8 M (a6 0) (bO hf)))) fun _=>⟨fun⟨p,_,h⟩=> ⟨p,h⟩,fun⟨p,h1,h2⟩=> ⟨p,⟨_,h2⟩,h1,h2⟩⟩
private theorem kz(M:bi U R){f a b: (Nat->U)->U}(hf:c9 f) (ha:c9 a) (hb:c9 b):
 cr M (fun N=>ay R (f N) (a N) (b N)):=ck (bC (d8 M hf) (bC
  (ci M hf (cX M (bO ha) (cX M (bO (bO hb)) (dJ M (a6 1) (a6 0) (a6 2)))))
  (ci M ha (cX M (bO hb) (bC (bw M (bO (bO hf)) (a6 1) (a6 0))
   (b7 (bz (bw M (bO (bO (bO hf))) (a6 2) (a6 0)) (dX M (a6 0) (a6 1))))))))) fun _=>
  aG fun _=>and_congr (aI fun _=>aH fun _=>
    ⟨fun⟨x,hx,y,hy,p⟩=> ⟨x,y,hx,hy,p⟩,fun⟨x,y,hx,hy,p⟩=> ⟨x,hx,y,hy,p⟩⟩) aQ
private theorem lF(M:bi U R){P:U->Prop}(h:cr M (fun N=>P (N 0))): ∃C, ∀z,R z C↔ (aq R z∧P z):=by
 obtain⟨Z,ps,hφ⟩:=h;let n:=ps.length
 let f:Nat->Nat:=fun k=>if k<n then k+1 else if k=n then 0 else k+1
 have hf: ∀a b,f a=f b->a=b:=fun a b e=>by
  dsimp [f]at e
  by_cases a1:a<n<;> by_cases b1:b<n
  · simp [a1,b1]at e;exact e
  · by_cases b2:b=n<;> simp [a1,b1,b2]at e;omega
  · by_cases a2:a=n<;> simp [a1,b1,a2]at e;omega
  · by_cases a2:a=n<;> by_cases b2:b=n<;> simp [a1,b1,a2,b2]at e<;> omega
 let ψ:=nJ f Z;let vW:Nat->U:=fun k=>if k=0 then M.1 else eP M.1 ps (ic M.1) (k - 1)
 obtain⟨C,hC⟩:=eJ M.2 (oJ (nV ψ) ψ) vW
 refine⟨C,fun z=> (hC z).trans (aG fun _=>(kN ψ (Nat.le_refl _) _).trans ((i5 hf Z _).trans ?_))⟩
 have he: (fun k=>updateEnv vW 0 z (f k))=eP M.1 ps (ca z (ic M.1)):=by
  funext k;dsimp [f,updateEnv,vW,eP,ic,n]
  by_cases h1:k<ps.length
  · simp [h1]
  · by_cases h2:k=ps.length
    · subst h2;simp [ca]
    · obtain⟨m,hm⟩: ∃m,k - ps.length=m+1:= ⟨k - ps.length - 1,by omega⟩;simp [h1,h2,hm,ca,ic]
 rw [he];exact hφ _
private theorem iP(M:bi U R){a:U}(ha:aq R a){P:U->Prop}
 (h:cr M (fun N=>P (N 0))): ∃b,aq R b∧ ∀z,R z b↔ (R z a∧P z):=by
 obtain⟨C,hC⟩:=lF M h
 exact⟨ja M a C,fJ M C ha,fun z=> (dd M ha).trans
  (aG fun hz=> (hC z).trans ⟨And.right,fun p=> ⟨⟨a,hz⟩,p⟩⟩)⟩
private theorem eN(M:bi U R){P:U->Prop}(h:cr M (fun N=>P (N 0)))
 (h0:P (bg M)) (hs: ∀k,R k (a4 M)->P k->P (bf M k)): ∀n,R n (a4 M)->P n:=by
 obtain⟨C,hC⟩:=lF M h
 exact fun n hn=> ((hC n).mp (j8 M ((hC _).mpr ⟨bn M,h0⟩)
  (fun k hk ih=> (hC _).mpr ⟨cp M ⟨_,hk⟩,hs k hk ((hC k).mp ih).2⟩) n hn)).2
private theorem nz(M:bi U R)(F:U->U)(hF: ∀x,aq R x->aq R (F x))
 (h:cr M (fun N=>aq R (N 0)->aq R (N 1)->N 1=F (N 0))): ∃G, ∀x y,aq R x->(au R G x y↔y=F x):=by
 obtain⟨Z,ps,hφ⟩:=h
 have h1:cr M (fun N=>aq R (N 1)->aq R (N 0)->N 0=F (N 1)):=by
  let n:=ps.length
  let g:Nat->Nat:=fun k=>if k<n then k else if k=n then n+1 else if k=n+1 then n else k
  have ig: ∀a b,g a=g b->a=b:=fun a b e=>by
   have gv: ∀x,(x<n∧g x=x)∨ (x=n∧g x=n+1)∨(x=n+1∧g x=n)∨ (n+1<x∧g x=x):=fun x=>by
    dsimp [g];by_cases c1:x<n;· exact aR ⟨c1,if_pos c1⟩
    by_cases c2:x=n;· subst c2;simp
    by_cases c3:x=n+1;· subst c3;simp
    exact aU (aU (aU ⟨by omega,by simp [c1,c2,c3]⟩))
   rcases gv a with⟨_,_⟩| ⟨_,_⟩| ⟨_,_⟩| ⟨_,_⟩<;>
    rcases gv b with⟨_,_⟩| ⟨_,_⟩| ⟨_,_⟩| ⟨_,_⟩<;> omega
  refine⟨nJ g Z,ps,fun N=> (i5 ig Z _).trans ?_⟩
  have he: (fun k=>eP M.1 ps N (g k))=
   eP M.1 ps (fun m=>if m=0 then N 1 else if m=1 then N 0 else N m):=by
   funext k;dsimp [g,n,eP]
   by_cases c1:k<ps.length
   · simp [c1]
   · by_cases c2:k=ps.length
     · subst c2;rw [if_neg c1,if_pos rfl,if_neg (by omega),if_neg c1];simp
     · by_cases c3:k=ps.length+1
       · subst c3;rw [if_neg c1,if_neg c2,if_pos rfl,if_neg (by omega),if_neg c1];simp
       · have d2:k - ps.length≠0:=by omega
         have d3:k - ps.length≠1:=by omega
         simp [c1,c2,c3,d2,d3]
  rw [he];exact hφ _
 obtain⟨G,hG⟩:=lF M (P:=fun p=> ∃u,aq R u∧ ∃v,aq R v∧aL R u v p∧ (aq R u->aq R v->v=F u)) (dS (dS
   (bC (dJ M (a6 1) (a6 0) (a6 2)) h1)))
 refine⟨G,fun x y hx=> ⟨fun⟨p,hp,hm⟩=>?_,fun he=>?_⟩⟩
 · obtain⟨u,su,v,sv,vz,eq⟩:= ((hG p).mp hm).2;obtain⟨rfl,rfl⟩:=bo M hp vz;exact eq su sv
 · subst he;have hy:=hF x hx
   exact⟨_,a8 M hx hy,(hG _).mpr ⟨bt M hx hy,x,hx,F x,hy,a8 M hx hy,fun _ _=>rfl⟩⟩
private theorem pj(M:bi U R){a b:U}(ha:aq R a)(hb:aq R b)(F:U->U) (hF: ∀x,R x a->R (F x) b)
 (hd:cr M (fun N=>R (N 0) a->R (N 1) b->N 1=F (N 0))): ∃f,ay R f a b∧ ∀x,R x a->aY M f x=F x:=by
 let F':U->U:=fun x=>gk (R x a) (fun _=>F x) (fun _=>bg M)
 rcases nz M F' (fun x _=>by
  by_cases hx:R x a
  · dsimp [F'];rw [bG hx];exact⟨b,hF x hx⟩
  · dsimp [F'];rw [bQ hx];exact bn M)
  (ck (bz (d8 M (a6 0)) (bz (d8 M (a6 1))
   (bC (bz (b8 M (a6 0) (bH a)) (bC (b8 M (a6 1) (bH b)) hd))
    (bz (eG (b8 M (a6 0) (bH a))) (dX M (a6 1) (bH (bg M)))))))
   fun N=>by
    by_cases hx:R (N 0) a
    · dsimp [F'];rw [bG hx]
      exact⟨fun h s0 s1=> ((h s0 s1).1 hx).2 hx ((h s0 s1).1 hx).1,
       fun h s0 s1=> ⟨fun _=> ⟨(h s0 s1).symm ▸ hF _ hx,fun _ _=>h s0 s1⟩,fun n=>aD (n hx)⟩⟩
    · dsimp [F'];rw [bQ hx];simp [hx]) with⟨G,hG⟩
 obtain⟨f,fs,Gy⟩:=nT M.2 (il M a b) G (b9 M ha hb)
 have mt: ∀x y,R x a->(au R f x y↔y=F x):=fun x y hx=>⟨fun⟨p,hp,m⟩=>by
   have e:= (hG x y ⟨a,hx⟩).mp ⟨p,hp,((Gy p).mp m).2⟩
   dsimp [F']at e;rwa [bG hx]at e,fun e=>by
    subst e;have hy:=hF x hx
    have mg:au R G x (F x):= (hG x _ ⟨a,hx⟩).mpr (by dsimp [F'];rw [bG hx])
    obtain⟨p,hp,mp⟩:=mg;rw [bB M hp]at mp
    exact⟨_,a8 M ⟨a,hx⟩ ⟨b,hy⟩,(Gy _).mpr ⟨(bS M ha hb).mpr ⟨x,F x,hx,hy,rfl⟩,mp⟩⟩⟩
 have hf:ay R f a b:= ⟨fs,fun p m=>by
  obtain⟨x,y,hx,hy,rfl⟩:= (bS M ha hb).mp ((Gy p).mp m).1;exact⟨x,y,hx,hy,a8 M ⟨a,hx⟩ ⟨b,hy⟩⟩,
  fun x hx=> ⟨F x,hF x hx,(mt x _ hx).mpr rfl,fun _ m=> (mt x _ hx).mp m⟩⟩
 exact⟨f,hf,fun x hx=> ((aW M hf hx).mp ((mt x _ hx).mpr rfl)).symm⟩
private theorem pk(M:bi U R)(pW:U)(u4:aq R pW)(F:U->U)(hF: ∀x,aq R x->aq R (F x)) {P:U->U->Prop}
 (hP:cr M (fun N=>P (N 0) (N 1))) (rH: ∀x y,aq R x->aq R y->(P x y↔y=F x)):
 ∃f p5,aq R p5∧ay R f (a4 M) p5∧aY M f (bg M)=pW∧ ∀n,R n (a4 M)->aY M f (bf M n)=F (aY M f n):=by
 have hd:cr M (fun N=>aq R (N 0)->aq R (N 1)->P (N 0) (N 1)):=
  bz (d8 M (a6 0)) (bz (d8 M (a6 1)) hP)
 rcases nz M F hF (ck hd fun _=>aH fun s0=>aH fun s1=>rH _ _ s0 s1) with⟨G,hG⟩
 rcases nM M G pW u4 (fun x hx=>⟨F x,hF x hx,(hG x _ hx).mpr rfl,fun _ m=> (hG x _ hx).mp m⟩)
  with⟨f,p5,hr,hf,h0,hs⟩
 exact⟨f,p5,hr,hf,h0,fun n hn=>(hG _ _ ⟨p5,(aV M hf hn).1⟩).mp (hs n hn)⟩
private theorem ii(M:bi U R){a:U}(ha:aq R a)(F:U->U)(hF: ∀x,aq R x->aq R (F x)) {P:U->U->Prop}
 (hP:cr M (fun N=>P (N 0) (N 1))) (rH: ∀x y,aq R x->aq R y->(P x y↔y=F x)):
 ∃b,aq R b∧ ∀y,R y b↔ ∃x,R x a∧y=F x:=by
 have hd:cr M (fun N=>aq R (N 0)->aq R (N 1)->N 1=F (N 0)):=
  ck (bz (d8 M (a6 0)) (bz (d8 M (a6 1)) hP)) fun _=>aH fun s0=>aH fun s1=>rH _ _ s0 s1
 obtain⟨G,hG⟩:=nz M F hF hd
 rcases g4 M ha (fun x pF pG hx m1 m2=>
  ((hG x pF ⟨a,hx⟩).mp m1).trans ((hG x pG ⟨a,hx⟩).mp m2).symm) with⟨b,bs,hb⟩
 exact⟨b,bs,fun y=> (hb y).trans ⟨fun⟨_,x,hx,m⟩=> ⟨x,hx,(hG x y ⟨a,hx⟩).mp m⟩,
  fun⟨x,hx,e⟩=> ⟨e ▸ hF x ⟨a,hx⟩,x,hx,(hG x y ⟨a,hx⟩).mpr e⟩⟩⟩
private theorem iy(M:bi U R){a b:U}(ha:aq R a)(hb:aq R b)
 (F:U->U) (hF: ∀x,R x a->R (F x) b) {P:U->U->Prop} (hP:cr M (fun N=>P (N 0) (N 1)))
 (rH: ∀x y,R x a->R y b->(P x y↔y=F x)): ∃f,ay R f a b∧ ∀x,R x a->aY M f x=F x:=pj M ha hb F hF (ck
  (bz (b8 M (a6 0) (bH a)) (bz (b8 M (a6 1) (bH b)) hP)) fun _=>aH fun s0=>aH fun s1=>rH _ _ s0 s1)
private def jQ(M:bi U R)(i j:U):U:=eV M 0 i j
private def l7(M:bi U R)(i j:U):U:=eV M 1 i j
private def jz(M:bi U R):U:=fm M 2 (bg M)
private def hV(M:bi U R)(Z ψ:U):U:=eV M 3 Z ψ
private def iv(M:bi U R)(i Z:U):U:=eV M 4 i Z
private def ng(M:bi U R)(Z:U):U:=hV M Z (jz M)
private def nh(M:bi U R)(Z ψ:U):U:=ng M (hV M Z (ng M ψ))
private def pl(M:bi U R)(Z ψ:U):U:=nh M (hV M Z ψ) (hV M ψ Z)
private def oY(M:bi U R)(i Z:U):U:=ng M (iv M i (ng M Z))
private theorem iQ(M:bi U R){i j:U}(hi:aq R i)(hj:aq R j):aq R (jQ M i j):=gI M 0 hi hj
private theorem jR(M:bi U R){i j:U}(hi:aq R i)(hj:aq R j):aq R (l7 M i j):=gI M 1 hi hj
private theorem gP(M:bi U R):aq R (jz M):=eL M 2 (bn M)
private theorem gd(M:bi U R){Z ψ:U}(hφ:aq R Z)(qF:aq R ψ):aq R (hV M Z ψ):=gI M 3 hφ qF
private theorem iU(M:bi U R){i Z:U}(hi:aq R i)(hφ:aq R Z):aq R (iv M i Z):=gI M 4 hi hφ
private theorem gx(M:bi U R){Z:U}(hφ:aq R Z):aq R (ng M Z):=gd M hφ (gP M)
private theorem i6(M:bi U R)(t:U):IsIntBot R t↔t=jz M:=
 ⟨fun⟨e,he,ht⟩=> (dP M 2 (bn M)).mp ((di M e).mp he ▸ ht),
  fun h=>h ▸ ⟨_,bE M,(dP M 2 (bn M)).mpr rfl⟩⟩
private theorem gj(M:bi U R){Z t:U}(hφ:aq R Z):IsIntNot R Z t↔t=ng M Z:=
 ⟨fun⟨_,hb,hi⟩=> (bh M 3 hφ (gP M)).mp ((i6 M _).mp hb ▸ hi),
  fun h=>h ▸ ⟨_,(i6 M _).mpr rfl,(bh M 3 hφ (gP M)).mpr rfl⟩⟩
private theorem kY(M:bi U R){Z ψ t:U}(hφ:aq R Z)(qF:aq R ψ):IsIntAnd R Z ψ t↔t=nh M Z ψ:=
 ⟨fun⟨_,_,h1,h2,h3⟩=>by
  rcases(gj M qF).mp h1 with rfl;rcases(bh M 3 hφ (gx M qF)).mp h2 with rfl
  exact(gj M (gd M hφ (gx M qF))).mp h3,fun h=>h ▸ ⟨_,_,(gj M qF).mpr rfl,
   (bh M 3 hφ (gx M qF)).mpr rfl,(gj M (gd M hφ (gx M qF))).mpr rfl⟩⟩
private theorem nX(M:bi U R){Z ψ t:U}(hφ:aq R Z)(qF:aq R ψ):IsIntIff R Z ψ t↔t=pl M Z ψ:=
 ⟨fun⟨_,_,h1,h2,h3⟩=>by
  rcases(bh M 3 hφ qF).mp h1 with rfl;rcases(bh M 3 qF hφ).mp h2 with rfl
  exact(kY M (gd M hφ qF) (gd M qF hφ)).mp h3,
  fun h=>h ▸ ⟨_,_,(bh M 3 hφ qF).mpr rfl,(bh M 3 qF hφ).mpr rfl,
   (kY M (gd M hφ qF) (gd M qF hφ)).mpr rfl⟩⟩
private theorem lr(M:bi U R){x Z t:U}(hx:aq R x)(hφ:aq R Z):IsIntEx R x Z t↔t=oY M x Z:=
 ⟨fun⟨_,_,h1,h2,h3⟩=>by
  rcases(gj M hφ).mp h1 with rfl;rcases(bh M 4 hx (gx M hφ)).mp h2 with rfl
  exact(gj M (iU M hx (gx M hφ))).mp h3,fun h=>h ▸ ⟨_,_,(gj M hφ).mpr rfl,
   (bh M 4 hx (gx M hφ)).mpr rfl,(gj M (iU M hx (gx M hφ))).mpr rfl⟩⟩
private theorem dY(M:bi U R){qZ q3:Nat}(h:qZ≠q3){a b c:U} (ha:aq R a) (hb:aq R b) (hc:aq R c):
 eV M qZ a b≠fm M q3 c:=fun e=>h (kU M (bt M ha hb) hc e).1
private theorem dD(M:bi U R){qZ q3:Nat}{pM qd pP qj:U}
 (s1:aq R pM) (s2:aq R qd) (s3:aq R pP) (s4:aq R qj)
 (e:eV M qZ pM qd=eV M q3 pP qj) (h:qZ≠q3:=by omega):False:=h (dI M s1 s2 s3 s4 e).1
private def kZ(M:bi U R)(k:Nat)(a b:U):U:=gk (aq R a∧aq R b) (fun h=>aA
  (ii M (b9 M h.1 h.2) (fm M k) (fun _ s=>eL M k s)
   (mO M k (a6 0) (a6 1)) (fun _ _ sx _=>dP M k sx))) (fun _=>bg M)
private theorem kc(M:bi U R)(k:Nat){a b:U}(ha:aq R a) (hb:aq R b):aq R (kZ M k a b)∧
 ∀z,R z (kZ M k a b)↔ ∃x y,R x a∧R y b∧z=eV M k x y:=by
 dsimp [kZ];rw [bG ⟨ha,hb⟩]
 obtain⟨hs,hm⟩:=az (ii M (b9 M ha hb) (fm M k) (fun _ s=>eL M k s) (mO M k (a6 0) (a6 1))
  (fun _ _ sx _=>dP M k sx))
 exact⟨hs,fun z=> (hm z).trans ⟨fun⟨p,m,e⟩=>by
  obtain⟨x,y,hx,hy,rfl⟩:= (bS M ha hb).mp m;exact⟨x,y,hx,hy,e⟩,
  fun⟨x,y,hx,hy,e⟩=> ⟨_,(bS M ha hb).mpr ⟨x,y,hx,hy,rfl⟩,e⟩⟩⟩
private def j5(M:bi U R):U:=ga M (ga M (kZ M 0 (a4 M) (a4 M)) (kZ M 1 (a4 M) (a4 M))) (lQ M (jz M))
private theorem cO(M:bi U R):aq R (j5 M)∧ ∀z,R z (j5 M)↔((∃i j,R i (a4 M)∧R j (a4 M)∧z=jQ M i j)∨
   (∃i j,R i (a4 M)∧R j (a4 M)∧z=l7 M i j)∨z=jz M):=by
 obtain⟨s0,m0⟩:=kc M 0 (bK M) (bK M);obtain⟨s1,m1⟩:=kc M 1 (bK M) (bK M);have sb:=cT M (gP M)
 refine⟨cD M (cD M s0 s1) sb,fun z=>?_⟩
 rw [j5,cC M (cD M s0 s1) sb,cC M s0 s1,m0,m1,dq M (gP M)];exact or_assoc
private def kO(M:bi U R)(X:U):U:=ga M (ga M X (kZ M 3 X X)) (kZ M 4 (a4 M) X)
private theorem ds(M:bi U R){X:U}(hX:aq R X):aq R (kO M X)∧ ∀z,R z (kO M X)↔
  (R z X∨ (∃a b,R a X∧R b X∧z=hV M a b)∨(∃i a,R i (a4 M)∧R a X∧z=iv M i a)):=by
 obtain⟨s3,m3⟩:=kc M 3 hX hX;obtain⟨s4,m4⟩:=kc M 4 (bK M) hX;refine⟨cD M (cD M hX s3) s4,fun z=>?_⟩
 rw [kO,cC M (cD M hX s3) s4,cC M hX s3,m3,m4];exact or_assoc
private theorem ls(M:bi U R): ∃f p5,aq R p5∧ay R f (a4 M) p5∧aY M f (bg M)=j5 M∧
  ∀d,R d (a4 M)->aY M f (bf M d)=kO M (aY M f d):=
 pk M (j5 M) (cO M).1 (kO M) (fun _ s=> (ds M s).1)
  (b7 (gw (b8 M (a6 0) (a6 2)) (jC (b8 M (a6 0) (a6 1))
   (jC (cX M (a6 1) (cX M (a6 2) (eR M 3 (a6 1) (a6 0) (a6 2)))) (cX M (bH (a4 M)) (cX M (a6 2)
     (eR M 4 (a6 1) (a6 0) (a6 2))))))))
  (P:=fun X Y=> ∀z,R z Y↔ (R z X∨ (∃a,R a X∧ ∃b,R b X∧IsTagged2 R 3 a b z)∨
   (∃i,R i (a4 M)∧ ∃a,R a X∧IsTagged2 R 4 i a z)))
  fun X Y hX _=> ⟨fun H=>jK M fun z=> (H z).trans (by
   rw [(ds M hX).2]
   exact or_congr_right (or_congr ⟨fun⟨a,ha,b,hb,t⟩=> ⟨a,b,ha,hb,(bh M 3 ⟨X,ha⟩ ⟨X,hb⟩).mp t⟩,
     fun⟨a,b,ha,hb,e⟩=> ⟨a,ha,b,hb,(bh M 3 ⟨X,ha⟩ ⟨X,hb⟩).mpr e⟩⟩
    ⟨fun⟨i,hi,a,ha,t⟩=> ⟨i,a,hi,ha,(bh M 4 ⟨_,hi⟩ ⟨X,ha⟩).mp t⟩,
     fun⟨i,a,hi,ha,e⟩=> ⟨i,hi,a,ha,(bh M 4 ⟨_,hi⟩ ⟨X,ha⟩).mpr e⟩⟩)),fun e z=>by
    subst e;rw [(ds M hX).2]
    exact or_congr_right (or_congr ⟨fun⟨a,b,ha,hb,e⟩=> ⟨a,ha,b,hb,(bh M 3 ⟨X,ha⟩ ⟨X,hb⟩).mpr e⟩,
      fun⟨a,ha,b,hb,t⟩=> ⟨a,b,ha,hb,(bh M 3 ⟨X,ha⟩ ⟨X,hb⟩).mp t⟩⟩
     ⟨fun⟨i,a,hi,ha,e⟩=> ⟨i,hi,a,ha,(bh M 4 ⟨_,hi⟩ ⟨X,ha⟩).mpr e⟩,
      fun⟨i,hi,a,ha,t⟩=> ⟨i,a,hi,ha,(bh M 4 ⟨_,hi⟩ ⟨X,ha⟩).mp t⟩⟩)⟩
private def e9(M:bi U R):U:=aA (ls M)
private def bJ(M:bi U R)(d:U):U:=aY M (e9 M) d
private theorem bZ(M:bi U R):(∃p5,aq R p5∧ay R (e9 M) (a4 M) p5)∧bJ M (bg M)=j5 M∧
 ∀d,R d (a4 M)->bJ M (bf M d)=kO M (bJ M d):=let⟨r,hr,hf,h0,hs⟩:=az (ls M);⟨⟨r,hr,hf⟩,h0,hs⟩
private theorem jt(M:bi U R){d: (Nat->U)->U}(hd:c9 d){Q: (Nat->U)->Prop} (hQ:cr M Q):
 cr M (fun N=> ∀X,au R (e9 M) (d N) X->Q (ca X N)):=
 ck (fW (bz (bw M (bH (e9 M)) (bO hd) (a6 0)) hQ)) fun _=>
  ⟨fun H X m=>H X (let⟨_,p,_⟩:=m;(b5 p).2) m,fun H X _ m=>H X m⟩
private theorem de(M:bi U R){d:U}(hd:R d (a4 M))(P:U->Prop):
 (∀X,au R (e9 M) d X->P X)↔P (bJ M d):=by
 obtain⟨_,_,hf⟩:= (bZ M).1;exact⟨fun H=>H _ (aV M hf hd).2,fun H _ m=> (aW M hf hd).mp m ▸ H⟩
private theorem c6(M:bi U R){d:U}(hd:R d (a4 M)):aq R (bJ M d):=
 let⟨r,_,hf⟩:= (bZ M).1;⟨r,(aV M hf hd).1⟩
private theorem ce(M:bi U R){d Z:U}(hd:R d (a4 M)) (hφ:R Z (bJ M d)):R Z (bJ M (bf M d)):=by
 rw [(bZ M).2.2 d hd];exact((ds M (c6 M hd)).2 Z).mpr (aR hφ)
private theorem gl(M:bi U R){pQ p8:U}(_h1:R pQ (a4 M)) (h2:R p8 (a4 M)) (x4:R pQ p8∨pQ=p8):
 ∀Z,R Z (bJ M pQ)->R Z (bJ M p8):=by
 have hd:cr M (fun N=> (R pQ (N 0)∨pQ=N 0) → ∀X,au R (e9 M) (N 0) X → ∀Z,R Z (bJ M pQ)->R Z X):=
  bz (jC (b8 M (bH pQ) (a6 0)) (dX M (bH pQ) (a6 0)))
   (jt M (a6 0) (ci M (bH (bJ M pQ)) (b8 M (a6 0) (a6 1))))
 refine(de M h2 (fun X=> ∀Z,R Z (bJ M pQ)->R Z X)).mp
  (eN M (P:=fun d=> (R pQ d∨pQ=d) → ∀X,au R (e9 M) d X → ∀Z,R Z (bJ M pQ)->R Z X) hd
  (fun h=> (de M (bF M) _).mpr fun Z m=>h.elim (fun l=>aD (bE M _ l)) (fun e=>e ▸ m))
  (fun k hk ih h=> (de M (br M hk) _).mpr fun Z m=>h.elim (fun l=>ce M hk
    ((de M hk _).mp (ih ((a5 M ⟨_,hk⟩).mp l)) Z m))
    (fun e=>e ▸ m)) p8 h2 x4)
private def eH(M:bi U R):U:=f9 M (g5 M (e9 M))
private theorem dt(M:bi U R):aq R (eH M):=let⟨_,_,hf⟩:= (bZ M).1;dN M (dy M hf.1).1
private theorem bI(M:bi U R)(Z:U):R Z (eH M)↔ ∃d,R d (a4 M)∧R Z (bJ M d):=by
 obtain⟨_,_,hf⟩:= (bZ M).1
 exact(db M (dy M hf.1).1).trans ⟨fun⟨_,hX,m⟩=>by obtain⟨d,hd,rfl⟩:= (dh M hf).mp hX;exact⟨d,hd,m⟩,
   fun⟨d,hd,m⟩=> ⟨_,(dh M hf).mpr ⟨d,hd,rfl⟩,m⟩⟩
private theorem gs(M:bi U R):IsFormulaClosed R (eH M):=by
 have d0: ∀ {z},R z (j5 M)->R z (eH M):=fun m=>(bI M _).mpr ⟨_,bF M,(bZ M).2.1.symm ▸ m⟩
 refine⟨fun i j t hi hj ht=>?_,fun i j t hi hj ht=>?_,fun e t he ht=>?_,
  fun a b t ha hb ht=>?_,fun i a t hi ha ht=>?_⟩
 · have i':= (bM M i).mp hi;have j':= (bM M j).mp hj
   exact((bh M 0 ⟨_,i'⟩ ⟨_,j'⟩).mp ht).symm ▸ d0 (((cO M).2 _).mpr (aR ⟨i,j,i',j',rfl⟩))
 · have i':= (bM M i).mp hi;have j':= (bM M j).mp hj
   exact((bh M 1 ⟨_,i'⟩ ⟨_,j'⟩).mp ht).symm ▸ d0 (((cO M).2 _).mpr (aU (aR ⟨i,j,i',j',rfl⟩)))
 · rw [(di M e).mp he]at ht;exact((dP M 2 (bn M)).mp ht).symm ▸ d0 (((cO M).2 _).mpr (aU (aU rfl)))
 · obtain⟨pQ,h1,m1⟩:= (bI M a).mp ha;obtain⟨p8,h2,m2⟩:= (bI M b).mp hb
   obtain⟨_,l1,l2⟩:=eE M (bA M h1) (bA M h2)
   have hd:R (dL M pQ p8) (a4 M):=by
    dsimp [dL];by_cases c:R pQ p8
    · rwa [bG c]
    · rwa [bQ c]
   rw [(bh M 3 ⟨_,ha⟩ ⟨_,hb⟩).mp ht];apply(bI M _).mpr;exact
   ⟨_,br M hd,(bZ M).2.2 _ hd ▸ ((ds M (c6 M hd)).2 _).mpr (aU (aR
     ⟨a,b,gl M h1 hd l1 a m1,gl M h2 hd l2 b m2,rfl⟩))⟩
 · have i':= (bM M i).mp hi;obtain⟨d,hd,m⟩:= (bI M a).mp ha
   rw [(bh M 4 ⟨_,i'⟩ ⟨_,ha⟩).mp ht];exact(bI M _).mpr ⟨_,br M hd,(bZ M).2.2 d hd ▸
    ((ds M (c6 M hd)).2 _).mpr (aU (aU ⟨i,a,i',m,rfl⟩))⟩
private theorem bu(M:bi U R)(Z:U):R Z (eH M)↔aF R Z:=by
 refine⟨fun h=> ⟨⟨_,h⟩,fun C hC=>?_⟩,fun⟨_,h⟩=>h _ (gs M)⟩
 obtain⟨d,hd,m⟩:= (bI M Z).mp h
 refine(de M hd (fun X=> ∀z,R z X->R z C)).mp
  (eN M (P:=fun d=> ∀X,au R (e9 M) d X → ∀z,R z X->R z C)
   (jt M (a6 0) (ci M (a6 0) (b8 M (a6 0) (bH C))))
   ((de M (bF M) _).mpr fun z hz=>by
    rw [(bZ M).2.1]at hz;rcases((cO M).2 z).mp hz with
     ⟨i,j,hi,hj,rfl⟩| ⟨i,j,hi,hj,rfl⟩|rfl
    · exact hC.1 i j _ ((bM M i).mpr hi) ((bM M j).mpr hj) ((bh M 0 ⟨_,hi⟩ ⟨_,hj⟩).mpr rfl)
    · exact hC.2.1 i j _ ((bM M i).mpr hi) ((bM M j).mpr hj) ((bh M 1 ⟨_,hi⟩ ⟨_,hj⟩).mpr rfl)
    · exact hC.2.2.1 _ _ (bE M) ((dP M 2 (bn M)).mpr rfl))
   (fun k hk ih=> (de M (br M hk) _).mpr fun z hz=>by
    have rY:= (de M hk _).mp ih;rw [(bZ M).2.2 k hk]at hz
    rcases((ds M (c6 M hk)).2 z).mp hz with h0| ⟨a,b,ha,hb,rfl⟩| ⟨i,a,hi,ha,rfl⟩
    · exact rY z h0
    · exact hC.2.2.2.1 a b _ (rY a ha) (rY b hb) ((bh M 3 ⟨_,ha⟩ ⟨_,hb⟩).mpr rfl)
    · exact hC.2.2.2.2 i a _ ((bM M i).mpr hi) (rY a ha)
       ((bh M 4 ⟨_,hi⟩ ⟨_,ha⟩).mpr rfl)) d hd) Z m
private theorem g7(M:bi U R){d a b:U}(hd:R d (a4 M)) (ha:aq R a) (hb:aq R b):
 (¬R (hV M a b) (bJ M (bg M)))∧(R (hV M a b) (bJ M (bf M d)) → R a (bJ M d)∧R b (bJ M d)):=by
 have h0: ¬R (hV M a b) (bJ M (bg M)):=fun m=>by
  rcases((cO M).2 _).mp ((bZ M).2.1 ▸ m) with
   ⟨u,v,hu,hv,e⟩| ⟨u,v,hu,hv,e⟩|e
  · exact dD M ha hb ⟨_,hu⟩ ⟨_,hv⟩ e
  · exact dD M ha hb ⟨_,hu⟩ ⟨_,hv⟩ e
  · exact dY M (by omega) ha hb (bn M) e
 let Q:U->Prop:=fun k=> ∀sk,aq R sk->IsSucc R k sk → ∀X,au R (e9 M) k X →
  ∀Y,au R (e9 M) sk Y->R (hV M a b) Y->R a X∧R b X
 have pq: ∀ {k},R k (a4 M) →
  (Q k↔ (R (hV M a b) (bJ M (bf M k)) → R a (bJ M k)∧R b (bJ M k))):=fun{k} hk=>
  ⟨fun H m=> (de M hk _).mp (fun X mX=> (de M (br M hk) _).mp
   (H _ (cp M ⟨_,hk⟩) ((bN M ⟨_,hk⟩).mpr rfl) X mX)) m,
   fun H sk _ hsk=> (bN M ⟨_,hk⟩).mp hsk ▸ (de M hk _).mpr ((de M (br M hk) _).mpr H)⟩
 have step: ∀ {k},R k (a4 M) →
  (R (hV M a b) (bJ M k)->R a (bJ M k)∧R b (bJ M k)) →
  R (hV M a b) (bJ M (bf M k))->R a (bJ M k)∧R b (bJ M k):=fun{k} hk ih m=>by
   rcases((ds M (c6 M hk)).2 _).mp ((bZ M).2.2 k hk ▸ m) with m0| ⟨u,v,hu,hv,e⟩| ⟨u,v,hu,hv,e⟩
   · exact ih m0
   · obtain⟨_,rfl,rfl⟩:=dI M ha hb ⟨_,hu⟩ ⟨_,hv⟩ e;exact⟨hu,hv⟩
   · exact aD (dD M ha hb ⟨_,hu⟩ ⟨_,hv⟩ e)
 refine⟨h0,(pq hd).mp (eN M (P:=Q) (ck (fW (bz (lD M (a6 1) (a6 0)) (jt M (a6 1) (jt M (a6 1)
   (bz (b8 M (bH (hV M a b)) (a6 0)) (bC (b8 M (bH a) (a6 1)) (b8 M (bH b) (a6 1)))))))) fun _=>aQ)
  ((pq (bF M)).mpr (step (bF M) fun m=>aD (h0 m)))
  (fun k hk ih=> (pq (br M hk)).mpr (step (br M hk) fun m=>⟨ce M hk ((pq hk).mp ih m).1,
    ce M hk ((pq hk).mp ih m).2⟩)) d hd)⟩
private theorem ix(M:bi U R){d i a:U}(hd:R d (a4 M)) (hi:aq R i) (ha:aq R a):
 (¬R (iv M i a) (bJ M (bg M)))∧(R (iv M i a) (bJ M (bf M d)) → R i (a4 M)∧R a (bJ M d)):=by
 have h0: ¬R (iv M i a) (bJ M (bg M)):=fun m=>by
  rcases((cO M).2 _).mp ((bZ M).2.1 ▸ m) with
   ⟨u,v,hu,hv,e⟩| ⟨u,v,hu,hv,e⟩|e
  · exact dD M hi ha ⟨_,hu⟩ ⟨_,hv⟩ e
  · exact dD M hi ha ⟨_,hu⟩ ⟨_,hv⟩ e
  · exact dY M (by omega) hi ha (bn M) e
 let Q:U->Prop:=fun k=> ∀sk,aq R sk->IsSucc R k sk → ∀X,au R (e9 M) k X →
  ∀Y,au R (e9 M) sk Y->R (iv M i a) Y->R i (a4 M)∧R a X
 have pq: ∀ {k},R k (a4 M) →
  (Q k↔ (R (iv M i a) (bJ M (bf M k)) → R i (a4 M)∧R a (bJ M k))):=fun{k} hk=>
  ⟨fun H m=> (de M hk _).mp (fun X mX=> (de M (br M hk) _).mp
   (H _ (cp M ⟨_,hk⟩) ((bN M ⟨_,hk⟩).mpr rfl) X mX)) m,
   fun H sk _ hsk=> (bN M ⟨_,hk⟩).mp hsk ▸ (de M hk _).mpr ((de M (br M hk) _).mpr H)⟩
 have step: ∀ {k},R k (a4 M) →
  (R (iv M i a) (bJ M k)->R i (a4 M)∧R a (bJ M k)) →
  R (iv M i a) (bJ M (bf M k))->R i (a4 M)∧R a (bJ M k):=fun{k} hk ih m=>by
   rcases((ds M (c6 M hk)).2 _).mp ((bZ M).2.2 k hk ▸ m) with m0| ⟨u,v,hu,hv,e⟩| ⟨u,v,hu,hv,e⟩
   · exact ih m0
   · exact aD (dD M hi ha ⟨_,hu⟩ ⟨_,hv⟩ e)
   · obtain⟨_,rfl,rfl⟩:=dI M hi ha ⟨_,hu⟩ ⟨_,hv⟩ e;exact⟨hu,hv⟩
 refine⟨h0,(pq hd).mp (eN M (P:=Q) (ck (fW (bz (lD M (a6 1) (a6 0)) (jt M (a6 1) (jt M (a6 1)
   (bz (b8 M (bH (iv M i a)) (a6 0))
    (bC (b8 M (bH i) (bH (a4 M))) (b8 M (bH a) (a6 1)))))))) fun _=>aQ)
  ((pq (bF M)).mpr (step (bF M) fun m=>aD (h0 m)))
  (fun k hk ih=> (pq (br M hk)).mpr (step (br M hk) fun m=>
   ⟨((pq hk).mp ih m).1,ce M hk ((pq hk).mp ih m).2⟩)) d hd)⟩
private theorem dp(M:bi U R){i j:U}(hi:R i (a4 M)) (hj:R j (a4 M)):aF R (jQ M i j):=
 (bu M _).mp ((gs M).1 i j _ ((bM M i).mpr hi) ((bM M j).mpr hj) ((bh M 0 ⟨_,hi⟩ ⟨_,hj⟩).mpr rfl))
private theorem c7(M:bi U R){i j:U}(hi:R i (a4 M)) (hj:R j (a4 M)):aF R (l7 M i j):=
 (bu M _).mp ((gs M).2.1 i j _ ((bM M i).mpr hi)
  ((bM M j).mpr hj) ((bh M 1 ⟨_,hi⟩ ⟨_,hj⟩).mpr rfl))
private theorem hW(M:bi U R):aF R (jz M):=(bu M _).mp ((gs M).2.2.1 _ _ (bE M)
  ((dP M 2 (bn M)).mpr rfl))
private theorem gz(M:bi U R){a b:U}(ha:aq R a)(hb:aq R b):aF R (hV M a b)↔ (aF R a∧aF R b):=
 ⟨fun h=>by
  obtain⟨d,hd,m⟩:= (bI M _).mp ((bu M _).mpr h);obtain⟨ma,mb⟩:= (g7 M hd ha hb).2 (ce M hd m)
  exact⟨(bu M a).mp ((bI M a).mpr ⟨d,hd,ma⟩),(bu M b).mp ((bI M b).mpr ⟨d,hd,mb⟩)⟩,
  fun⟨fa,fb⟩=> (bu M _).mp ((gs M).2.2.2.1 a b _ ((bu M a).mpr fa) ((bu M b).mpr fb)
   ((bh M 3 ha hb).mpr rfl))⟩
private theorem hZ(M:bi U R){i a:U}(hi:aq R i)(ha:aq R a):aF R (iv M i a)↔ (R i (a4 M)∧aF R a):=
 ⟨fun h=>by
  obtain⟨d,hd,m⟩:= (bI M _).mp ((bu M _).mpr h);obtain⟨mi,ma⟩:= (ix M hd hi ha).2 (ce M hd m)
  exact⟨mi,(bu M a).mp ((bI M a).mpr ⟨d,hd,ma⟩)⟩,fun⟨mi,fa⟩=> (bu M _).mp ((gs M).2.2.2.2 i a _
   ((bM M i).mpr mi) ((bu M a).mpr fa) ((bh M 4 hi ha).mpr rfl))⟩
private theorem gg(M:bi U R){a b:U}(ha:aF R a)(hb:aF R b):
 aF R (hV M a b):= (gz M ha.1 hb.1).mpr ⟨ha,hb⟩
private theorem j6(M:bi U R){i a:U}(hi:R i (a4 M))(ha:aF R a):
 aF R (iv M i a):= (hZ M ⟨_,hi⟩ ha.1).mpr ⟨hi,ha⟩
private theorem dK(M:bi U R){a:U}(ha:aF R a):aF R (ng M a):= (gz M ha.1 (gP M)).mpr ⟨ha,hW M⟩
private theorem gB(M:bi U R){a b:U}(ha:aF R a) (hb:aF R b):aF R (nh M a b):=
 dK M ((gz M ha.1 (gx M hb.1)).mpr ⟨ha,dK M hb⟩)
private theorem oZ(M:bi U R){a b:U}(ha:aF R a) (hb:aF R b):aF R (pl M a b):=
 gB M ((gz M ha.1 hb.1).mpr ⟨ha,hb⟩) ((gz M hb.1 ha.1).mpr ⟨hb,ha⟩)
private theorem gu(M:bi U R){i a:U}(hi:R i (a4 M)) (ha:aF R a):aF R (oY M i a):=
 dK M ((hZ M ⟨_,hi⟩ (gx M ha.1)).mpr ⟨hi,dK M ha⟩)
private theorem jD(M:bi U R){P:U->Prop}(hP:cr M (fun N=>P (N 0)))
 (hm: ∀i j,R i (a4 M)->R j (a4 M)->P (jQ M i j)) (he: ∀i j,R i (a4 M)->R j (a4 M)->P (l7 M i j))
 (hb:P (jz M)) (hi: ∀a b,aF R a->aF R b->P a->P b->P (hV M a b))
 (ha: ∀i a,R i (a4 M)->aF R a->P a->P (iv M i a)): ∀Z,aF R Z->P Z:=by
 obtain⟨C,_,hC⟩:=iP M (dt M) hP
 have hcl:IsFormulaClosed R C:=⟨fun i j t u v ht=>by
   have i':= (bM M i).mp u;have j':= (bM M j).mp v;rw [(bh M 0 ⟨_,i'⟩ ⟨_,j'⟩).mp ht]
   exact(hC _).mpr ⟨(bu M _).mpr (dp M i' j'),hm i j i' j'⟩,fun i j t u v ht=>by
    have i':= (bM M i).mp u;have j':= (bM M j).mp v;rw [(bh M 1 ⟨_,i'⟩ ⟨_,j'⟩).mp ht]
    exact(hC _).mpr ⟨(bu M _).mpr (c7 M i' j'),he i j i' j'⟩,fun e t u ht=>by
    rw [(di M e).mp u]at ht;rw [(dP M 2 (bn M)).mp ht]
    exact(hC _).mpr ⟨(bu M _).mpr (hW M),hb⟩,fun a b t ma mb ht=>by
    obtain⟨fa,pa⟩:= (hC a).mp ma;obtain⟨fb,pb⟩:= (hC b).mp mb
    have fa':= (bu M a).mp fa;have fb':= (bu M b).mp fb;rw [(bh M 3 fa'.1 fb'.1).mp ht]
    exact(hC _).mpr ⟨(bu M _).mpr ((gz M fa'.1 fb'.1).mpr ⟨fa',fb'⟩),hi a b fa' fb' pa pb⟩,
   fun i a t u ma ht=>by
    have i':= (bM M i).mp u;obtain⟨fa,pa⟩:= (hC a).mp ma;have fa':= (bu M a).mp fa
    rw [(bh M 4 ⟨_,i'⟩ fa'.1).mp ht]
    exact(hC _).mpr ⟨(bu M _).mpr ((hZ M ⟨_,i'⟩ fa'.1).mpr ⟨i',fa'⟩),ha i a i' fa' pa⟩⟩
 exact fun Z hφ=> ((hC Z).mp (hφ.2 C hcl)).2
private theorem k3(M:bi U R){t: (Nat->U)->U}(ht:c9 t):cr M (fun N=>aF R (t N)):=
 ck (b8 M ht (bH (eH M))) fun _=>bu M _
private theorem lV(M:bi U R){t: (Nat->U)->U}(ht:c9 t):cr M (fun N=>IsNat R (t N)):=
 ck (b8 M ht (bH (a4 M))) fun _=> (bM M _).symm
private theorem n8(M:bi U R){f: (Nat->U)->U}(hf:c9 f):cr M (fun N=>IsFreeVarClosed R (f N)):=by
 let f5:=bO (bO (bO (bO (bO hf))));let f7:=bO (bO f5);let f6:=bO f5
 exact bC (b7 (b7 (b7 (b7 (b7 (bz (lV M (a6 3)) (bz (lV M (a6 2)) (bz (jC (dX M (a6 4) (a6 3))
    (dX M (a6 4) (a6 2))) (bz (eR M 0 (a6 3) (a6 2) (a6 1))
     (bz (dJ M (a6 4) (a6 1) (a6 0)) (b8 M (a6 0) f5)))))))))))
  (bC (b7 (b7 (b7 (b7 (b7 (bz (lV M (a6 3)) (bz (lV M (a6 2)) (bz (jC (dX M (a6 4) (a6 3))
     (dX M (a6 4) (a6 2))) (bz (eR M 1 (a6 3) (a6 2) (a6 1))
      (bz (dJ M (a6 4) (a6 1) (a6 0)) (b8 M (a6 0) f5)))))))))))
   (bC (b7 (b7 (b7 (b7 (b7 (b7 (b7 (bz (k3 M (a6 5)) (bz (k3 M (a6 4))
      (bz (dJ M (a6 6) (a6 5) (a6 1)) (bz (dJ M (a6 6) (a6 4) (a6 0))
        (bz (jC (b8 M (a6 1) f7) (b8 M (a6 0) f7)) (bz (eR M 3 (a6 5) (a6 4) (a6 3))
          (bz (dJ M (a6 6) (a6 3) (a6 2)) (b8 M (a6 2) f7)))))))))))))))
    (b7 (b7 (b7 (b7 (b7 (b7 (bz (lV M (a6 4)) (bz (k3 M (a6 3)) (bz (eG (dX M (a6 5) (a6 4)))
       (bz (dJ M (a6 5) (a6 3) (a6 0)) (bz (b8 M (a6 0) f6) (bz (eR M 4 (a6 4) (a6 3) (a6 2))
          (bz (dJ M (a6 5) (a6 2) (a6 1)) (b8 M (a6 1) f6))))))))))))))))
private theorem g8(M:bi U R){v a: (Nat->U)->U}(hv:c9 v)(ha:c9 a):cr M (fun N=>aK R (v N) (a N)):=
 bC (lV M hv) (bC (k3 M ha) (b7 (bz (n8 M (a6 0)) (b7 (bz (dJ M (bO (bO hv)) (bO (bO ha)) (a6 0))
    (b8 M (a6 0) (a6 1)))))))
private theorem d5(M:bi U R):(∀v i j,R i (a4 M)->R j (a4 M) → (aK R v (jQ M i j)↔ (v=i∨v=j)))∧
 (∀v i j,R i (a4 M)->R j (a4 M) → (aK R v (l7 M i j)↔ (v=i∨v=j)))∧(∀v, ¬aK R v (jz M))∧
 (∀v a b,aF R a->aF R b → (aK R v (hV M a b)↔ (aK R v a∨aK R v b)))∧(∀v i a,R i (a4 M)->aF R a →
  (aK R v (iv M i a)↔ (R v (a4 M)∧v≠i∧aK R v a))):=by
 rcases iP M (b9 M (bK M) (dt M)) (P:=fun p=> ∃u,R u (a4 M)∧ ∃b,R b (eH M)∧aL R u b p∧aK R u b)
  (cX M (bH (a4 M)) (cX M (bH (eH M)) (bC (dJ M (a6 1) (a6 0) (a6 2))
    (g8 M (a6 1) (a6 0))))) with⟨F0,Gb,D0⟩
 have mF: ∀v a p,aL R v a p->(R p F0↔aK R v a):=fun v a p hp=>
  (D0 p).trans ⟨fun⟨_,u,_,b,_,vz,hf⟩=>by
   obtain⟨rfl,rfl⟩:=bo M hp vz;exact hf,fun hf=>by
    have v':= (bM M v).mp hf.1;have am:= (bu M a).mpr hf.2.1
    exact⟨bB M hp ▸ (bS M (bK M) (dt M)).mpr ⟨v,a,v',am,rfl⟩,v,v',a,am,hp,hf⟩⟩
 have hcl:IsFreeVarClosed R F0:=⟨fun v i j t p hi hj ho ht hp=> (mF v t p hp).mpr
   ⟨ho.elim (· ▸ hi) (· ▸ hj),((bh M 0 ⟨_,(bM M i).mp hi⟩ ⟨_,(bM M j).mp hj⟩).mp ht).symm ▸
    dp M ((bM M i).mp hi) ((bM M j).mp hj),
    fun F c q hq=>bB M hq ▸ bB M hp ▸ c.1 v i j t p hi hj ho ht hp⟩,
   fun v i j t p hi hj ho ht hp=> (mF v t p hp).mpr
    ⟨ho.elim (· ▸ hi) (· ▸ hj),((bh M 1 ⟨_,(bM M i).mp hi⟩ ⟨_,(bM M j).mp hj⟩).mp ht).symm ▸
     c7 M ((bM M i).mp hi) ((bM M j).mp hj),
     fun F c q hq=>bB M hq ▸ bB M hp ▸ c.2.1 v i j t p hi hj ho ht hp⟩,
   fun v a b t p p1 p2 ha hb h1 h2 ho ht hp=>by
    have ho':=ho.elim (aR ∘ (mF v a p1 h1).mp) (aU ∘ (mF v b p2 h2).mp)
    exact(mF v t p hp).mpr ⟨ho'.elim And.left And.left,
     ((bh M 3 ha.1 hb.1).mp ht).symm ▸ (gz M ha.1 hb.1).mpr ⟨ha,hb⟩,
     fun F c q hq=>bB M hq ▸ bB M hp ▸ c.2.2.1 v a b t p p1 p2 ha hb h1 h2
       (ho'.elim (fun f=>aR (f.2.2 F c p1 h1)) (fun f=>aU (f.2.2 F c p2 h2))) ht hp⟩,
   fun v i a t p p1 hi ha ne h1 m1 ht hp=>by
    have f1:= (mF v a p1 h1).mp m1;have i':= (bM M i).mp hi
    exact(mF v t p hp).mpr ⟨f1.1,((bh M 4 ⟨_,i'⟩ ha.1).mp ht).symm ▸
     (hZ M ⟨_,i'⟩ ha.1).mpr ⟨i',ha⟩,fun F c q hq=>bB M hq ▸ bB M hp ▸
      c.2.2.2 v i a t p p1 hi ha ne h1 (f1.2.2 F c p1 h1) ht hp⟩⟩
 have w5: ∀v χ,aK R v χ →
  ((∃i j,R i (a4 M)∧R j (a4 M)∧ (v=i∨v=j)∧χ=jQ M i j)∨
   (∃i j,R i (a4 M)∧R j (a4 M)∧ (v=i∨v=j)∧χ=l7 M i j)∨(∃a b,aF R a∧aF R b∧
    (aK R v a∨aK R v b)∧χ=hV M a b)∨(∃i a,R i (a4 M)∧aF R a∧v≠i∧aK R v a∧χ=iv M i a)):=fun v χ hf=>
  aB fun hn=>by
   have hv:= (bM M v).mp hf.1;let q0:=dc M v χ
   have qs:=bt M ⟨_,hv⟩ hf.2.1.1;let F1:=nL M F0 (lQ M q0);have _:=Gb
   have mk: ∀ {u t q},aL R u t q->R q F0->(u=v->t=χ->False)->R q F1:=
    fun hq m ne=> (fz M).mpr ⟨m,fun s=>by
     obtain⟨e1,e2⟩:=bo M ((dq M qs).mp s ▸ hq) (a8 M ⟨_,hv⟩ hf.2.1.1);exact ne e1 e2⟩
   have c1:IsFreeVarClosed R F1:=
    ⟨fun u i j t q hi hj ho ht hq=>mk hq (hcl.1 u i j t q hi hj ho ht hq) fun e1 e2=>
     hn (aR ⟨i,j,(bM M i).mp hi,(bM M j).mp hj,e1 ▸ ho,e2.symm.trans
      ((bh M 0 ⟨_,(bM M i).mp hi⟩ ⟨_,(bM M j).mp hj⟩).mp ht)⟩),
     fun u i j t q hi hj ho ht hq=>mk hq (hcl.2.1 u i j t q hi hj ho ht hq) fun e1 e2=>
      hn (aU (aR ⟨i,j,(bM M i).mp hi,(bM M j).mp hj,e1 ▸ ho,
       e2.symm.trans ((bh M 1 ⟨_,(bM M i).mp hi⟩ ⟨_,(bM M j).mp hj⟩).mp ht)⟩)),
     fun u a b t q q1 q2 ha hb h1 h2 ho ht hq=>by
      have o':=ho.elim (fun m=>aR ((fz M).mp m).1)
       (fun m=>aU ((fz M).mp m).1)
      exact mk hq (hcl.2.2.1 u a b t q q1 q2 ha hb h1 h2 o' ht hq) fun e1 e2=>
       hn (aU (aU (aR ⟨a,b,ha,hb,e1 ▸ o'.elim (aR ∘ (mF u a q1 h1).mp) (aU ∘ (mF u b q2 h2).mp),
        e2.symm.trans ((bh M 3 ha.1 hb.1).mp ht)⟩))),fun u i a t q q1 hi ha ne h1 m1 ht hq=>by
      have m':= ((fz M).mp m1).1;have i':= (bM M i).mp hi
      exact mk hq (hcl.2.2.2 u i a t q q1 hi ha ne h1 m' ht hq) fun e1 e2=>
       hn (aU (aU (aU ⟨i,a,i',ha,e1 ▸ ne,e1 ▸ (mF u a q1 h1).mp m',
        e2.symm.trans ((bh M 4 ⟨_,i'⟩ ha.1).mp ht)⟩)))⟩
   exact((fz M).mp (hf.2.2 F1 c1 q0 (a8 M ⟨_,hv⟩ hf.2.1.1))).2 ((dq M qs).mpr rfl)
 refine⟨fun v i j hi hj=> ⟨fun h=>?_,fun ho=>?_⟩,fun v i j hi hj=> ⟨fun h=>?_,fun ho=>?_⟩,
  fun v h=>?_,fun v a b ha hb=> ⟨fun h=>?_,fun ho=>?_⟩,
  fun v i a hi ha=> ⟨fun h=>?_,fun⟨hv,ne,h⟩=>?_⟩⟩
 · rcases w5 v _ h with⟨a,b,ha,hb,o,e⟩| ⟨_,_,ha,hb,_,e⟩| ⟨_,_,ha,hb,_,e⟩| ⟨_,_,ha,hb,_,_,e⟩
   · obtain⟨_,rfl,rfl⟩:=dI M ⟨_,hi⟩ ⟨_,hj⟩ ⟨_,ha⟩ ⟨_,hb⟩ e;exact o
   · exact aD (dD M ⟨_,hi⟩ ⟨_,hj⟩ ⟨_,ha⟩ ⟨_,hb⟩ e)
   · exact aD (dD M ⟨_,hi⟩ ⟨_,hj⟩ ha.1 hb.1 e)
   · exact aD (dD M ⟨_,hi⟩ ⟨_,hj⟩ ⟨_,ha⟩ hb.1 e)
 · have hv:R v (a4 M):=ho.elim (· ▸ hi) (· ▸ hj)
   exact(mF v _ _ (a8 M ⟨_,hv⟩ (iQ M ⟨_,hi⟩ ⟨_,hj⟩))).mp
    (hcl.1 v i j _ _ ((bM M i).mpr hi) ((bM M j).mpr hj) ho ((bh M 0 ⟨_,hi⟩ ⟨_,hj⟩).mpr rfl)
     (a8 M ⟨_,hv⟩ (iQ M ⟨_,hi⟩ ⟨_,hj⟩)))
 · rcases w5 v _ h with⟨_,_,ha,hb,_,e⟩| ⟨a,b,ha,hb,o,e⟩| ⟨_,_,ha,hb,_,e⟩| ⟨_,_,ha,hb,_,_,e⟩
   · exact aD (dD M ⟨_,hi⟩ ⟨_,hj⟩ ⟨_,ha⟩ ⟨_,hb⟩ e)
   · obtain⟨_,rfl,rfl⟩:=dI M ⟨_,hi⟩ ⟨_,hj⟩ ⟨_,ha⟩ ⟨_,hb⟩ e;exact o
   · exact aD (dD M ⟨_,hi⟩ ⟨_,hj⟩ ha.1 hb.1 e)
   · exact aD (dD M ⟨_,hi⟩ ⟨_,hj⟩ ⟨_,ha⟩ hb.1 e)
 · have hv:R v (a4 M):=ho.elim (· ▸ hi) (· ▸ hj)
   exact(mF v _ _ (a8 M ⟨_,hv⟩ (jR M ⟨_,hi⟩ ⟨_,hj⟩))).mp
    (hcl.2.1 v i j _ _ ((bM M i).mpr hi) ((bM M j).mpr hj) ho ((bh M 1 ⟨_,hi⟩ ⟨_,hj⟩).mpr rfl)
     (a8 M ⟨_,hv⟩ (jR M ⟨_,hi⟩ ⟨_,hj⟩)))
 · rcases w5 v _ h with⟨_,_,ha,hb,_,e⟩| ⟨_,_,ha,hb,_,e⟩| ⟨_,_,ha,hb,_,e⟩| ⟨_,_,ha,hb,_,_,e⟩
   · exact dY M (by omega) ⟨_,ha⟩ ⟨_,hb⟩ (bn M) e.symm
   · exact dY M (by omega) ⟨_,ha⟩ ⟨_,hb⟩ (bn M) e.symm
   · exact dY M (by omega) ha.1 hb.1 (bn M) e.symm
   · exact dY M (by omega) ⟨_,ha⟩ hb.1 (bn M) e.symm
 · rcases w5 v _ h with⟨_,_,hu,hw,_,e⟩| ⟨_,_,hu,hw,_,e⟩| ⟨u,w,hu,hw,o,e⟩| ⟨_,_,hu,hw,_,_,e⟩
   · exact aD (dD M ha.1 hb.1 ⟨_,hu⟩ ⟨_,hw⟩ e)
   · exact aD (dD M ha.1 hb.1 ⟨_,hu⟩ ⟨_,hw⟩ e)
   · obtain⟨_,rfl,rfl⟩:=dI M ha.1 hb.1 hu.1 hw.1 e;exact o
   · exact aD (dD M ha.1 hb.1 ⟨_,hu⟩ hw.1 e)
 · have hv:= (bM M v).mp (ho.elim And.left And.left)
   have pa:=a8 M ⟨_,hv⟩ ha.1;have pb:=a8 M ⟨_,hv⟩ hb.1;have pt:=a8 M ⟨_,hv⟩ (gd M ha.1 hb.1)
   exact(mF v _ _ pt).mp (hcl.2.2.1 v a b _ _ _ _ ha hb pa pb
    (ho.elim (aR ∘ (mF v a _ pa).mpr) (aU ∘ (mF v b _ pb).mpr))
    ((bh M 3 ha.1 hb.1).mpr rfl) pt)
 · rcases w5 v _ h with⟨_,_,hu,hw,_,e⟩| ⟨_,_,hu,hw,_,e⟩| ⟨_,_,hu,hw,_,e⟩| ⟨u,w,hu,hw,ne,f,e⟩
   · exact aD (dD M ⟨_,hi⟩ ha.1 ⟨_,hu⟩ ⟨_,hw⟩ e)
   · exact aD (dD M ⟨_,hi⟩ ha.1 ⟨_,hu⟩ ⟨_,hw⟩ e)
   · exact aD (dD M ⟨_,hi⟩ ha.1 hu.1 hw.1 e)
   · obtain⟨_,rfl,rfl⟩:=dI M ⟨_,hi⟩ ha.1 ⟨_,hu⟩ hw.1 e;exact⟨(bM M v).mp h.1,ne,f⟩
 · have pa:=a8 M ⟨_,hv⟩ ha.1;have pt:=a8 M ⟨_,hv⟩ (iU M ⟨_,hi⟩ ha.1)
   exact(mF v _ _ pt).mp (hcl.2.2.2 v i a _ _ _ ((bM M i).mpr hi) ha ne pa
    ((mF v a _ pa).mpr h) ((bh M 4 ⟨_,hi⟩ ha.1).mpr rfl) pt)
private theorem lw(M:bi U R){Z:U}(hφ:aF R Z): ∃b,R b (a4 M)∧ ∀v,aK R v Z->R v b:=by
 have oc:=d5 M
 have IW: ∀i j,R i (a4 M)->R j (a4 M) →
  ∃b,R b (a4 M)∧ ∀v,(v=i∨v=j)->R v b:=fun i j hi hj=>by
  obtain⟨ho,l1,l2⟩:=eE M (bA M hi) (bA M hj)
  have hm:R (dL M i j) (a4 M):=by
   dsimp [dL];by_cases c:R i j
   · rwa [bG c]
   · rwa [bQ c]
  exact⟨bf M (dL M i j),br M hm,fun v o=> (a5 M ho.1).mpr (o.elim (· ▸ l1) (· ▸ l2))⟩
 exact jD M (P:=fun Z=> ∃b,R b (a4 M)∧ ∀v,aK R v Z->R v b) (cX M (bH (a4 M))
   (b7 (bz (g8 M (a6 0) (a6 2)) (b8 M (a6 0) (a6 1)))))
  (fun i j hi hj=>let⟨b,hb,H⟩:=IW i j hi hj
   ⟨b,hb,fun v f=>H v ((oc.1 v i j hi hj).mp f)⟩)
  (fun i j hi hj=>let⟨b,hb,H⟩:=IW i j hi hj
   ⟨b,hb,fun v f=>H v ((oc.2.1 v i j hi hj).mp f)⟩)
  ⟨_,bF M,fun v f=>aD (oc.2.2.1 v f)⟩
  (fun a c ha hc ⟨qd,h1,H1⟩ ⟨qj,h2,H2⟩=>by
   obtain⟨ho,l1,l2⟩:=eE M (bA M h1) (bA M h2)
   have hm:R (dL M qd qj) (a4 M):=by
    dsimp [dL];by_cases c:R qd qj
    · rwa [bG c]
    · rwa [bQ c]
   exact⟨_,hm,fun v f=> ((oc.2.2.2.1 v a c ha hc).mp f).elim
    (iB ho l1 v ∘ H1 v) (iB ho l2 v ∘ H2 v)⟩)
  (fun i a hi ha ⟨b,hb,H⟩=> ⟨b,hb,fun v f=>H v ((oc.2.2.2.2 v i a hi ha).mp f).2.2⟩) Z hφ
private def c8(i j v:U):U:=gk (v=i) (fun _=>j) (fun _=>gk (v=j) (fun _=>i) (fun _=>v))
private theorem kd(i j:U):c8 i j i=j:=bG rfl
private theorem jW(i j:U):c8 i j j=i:=by
 by_cases h:j=i
 · subst h;exact bG rfl
 · dsimp [c8];rw [bQ h,bG rfl]
private theorem jX{i j v:U}(h1:v≠i)(h2:v≠j):c8 i j v=v:=by dsimp [c8];rw [bQ h1,bQ h2]
private theorem eU(i j v:U):c8 i j (c8 i j v)=v:=by
 by_cases h1:v=i
 · subst h1;rw [kd,jW]
 · by_cases h2:v=j
   · subst h2;rw [jW,kd]
   · rw [jX h1 h2,jX h1 h2]
private theorem n9{i j u v:U}(h:c8 i j u=c8 i j v):u=v:=by
 have:=congrArg (c8 i j) h;rwa [eU,eU]at this
private theorem cy{M:bi U R}{i j v:U}(hi:R i (a4 M)) (hj:R j (a4 M)) (hv:R v (a4 M)):
 R (c8 i j v) (a4 M):=by
 by_cases h1:v=i
 · subst h1;rwa [kd]
 · by_cases h2:v=j
   · subst h2;rwa [jW]
   · rwa [jX h1 h2]
private theorem l8(M:bi U R)(i j:U){u v: (Nat->U)->U}
 (hu:c9 u) (hv:c9 v):cr M (fun N=>v N=c8 i j (u N)):=ck (bC (bz (dX M hu (bH i)) (dX M hv (bH j)))
  (bC (bz (bC (eG (dX M hu (bH i))) (dX M hu (bH j))) (dX M hv (bH i)))
   (bz (bC (eG (dX M hu (bH i))) (eG (dX M hu (bH j)))) (dX M hv hu)))) fun N=>by
  by_cases h1:u N=i
  · simp [h1,kd]
  · by_cases h2:u N=j
    · subst h2;simp [h1,jW]
    · simp [h1,h2,jX h1 h2]
private def lx(M:bi U R)(i j S:U):Prop:=(∀u v,R u (a4 M)->R v (a4 M) →
  au R S (jQ M u v) (jQ M (c8 i j u) (c8 i j v)))∧(∀u v,R u (a4 M)->R v (a4 M) →
  au R S (l7 M u v) (l7 M (c8 i j u) (c8 i j v)))∧au R S (jz M) (jz M)∧
 (∀a b a' b',aF R a->aF R b->aF R a'->aF R b' →
  au R S a a'->au R S b b'->au R S (hV M a b) (hV M a' b'))∧(∀u a a',R u (a4 M)->aF R a->aF R a' →
  au R S a a'->au R S (iv M u a) (iv M (c8 i j u) a'))
private theorem oL(M:bi U R){i j:U}(hi:R i (a4 M)) (hj:R j (a4 M)) {s: (Nat->U)->U} (hs:c9 s):
 cr M (fun N=>lx M i j (s N)):=by
 let w:=a4 M;let F:=eH M
 have IX: ∀k,cr M (fun N=> ∀u v,R u w->R v w →
  au R (s N) (eV M k u v) (eV M k (c8 i j u) (c8 i j v))):=
  fun k=>ck (ci M (bH w) (ci M (bH w) (b7 (b7 (b7 (b7
   (bz (l8 M i j (a6 5) (a6 3)) (bz (l8 M i j (a6 4) (a6 2)) (bz (eR M k (a6 5) (a6 4) (a6 1))
     (bz (eR M k (a6 3) (a6 2) (a6 0)) (bw M (bO (bO (bO (bO (bO (bO hs))))))
       (a6 1) (a6 0)))))))))))) fun _=>⟨fun H u v hu hv=>H u hu v hv _ _ _ _ rfl rfl
    ((bh M k ⟨_,hu⟩ ⟨_,hv⟩).mpr rfl)
    ((bh M k ⟨_,cy hi hj hu⟩ ⟨_,cy hi hj hv⟩).mpr rfl),fun H u hu v hv _ _ _ _ eu ev t1 t2=>by
     dsimp [ca]at eu ev t1 t2 ⊢;rw [eu,ev]at t2
     rw [(bh M k ⟨_,hu⟩ ⟨_,hv⟩).mp t1,(bh M k ⟨_,cy hi hj hu⟩ ⟨_,cy hi hj hv⟩).mp t2]
     exact H u v hu hv⟩
 exact bC (IX 0) (bC (IX 1) (bC (bw M hs (bH (jz M)) (bH (jz M))) (bC
   (ck (ci M (bH F) (ci M (bH F) (ci M (bH F) (ci M (bH F)
    (bz (bw M (bO (bO (bO (bO hs)))) (a6 3) (a6 1)) (bz (bw M (bO (bO (bO (bO hs)))) (a6 2) (a6 0))
      (b7 (b7 (bz (eR M 3 (a6 5) (a6 4) (a6 1)) (bz (eR M 3 (a6 3) (a6 2) (a6 0))
        (bw M (bO (bO (bO (bO (bO (bO hs)))))) (a6 1) (a6 0)))))))))))) fun _=>
    ⟨fun H a b a' b' fa fb fa' fb' ma mb=>H a ((bu M a).mpr fa) b ((bu M b).mpr fb)
      a' ((bu M a').mpr fa') b' ((bu M b').mpr fb') ma mb _ _
      ((bh M 3 fa.1 fb.1).mpr rfl) ((bh M 3 fa'.1 fb'.1).mpr rfl),
     fun H a ha b hb a' qh b' rL ma mb _ _ t1 t2=>by
      rw [(bh M 3 ⟨_,ha⟩ ⟨_,hb⟩).mp t1,(bh M 3 ⟨_,qh⟩ ⟨_,rL⟩).mp t2]
      exact H a b a' b' ((bu M a).mp ha) ((bu M b).mp hb)
       ((bu M a').mp qh) ((bu M b').mp rL) ma mb⟩)
   (ck (ci M (bH w) (ci M (bH F) (ci M (bH F) (bz (bw M (bO (bO (bO hs))) (a6 1) (a6 0))
     (b7 (b7 (b7 (bz (l8 M i j (a6 5) (a6 2)) (bz (eR M 4 (a6 5) (a6 4) (a6 1))
       (bz (eR M 4 (a6 2) (a6 3) (a6 0)) (bw M (bO (bO (bO (bO (bO (bO hs))))))
         (a6 1) (a6 0)))))))))))) fun _=>⟨fun H u a a' hu fa fa' ma=>
     H u hu a ((bu M a).mpr fa) a' ((bu M a').mpr fa') ma _ _ _ rfl ((bh M 4 ⟨_,hu⟩ fa.1).mpr rfl)
      ((bh M 4 ⟨_,cy hi hj hu⟩ fa'.1).mpr rfl),fun H u hu a ha a' qh ma _ _ _ eu t1 t2=>by
      dsimp [ca]at eu t1 t2 ⊢;rw [eu]at t2
      rw [(bh M 4 ⟨_,hu⟩ ⟨_,ha⟩).mp t1,(bh M 4 ⟨_,cy hi hj hu⟩ ⟨_,qh⟩).mp t2]
      exact H u a a' hu ((bu M a).mp ha) ((bu M a').mp qh) ma⟩))))
private theorem j9(M:bi U R){i j:U}(hi:R i (a4 M)) (hj:R j (a4 M)): ∃G,ay R G (eH M) (eH M)∧
  (∀d Z,R d (a4 M)->R Z (bJ M d)->R (aY M G Z) (bJ M d))∧(∀u v,R u (a4 M)->R v (a4 M) →
   aY M G (jQ M u v)=jQ M (c8 i j u) (c8 i j v))∧(∀u v,R u (a4 M)->R v (a4 M) →
   aY M G (l7 M u v)=l7 M (c8 i j u) (c8 i j v))∧aY M G (jz M)=jz M∧(∀a b,aF R a->aF R b →
   aY M G (hV M a b)=hV M (aY M G a) (aY M G b))∧(∀u a,R u (a4 M)->aF R a →
   aY M G (iv M u a)=iv M (c8 i j u) (aY M G a)):=by
 have hp:=b9 M (dt M) (dt M)
 rcases iP M hp (P:=fun z=> ∀S,aq R S->lx M i j S->R z S)
  (fW (bz (oL M hi hj (a6 0)) (b8 M (a6 1) (a6 0))))
  with⟨G,IY,hG⟩
 have mG: ∀ {a b},aF R a->aF R b →
  (au R G a b↔ ∀S,aq R S->lx M i j S->au R S a b):=fun{a b} fa fb=>
  (dg M fa.1 fb.1).trans ((hG _).trans ⟨fun⟨_,H⟩ S s c=>⟨_,a8 M fa.1 fb.1,H S s c⟩,
   fun H=> ⟨(bS M (dt M) (dt M)).mpr ⟨a,b,(bu M a).mpr fa,(bu M b).mpr fb,rfl⟩,
    fun S s c=>let⟨_,p,m⟩:=H S s c;bB M p ▸ m⟩⟩)
 have hcl:lx M i j G:=⟨fun u v hu hv=> (mG (dp M hu hv)
   (dp M (cy hi hj hu) (cy hi hj hv))).mpr fun _ _ c=>c.1 u v hu hv,
   fun u v hu hv=> (mG (c7 M hu hv)
    (c7 M (cy hi hj hu) (cy hi hj hv))).mpr fun _ _ c=>c.2.1 u v hu hv,
   (mG (hW M) (hW M)).mpr fun _ _ c=>c.2.2.1,
   fun a b a' b' fa fb fa' fb' ma mb=> (mG ((gz M fa.1 fb.1).mpr ⟨fa,fb⟩)
    ((gz M fa'.1 fb'.1).mpr ⟨fa',fb'⟩)).mpr fun S s c=>
    c.2.2.2.1 a b a' b' fa fb fa' fb' ((mG fa fa').mp ma S s c) ((mG fb fb').mp mb S s c),
   fun u a a' hu fa fa' ma=> (mG ((hZ M ⟨_,hu⟩ fa.1).mpr ⟨hu,fa⟩)
    ((hZ M ⟨_,cy hi hj hu⟩ fa'.1).mpr ⟨cy hi hj hu,fa'⟩)).mpr
    fun S s c=>c.2.2.2.2 u a a' hu fa fa' ((mG fa fa').mp ma S s c)⟩
 have w5: ∀ {a c},aF R a->aF R c->au R G a c →
  ((∃u v,R u (a4 M)∧R v (a4 M)∧a=jQ M u v∧c=jQ M (c8 i j u) (c8 i j v))∨
   (∃u v,R u (a4 M)∧R v (a4 M)∧a=l7 M u v∧c=l7 M (c8 i j u) (c8 i j v))∨(a=jz M∧c=jz M)∨
   (∃p q p' q',aF R p∧aF R q∧aF R p'∧aF R q'∧au R G p p'∧au R G q q'∧a=hV M p q∧c=hV M p' q')∨
   (∃u p p',R u (a4 M)∧aF R p∧aF R p'∧au R G p p'∧a=iv M u p∧c=iv M (c8 i j u) p')):=
  fun{a c} fa fc hm=>aB fun hn=>by
   let q0:=dc M a c;have qs:=bt M fa.1 fc.1;let S:=nL M G (lQ M q0)
   have mk: ∀ {x y},aq R x->aq R y->au R G x y →
    (x=a->y=c->False)->au R S x y:=fun sx sy m ne=>
    (dg M sx sy).mpr ((fz M).mpr ⟨(dg M sx sy).mp m,fun s=>by
     obtain⟨e1,e2⟩:=fZ M sx sy fa.1 fc.1 ((dq M qs).mp s);exact ne e1 e2⟩)
   have un: ∀ {x y},au R S x y->au R G x y:=fun⟨p,hp',m⟩=> ⟨p,hp',((fz M).mp m).1⟩
   have sc:lx M i j S:=⟨fun u v hu hv=>mk (iQ M ⟨_,hu⟩ ⟨_,hv⟩)
     (iQ M ⟨_,cy hi hj hu⟩ ⟨_,cy hi hj hv⟩) (hcl.1 u v hu hv)
     fun e1 e2=>hn (aR ⟨u,v,hu,hv,e1.symm,e2.symm⟩),fun u v hu hv=>mk (jR M ⟨_,hu⟩ ⟨_,hv⟩)
      (jR M ⟨_,cy hi hj hu⟩ ⟨_,cy hi hj hv⟩) (hcl.2.1 u v hu hv)
      fun e1 e2=>hn (aU (aR ⟨u,v,hu,hv,e1.symm,e2.symm⟩)),mk (gP M) (gP M) hcl.2.2.1
      fun e1 e2=>hn (aU (aU (aR ⟨e1.symm,e2.symm⟩))),
     fun p q p' q' fp fq fp' fq' m1 m2=>mk (gd M fp.1 fq.1)
      (gd M fp'.1 fq'.1) (hcl.2.2.2.1 p q p' q' fp fq fp' fq' (un m1) (un m2))
      fun e1 e2=>hn (aU (aU (aU (aR ⟨p,q,p',q',fp,fq,fp',fq',un m1,un m2,e1.symm,e2.symm⟩)))),
     fun u p p' hu fp fp' m1=>mk (iU M ⟨_,hu⟩ fp.1)
      (iU M ⟨_,cy hi hj hu⟩ fp'.1) (hcl.2.2.2.2 u p p' hu fp fp' (un m1))
      fun e1 e2=>hn (aU (aU (aU (aU ⟨u,p,p',hu,fp,fp',un m1,e1.symm,e2.symm⟩))))⟩
   obtain⟨q,hq,mq⟩:= (mG fa fc).mp hm S (lk M _ IY) sc
   exact((fz M).mp mq).2 ((dq M qs).mpr (bB M hq))
 have CL: ∀ {a b},au R G a b->aF R b:=fun⟨p,hp',m⟩=>by
  rcases(bS M (dt M) (dt M)).mp ((hG p).mp m).1 with
   ⟨u,v,hu,hv,rfl⟩
  exact(bu M _).mp ((bo M hp' (a8 M ⟨_,hu⟩ ⟨_,hv⟩)).2.symm ▸ hv)
 have uq: ∀Z,aF R Z → ∀x y,au R G Z x->au R G Z y->x=y:=
  jD M (b7 (b7 (bz (bw M (bH G) (a6 2) (a6 1))
   (bz (bw M (bH G) (a6 2) (a6 0)) (dX M (a6 1) (a6 0))))))
   (fun u v hu hv x y mx my=>by
    have f: ∀ {z},au R G (jQ M u v) z →
     z=jQ M (c8 i j u) (c8 i j v):=fun m=>by
     rcases w5 (dp M hu hv) (CL m) m with⟨a,b,ha,hb,e,rfl⟩|
      ⟨_,_,ha,hb,e,_⟩| ⟨e,_⟩| ⟨_,_,_,_,ha,hb,_,_,_,_,e,_⟩|
      ⟨_,_,_,ha,hb,_,_,e,_⟩
     · obtain⟨_,rfl,rfl⟩:=dI M ⟨_,hu⟩ ⟨_,hv⟩ ⟨_,ha⟩ ⟨_,hb⟩ e;rfl
     · exact aD (dD M ⟨_,hu⟩ ⟨_,hv⟩ ⟨_,ha⟩ ⟨_,hb⟩ e)
     · exact aD (dY M (by omega) ⟨_,hu⟩ ⟨_,hv⟩ (bn M) e)
     · exact aD (dD M ⟨_,hu⟩ ⟨_,hv⟩ ha.1 hb.1 e)
     · exact aD (dD M ⟨_,hu⟩ ⟨_,hv⟩ ⟨_,ha⟩ hb.1 e)
    exact(f mx).trans (f my).symm)
   (fun u v hu hv x y mx my=>by
    have f: ∀ {z},au R G (l7 M u v) z →
     z=l7 M (c8 i j u) (c8 i j v):=fun m=>by
     rcases w5 (c7 M hu hv) (CL m) m with⟨_,_,ha,hb,e,_⟩|
      ⟨a,b,ha,hb,e,rfl⟩| ⟨e,_⟩| ⟨_,_,_,_,ha,hb,_,_,_,_,e,_⟩|
      ⟨_,_,_,ha,hb,_,_,e,_⟩
     · exact aD (dD M ⟨_,hu⟩ ⟨_,hv⟩ ⟨_,ha⟩ ⟨_,hb⟩ e)
     · obtain⟨_,rfl,rfl⟩:=dI M ⟨_,hu⟩ ⟨_,hv⟩ ⟨_,ha⟩ ⟨_,hb⟩ e;rfl
     · exact aD (dY M (by omega) ⟨_,hu⟩ ⟨_,hv⟩ (bn M) e)
     · exact aD (dD M ⟨_,hu⟩ ⟨_,hv⟩ ha.1 hb.1 e)
     · exact aD (dD M ⟨_,hu⟩ ⟨_,hv⟩ ⟨_,ha⟩ hb.1 e)
    exact(f mx).trans (f my).symm)
   (fun x y mx my=>by
    have f: ∀ {z},au R G (jz M) z->z=jz M:=fun m=>by
     rcases w5 (hW M) (CL m) m with⟨_,_,ha,hb,e,_⟩|
      ⟨_,_,ha,hb,e,_⟩| ⟨_,rfl⟩| ⟨_,_,_,_,ha,hb,_,_,_,_,e,_⟩|
      ⟨_,_,_,ha,hb,_,_,e,_⟩
     · exact aD (dY M (by omega) ⟨_,ha⟩ ⟨_,hb⟩ (bn M) e.symm)
     · exact aD (dY M (by omega) ⟨_,ha⟩ ⟨_,hb⟩ (bn M) e.symm)
     · rfl
     · exact aD (dY M (by omega) ha.1 hb.1 (bn M) e.symm)
     · exact aD (dY M (by omega) ⟨_,ha⟩ hb.1 (bn M) e.symm)
    exact(f mx).trans (f my).symm)
   (fun a b fa fb ia ib x y mx my=>by
    have f: ∀ {z},au R G (hV M a b) z →
     ∃a' b',au R G a a'∧au R G b b'∧z=hV M a' b':=fun m=>by
     rcases w5 ((gz M fa.1 fb.1).mpr ⟨fa,fb⟩) (CL m) m with
      ⟨_,_,hu,hv,e,_⟩| ⟨_,_,hu,hv,e,_⟩| ⟨e,_⟩|
      ⟨p,q,p',q',hp,hq,_,_,m1,m2,e,rfl⟩| ⟨_,_,_,hu,hv,_,_,e,_⟩
     · exact aD (dD M fa.1 fb.1 ⟨_,hu⟩ ⟨_,hv⟩ e)
     · exact aD (dD M fa.1 fb.1 ⟨_,hu⟩ ⟨_,hv⟩ e)
     · exact aD (dY M (by omega) fa.1 fb.1 (bn M) e)
     · obtain⟨_,rfl,rfl⟩:=dI M fa.1 fb.1 hp.1 hq.1 e;exact⟨p',q',m1,m2,rfl⟩
     · exact aD (dD M fa.1 fb.1 ⟨_,hu⟩ hv.1 e)
    obtain⟨a1,b1,m1,n1,rfl⟩:=f mx;obtain⟨a2,b2,m2,n2,rfl⟩:=f my;rw [ia a1 a2 m1 m2,ib b1 b2 n1 n2])
   (fun u a hu fa ia x y mx my=>by
    have f: ∀ {z},au R G (iv M u a) z →
     ∃a',au R G a a'∧z=iv M (c8 i j u) a':=fun m=>by
     rcases w5 ((hZ M ⟨_,hu⟩ fa.1).mpr ⟨hu,fa⟩) (CL m) m with
      ⟨_,_,hw,hv,e,_⟩| ⟨_,_,hw,hv,e,_⟩| ⟨e,_⟩|
      ⟨_,_,_,_,hw,hv,_,_,_,_,e,_⟩| ⟨w,p,p',hw,hp,_,m1,e,rfl⟩
     · exact aD (dD M ⟨_,hu⟩ fa.1 ⟨_,hw⟩ ⟨_,hv⟩ e)
     · exact aD (dD M ⟨_,hu⟩ fa.1 ⟨_,hw⟩ ⟨_,hv⟩ e)
     · exact aD (dY M (by omega) ⟨_,hu⟩ fa.1 (bn M) e)
     · exact aD (dD M ⟨_,hu⟩ fa.1 hw.1 hv.1 e)
     · obtain⟨_,rfl,rfl⟩:=dI M ⟨_,hu⟩ fa.1 ⟨_,hw⟩ hp.1 e;exact⟨p',m1,rfl⟩
    obtain⟨a1,m1,rfl⟩:=f mx;obtain⟨a2,m2,rfl⟩:=f my;rw [ia a1 a2 m1 m2])
 have IZ: ∀d,R d (a4 M) → ∀Z,R Z (bJ M d) →
  ∃ψ,R ψ (bJ M d)∧au R G Z ψ:=fun d hd=>(de M hd (fun X=> ∀Z,R Z X → ∃ψ,R ψ X∧au R G Z ψ)).mp
   (eN M (P:=fun d=> ∀X,au R (e9 M) d X → ∀Z,R Z X → ∃ψ,R ψ X∧au R G Z ψ)
    (jt M (a6 0) (ci M (a6 0) (cX M (a6 1) (bw M (bH G) (a6 1) (a6 0)))))
    ((de M (bF M) _).mpr fun Z m=>by
     rw [(bZ M).2.1]at m ⊢;rcases((cO M).2 Z).mp m with⟨u,v,hu,hv,rfl⟩| ⟨u,v,hu,hv,rfl⟩|rfl
     · exact⟨_,((cO M).2 _).mpr (aR ⟨_,_,cy hi hj hu,cy hi hj hv,rfl⟩),hcl.1 u v hu hv⟩
     · exact⟨_,((cO M).2 _).mpr (aU (aR ⟨_,_,cy hi hj hu,cy hi hj hv,rfl⟩)),hcl.2.1 u v hu hv⟩
     · exact⟨_,((cO M).2 _).mpr (aU (aU rfl)),hcl.2.2.1⟩)
    (fun k hk ih=> (de M (br M hk) _).mpr fun Z m=>by
     have rY:= (de M hk _).mp ih
     have fi: ∀ {z},R z (bJ M k)->aF R z:=fun hz=>(bu M _).mp ((bI M _).mpr ⟨k,hk,hz⟩)
     rcases((ds M (c6 M hk)).2 Z).mp
      ((bZ M).2.2 k hk ▸ m) with m0| ⟨a,b,ha,hb,rfl⟩| ⟨u,a,hu,ha,rfl⟩
     · obtain⟨ψ,qF,mg⟩:=rY Z m0;exact⟨ψ,ce M hk qF,mg⟩
     · obtain⟨a',qh,ma⟩:=rY a ha;obtain⟨b',rL,mb⟩:=rY b hb
       exact⟨_,(bZ M).2.2 k hk ▸ ((ds M (c6 M hk)).2 _).mpr (aU (aR ⟨a',b',qh,rL,rfl⟩)),
        hcl.2.2.2.1 a b a' b' (fi ha) (fi hb) (fi qh) (fi rL) ma mb⟩
     · obtain⟨a',qh,ma⟩:=rY a ha
       exact⟨_,(bZ M).2.2 k hk ▸ ((ds M (c6 M hk)).2 _).mpr (aU (aU ⟨_,a',cy hi hj hu,qh,rfl⟩)),
        hcl.2.2.2.2 u a a' hu (fi ha) (fi qh) ma⟩) d hd)
 have hgf:ay R G (eH M) (eH M):= ⟨IY,fun p m=>by
  rcases(bS M (dt M) (dt M)).mp ((hG p).mp m).1 with
   ⟨a,b,ha,hb,rfl⟩
  exact⟨a,b,ha,hb,a8 M ⟨_,ha⟩ ⟨_,hb⟩⟩,fun Z hφ=>by
   obtain⟨d,hd,m⟩:= (bI M Z).mp hφ;obtain⟨ψ,qF,mg⟩:=IZ d hd Z m
   exact⟨ψ,(bI M ψ).mpr ⟨d,hd,qF⟩,mg,fun _ Ld=>uq Z ((bu M Z).mp hφ) _ ψ Ld mg⟩⟩
 have eq: ∀ {a b},aF R a->au R G a b->aY M G a=b:=fun fa m=>
  ((aW M hgf ((bu M _).mpr fa)).mp m).symm
 have am: ∀ {a},aF R a->aF R (aY M G a)∧au R G a (aY M G a):=
  fun fa=>let⟨m1,m2⟩:=aV M hgf ((bu M _).mpr fa)
   ⟨(bu M _).mp m1,m2⟩
 exact⟨G,hgf,fun d Z hd m=>by
  obtain⟨ψ,qF,mg⟩:=IZ d hd Z m;rwa [eq ((bu M Z).mp ((bI M Z).mpr ⟨d,hd,m⟩)) mg],
  fun u v hu hv=>eq (dp M hu hv) (hcl.1 u v hu hv),
  fun u v hu hv=>eq (c7 M hu hv) (hcl.2.1 u v hu hv),eq (hW M) hcl.2.2.1,
  fun a b fa fb=>eq ((gz M fa.1 fb.1).mpr ⟨fa,fb⟩)
   (hcl.2.2.2.1 a b _ _ fa fb (am fa).1 (am fb).1 (am fa).2 (am fb).2),
  fun u a hu fa=>eq ((hZ M ⟨_,hu⟩ fa.1).mpr ⟨hu,fa⟩) (hcl.2.2.2.2 u a _ hu fa (am fa).1 (am fa).2)⟩
private def gm(M:bi U R)(i j Z:U):U:=gk (R i (a4 M)∧R j (a4 M))
  (fun h=>aY M (aA (j9 M h.1 h.2)) Z) (fun _=>Z)
private theorem kE(M:bi U R){i j:U}(hi:R i (a4 M)) (hj:R j (a4 M)):(∃G,ay R G (eH M) (eH M)∧
  ∀Z,aF R Z->aY M G Z=gm M i j Z)∧(∀d Z,R d (a4 M)->R Z (bJ M d)->R (gm M i j Z) (bJ M d))∧
 (∀Z,aF R Z->aF R (gm M i j Z))∧(∀u v,R u (a4 M)->R v (a4 M) →
  gm M i j (jQ M u v)=jQ M (c8 i j u) (c8 i j v))∧(∀u v,R u (a4 M)->R v (a4 M) →
  gm M i j (l7 M u v)=l7 M (c8 i j u) (c8 i j v))∧gm M i j (jz M)=jz M∧(∀a b,aF R a->aF R b →
  gm M i j (hV M a b)=hV M (gm M i j a) (gm M i j b))∧(∀u a,R u (a4 M)->aF R a →
  gm M i j (iv M u a)=iv M (c8 i j u) (gm M i j a)):=by
 let G:=aA (j9 M hi hj);obtain⟨hf,hl,hm,he,hb,Lf,ha⟩:=az (j9 M hi hj)
 have ev: ∀Z,gm M i j Z=aY M G Z:=fun _=>bG ⟨hi,hj⟩;simp only [ev]
 exact⟨⟨G,hf,fun _ _=>rfl⟩,hl,fun Z hφ=> (bu M _).mp (aV M hf ((bu M Z).mpr hφ)).1,hm,he,hb,Lf,ha⟩
private theorem lL(M:bi U R){i j Z:U}(hi:R i (a4 M)) (hj:R j (a4 M)) (hφ:aF R Z): ∀v,R v (a4 M) →
  (aK R v (gm M i j Z)↔aK R (c8 i j v) Z):=by
 obtain⟨⟨G,hgf,hgv⟩,_,sI,sM,sE,sB,sP,sA⟩:=kE M hi hj;have oc:=d5 M
 have yd: ∀ {ψ},aF R ψ →
  ((∀w,au R G ψ w → ∀v,R v (a4 M) → ∀u,u=c8 i j v → (aK R v w↔aK R u ψ))↔(∀v,R v (a4 M) →
    (aK R v (gm M i j ψ)↔aK R (c8 i j v) ψ))):=fun{ψ} qF=>
  ⟨fun H v hv=>H _ (hgv ψ qF ▸ (aV M hgf ((bu M ψ).mpr qF)).2) v hv _ rfl,fun H _ m v hv _ e=>by
    rw [(aW M hgf ((bu M ψ).mpr qF)).mp m,hgv ψ qF,e];exact H v hv⟩
 refine(yd hφ).mp (jD M (b7 (bz (bw M (bH G) (a6 1) (a6 0))
   (ci M (bH (a4 M)) (b7 (bz (l8 M i j (a6 1) (a6 0))
    (gw (g8 M (a6 1) (a6 2)) (g8 M (a6 0) (a6 3))))))))
  (fun u w hu hw=> (yd (dp M hu hw)).mpr fun v _=>by
   rw [sM u w hu hw,oc.1 _ _ _ (cy hi hj hu) (cy hi hj hw),oc.1 _ u w hu hw]
   exact⟨fun h=>h.elim (fun e=>aR (e ▸ eU i j u)) (fun e=>aU (e ▸ eU i j w)),
    fun h=>h.elim (fun e=>aR (e ▸ (eU i j v).symm)) (fun e=>aU (e ▸ (eU i j v).symm))⟩)
  (fun u w hu hw=> (yd (c7 M hu hw)).mpr fun v _=>by
   rw [sE u w hu hw,oc.2.1 _ _ _ (cy hi hj hu) (cy hi hj hw),oc.2.1 _ u w hu hw]
   exact⟨fun h=>h.elim (fun e=>aR (e ▸ eU i j u)) (fun e=>aU (e ▸ eU i j w)),
    fun h=>h.elim (fun e=>aR (e ▸ (eU i j v).symm)) (fun e=>aU (e ▸ (eU i j v).symm))⟩)
  ((yd (hW M)).mpr fun _ _=>by
   rw [sB];exact⟨aD ∘ oc.2.2.1 _,aD ∘ oc.2.2.1 _⟩)
  (fun a b fa fb ia ib=> (yd ((gz M fa.1 fb.1).mpr ⟨fa,fb⟩)).mpr fun v hv=>by
   rw [sP a b fa fb,oc.2.2.2.1 _ _ _ (sI a fa) (sI b fb),oc.2.2.2.1 _ a b fa fb,
    (yd fa).mp ia v hv,(yd fb).mp ib v hv])
  (fun u a hu fa ia=> (yd ((hZ M ⟨_,hu⟩ fa.1).mpr ⟨hu,fa⟩)).mpr fun v hv=>by
   rw [sA u a hu fa,oc.2.2.2.2 _ _ _ (cy hi hj hu) (sI a fa),
    oc.2.2.2.2 _ u a hu fa,(yd fa).mp ia v hv]
   exact⟨fun⟨_,ne,f⟩=> ⟨cy hi hj hv,fun e=>ne (e ▸ (eU i j v).symm),f⟩,
    fun⟨_,ne,f⟩=> ⟨hv,fun e=>ne (e ▸ eU i j u),f⟩⟩) Z hφ)
private def fw(M:bi U R):ah->U
 | Formula.mem i j=>jQ M (be M i) (be M j)
 | Formula.eq i j=>l7 M (be M i) (be M j)
 | Formula.bot=>jz M
 | Formula.imp Z ψ=>hV M (fw M Z) (fw M ψ)
 | Formula.all i Z=>iv M (be M i) (fw M Z)
private theorem cM(M:bi U R): ∀θ,aF R (fw M θ)
 | Formula.mem i j=>dp M (bm M i) (bm M j)
 | Formula.eq i j=>c7 M (bm M i) (bm M j)
 | Formula.bot=>hW M
 | Formula.imp Z ψ=> (gz M (cM M Z).1 (cM M ψ).1).mpr ⟨cM M Z,cM M ψ⟩
 | Formula.all i Z=> (hZ M (bb M i) (cM M Z).1).mpr ⟨bm M i,cM M Z⟩
private theorem gQ(M:bi U R): ∀ (θ:ah) (t:U),IsEncoding R θ t↔t=fw M θ
 | Formula.mem i j,_=>
   ⟨fun⟨_,_,h1,h2,m⟩=> (bh M 0 (bb M i) (bb M j)).mp
   ((dC M i _).mp h1 ▸ (dC M j _).mp h2 ▸ m),fun e=>e ▸ ⟨_,_,(dC M i _).mpr rfl,(dC M j _).mpr rfl,
    (bh M 0 (bb M i) (bb M j)).mpr rfl⟩⟩
 | Formula.eq i j,_=>
   ⟨fun⟨_,_,h1,h2,m⟩=> (bh M 1 (bb M i) (bb M j)).mp
   ((dC M i _).mp h1 ▸ (dC M j _).mp h2 ▸ m),fun e=>e ▸ ⟨_,_,(dC M i _).mpr rfl,(dC M j _).mpr rfl,
    (bh M 1 (bb M i) (bb M j)).mpr rfl⟩⟩
 | Formula.bot,t=>i6 M t
 | Formula.imp Z ψ,_=>
    ⟨fun⟨_,_,h1,h2,m⟩=>(bh M 3 (cM M Z).1 (cM M ψ).1).mp
    ((gQ M Z _).mp h1 ▸ (gQ M ψ _).mp h2 ▸ m),
   fun e=>e ▸ ⟨_,_,(gQ M Z _).mpr rfl,(gQ M ψ _).mpr rfl,(bh M 3 (cM M Z).1 (cM M ψ).1).mpr rfl⟩⟩
 | Formula.all i Z,_=>
    ⟨fun⟨_,_,h1,h2,m⟩=>(bh M 4 (bb M i) (cM M Z).1).mp
    ((dC M i _).mp h1 ▸ (gQ M Z _).mp h2 ▸ m),
   fun e=>e ▸ ⟨_,_,(dC M i _).mpr rfl,(gQ M Z _).mpr rfl,(bh M 4 (bb M i) (cM M Z).1).mpr rfl⟩⟩
private def k4(M:bi U R)(b:U):Nat->U
 | 0=>b
 | k+1=>bf M (k4 M b k)
private theorem k5(M:bi U R){b:U}(hb:R b (a4 M)): ∀k,R (k4 M b k) (a4 M)
 | 0=>hb
 | k+1=>br M (k5 M hb k)
private theorem lG(M:bi U R){b:U}(hb:R b (a4 M)): ∀ {a c:Nat},a<c->R (k4 M b a) (k4 M b c)
 | _,c+1,h=>
  (a5 M ⟨_,k5 M hb c⟩).mpr
  ((Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h)).elim (aR ∘ lG M hb) (aU ∘ congrArg _))
private theorem oo(M:bi U R){b:U}(hb:R b (a4 M)){a c:Nat} (h:k4 M b a=k4 M b c):a=c:=by
 by_cases h1:a<c
 · have l:=lG M hb h1;rw [h]at l;exact aD (ch M _ l)
 · by_cases h2:c<a
   · have l:=lG M hb h2;rw [h]at l;exact aD (ch M _ l)
   · omega
private def eO(M:bi U R)(b:U)(k:Nat):U:=if k<4 then be M k else k4 M b (k - 4)
private theorem du(M:bi U R){b:U}(hb:R b (a4 M))(k:Nat):R (eO M b k) (a4 M):=by
 dsimp [eO];split
 · exact bm M k
 · exact k5 M hb _
private theorem nY(M:bi U R){b:U}(hb:R b (a4 M))
 (h4:R (be M 3) b) {a c:Nat} (h:eO M b a=eO M b c):a=c:=by
 have I0: ∀ (j r:Nat),j<4->R (be M j) (k4 M b r):=by
  intro j r hj;have x4:j≤3:=by omega
  have jb:R (be M j) b:= (Nat.lt_or_eq_of_le x4).elim
   (fun l=> (bA M hb).2.1 _ _ h4 (cJ M l)) (fun e=>e ▸ h4)
  cases r with
  | zero=>exact jb
  | succ r=>
   have hlt:R b (k4 M b (r+1)):=lG M hb (Nat.zero_lt_succ r)
   exact(bA M (k5 M hb (r+1))).2.1 _ _ hlt jb
 dsimp [eO]at h
 by_cases ha:a<4<;> by_cases hc:c<4
 · rw [if_pos ha,if_pos hc]at h;exact g6 M h
 · rw [if_pos ha,if_neg hc]at h;have l:=I0 a (c - 4) ha;rw [h]at l;exact aD (ch M _ l)
 · rw [if_neg ha,if_pos hc]at h;have l:=I0 c (a - 4) hc;rw [← h]at l;exact aD (ch M _ l)
 · rw [if_neg ha,if_neg hc]at h;have:=oo M hb h;omega
private def iV(M:bi U R)(b:U):ah->U
 | Formula.mem i j=>jQ M (eO M b i) (eO M b j)
 | Formula.eq i j=>l7 M (eO M b i) (eO M b j)
 | Formula.bot=>jz M
 | Formula.imp Z ψ=>hV M (iV M b Z) (iV M b ψ)
 | Formula.all i Z=>iv M (eO M b i) (iV M b Z)
private theorem dM(M:bi U R){b:U}(hb:R b (a4 M)): ∀θ,aF R (iV M b θ)
 | Formula.mem i j=>dp M (du M hb i) (du M hb j)
 | Formula.eq i j=>c7 M (du M hb i) (du M hb j)
 | Formula.bot=>hW M
 | Formula.imp Z ψ=> (gz M (dM M hb Z).1 (dM M hb ψ).1).mpr ⟨dM M hb Z,dM M hb ψ⟩
 | Formula.all i Z=> (hZ M ⟨_,du M hb i⟩ (dM M hb Z).1).mpr ⟨du M hb i,dM M hb Z⟩
private theorem gD(M:bi U R){b:U}(hb:R b (a4 M)): ∀ (θ:ah) {v:U},aK R v (iV M b θ) →
  ∃k,aN k θ∧v=eO M b k
 | Formula.mem i j,_,h=>
  (((d5 M).1 _ _ _ (du M hb i)
  (du M hb j)).mp h).elim (⟨i,aR rfl,·⟩) (⟨j,aU rfl,·⟩)
 | Formula.eq i j,_,h=>
  (((d5 M).2.1 _ _ _ (du M hb i)
  (du M hb j)).mp h).elim (⟨i,aR rfl,·⟩) (⟨j,aU rfl,·⟩)
 | Formula.bot,_,h=>aD ((d5 M).2.2.1 _ h)
 | Formula.imp Z ψ,_,h=>
  (((d5 M).2.2.2.1 _ _ _ (dM M hb Z) (dM M hb ψ)).mp h).elim
  (fun m=>let⟨k,f,e⟩:=gD M hb Z m;⟨k,aR f,e⟩)
  (fun m=>let⟨k,f,e⟩:=gD M hb ψ m;⟨k,aU f,e⟩)
 | Formula.all i Z,_,h=>by
  obtain⟨_,ne,m⟩:= ((d5 M).2.2.2.2 _ _ _ (du M hb i) (dM M hb Z)).mp h;obtain⟨k,f,rfl⟩:=gD M hb Z m
  exact⟨k,⟨fun e=>ne (e ▸ rfl),f⟩,rfl⟩
private theorem gR(M:bi U R)(N:U):IsVEnv R N↔ ∃p5,aq R p5∧ay R N (a4 M) p5:=⟨fun⟨vn,w,hw,h1,h2⟩=>by
  rw [(ie M w).mp hw]at h1 h2
  exact⟨g5 M N,(dy M vn).1,vn,fun p m=>let⟨i,a,hi,_,hp⟩:=h1 p m
    ⟨i,a,hi,((dy M vn).2 a).mpr ⟨i,p,hp,m⟩,hp⟩,fun i hi=>let⟨a,_,m,u⟩:=h2 i hi
    ⟨a,((dy M vn).2 a).mpr ⟨i,m⟩,m,u⟩⟩,fun⟨r,_,hf⟩=> ⟨hf.1,_,gh M,
   fun p m=>let⟨i,a,hi,ha,hp⟩:=hf.2.1 p m;⟨i,a,hi,⟨r,ha⟩,hp⟩,
   fun i hi=>let⟨a,ha,m,u⟩:=hf.2.2 i hi;⟨a,⟨r,ha⟩,m,u⟩⟩⟩
private theorem gF(M:bi U R){r: (Nat->U)->U}(hr:c9 r):cr M (fun N=>IsVEnv R (r N)):=
 ck (dS (kz M (bO hr) (bH (a4 M)) (a6 0))) fun N=> (gR M (r N)).symm
private theorem g3(M:bi U R){N i:U}(vn:IsVEnv R N)(hi:R i (a4 M)):aq R (aY M N i):=
 let⟨r,_,hf⟩:= (gR M N).mp vn;⟨r,(aV M hf hi).1⟩
private theorem bL(M:bi U R){N i a:U}(vn:IsVEnv R N)(hi:R i (a4 M)):au R N i a↔a=aY M N i:=
 let⟨_,_,hf⟩:= (gR M N).mp vn;aW M hf hi
private theorem ob(M:bi U R){qG qJ:U}(h1:IsVEnv R qG)(h2:IsVEnv R qJ)
 (h: ∀i,R i (a4 M)->aY M qG i=aY M qJ i):qG=qJ:=let⟨_,_,f1⟩:= (gR M qG).mp h1
 let⟨_,_,f2⟩:= (gR M qJ).mp h2;nr M f1 f2 h
private theorem b4(M:bi U R){N i a:U}(vn:IsVEnv R N) (hi:R i (a4 M)) (ha:aq R a):
 IsVEnv R (cY M N i a)∧aY M (cY M N i a) i=a∧ ∀j,R j (a4 M)->j≠i->aY M (cY M N i a) j=aY M N j:=by
 obtain⟨r,rs,hf⟩:= (gR M N).mp vn;have sb:=cD M rs (cT M ha)
 obtain⟨hu,h1,h2⟩:=fS M (kD M hf fun j hj=>(cC M rs (cT M ha)).mpr (aR (aV M hf hj).1)) hi
  ((cC M rs (cT M ha)).mpr (aU ((dq M ha).mpr rfl)))
 exact⟨(gR M _).mpr ⟨_,sb,hu⟩,h1,h2⟩
private theorem eD(M:bi U R){N i a yH:U}(vn:IsVEnv R N) (hi:R i (a4 M)) (ha:aq R a):
 IsVEnvUpdate R N i a yH↔yH=cY M N i a:=by
 obtain⟨hv,h1,h2⟩:=b4 M vn hi ha
 exact⟨fun⟨s6,m,o⟩=>ob M s6 hv fun j hj=>by
  by_cases e:j=i
  · subst e;exact((bL M s6 hi).mp m).symm.trans h1.symm
  · exact((bL M s6 hj).mp (o j _ ((bM M j).mpr hj) e ((bL M vn hj).mpr rfl))).symm.trans
     (h2 j hj e).symm,fun e=>e ▸ ⟨hv,(bL M hv hi).mpr h1.symm,fun j b hj ne m=>by
      have j':= (bM M j).mp hj;rw [(bL M vn j').mp m];exact(bL M hv j').mpr (h2 j j' ne).symm⟩⟩
private theorem oC(M:bi U R){r i a r': (Nat->U)->U}(hr:c9 r) (hi:c9 i) (ha:c9 a) (tF:c9 r'):
 cr M (fun N=>IsVEnvUpdate R (r N) (i N) (a N) (r' N)):=bC (gF M tF) (bC (bw M tF hi ha)
  (b7 (b7 (bz (lV M (a6 1)) (bz (eG (dX M (a6 1)
   (bO (bO hi)))) (bz (bw M (bO (bO hr)) (a6 1) (a6 0)) (bw M (bO (bO tF)) (a6 1) (a6 0))))))))
private def jh(M:bi U R)(X S:U):Prop:=(∀u v r,R u (a4 M)->R v (a4 M)->IsVEnv R r →
  (au R S (jQ M u v) r↔R (aY M r u) (aY M r v)))∧(∀u v r,R u (a4 M)->R v (a4 M)->IsVEnv R r →
  (au R S (l7 M u v) r↔aY M r u=aY M r v))∧(∀r,IsVEnv R r → ¬au R S (jz M) r)∧
 (∀a b r,R a X->R b X->R (hV M a b) X->IsVEnv R r →
  (au R S (hV M a b) r↔ (au R S a r->au R S b r)))∧
 (∀i a r,R i (a4 M)->R a X->R (iv M i a) X->IsVEnv R r →
  (au R S (iv M i a) r↔ ∀z,aq R z->au R S a (cY M r i z)))
private theorem nN(M:bi U R){X S: (Nat->U)->U}(hX:c9 X)(hS:c9 S):cr M (fun N=>jh M (X N) (S N)):=by
 let w:=a4 M;let S4:=bO (bO (bO (bO hS)));let S6:=bO (bO S4)
 exact bC (ck (ci M (bH w) (ci M (bH w) (fW (bz (gF M (a6 0))
   (b7 (b7 (b7 (bz (eR M 0 (a6 5) (a6 4) (a6 2)) (bz (bw M (a6 3) (a6 5) (a6 1))
     (bz (bw M (a6 3) (a6 4) (a6 0)) (gw (bw M S6 (a6 2) (a6 3)) (b8 M (a6 1) (a6 0)))))))))))))
   fun _=> ⟨fun H u v r hu hv hr=>H u hu v hv r hr.1 hr _ _ _ ((bh M 0 ⟨_,hu⟩ ⟨_,hv⟩).mpr rfl)
    ((bL M hr hu).mpr rfl) ((bL M hr hv).mpr rfl),fun H u hu v hv r _ hr _ _ _ ht ma mb=>by
     rw [(bh M 0 ⟨_,hu⟩ ⟨_,hv⟩).mp ht,
      (bL M hr hu).mp ma,(bL M hr hv).mp mb];exact H u v r hu hv hr⟩)
  (bC (ck (ci M (bH w) (ci M (bH w) (fW (bz (gF M (a6 0))
    (b7 (b7 (b7 (bz (eR M 1 (a6 5) (a6 4) (a6 2)) (bz (bw M (a6 3) (a6 5) (a6 1))
      (bz (bw M (a6 3) (a6 4) (a6 0)) (gw (bw M S6 (a6 2) (a6 3)) (dX M (a6 1) (a6 0)))))))))))))
    fun _=> ⟨fun H u v r hu hv hr=>H u hu v hv r hr.1 hr _ _ _ ((bh M 1 ⟨_,hu⟩ ⟨_,hv⟩).mpr rfl)
     ((bL M hr hu).mpr rfl) ((bL M hr hv).mpr rfl),fun H u hu v hv r _ hr _ _ _ ht ma mb=>by
      rw [(bh M 1 ⟨_,hu⟩ ⟨_,hv⟩).mp ht,
       (bL M hr hu).mp ma,(bL M hr hv).mp mb];exact H u v r hu hv hr⟩)
   (bC (ck (fW (bz (gF M (a6 0)) (eG (bw M (bO hS) (bH (jz M)) (a6 0))))) fun _=>
     ⟨fun H r hr=>H r hr.1 hr,fun H r _ hr=>H r hr⟩)
    (bC (ck (ci M hX (ci M (bO hX) (ci M (bO (bO hX))
      (fW (bz (gF M (a6 0)) (bz (eR M 3 (a6 3) (a6 2) (a6 1)) (gw (bw M S4 (a6 1) (a6 0))
        (bz (bw M S4 (a6 3) (a6 0)) (bw M S4 (a6 2) (a6 0))))))))))
      fun _=> ⟨fun H a b r ha hb hc hr=>H a ha b hb _ hc r hr.1 hr
       ((bh M 3 ⟨_,ha⟩ ⟨_,hb⟩).mpr rfl),fun H a ha b hb c hc r _ hr ht=>by
        rcases(bh M 3 ⟨_,ha⟩ ⟨_,hb⟩).mp ht with rfl;exact H a b r ha hb hc hr⟩)
     (ck (ci M (bH w) (ci M (bO hX) (ci M (bO (bO hX))
      (fW (bz (gF M (a6 0)) (bz (eR M 4 (a6 3) (a6 2) (a6 1)) (gw (bw M S4 (a6 1) (a6 0))
        (fW (fW (bz (oC M (a6 2) (a6 5) (a6 1) (a6 0)) (bw M S6 (a6 4) (a6 0)))))))))))) fun _=>
      ⟨fun H i a r hi ha hc hr=> (H i hi a ha _ hc r hr.1 hr
       ((bh M 4 ⟨_,hi⟩ ⟨_,ha⟩).mpr rfl)).trans
       ⟨fun Q z hz=>Q z hz _ (b4 M hr hi hz).1.1 ((eD M hr hi hz).mpr rfl),
        fun Q z hz r' _ hu=> (eD M hr hi hz).mp hu ▸ Q z hz⟩,fun H i hi a ha c hc r _ hr ht=>by
        rcases(bh M 4 ⟨_,hi⟩ ⟨_,ha⟩).mp ht with rfl
        exact(H i a r hi ha hc hr).trans ⟨fun Q z hz r' _ hu=> (eD M hr hi hz).mp hu ▸ Q z hz,
          fun Q z hz=>Q z hz _ (b4 M hr hi hz).1.1 ((eD M hr hi hz).mpr rfl)⟩⟩))))
private theorem jj(M:bi U R){d:U}(hd:R d (a4 M)): ∃S,jh M (bJ M d) S:=by
 let w:=a4 M
 refine(de M hd (fun X=> ∃S,jh M X S)).mp (eN M (P:=fun d=> ∀X,au R (e9 M) d X → ∃S,jh M X S)
   (jt M (a6 0) (ky (nN M (a6 1) (a6 0))))
   ((de M (bF M) _).mpr ?_)
   (fun k hk ih=> (de M (br M hk) _).mpr ?_) d hd)
 · rcases lF M (P:=fun z=> ∃Z,aq R Z∧ ∃r,aq R r∧aL R Z r z∧IsVEnv R r∧ ((∃i,R i w∧ ∃j,R j
    w∧IsTagged2 R 0 i j Z∧ ∃a,aq R a∧ ∃b,aq R b∧au R r i a∧au R r j b∧R a b)∨ (∃i,R i w∧ ∃j,R j
    w∧IsTagged2 R 1 i j Z∧ ∃a,aq R a∧ ∃b,aq R b∧au R r i a∧au R r j b∧a=b))) (dS (dS (bC (dJ M (a6
    1) (a6 0) (a6 2))
    (bC (gF M (a6 0)) (jC (cX M (bH w) (cX M (bH w) (bC (eR M 0 (a6 1) (a6 0) (a6 3))
      (dS (dS (bC (bw M (a6 4) (a6 3) (a6 1))
       (bC (bw M (a6 4) (a6 2) (a6 0)) (b8 M (a6 1) (a6 0)))))))))
     (cX M (bH w) (cX M (bH w) (bC (eR M 1 (a6 1) (a6 0) (a6 3))
      (dS (dS (bC (bw M (a6 4) (a6 3) (a6 1))
       (bC (bw M (a6 4) (a6 2) (a6 0)) (dX M (a6 1) (a6 0))))))))))))))
    with⟨S0,hS0⟩
   have m0: ∀ {Z r},aq R Z->IsVEnv R r->(au R S0 Z r↔
    ((∃u v,R u w∧R v w∧Z=jQ M u v∧R (aY M r u) (aY M r v))∨
     (∃u v,R u w∧R v w∧Z=l7 M u v∧aY M r u=aY M r v))):=
    fun{Z r} vC hr=> (dg M vC hr.1).trans ((hS0 _).trans ⟨fun⟨_,_,s1,_,s2,hp,_,o⟩=>by
      obtain⟨rfl,rfl⟩:=bo M hp (a8 M vC hr.1)
      exact o.elim (fun⟨u,hu,v,hv,ht,a,_,b,_,ma,mb,h⟩=>aR ⟨u,v,hu,hv,(bh M 0 ⟨_,hu⟩ ⟨_,hv⟩).mp ht,
         (bL M hr hu).mp ma ▸ (bL M hr hv).mp mb ▸ h⟩)
       (fun⟨u,hu,v,hv,ht,a,_,b,_,ma,mb,h⟩=>aU ⟨u,v,hu,hv,(bh M 1 ⟨_,hu⟩ ⟨_,hv⟩).mp ht,
         (bL M hr hu).mp ma ▸ (bL M hr hv).mp mb ▸ h⟩),
      fun o=> ⟨bt M vC hr.1,Z,vC,r,hr.1,a8 M vC hr.1,hr,o.elim (fun⟨u,v,hu,hv,e,h⟩=>aR ⟨u,hu,v,hv,
        e ▸ (bh M 0 ⟨_,hu⟩ ⟨_,hv⟩).mpr rfl,_,g3 M hr hu,
        _,g3 M hr hv,(bL M hr hu).mpr rfl,(bL M hr hv).mpr rfl,h⟩)
       (fun⟨u,v,hu,hv,e,h⟩=>aU ⟨u,hu,v,hv,e ▸ (bh M 1 ⟨_,hu⟩ ⟨_,hv⟩).mpr rfl,_,g3 M hr hu,
        _,g3 M hr hv,(bL M hr hu).mpr rfl,(bL M hr hv).mpr rfl,h⟩)⟩⟩)
   exact⟨S0,fun u v r hu hv hr=> (m0 (iQ M ⟨_,hu⟩ ⟨_,hv⟩) hr).trans
     ⟨fun o=>o.elim (fun⟨a,b,ha,hb,e,m⟩=>by
      obtain⟨_,rfl,rfl⟩:=dI M ⟨_,hu⟩ ⟨_,hv⟩ ⟨_,ha⟩ ⟨_,hb⟩ e;exact m)
      (fun⟨_,_,ha,hb,e,_⟩=>aD (dD M ⟨_,hu⟩ ⟨_,hv⟩ ⟨_,ha⟩ ⟨_,hb⟩ e)),fun m=>aR ⟨u,v,hu,hv,rfl,m⟩⟩,
    fun u v r hu hv hr=> (m0 (jR M ⟨_,hu⟩ ⟨_,hv⟩) hr).trans ⟨fun o=>o.elim (fun⟨_,_,ha,hb,e,_⟩=>
      aD (dD M ⟨_,hu⟩ ⟨_,hv⟩ ⟨_,ha⟩ ⟨_,hb⟩ e))
      (fun⟨a,b,ha,hb,e,m⟩=>by
       obtain⟨_,rfl,rfl⟩:=dI M ⟨_,hu⟩ ⟨_,hv⟩ ⟨_,ha⟩ ⟨_,hb⟩ e;exact m),fun m=>aU ⟨u,v,hu,hv,rfl,m⟩⟩,
    fun r hr m=> ((m0 (gP M) hr).mp m).elim
     (fun⟨_,_,ha,hb,e,_⟩=>dY M (by omega) ⟨_,ha⟩ ⟨_,hb⟩ (bn M) e.symm)
     (fun⟨_,_,ha,hb,e,_⟩=>dY M (by omega) ⟨_,ha⟩ ⟨_,hb⟩ (bn M) e.symm),
    fun _ _ _ ha hb hc _=>aD ((g7 M (bF M) ⟨_,ha⟩ ⟨_,hb⟩).1 hc),
    fun _ _ _ hi ha hc _=>aD ((ix M (bF M) ⟨_,hi⟩ ⟨_,ha⟩).1 hc)⟩
 · obtain⟨S,hS⟩:= (de M hk _).mp ih;let X:=bJ M k
   rcases lF M (P:=fun z=> ∃Z,aq R Z∧ ∃r,aq R r∧aL R Z r z∧IsVEnv R r∧ ((R Z X∧au R S Z r)∨ ((∃a,R
     a X∧ ∃b,R b X∧IsTagged2 R 3 a b Z∧ (au R S a r->au R S b r))∨ (∃i,R i w∧ ∃a,R a X∧IsTagged2 R
     4 i a Z∧ ∀u,aq R u → ∀r',aq R r'->IsVEnvUpdate R r i u r'->au R S a r')))) (dS (dS (bC (dJ M
     (a6 1) (a6 0) (a6 2))
    (bC (gF M (a6 0)) (jC (bC (b8 M (a6 1) (bH X)) (bw M (bH S) (a6 1) (a6 0))) (jC
      (cX M (bH X) (cX M (bH X) (bC (eR M 3 (a6 1) (a6 0) (a6 3)) (bz (bw M (bH S) (a6 1) (a6 2))
        (bw M (bH S) (a6 0) (a6 2))))))
      (cX M (bH w) (cX M (bH X) (bC (eR M 4 (a6 1) (a6 0) (a6 3))
       (fW (fW (bz (oC M (a6 4) (a6 3) (a6 1) (a6 0))
        (bw M (bH S) (a6 2) (a6 0)))))))))))))) with⟨S',x7⟩
   have mS: ∀ {Z r},aq R Z->IsVEnv R r->(au R S' Z r↔((R Z X∧au R S Z r)∨
     (∃a b,R a X∧R b X∧Z=hV M a b∧ (au R S a r->au R S b r))∨
     (∃i a,R i w∧R a X∧Z=iv M i a∧ ∀z,aq R z->au R S a (cY M r i z)))):=
    fun{Z r} vC hr=> (dg M vC hr.1).trans ((x7 _).trans ⟨fun⟨_,_,_,_,_,hp,_,o⟩=>by
      obtain⟨rfl,rfl⟩:=bo M hp (a8 M vC hr.1)
      exact o.elim aR fun o2=>o2.elim (fun⟨a,ha,b,hb,ht,hi⟩=>
        aU (aR ⟨a,b,ha,hb,(bh M 3 ⟨X,ha⟩ ⟨X,hb⟩).mp ht,hi⟩))
       (fun⟨i,hi,a,ha,ht,H⟩=>aU (aU ⟨i,a,hi,ha,(bh M 4 ⟨w,hi⟩ ⟨X,ha⟩).mp ht,fun z hz=>
        H z hz _ (b4 M hr hi hz).1.1 ((eD M hr hi hz).mpr rfl)⟩)),
      fun o=> ⟨bt M vC hr.1,Z,vC,r,hr.1,a8 M vC hr.1,hr,o.elim aR fun o2=>o2.elim
        (fun⟨a,b,ha,hb,e,hi⟩=>aU (aR ⟨a,ha,b,hb,e ▸ (bh M 3 ⟨X,ha⟩ ⟨X,hb⟩).mpr rfl,hi⟩))
        (fun⟨i,a,hi,ha,e,H⟩=>aU (aU ⟨i,hi,a,ha,e ▸ (bh M 4 ⟨w,hi⟩ ⟨X,ha⟩).mpr rfl,
          fun z hz _ _ u=> (eD M hr hi hz).mp u ▸ H z hz⟩))⟩⟩)
   have ag: ∀ {Z r},R Z X->IsVEnv R r->(au R S' Z r↔au R S Z r):=
    fun{Z r} hφ hr=> (mS ⟨X,hφ⟩ hr).trans ⟨fun o=>o.elim And.right fun o2=>o2.elim
     (fun⟨a,b,ha,hb,e,hi⟩=>e ▸ (hS.2.2.2.1 a b r ha hb (e ▸ hφ) hr).mpr hi)
     (fun⟨i,a,hi,ha,e,H⟩=>e ▸ (hS.2.2.2.2 i a r hi ha (e ▸ hφ) hr).mpr H),fun m=>aR ⟨hφ,m⟩⟩
   have bs: ∀ {Z},R Z (j5 M)->R Z X:=fun m=>gl M (bF M) hk (ku M (bA M hk)) _
     ((bZ M).2.1.symm ▸ m)
   exact⟨S',fun u v r hu hv hr=> (ag (bs (((cO M).2 _).mpr
     (aR ⟨u,v,hu,hv,rfl⟩))) hr).trans (hS.1 u v r hu hv hr),
    fun u v r hu hv hr=> (ag (bs (((cO M).2 _).mpr
     (aU (aR ⟨u,v,hu,hv,rfl⟩)))) hr).trans (hS.2.1 u v r hu hv hr),
    fun r hr=>mt (ag (bs (((cO M).2 _).mpr (aU (aU rfl)))) hr).mp (hS.2.2.1 r hr),
    fun a b r yf D1 hc hr=>by
     obtain⟨ha,hb⟩:= (g7 M hk ⟨_,yf⟩ ⟨_,D1⟩).2 hc;rw [ag ha hr,ag hb hr,mS (gd M ⟨X,ha⟩ ⟨X,hb⟩) hr]
     exact⟨fun o=>o.elim (fun⟨m,s⟩=> (hS.2.2.2.1 a b r ha hb m hr).mp s) fun o2=>o2.elim
      (fun⟨a',b',qh,rL,e,hi⟩=>by
       obtain⟨_,rfl,rfl⟩:=dI M ⟨X,ha⟩ ⟨X,hb⟩ ⟨X,qh⟩ ⟨X,rL⟩ e;exact hi)
      (fun⟨_,_,hi,qh,e,_⟩=>aD (dD M ⟨X,ha⟩ ⟨X,hb⟩ ⟨w,hi⟩ ⟨X,qh⟩ e)),
      fun hi=>aU (aR ⟨a,b,ha,hb,rfl,hi⟩)⟩,fun i a r hi yf hc hr=>by
     obtain⟨_,ha⟩:= (ix M hk ⟨w,hi⟩ ⟨_,yf⟩).2 hc;rw [mS (iU M ⟨w,hi⟩ ⟨X,ha⟩) hr]
     exact⟨fun o z hz=> (ag ha (b4 M hr hi hz).1).mpr (o.elim
      (fun⟨m,s⟩=> (hS.2.2.2.2 i a r hi ha m hr).mp s z hz) fun o2=>o2.elim
      (fun⟨_,_,qh,rL,e,_⟩=>aD (dD M ⟨w,hi⟩ ⟨X,ha⟩ ⟨X,qh⟩ ⟨X,rL⟩ e))
      (fun⟨i',a',hi',qh,e,H⟩=>by
       obtain⟨_,rfl,rfl⟩:=dI M ⟨w,hi⟩ ⟨X,ha⟩ ⟨w,hi'⟩ ⟨X,qh⟩ e
       exact H z hz)),fun H=>aU (aU ⟨i,a,hi,ha,rfl,
       fun z hz=> (ag ha (b4 M hr hi hz).1).mp (H z hz)⟩)⟩⟩
private theorem nZ(M:bi U R){pQ p8 qP q9:U}(h1:R pQ (a4 M)) (h2:R p8 (a4 M))
 (p1:jh M (bJ M pQ) qP) (p2:jh M (bJ M p8) q9): ∀Z r,R Z (bJ M pQ)->R Z (bJ M p8)->IsVEnv R r →
  (au R qP Z r↔au R q9 Z r):=by
 let CM:=bJ M pQ;let CN:=bJ M p8
 let Q:U->Prop:=fun Z=>R Z CM->R Z CN →
  ∀r,IsVEnv R r->(au R qP Z r↔au R q9 Z r)
 have hQ: ∀d,R d (a4 M) → ∀Z,R Z (bJ M d)->Q Z:=fun d hd=>
  (de M hd (fun X=> ∀Z,R Z X->Q Z)).mp (eN M
   (P:=fun d=> ∀X,au R (e9 M) d X → ∀Z,R Z X->Q Z) (jt M (a6 0) (ci M (a6 0) (bz (b8 M (a6 0) (bH
     CM))
    (bz (b8 M (a6 0) (bH CN)) (b7 (bz (gF M (a6 0)) (gw (bw M (bH qP) (a6 1) (a6 0))
      (bw M (bH q9) (a6 1) (a6 0)))))))))
   ((de M (bF M) _).mpr fun Z m _ _ r hr=>by
    rw [(bZ M).2.1]at m;rcases((cO M).2 Z).mp m with
     ⟨u,v,hu,hv,rfl⟩| ⟨u,v,hu,hv,rfl⟩|rfl
    · exact(p1.1 u v r hu hv hr).trans (p2.1 u v r hu hv hr).symm
    · exact(p1.2.1 u v r hu hv hr).trans (p2.2.1 u v r hu hv hr).symm
    · exact⟨aD ∘ p1.2.2.1 r hr,aD ∘ p2.2.2.1 r hr⟩)
   (fun k hk ih=> (de M (br M hk) _).mpr fun Z m m1 m2 r hr=>by
    have rY:= (de M hk _).mp ih;rw [(bZ M).2.2 k hk]at m
    rcases((ds M (c6 M hk)).2 Z).mp m with m0| ⟨a,b,ha,hb,rfl⟩| ⟨i,a,hi,ha,rfl⟩
    · exact rY Z m0 m1 m2 r hr
    · obtain⟨a1,b1⟩:= (g7 M h1 ⟨_,ha⟩ ⟨_,hb⟩).2 (ce M h1 m1)
      obtain⟨a2,b2⟩:= (g7 M h2 ⟨_,ha⟩ ⟨_,hb⟩).2 (ce M h2 m2)
      exact((p1.2.2.2.1 a b r a1 b1 m1 hr).trans
       (imp_congr (rY a ha a1 a2 r hr) (rY b hb b1 b2 r hr))).trans
       (p2.2.2.2.1 a b r a2 b2 m2 hr).symm
    · obtain⟨_,a1⟩:= (ix M h1 ⟨_,hi⟩ ⟨_,ha⟩).2 (ce M h1 m1)
      obtain⟨_,a2⟩:= (ix M h2 ⟨_,hi⟩ ⟨_,ha⟩).2 (ce M h2 m2)
      exact((p1.2.2.2.2 i a r hi a1 m1 hr).trans (aI fun z=>aH
       fun hz=>rY a ha a1 a2 _ (b4 M hr hi hz).1)).trans
       (p2.2.2.2.2 i a r hi a2 m2 hr).symm) d hd)
 exact fun Z r m1 m2 hr=>hQ pQ h1 Z m1 m1 m2 r hr
private theorem kF(M:bi U R): ∃T, ∀z,R z T↔ ∃Z r d X S,aL R Z r z∧IsVEnv R r∧
  R d (a4 M)∧au R (e9 M) d X∧R Z X∧jh M X S∧au R S Z r:=by
 rcases lF M (P:=fun z=> ∃Z,aq R Z∧ ∃r,aq R r∧ ∃d,R d (a4 M)∧
  ∃X,aq R X∧ ∃S,aL R Z r z∧IsVEnv R r∧au R (e9 M) d X∧R Z X∧jh M X S∧au R S Z r)
  (dS (dS (cX M (bH (a4 M)) (dS (ky (bC (dJ M (a6 4) (a6 3) (a6 5)) (bC (gF M (a6 3))
   (bC (bw M (bH (e9 M)) (a6 2) (a6 1)) (bC (b8 M (a6 4) (a6 1)) (bC (nN M (a6 1) (a6 0))
     (bw M (a6 0) (a6 4) (a6 3)))))))))))) with⟨T,hT⟩
 exact⟨T,fun z=> (hT z).trans ⟨fun⟨_,Z,_,r,_,d,hd,X,_,S,hp,hr,mX,uN,pS,mS⟩=>
   ⟨Z,r,d,X,S,hp,hr,hd,mX,uN,pS,mS⟩,fun⟨Z,r,d,X,S,hp,hr,hd,mX,uN,pS,mS⟩=>
    ⟨bB M hp ▸ bt M ⟨X,uN⟩ hr.1,Z,⟨X,uN⟩,r,hr.1,d,hd,X,
     (aW M (bZ M).1.choose_spec.2 hd).mp mX ▸ c6 M hd,S,hp,hr,mX,uN,pS,mS⟩⟩⟩
private def fg(M:bi U R):U:=aA (kF M)
private def i7(M:bi U R)(Z N:U):Prop:=au R (fg M) Z N
private theorem g9(M:bi U R){d S Z r:U}(hd:R d (a4 M)) (hS:jh M (bJ M d) S)
 (hφ:R Z (bJ M d)) (hr:IsVEnv R r):i7 M Z r↔au R S Z r:=by
 have hT:=az (kF M);obtain⟨_,_,hf⟩:= (bZ M).1
 refine⟨fun⟨p,hp,m⟩=>?_,fun m=> ⟨_,a8 M ⟨_,hφ⟩ hr.1,(hT _).mpr
  ⟨Z,r,d,_,S,a8 M ⟨_,hφ⟩ hr.1,hr,hd,(aV M hf hd).2,hφ,hS,m⟩⟩⟩
 obtain⟨Lg,r',d',X,S',hp',_,Au,mX,uN,pS,mS⟩:= (hT p).mp m;obtain⟨rfl,rfl⟩:=bo M hp hp'
 rcases(aW M hf Au).mp mX with rfl;exact(nZ M Au hd pS hS Z r uN hφ hr).mp mS
private theorem jl(M:bi U R){i j r:U}(hi:R i (a4 M)) (hj:R j (a4 M)) (hr:IsVEnv R r):
 i7 M (jQ M i j) r↔R (aY M r i) (aY M r j):=by
 obtain⟨S,hS⟩:=jj M (bF M)
 exact(g9 M (bF M) hS ((bZ M).2.1.symm ▸
  ((cO M).2 _).mpr (aR ⟨i,j,hi,hj,rfl⟩)) hr).trans (hS.1 i j r hi hj hr)
private theorem iJ(M:bi U R){i j r:U}(hi:R i (a4 M)) (hj:R j (a4 M)) (hr:IsVEnv R r):
 i7 M (l7 M i j) r↔aY M r i=aY M r j:=by
 obtain⟨S,hS⟩:=jj M (bF M)
 exact(g9 M (bF M) hS ((bZ M).2.1.symm ▸ ((cO M).2 _).mpr (aU (aR ⟨i,j,hi,hj,rfl⟩))) hr).trans
  (hS.2.1 i j r hi hj hr)
private theorem jJ(M:bi U R){r:U}(hr:IsVEnv R r): ¬i7 M (jz M) r:=by
 obtain⟨S,hS⟩:=jj M (bF M)
 exact mt (g9 M (bF M) hS ((bZ M).2.1.symm ▸ ((cO M).2 _).mpr (aU (aU rfl))) hr).mp (hS.2.2.1 r hr)
private theorem jn(M:bi U R){a b r:U}(ha:aF R a) (hb:aF R b) (hr:IsVEnv R r):
 i7 M (hV M a b) r↔ (i7 M a r->i7 M b r):=by
 obtain⟨pQ,h1,m1⟩:= (bI M a).mp ((bu M a).mpr ha);obtain⟨p8,h2,m2⟩:= (bI M b).mp ((bu M b).mpr hb)
 obtain⟨_,l1,l2⟩:=eE M (bA M h1) (bA M h2)
 have hd:R (dL M pQ p8) (a4 M):=by
  dsimp [dL];by_cases c:R pQ p8
  · rw [bG c];exact h2
  · rw [bQ c];exact h1
 have sd:=br M hd;have n1:=gl M h1 hd l1 a m1;have n2:=gl M h2 hd l2 b m2
 have nc:R (hV M a b) (bJ M (bf M (dL M pQ p8))):=(bZ M).2.2 _ hd ▸ ((ds M (c6 M hd)).2 _).mpr
   (aU (aR ⟨a,b,n1,n2,rfl⟩))
 obtain⟨S,hS⟩:=jj M sd;have k1:=ce M hd n1;have k2:=ce M hd n2
 rw [g9 M sd hS nc hr,g9 M sd hS k1 hr,g9 M sd hS k2 hr];exact hS.2.2.2.1 a b r k1 k2 nc hr
private theorem iW(M:bi U R){i a r:U}(hi:R i (a4 M)) (ha:aF R a) (hr:IsVEnv R r):
 i7 M (iv M i a) r↔ ∀z,aq R z->i7 M a (cY M r i z):=by
 obtain⟨d,hd,m⟩:= (bI M a).mp ((bu M a).mpr ha);have sd:=br M hd;have k:=ce M hd m
 have nc:R (iv M i a) (bJ M (bf M d)):=(bZ M).2.2 d hd ▸ ((ds M (c6 M hd)).2 _).mpr
   (aU (aU ⟨i,a,hi,m,rfl⟩))
 obtain⟨S,hS⟩:=jj M sd
 exact(g9 M sd hS nc hr).trans ((hS.2.2.2.2 i a r hi k nc hr).trans (aI fun z=>aH
   fun hz=> (g9 M sd hS k (b4 M hr hi hz).1).symm))
private theorem j7(M:bi U R){a r:U}(ha:aF R a)(hr:IsVEnv R r):i7 M (ng M a) r↔ ¬i7 M a r:=
 (jn M ha (hW M) hr).trans ⟨fun h m=>jJ M hr (h m),fun h m=>aD (h m)⟩
private theorem jo(M:bi U R){a b r:U}(ha:aF R a) (hb:aF R b) (hr:IsVEnv R r):
 i7 M (nh M a b) r↔ (i7 M a r∧i7 M b r):=by
 rw [nh,j7 M ((gz M ha.1 (gx M hb.1)).mpr ⟨ha,dK M hb⟩) hr,jn M ha (dK M hb) hr,j7 M hb hr]
 exact⟨fun h=> ⟨aB fun n=>h fun p _=>n p,aB fun n=>h fun _ q=>n q⟩,fun⟨p,q⟩ h=>h p q⟩
private theorem jY(M:bi U R){i a r:U}(hi:R i (a4 M)) (ha:aF R a) (hr:IsVEnv R r):
 i7 M (oY M i a) r↔ ∃z,aq R z∧i7 M a (cY M r i z):=by
 rw [oY,j7 M ((hZ M ⟨_,hi⟩ (gx M ha.1)).mpr ⟨hi,dK M ha⟩) hr,iW M hi (dK M ha) hr]
 exact⟨fun h=>aB fun n=>h fun z hz=>(j7 M ha (b4 M hr hi hz).1).mpr fun m=>n ⟨z,hz,m⟩,
  fun⟨z,hz,m⟩ h=> (j7 M ha (b4 M hr hi hz).1).mp (h z hz) m⟩
private theorem kP(M:bi U R):IsVTruthClass R (fg M):=by
 have hT:=az (kF M);obtain⟨_,_,hf⟩:= (bZ M).1
 have mp: ∀ {a r p},aL R a r p->(R p (fg M)↔i7 M a r):=fun hp=>
  ⟨fun m=> ⟨_,hp,m⟩,fun⟨_,hp',m⟩=>bB M hp ▸ bB M hp' ▸ m⟩
 exact⟨fun z hz=>by
  obtain⟨Z,r,d,X,_,hp,hr,hd,mX,uN,_,_⟩:= (hT z).mp hz;rcases(aW M hf hd).mp mX with rfl
  exact⟨Z,r,(bu M Z).mp ((bI M Z).mpr ⟨d,hd,uN⟩),hr,hp⟩,fun i j Z r p a b hi hj ht hr hp ma mb=>by
   have i':= (bM M i).mp hi;have j':= (bM M j).mp hj
   rw [mp hp,(bh M 0 ⟨_,i'⟩ ⟨_,j'⟩).mp ht,
    (bL M hr i').mp ma,(bL M hr j').mp mb];exact jl M i' j' hr,
  fun i j Z r p a b hi hj ht hr hp ma mb=>by
   have i':= (bM M i).mp hi;have j':= (bM M j).mp hj
   rw [mp hp,(bh M 1 ⟨_,i'⟩ ⟨_,j'⟩).mp ht,
    (bL M hr i').mp ma,(bL M hr j').mp mb];exact iJ M i' j' hr,
  fun Z r p ht hr hp=>by rw [mp hp,(i6 M Z).mp ht];exact jJ M hr,
  fun a b c r p p1 p2 fa fb ht hr hp h1 h2=>by
   rw [mp hp,mp h1,mp h2,(bh M 3 fa.1 fb.1).mp ht];exact jn M fa fb hr,
  fun i a c r p hi fa ht hr hp=>by
   have i':= (bM M i).mp hi;rw [mp hp,(bh M 4 ⟨_,i'⟩ fa.1).mp ht]
   exact(iW M i' fa hr).trans
    ⟨fun H z r' p' hz hu hp'=> (mp hp').mpr ((eD M hr i' hz).mp hu ▸ H z hz),
     fun H z hz=> (mp (a8 M fa.1 (b4 M hr i' hz).1.1)).mp (H z _ _ hz ((eD M hr i' hz).mpr rfl)
       (a8 M fa.1 (b4 M hr i' hz).1.1))⟩⟩
private theorem lW(M:bi U R){T:U}(hT:IsVTruthClass R T):T=fg M:=by
 have mp: ∀ {S a r},aq R a->aq R r->(au R S a r↔R (dc M a r) S):=fun ha hr=>dg M ha hr
 have pT: ∀d,R d (a4 M)->jh M (bJ M d) T:=fun d hd=>by
  have fi: ∀ {Z},R Z (bJ M d)->aF R Z:=fun m=>(bu M _).mp ((bI M _).mpr ⟨d,hd,m⟩)
  exact⟨fun u v r hu hv hr=> (mp (iQ M ⟨_,hu⟩ ⟨_,hv⟩) hr.1).trans
   (hT.2.1 u v _ r _ _ _ ((bM M u).mpr hu) ((bM M v).mpr hv) ((bh M 0 ⟨_,hu⟩ ⟨_,hv⟩).mpr rfl) hr
    (a8 M (iQ M ⟨_,hu⟩ ⟨_,hv⟩) hr.1)
    ((bL M hr hu).mpr rfl) ((bL M hr hv).mpr rfl)),
   fun u v r hu hv hr=> (mp (jR M ⟨_,hu⟩ ⟨_,hv⟩) hr.1).trans
    (hT.2.2.1 u v _ r _ _ _ ((bM M u).mpr hu) ((bM M v).mpr hv) ((bh M 1 ⟨_,hu⟩ ⟨_,hv⟩).mpr rfl) hr
     (a8 M (jR M ⟨_,hu⟩ ⟨_,hv⟩) hr.1)
     ((bL M hr hu).mpr rfl) ((bL M hr hv).mpr rfl)),
   fun r hr=>mt (mp (gP M) hr.1).mp (hT.2.2.2.1 _ r _ ((i6 M _).mpr rfl) hr (a8 M (gP M) hr.1)),
   fun a b r ha hb _ hr=> ((mp (gd M ⟨_,ha⟩ ⟨_,hb⟩) hr.1).trans
    (hT.2.2.2.2.1 a b _ r _ _ _ (fi ha) (fi hb) ((bh M 3 ⟨_,ha⟩ ⟨_,hb⟩).mpr rfl)
     hr (a8 M (gd M ⟨_,ha⟩ ⟨_,hb⟩) hr.1)
     (a8 M ⟨_,ha⟩ hr.1) (a8 M ⟨_,hb⟩ hr.1))).trans
    (imp_congr (mp ⟨_,ha⟩ hr.1).symm (mp ⟨_,hb⟩ hr.1).symm),
   fun i a r hi ha _ hr=> ((mp (iU M ⟨_,hi⟩ ⟨_,ha⟩) hr.1).trans
    (hT.2.2.2.2.2 i a _ r _ ((bM M i).mpr hi) (fi ha) ((bh M 4 ⟨_,hi⟩ ⟨_,ha⟩).mpr rfl) hr
     (a8 M (iU M ⟨_,hi⟩ ⟨_,ha⟩) hr.1))).trans
    ⟨fun H z hz=> (mp ⟨_,ha⟩ (b4 M hr hi hz).1.1).mpr (H z _ _ hz ((eD M hr hi hz).mpr rfl)
      (a8 M ⟨_,ha⟩ (b4 M hr hi hz).1.1)),
     fun H z r' p' hz hu hp'=>bB M hp' ▸ (eD M hr hi hz).mp hu ▸
      (mp ⟨_,ha⟩ (b4 M hr hi hz).1.1).mp (H z hz)⟩⟩
 refine jK M fun z=> ⟨fun hz=>?_,fun hz=>?_⟩
 · obtain⟨Z,r,hφ,hr,hp⟩:=hT.1 z hz;obtain⟨d,hd,m⟩:= (bI M Z).mp ((bu M Z).mpr hφ)
   rw [bB M hp]at hz ⊢
   exact(mp hφ.1 hr.1).mp ((g9 M hd (pT d hd) m hr).mpr ((mp hφ.1 hr.1).mpr hz))
 · obtain⟨Z,r,hφ,hr,hp⟩:= (kP M).1 z hz;obtain⟨d,hd,m⟩:= (bI M Z).mp ((bu M Z).mpr hφ)
   rw [bB M hp]at hz ⊢;exact(mp hφ.1 hr.1).mp ((g9 M hd (pT d hd) m hr).mp ((mp hφ.1 hr.1).mpr hz))
private theorem lX(M:bi U R){Z:U}(hφ:aF R Z): ∀ {qf qg},IsVEnv R qf->IsVEnv R qg →
  (∀v,aK R v Z->aY M qf v=aY M qg v) → (i7 M Z qf↔i7 M Z qg):=by
 have oc:=d5 M
 have eq: ∀ {ψ qf qg},IsVEnv R qf->IsVEnv R qg →
  ((∀v,aK R v ψ → ∀a,au R qf v a->au R qg v a)↔(∀v,aK R v ψ->aY M qf v=aY M qg v)):=fun v1 v2=>
  aI fun v=>aH fun fv=>by
   have nv:= (bM M v).mp fv.1
   exact⟨fun H=> (bL M v2 nv).mp (H _ ((bL M v1 nv).mpr rfl)),
    fun H _ m=> (bL M v2 nv).mpr (((bL M v1 nv).mp m).trans H)⟩
 intro qf qg v1 v2 h
 refine jD M (P:=fun ψ=> ∀r1 r2,IsVEnv R r1->IsVEnv R r2 →
  (∀v,aK R v ψ → ∀a,au R r1 v a->au R r2 v a) →
  (i7 M ψ r1↔i7 M ψ r2)) (b7 (b7 (bz (gF M (a6 1)) (bz (gF M (a6 0))
  (bz (b7 (bz (g8 M (a6 0) (a6 3)) (b7 (bz (bw M (a6 3) (a6 1) (a6 0))
    (bw M (a6 2) (a6 1) (a6 0))))))
   (gw (bw M (bH (fg M)) (a6 2) (a6 1)) (bw M (bH (fg M)) (a6 2) (a6 0))))))))
  (fun u v hu hv r1 r2 w1 w2 g=>by
   have g':= (eq w1 w2).mp g
   rw [jl M hu hv w1,jl M hu hv w2,g' u ((oc.1 u u v hu hv).mpr (aR rfl)),
    g' v ((oc.1 v u v hu hv).mpr (aU rfl))])
  (fun u v hu hv r1 r2 w1 w2 g=>by
   have g':= (eq w1 w2).mp g
   rw [iJ M hu hv w1,iJ M hu hv w2,g' u ((oc.2.1 u u v hu hv).mpr (aR rfl)),
    g' v ((oc.2.1 v u v hu hv).mpr (aU rfl))])
  (fun _ _ w1 w2 _=> ⟨aD ∘ jJ M w1,aD ∘ jJ M w2⟩)
  (fun a b fa fb ia ib r1 r2 w1 w2 g=>by
   have g':= (eq w1 w2).mp g;rw [jn M fa fb w1,jn M fa fb w2]
   exact imp_congr
    (ia r1 r2 w1 w2 ((eq w1 w2).mpr fun v f=>g' v ((oc.2.2.2.1 v a b fa fb).mpr (aR f))))
    (ib r1 r2 w1 w2 ((eq w1 w2).mpr fun v f=>g' v ((oc.2.2.2.1 v a b fa fb).mpr (aU f)))))
  (fun i a hi fa ia r1 r2 w1 w2 g=>by
   have g':= (eq w1 w2).mp g;rw [iW M hi fa w1,iW M hi fa w2];refine aI fun z=>aH fun hz=>?_
   obtain⟨u1,s1,o1⟩:=b4 M w1 hi hz;obtain⟨u2,s2,o2⟩:=b4 M w2 hi hz
   exact ia _ _ u1 u2 ((eq u1 u2).mpr fun v f=>by
    have nv:= (bM M v).mp f.1
    by_cases e:v=i
    · subst e;exact s1.trans s2.symm
    · rw [o1 v nv e,o2 v nv e,g' v ((oc.2.2.2.2 v i a hi fa).mpr ⟨nv,e,f⟩)]))
  Z hφ qf qg v1 v2 ((eq v1 v2).mpr h)
private theorem lN(M:bi U R){i j Z:U}(hi:R i (a4 M)) (hj:R j (a4 M)) (hφ:aF R Z):
 ∀ {r r'},IsVEnv R r->IsVEnv R r' → (∀v,R v (a4 M)->aY M r' v=aY M r (c8 i j v)) →
  (i7 M (gm M i j Z) r↔i7 M Z r'):=by
 obtain⟨⟨G,hgf,hgv⟩,_,sI,sM,sE,sB,sP,sA⟩:=kE M hi hj
 let Ag:U->U->Prop:=fun r r'=> ∀v,R v (a4 M) → ∀u,u=c8 i j v →
  ∀a,au R r u a->au R r' v a
 have I1: ∀ {r r'},IsVEnv R r->IsVEnv R r' →
  (Ag r r'↔ ∀v,R v (a4 M)->aY M r' v=aY M r (c8 i j v)):=fun vr rb=>aI fun v=>aH fun hv=>
   ⟨fun H=> ((bL M rb hv).mp (H _ rfl _ ((bL M vr (cy hi hj hv)).mpr rfl))).symm,
    fun H _ eu a m=> (bL M rb hv).mpr (((bL M vr (cy hi hj hv)).mp (eu ▸ m)).trans H.symm)⟩
 let Q:U->Prop:=fun ψ=> ∀w,au R G ψ w → ∀r r',IsVEnv R r->IsVEnv R r' →
  Ag r r'->(i7 M w r↔i7 M ψ r')
 have qI: ∀ {ψ},aF R ψ->(Q ψ↔ ∀r r',IsVEnv R r->IsVEnv R r' →
  (∀v,R v (a4 M)->aY M r' v=aY M r (c8 i j v)) →
  (i7 M (gm M i j ψ) r↔i7 M ψ r')):=fun{ψ} qF=>
  ⟨fun H r r' vr rb g=>H _ (hgv ψ qF ▸ (aV M hgf ((bu M ψ).mpr qF)).2)
   r r' vr rb ((I1 vr rb).mpr g),fun H _ m r r' vr rb g=>by
    rw [(aW M hgf ((bu M ψ).mpr qF)).mp m,hgv ψ qF];exact H r r' vr rb ((I1 vr rb).mp g)⟩
 exact(qI hφ).mp (jD M (P:=Q) (b7 (bz (bw M (bH G) (a6 1) (a6 0))
  (b7 (b7 (bz (gF M (a6 1)) (bz (gF M (a6 0))
   (bz (ci M (bH (a4 M)) (b7 (bz (l8 M i j (a6 1) (a6 0)) (b7 (bz (bw M (a6 4) (a6 1) (a6 0))
     (bw M (a6 3) (a6 2) (a6 0)))))))
    (gw (bw M (bH (fg M)) (a6 2) (a6 1)) (bw M (bH (fg M)) (a6 3) (a6 0))))))))))
  (fun u v hu hv=> (qI (dp M hu hv)).mpr fun r r' vr rb g=>by
   rw [sM u v hu hv,jl M (cy hi hj hu) (cy hi hj hv) vr,jl M hu hv rb,g u hu,g v hv])
  (fun u v hu hv=> (qI (c7 M hu hv)).mpr fun r r' vr rb g=>by
   rw [sE u v hu hv,iJ M (cy hi hj hu) (cy hi hj hv) vr,iJ M hu hv rb,g u hu,g v hv])
  ((qI (hW M)).mpr fun _ _ vr rb _=>by
   rw [sB];exact⟨aD ∘ jJ M vr,aD ∘ jJ M rb⟩)
  (fun a b fa fb ia ib=> (qI ((gz M fa.1 fb.1).mpr ⟨fa,fb⟩)).mpr fun r r' vr rb g=>by
   rw [sP a b fa fb,jn M (sI a fa) (sI b fb) vr,jn M fa fb rb]
   exact imp_congr ((qI fa).mp ia r r' vr rb g) ((qI fb).mp ib r r' vr rb g))
  (fun u a hu fa ia=> (qI ((hZ M ⟨_,hu⟩ fa.1).mpr ⟨hu,fa⟩)).mpr fun r r' vr rb g=>by
   have su:=cy hi hj hu;rw [sA u a hu fa,iW M su (sI a fa) vr,iW M hu fa rb]
   refine aI fun z=>aH fun hz=>?_
   obtain⟨v1,s1,o1⟩:=b4 M vr su hz;obtain⟨v2,s2,o2⟩:=b4 M rb hu hz
   exact(qI fa).mp ia _ _ v1 v2 fun w hw=>by
    by_cases e:w=u
    · subst e;exact s2.trans s1.symm
    · rw [o2 w hw e,o1 _ (cy hi hj hw) (mt n9 e),g w hw]) Z hφ)
private theorem gJ(M:bi U R): ∀ (θ:ah) {r:U},IsVEnv R r →
 (i7 M (fw M θ) r↔kb R θ (fun k=>aY M r (be M k)))
 | Formula.mem i j,_,hr=>jl M (bm M i) (bm M j) hr
 | Formula.eq i j,_,hr=>iJ M (bm M i) (bm M j) hr
 | Formula.bot,_,hr=> ⟨aD ∘ jJ M hr,aD⟩
 | Formula.imp Z ψ,_,hr=> (jn M (cM M Z) (cM M ψ) hr).trans (imp_congr (gJ M Z hr) (gJ M ψ hr))
 | Formula.all i Z,r,hr=> (iW M (bm M i) (cM M Z) hr).trans (aI fun a=>aH fun ha=>by
   obtain⟨hv,h1,h2⟩:=b4 M hr (bm M i) ha
   have he: (fun k=>aY M (cY M r (be M i) a) (be M k))=updateEnv (fun k=>aY M r (be M k)) i a:=by
    funext k;by_cases e:k=i
    · subst e;simp [updateEnv,h1]
    · simp [updateEnv,e,h2 _ (bm M k) (mt (g6 M) e)]
   rw [← he];exact gJ M Z hv)
private theorem h9(M:bi U R){b:U}(hb:R b (a4 M))(h4:R (be M 3) b): ∀ (θ:ah) {r:U},IsVEnv R r →
 (i7 M (iV M b θ) r↔kb R θ (fun k=>aY M r (eO M b k)))
 | Formula.mem i j,_,hr=>jl M (du M hb i) (du M hb j) hr
 | Formula.eq i j,_,hr=>iJ M (du M hb i) (du M hb j) hr
 | Formula.bot,_,hr=> ⟨aD ∘ jJ M hr,aD⟩
 | Formula.imp Z ψ,_,hr=>
   (jn M (dM M hb Z) (dM M hb ψ) hr).trans
   (imp_congr (h9 M hb h4 Z hr) (h9 M hb h4 ψ hr))
 | Formula.all i Z,r,hr=>(iW M (du M hb i) (dM M hb Z) hr).trans (aI fun a=>aH fun ha=>by
    obtain⟨hv,h1,h2⟩:=b4 M hr (du M hb i) ha
    have he: (fun k=>aY M (cY M r (eO M b i) a) (eO M b k))=
     updateEnv (fun k=>aY M r (eO M b k)) i a:=by
     funext k;by_cases e:k=i
     · subst e;simp [updateEnv,h1]
     · simp [updateEnv,e,h2 _ (du M hb k) (mt (nY M hb h4) e)]
    rw [← he];exact h9 M hb h4 Z hv)
private theorem lh(M:bi U R): ∃r,IsVEnv R r∧ ∀i,R i (a4 M)->aY M r i=bg M:=by
 rcases iy M (bK M) (cT M (bn M)) (fun _=>bg M)
  (fun _ _=> (dq M (bn M)).mpr rfl) (P:=fun _ y=>y=bg M) (dX M (a6 1) (bH (bg M)))
  (fun _ _ _ _=>aQ) with⟨r,hf,hv⟩
 exact⟨r,(gR M r).mpr ⟨_,cT M (bn M),hf⟩,hv⟩
private def mQ(M:bi U R)(pW pM pP qy:U):U:=cY M (cY M (cY M (cY M (aA (lh M))
  (be M 0) pW) (be M 1) pM) (be M 2) pP) (be M 3) qy
private theorem i8(M:bi U R){pW pM pP qy:U}(h0:aq R pW) (h1:aq R pM) (h2:aq R pP) (h3:aq R qy):
 IsVEnv R (mQ M pW pM pP qy)∧aY M (mQ M pW pM pP qy) (be M 0)=pW∧
 aY M (mQ M pW pM pP qy) (be M 1)=pM∧aY M (mQ M pW pM pP qy) (be M 2)=pP∧
 aY M (mQ M pW pM pP qy) (be M 3)=qy∧ ∀i,R i (a4 M)->(∀k,k<4->i≠be M k) →
  aY M (mQ M pW pM pP qy) i=bg M:=by
 obtain⟨ve,he⟩:=az (lh M);obtain⟨v0,s0,o0⟩:=b4 M ve (bm M 0) h0
 obtain⟨v1,s1,o1⟩:=b4 M v0 (bm M 1) h1;obtain⟨v2,s2,o2⟩:=b4 M v1 (bm M 2) h2
 obtain⟨v3,s3,o3⟩:=b4 M v2 (bm M 3) h3;have ne: ∀ {a b:Nat},a≠b->be M a≠be M b:=fun h=>mt (g6 M) h
 refine⟨v3,?_,?_,?_,s3,fun i hi hn=>?_⟩
 · dsimp [mQ];rw [o3 _ (bm M 0) (ne (by omega)),
    o2 _ (bm M 0) (ne (by omega)),o1 _ (bm M 0) (ne (by omega)),s0]
 · dsimp [mQ];rw [o3 _ (bm M 1) (ne (by omega)),o2 _ (bm M 1) (ne (by omega)),s1]
 · dsimp [mQ];rw [o3 _ (bm M 2) (ne (by omega)),s2]
 · dsimp [mQ];rw [o3 i hi (hn 3 (by omega)),o2 i hi (hn 2 (by omega)),
    o1 i hi (hn 1 (by omega)),o0 i hi (hn 0 (by omega)),he i hi]
private theorem kQ(M:bi U R){Z pW pM pP qy:U}(h0:aq R pW) (h1:aq R pM) (h2:aq R pP) (h3:aq R qy):
 SatV4 R Z pW pM pP qy↔i7 M Z (mQ M pW pM pP qy):=by
 obtain⟨ve,e0,e1,e2,e3,eo⟩:=i8 M h0 h1 h2 h3
 refine⟨fun⟨T,r,p,hT,hr,m0,m1,m2,m3,mo,hp,hm⟩=>?_,fun⟨p,hp,hm⟩=>?_⟩
 · rw [lW M hT]at hm
   have er:r=mQ M pW pM pP qy:=ob M hr ve fun i hi=>by
    by_cases c0:i=be M 0
    · subst c0;exact((bL M hr hi).mp (m0 _ ((dC M 0 _).mpr rfl))).symm.trans e0.symm
    · by_cases c1:i=be M 1
      · subst c1;exact((bL M hr hi).mp (m1 _ ((dC M 1 _).mpr rfl))).symm.trans e1.symm
      · by_cases c2:i=be M 2
        · subst c2;exact((bL M hr hi).mp (m2 _ ((dC M 2 _).mpr rfl))).symm.trans e2.symm
        · by_cases c3:i=be M 3
          · subst c3;exact((bL M hr hi).mp (m3 _ ((dC M 3 _).mpr rfl))).symm.trans e3.symm
          · have hn: ∀k,k<4->i≠be M k:=fun k hk=>by
             match k with
             | 0=>exact c0
             | 1=>exact c1
             | 2=>exact c2
             | 3=>exact c3
             | k+4=>omega
            exact((bL M hr hi).mp (mo i _ ((bM M i).mpr hi)
             (fun k hk nk=>hn k hk ((dC M k i).mp nk))
             (bE M))).symm.trans (eo i hi hn).symm
   exact er ▸ ⟨p,hp,hm⟩
 · exact⟨fg M,_,p,kP M,ve,fun _ n=> (dC M 0 _).mp n ▸ (bL M ve (bm M 0)).mpr e0.symm,
    fun _ n=> (dC M 1 _).mp n ▸ (bL M ve (bm M 1)).mpr e1.symm,
    fun _ n=> (dC M 2 _).mp n ▸ (bL M ve (bm M 2)).mpr e2.symm,
    fun _ n=> (dC M 3 _).mp n ▸ (bL M ve (bm M 3)).mpr e3.symm,
    fun i e hi hn he=> (di M e).mp he ▸ (bL M ve ((bM M i).mp hi)).mpr
     (eo i ((bM M i).mp hi) fun k hk ik=>hn k hk ((dC M k i).mpr ik)).symm,hp,hm⟩
private def cR(R:U->U->Prop)(P: (Nat->U)->Prop):Prop:= ∃θ:ah, ∀N,(∀k,aq R (N k))->(kb R θ N↔P N)
private theorem cN{P Q: (Nat->U)->Prop}(h:cR R P)(he: ∀N,(∀k,aq R (N k))->(P N↔Q N)):cR R Q:=
 let⟨θ,hθ⟩:=h;⟨θ,fun N hs=> (hθ N hs).trans (he N hs)⟩
private def oM(f:Nat->Nat):ah->ah
 | Formula.mem i j=>aa (f i) (f j)
 | Formula.eq i j=>ad (f i) (f j)
 | Formula.bot=>Formula.bot
 | Formula.imp Z ψ=>ae (oM f Z) (oM f ψ)
 | Formula.all i Z=>af (f i) (oM f Z)
private theorem k6{f:Nat->Nat}(hf: ∀a b,f a=f b->a=b):
 ∀ (θ:ah) (N:Nat->U),kb R (oM f θ) N↔kb R θ (fun k=>N (f k))
 | Formula.mem _ _,_=>aQ
 | Formula.eq _ _,_=>aQ
 | Formula.bot,_=>aQ
 | Formula.imp Z ψ,N=>imp_congr (k6 hf Z N) (k6 hf ψ N)
 | Formula.all i Z,N=>aI fun a=>imp_congr aQ ((k6 hf Z _).trans (by
  have he: (fun k=>updateEnv N (f i) a (f k))=updateEnv (fun k=>N (f k)) i a:=by
   funext k;by_cases h:k=i
   · subst h;simp [updateEnv]
   · simp [updateEnv,h,mt (hf k i) h]
  rw [he]))
private theorem dT(i j:Nat):cR R (fun N=>R (N i) (N j)):=⟨aa i j,fun _ _=>aQ⟩
private theorem lj(i j:Nat):cR R (fun N=>N i=N j):=⟨ad i j,fun _ _=>aQ⟩
private theorem oq:cR R (fun _=>False):= ⟨Formula.bot,fun _ _=>aQ⟩
private theorem d6{P Q: (Nat->U)->Prop}(hP:cR R P)(hQ:cR R Q):cR R (fun N=>P N->Q N):=
 let⟨Z,h1⟩:=hP;let⟨ψ,h2⟩:=hQ;⟨ae Z ψ,fun N s=>imp_congr (h1 N s) (h2 N s)⟩
private theorem kk{P: (Nat->U)->Prop}(h:cR R P):cR R (fun N=> ¬P N):=d6 h oq
private theorem m8{P Q: (Nat->U)->Prop}(hP:cR R P)(hQ:cR R Q):cR R (fun N=>P N∨Q N):=
 cN (d6 (kk hP) hQ) fun _ _=>⟨fun h=>Classical.byCases aR (aU ∘ h),fun h n=>h.elim (aD ∘ n) id⟩
private theorem bD{P Q: (Nat->U)->Prop}(hP:cR R P)(hQ:cR R Q):cR R (fun N=>P N∧Q N):=
 cN (kk (d6 hP (kk hQ))) fun _ _=>⟨fun h=> ⟨aB fun n=>h fun p _=>n p,
   aB fun n=>h fun _ q=>n q⟩,fun⟨p,q⟩ h=>h p q⟩
private theorem iH{P Q: (Nat->U)->Prop}(hP:cR R P)(hQ:cR R Q):cR R (fun N=>P N↔Q N):=
 cN (bD (d6 hP hQ) (d6 hQ hP)) fun _ _=>⟨fun⟨a,b⟩=> ⟨a,b⟩,fun⟨a,b⟩=> ⟨a,b⟩⟩
private theorem cZ{Q: (Nat->U)->Prop}(h:cR R Q):cR R (fun N=> ∀a,aq R a->Q (ca a N)):=by
 obtain⟨θ,hθ⟩:=h;let B:=gX θ;let sh:ah->ah:=oM (· +1)
 have _:=sh;let g:Nat->Nat:=fun k=>if k=0 then B else if k≤B then k - 1 else k
 have ig: ∀a b,g a=g b->a=b:=fun a b e=>by
  dsimp [g]at e
  by_cases a0:a=0<;> by_cases b0:b=0<;>
   by_cases a1:a≤B<;> by_cases b1:b≤B<;>
   simp [a0,b0,a1,b1]at e<;> omega
 refine⟨af B (oM g θ),fun N hs=>aI fun a=>aH fun ha=>(k6 ig θ _).trans ?_⟩
 have Lh: ∀ (χ:ah) (qf qg:Nat->U),(∀v,aN v χ->qf v=qg v) →
  (kb R χ qf↔kb R χ qg):=by
  intro χ;induction χ with
  | mem i j=>intro _ _ e;dsimp [kb];rw [e i (aR rfl),e j (aU rfl)]
  | eq i j=>intro _ _ e;dsimp [kb];rw [e i (aR rfl),e j (aU rfl)]
  | bot=>intro _ _ _;exact aQ
  | imp p q ip iq=>
   intro r1 r2 e
   exact imp_congr (ip r1 r2 fun v fv=>e v (aR fv)) (iq r1 r2 fun v fv=>e v (aU fv))
  | all i p ip=>
   intro r1 r2 e
   exact aI fun z=>aH fun _=>ip _ _ fun v fv=>by
    by_cases vi:v=i
    · subst vi;simp [updateEnv]
    · simp [updateEnv,vi,e v ⟨vi,fv⟩]
 refine(Lh θ _ (ca a N) fun v fv=>?_).trans
  (hθ (ca a N) fun k=>by cases k with|zero=>exact ha|succ k=>exact hs k)
 have hv:v<B:=aB fun h=>hN θ (by omega) fv
 cases v with
 | zero=>simp [g,updateEnv,ca]
 | succ m=>
  have m1:m+1≤B:=by omega
  have m2:m≠B:=by omega
  simp [g,m1,m2,updateEnv,ca]
private theorem bT{Q: (Nat->U)->Prop}(h:cR R Q):cR R (fun N=> ∃a,aq R a∧Q (ca a N)):=
 cN (kk (cZ (kk h))) fun _ _=>⟨fun H=>aB fun n=>H fun a s p=>n ⟨a,s,p⟩,fun⟨a,s,p⟩ H=>H a s p⟩
private theorem ee(b:Nat){Q: (Nat->U)->Prop}(h:cR R Q):cR R (fun N=> ∀a,R a (N b)->Q (ca a N)):=
 cN (cZ (d6 (dT 0 (b+1)) h)) fun _ _=>⟨fun H a m=>H a ⟨_,m⟩ m,fun H a _ m=>H a m⟩
private theorem hL(b:Nat){Q: (Nat->U)->Prop}(h:cR R Q):cR R (fun N=> ∃a,R a (N b)∧Q (ca a N)):=
 cN (bT (bD (dT 0 (b+1)) h)) fun _ _=>⟨fun⟨a,_,m,p⟩=> ⟨a,m,p⟩,fun⟨a,m,p⟩=> ⟨a,⟨_,m⟩,m,p⟩⟩
private theorem jp(e:Nat):cR R (fun N=>IsEmpty R (N e)):=cN (cZ (kk (dT 0 (e+1)))) fun _ _=>
  ⟨fun H z m=>H z ⟨_,m⟩ m,fun H z _ m=>H z m⟩
private theorem o5(a s:Nat):cR R (fun N=>aM R (N a) (N s)):=
 cN (cZ (iH (dT 0 (s+1)) (lj 0 (a+1)))) fun _ hs=>
  ⟨fun H z=> ⟨fun m=> (H z ⟨_,m⟩).mp m,fun e=> (H z (e.symm ▸ hs a)).mpr e⟩,fun H z _=>H z⟩
private theorem nA(a b p:Nat):cR R (fun N=>IsUnordPair R (N a) (N b) (N p)):=
 cN (cZ (iH (dT 0 (p+1)) (m8 (lj 0 (a+1)) (lj 0 (b+1)))))
  fun _ hs=> ⟨fun H z=> ⟨fun m=> (H z ⟨_,m⟩).mp m,
   fun o=> (H z (o.elim (·.symm ▸ hs a) (·.symm ▸ hs b))).mpr o⟩,fun H z _=>H z⟩
private theorem gn(a b p:Nat):cR R (fun N=>aL R (N a) (N b) (N p)):=cN (bT (bT (bD (o5 (a+2) 1)
  (bD (nA (a+2) (b+2) 0) (nA 1 0 (p+2)))))) fun _ _=>⟨fun⟨s,_,t,_,h⟩=> ⟨s,t,h⟩,
   fun⟨s,t,h1,h2,h3⟩=> ⟨s,⟨_,(h3 s).mpr (aR rfl)⟩,t,⟨_,(h3 t).mpr (aU rfl)⟩,h1,h2,h3⟩⟩
private theorem ju(x y:Nat):cR R (fun N=>IsSucc R (N x) (N y)):=
 cN (cZ (iH (dT 0 (y+1)) (m8 (dT 0 (x+1)) (lj 0 (x+1)))))
  fun _ hs=> ⟨fun H z=> ⟨fun m=> (H z ⟨_,m⟩).mp m,
   fun o=> (H z (o.elim (⟨_,·⟩) (·.symm ▸ hs x))).mpr o⟩,fun H z _=>H z⟩
private theorem k7(M:bi U R): ∀ (n x:Nat),cR R (fun N=>N x=be M n)
 | 0,x=>cN (jp x) fun _ _=>di M _
 | n+1,x=>cN (bT (bD (k7 M n 0) (ju 0 (x+1)))) fun _ _=>
  ⟨fun⟨_,_,e,s⟩=> (bN M (bb M n)).mp (by dsimp [ca]at e s;rwa [← e]),
   fun e=> ⟨_,bb M n,rfl,by dsimp [ca];rw [e];exact(bN M (bb M n)).mpr rfl⟩⟩
private theorem nB(M:bi U R)(n a t:Nat):cR R (fun N=>N t=fm M n (N a)):=
 cN (bT (bD (k7 M n 0) (gn 0 (a+1) (t+1)))) fun _ hs=>
  ⟨fun⟨_,_,e,p⟩=>bB M (by dsimp [ca]at e p;rwa [← e]),
   fun e=> ⟨_,bb M n,rfl,by dsimp [ca];rw [e];exact a8 M (bb M n) (hs a)⟩⟩
private theorem oD(M:bi U R)(n a b t:Nat):cR R (fun N=>N t=eV M n (N a) (N b)):=
 cN (bT (bD (gn (a+1) (b+1) 0) (nB M n 0 (t+1)))) fun _ hs=>
  ⟨fun⟨_,_,p,e⟩=>by dsimp [ca]at p e;rwa [bB M p]at e,
   fun e=> ⟨_,bt M (hs a) (hs b),a8 M (hs a) (hs b),e⟩⟩
private theorem cF(f x y:Nat):cR R (fun N=>au R (N f) (N x) (N y)):=
 cN (bT (bD (gn (x+1) (y+1) 0) (dT 0 (f+1)))) fun _ _=>
  ⟨fun⟨p,_,h⟩=> ⟨p,h⟩,fun⟨p,h1,h2⟩=> ⟨p,⟨_,h2⟩,h1,h2⟩⟩
private theorem gG(f a b:Nat):cR R (fun N=>ay R (N f) (N a) (N b)):=
 cN (bD (ee f (hL (a+1) (hL (b+2) (gn 1 0 2)))) (ee a (hL (b+1) (bD (cF (f+2) 1 0)
   (cZ (d6 (cF (f+3) 2 0) (lj 0 1))))))) fun _ hs=>
  ⟨fun⟨h1,h2⟩=> ⟨hs f,fun p mp=>let⟨x,hx,y,hy,pr⟩:=h1 p mp;⟨x,y,hx,hy,pr⟩,
   fun x hx=>let⟨y,hy,m,u⟩:=h2 x hx
   ⟨y,hy,m,fun y' m'=>u y' (let⟨_,p,_⟩:=m';(b5 p).2) m'⟩⟩,
   fun⟨_,h1,h2⟩=> ⟨fun p mp=>let⟨x,y,hx,hy,pr⟩:=h1 p mp;⟨x,hx,y,hy,pr⟩,
    fun x hx=>let⟨y,hy,m,u⟩:=h2 x hx
    ⟨y,hy,m,fun y' _ m'=>u y' m'⟩⟩⟩
private theorem ly(M:bi U R)(w:Nat):cR R (fun N=>N w=a4 M):=by
 have D2: ∀u,cR R (fun N=>IsInductive R (N u)):=fun u=>
  cN (bD (hL u (jp 0)) (ee u (hL (u+1) (ju 1 0))))
   fun _ _=> ⟨fun⟨⟨e,m,he⟩,h2⟩=> ⟨⟨e,he,m⟩,fun x m=>let⟨y,my,sy⟩:=h2 x m;⟨y,sy,my⟩⟩,
    fun⟨⟨e,he,m⟩,h2⟩=> ⟨⟨e,m,he⟩,fun x m=>let⟨y,sy,my⟩:=h2 x m;⟨y,my,sy⟩⟩⟩
 exact cN (bD (D2 w) (cZ (d6 (D2 0) (ee (w+1) (dT 0 1))))) fun N hs=>by
   refine Iff.trans ⟨fun⟨h1,h2⟩=> ⟨hs w,?_,fun u su iu=>h2 u su ?_⟩,
    fun⟨_,h1,h2⟩=> ⟨?_,fun u su iu=>h2 u su ?_⟩⟩ (ie M (N w))
   · exact h1
   · exact iu
   · exact h1
   · exact iu
private theorem mR(a:Nat):cR R (fun N=>aE R (N a)):=cN (bD (ee a (ee 0 (dT 0 (a+2))))
  (ee a (ee 0 (ee 0 (dT 0 2))))) fun _ hs=>
  ⟨fun⟨h1,h2⟩=> ⟨hs a,fun y z m1 m2=>h1 y m1 z m2,fun x m1 y z m2 m3=>h2 x m1 y m2 z m3⟩,
   fun⟨_,h1,h2⟩=> ⟨fun y m1 z m2=>h1 y z m1 m2,fun x m1 y m2 z m3=>h2 x m1 y z m2 m3⟩⟩
private theorem pc(M:bi U R)(l g:Nat):cR R (fun N=>kf M (N l) (N g)):=
 cN (bD (mR l) (bD (bT (gG (g+1) (l+1) 0)) (ee l (cZ (d6 (cF (g+2) 1 0) (cZ
   (iH (dT 0 1) (hL 2 (cZ (d6 (cF (g+5) 1 0)
    (ee 2 (dT 0 1)))))))))))) fun N _=>aG fun ho=>aG fun⟨_,_,hf⟩=>aI fun γ=>aH fun pJ=>
   ⟨fun H z=> ⟨fun m=>let⟨δ,py,q⟩:= (H _ ⟨_,(aV M hf pJ).1⟩ (aV M hf pJ).2 z ⟨_,m⟩).mp m
    ⟨⟨_,m⟩,δ,py,fun w mw=>q _ ⟨_,(aV M hf (ho.2.1 γ δ pJ py)).1⟩ (aV M hf (ho.2.1 γ δ pJ py)).2 w
      mw⟩,fun⟨sz,δ,py,q⟩=> (H _ ⟨_,(aV M hf pJ).1⟩ (aV M hf pJ).2 z sz).mpr
     ⟨δ,py,fun _ _ m w mw=>by dsimp [ca]at m;rw [(aW M hf (ho.2.1 γ δ pJ py)).mp m];exact q w mw⟩⟩,
    fun H _ _ m z sz=>by
     dsimp [ca]at m;rw [(aW M hf pJ).mp m]
     exact(H z).trans ⟨fun⟨_,δ,py,q⟩=> ⟨δ,py,fun _ _ m' w mw=>by
      dsimp [ca]at m';rw [(aW M hf (ho.2.1 γ δ pJ py)).mp m'];exact q w mw⟩,
      fun⟨δ,py,q⟩=> ⟨sz,δ,py,fun w mw=>q _ ⟨_,(aV M hf (ho.2.1 γ δ pJ py)).1⟩ (aV M hf (ho.2.1 γ δ
        pJ py)).2 w mw⟩⟩⟩
private theorem k9(M:bi U R)(x a:Nat):cR R (fun N=>aE R (N a)∧R (N x) (cG M (N a))):=
 cN (bD (mR a) (bT (bD (ju (a+1) 0) (bT (bD (pc M 1 0) (bT (bD (cF 1 (a+3) 0)
   (dT (x+3) 0)))))))) fun N _=>aG fun ho=>⟨fun⟨_,_,hs,g,_,hg,_,_,m,mx⟩=>by
   rcases(bN M ho.1).mp hs with rfl;obtain⟨_,_,hf⟩:=hg.2.1;have ha:= (a5 M ho.1).mpr (aU rfl)
   rwa [← dW M hg ha, ← (aW M hf ha).mp m],fun mx=>by
    have so:=bR M ho;obtain⟨g,hg⟩:=fT M so
    obtain⟨_,_,hf⟩:=hg.2.1;have ha:= (a5 M ho.1).mpr (aU rfl)
    exact⟨_,so.1,(bN M ho.1).mpr rfl,g,hf.1,hg,_,cs M ho,dW M hg ha ▸ (aV M hf ha).2,mx⟩⟩
private theorem nC(M:bi U R)(x a:Nat):cR R (fun N=>N a=eY M (N x)):=
 cN (bD (k9 M x a) (ee a (kk (k9 M (x+1) 0)))) fun N hs=>⟨fun⟨⟨ho,mx⟩,mn⟩=>by
   obtain⟨mo,mm,ml⟩:=dZ M (hs x);rcases b6 M ho mo with l|e|g
   · exact aD (ml _ l mx)
   · exact e
   · exact aD (mn _ g ⟨mo,mm⟩),fun e=>by
    rw [e];obtain⟨mo,mm,ml⟩:=dZ M (hs x);exact⟨⟨mo,mm⟩,fun β hβ ⟨_,m⟩=>ml β hβ m⟩⟩
private theorem iX(M:bi U R)(a b:Nat):cR R (fun N=>aE R (N a)∧N b=cP M (N a)):=
 cN (bD (mR a) (bD (mR b) (bT (bD (ly M 0) (bT (bT (bD (gG 1 2 0) (bD
   (bT (bD (jp 0) (cF 2 0 (a+4)))) (bD (ee 2 (bT (bD (ju 1 0) (bT (bT
     (bD (cF 5 3 1) (bD (cF 5 2 0) (ju 1 0)))))))) (cZ (iH (dT 0 (b+4))
     (hL 3 (bT (bD (cF 4 1 0) (dT 2 0))))))))))))))) fun N _=>aG fun ha=>by
   refine Iff.trans ?_ (ln M ha)
   refine⟨fun⟨_,_,_,hw,f,_,r,rs,hf,⟨_,_,he,m0⟩,hst,hu⟩=>by
    dsimp [ca]at hw hf he m0 hst hu;rw [hw]at hf hst hu;rw [(di M _).mp he]at m0
    exact⟨f,r,rs,hf,((aW M hf (bF M)).mp m0).symm,fun n hn=>by
      obtain⟨_,_,hs,_,_,_,_,m1,m2,su⟩:=hst n hn;rcases(bN M ⟨_,hn⟩).mp hs with rfl
      rw [(aW M hf hn).mp m1,(aW M hf (br M hn)).mp m2]at su;exact(bN M ⟨r,(aV M hf hn).1⟩).mp su,
     jK M fun γ=> ⟨fun m=>let⟨n,hn,y,_,mn,mγ⟩:= (hu γ ⟨_,m⟩).mp m
      (db M (dy M hf.1).1).mpr ⟨y,(dh M hf).mpr ⟨n,hn,((aW M hf hn).mp mn).symm⟩,mγ⟩,
      fun m=>let⟨y,my,mγ⟩:= (db M (dy M hf.1).1).mp m
       let⟨n,hn,ey⟩:= (dh M hf).mp my
       (hu γ ⟨y,mγ⟩).mpr ⟨n,hn,y,⟨_,my⟩,ey ▸ (aV M hf hn).2,mγ⟩⟩⟩,fun⟨f,r,rs,hf,h0,hs,hβ⟩=>
     ⟨(ln M ha).mp ⟨f,r,rs,hf,h0,hs,hβ⟩ ▸ (cq M ha).1,_,bK M,rfl,f,hf.1,r,rs,hf,
      ⟨_,bn M,bE M,by dsimp [ca];rw [← h0];exact(aV M hf (bF M)).2⟩,
      fun n hn=> ⟨_,cp M ⟨_,hn⟩,(bN M ⟨_,hn⟩).mpr rfl,
       _,⟨r,(aV M hf hn).1⟩,_,⟨r,(aV M hf (br M hn)).1⟩,(aV M hf hn).2,(aV M hf (br M hn)).2,
       by dsimp [ca];rw [hs n hn];exact(bN M ⟨r,(aV M hf hn).1⟩).mpr rfl⟩,fun γ _=>by
       dsimp [ca];rw [hβ]
       exact(db M (dy M hf.1).1).trans ⟨fun⟨y,my,mγ⟩=>let⟨n,hn,ey⟩:= (dh M hf).mp my
         ⟨n,hn,y,⟨_,my⟩,ey ▸ (aV M hf hn).2,mγ⟩,fun⟨n,hn,y,_,mn,mγ⟩=>
          ⟨y,(dh M hf).mpr ⟨n,hn,((aW M hf hn).mp mn).symm⟩,mγ⟩⟩⟩⟩
private theorem o6(M:bi U R){P:U->U->U->U->Prop}(h:cR R (fun N=>P (N 0) (N 1) (N 2) (N 3))):
 ∃vD,aF R vD∧ ∀pW pM pP qy,aq R pW->aq R pM->aq R pP->aq R qy →
  (SatV4 R vD pW pM pP qy↔P pW pM pP qy):=by
 obtain⟨θ,hθ⟩:=h;refine⟨fw M θ,cM M θ,fun pW pM pP qy h0 h1 h2 h3=>?_⟩
 obtain⟨ve,e0,e1,e2,e3,_⟩:=i8 M h0 h1 h2 h3
 rw [kQ M h0 h1 h2 h3,gJ M θ ve,hθ _ (fun k=>g3 M ve (bm M k))];dsimp;rw [e0,e1,e2,e3]
end Sec3
noncomputable section Sec4
variable {U:Type} {R:U->U->Prop}
private def gH(M:bi U R)(a:U):U:=lQ M (dc M (be M 0) a)
private def jq(M:bi U R)(a b:U):U:=gr M (dc M (be M 0) a) (dc M (be M 1) b)
private theorem jA(M:bi U R){a:U}(ha:aq R a):aq R (gH M a):=cT M (bt M (bb M 0) ha)
private theorem lY(M:bi U R){a b:U}(ha:aq R a)(hb:aq R b):aq R (jq M a b):=
 dv M (bt M (bb M 0) ha) (bt M (bb M 1) hb)
private theorem iY(M:bi U R){a b:U}(ha:aq R a)(hb:aq R b)(h:gH M a=gH M b):a=b:=by
 have p0:=bt M (bb M 0) ha;have p1:=bt M (bb M 0) hb
 have m:R (dc M (be M 0) a) (gH M b):=h ▸ (dq M p0).mpr rfl
 exact(fZ M (bb M 0) ha (bb M 0) hb ((dq M p1).mp m)).2
private theorem lA(M:bi U R){a b a' b':U}(ha:aq R a) (hb:aq R b) (qh:aq R a') (rL:aq R b')
 (h:jq M a b=jq M a' b'):a=a'∧b=b':=by
 have s0:=bb M 0;have s1:=bb M 1;have w6:be M 0≠be M 1:=fun e=>by have:=g6 M e;omega
 have m0:R (dc M (be M 0) a) (jq M a' b'):=h ▸ (bX M (bt M s0 ha) (bt M s1 hb)).mpr (aR rfl)
 have m1:R (dc M (be M 1) b) (jq M a' b'):=h ▸ (bX M (bt M s0 ha) (bt M s1 hb)).mpr (aU rfl)
 refine⟨?_,?_⟩
 · rcases(bX M (bt M s0 qh) (bt M s1 rL)).mp m0 with e|e
   · exact(fZ M s0 ha s0 qh e).2
   · exact aD (w6 (fZ M s0 ha s1 rL e).1)
 · rcases(bX M (bt M s0 qh) (bt M s1 rL)).mp m1 with e|e
   · exact aD (w6 (fZ M s1 hb s0 qh e).1.symm)
   · exact(fZ M s1 hb s1 rL e).2
private theorem e7(M:bi U R){t A:U}:ay R t (be M 0) A↔t=bg M:=
 ⟨fun hf=>jK M fun p=> ⟨fun mp=>let⟨x,_,hx,_,_⟩:=hf.2.1 p mp
  aD (bE M x hx),fun mp=>aD (bE M p mp)⟩,fun e=>e ▸ ⟨bn M,fun p mp=>aD (bE M p mp),
   fun x hx=>aD (bE M x hx)⟩⟩
private theorem dE(M:bi U R){t A:U}:ay R t (be M 1) A↔ ∃a,R a A∧t=gH M a:=by
 have s0:=bb M 0
 have m1: ∀ {x},R x (be M 1)↔x=be M 0:=fun{x}=>
  (fl M 1 x).trans ⟨fun⟨j,hj,e⟩=> (by cases j with|zero=>exact e|succ _=>omega),fun e=> ⟨0,by
    omega,e⟩⟩
 refine⟨fun hf=>?_,fun⟨a,ha,e⟩=>?_⟩
 · obtain⟨a,ha,⟨p0,Aw,I2⟩,hu⟩:=hf.2.2 _ (m1.mpr rfl)
   refine⟨a,ha,jK M fun p=> ⟨fun mp=> (dq M (bt M s0 ⟨A,ha⟩)).mpr (by
    obtain⟨x,y,hx,_,hp⟩:=hf.2.1 p mp;rw [m1.mp hx]at hp;rw [hu y ⟨p,hp,mp⟩]at hp;exact bB M hp),
    fun mp=>by rw [(dq M (bt M s0 ⟨A,ha⟩)).mp mp, ← bB M Aw];exact I2⟩⟩
 · subst e;have sa:aq R a:= ⟨A,ha⟩;have ps:=bt M s0 sa
   refine⟨jA M sa,fun p mp=> ⟨_,a,m1.mpr rfl,ha,(dq M ps).mp mp ▸ a8 M s0 sa⟩,fun x hx=>by
     rcases m1.mp hx with rfl
     exact⟨a,ha,⟨_,a8 M s0 sa,(dq M ps).mpr rfl⟩,
      fun y ⟨p,hp,mp⟩=> (bo M hp ((dq M ps).mp mp ▸ a8 M s0 sa)).2⟩⟩
private theorem eT(M:bi U R){t A:U}:ay R t (be M 2) A↔ ∃a b,R a A∧R b A∧t=jq M a b:=by
 have s0:=bb M 0;have s1:=bb M 1;have w6:be M 0≠be M 1:=fun e=>by have:=g6 M e;omega
 have m2: ∀ {x},R x (be M 2)↔ (x=be M 0∨x=be M 1):=fun{x}=>(fl M 2 x).trans ⟨fun⟨j,hj,e⟩=>by
   rcases(show j=0∨j=1 by omega) with rfl|rfl
   · exact aR e
   · exact aU e,fun o=>o.elim (fun e=> ⟨0,by omega,e⟩) (fun e=> ⟨1,by omega,e⟩)⟩
 refine⟨fun hf=>?_,fun⟨a,b,ha,hb,e⟩=>?_⟩
 · obtain⟨a,ha,⟨p0,Aw,I2⟩,se⟩:=hf.2.2 _ (m2.mpr (aR rfl))
   obtain⟨b,hb,⟨p1,qK,mp1⟩,EB⟩:=hf.2.2 _ (m2.mpr (aU rfl))
   have q0:=bt M s0 ⟨A,ha⟩;have q1:=bt M s1 ⟨A,hb⟩
   refine⟨a,b,ha,hb,jK M fun p=> ⟨fun mp=> (bX M q0 q1).mpr ?_,fun mp=>?_⟩⟩
   · obtain⟨x,y,hx,_,hp⟩:=hf.2.1 p mp;rcases m2.mp hx with rfl|rfl
     · rw [se y ⟨p,hp,mp⟩]at hp;exact aR (bB M hp)
     · rw [EB y ⟨p,hp,mp⟩]at hp;exact aU (bB M hp)
   · rcases(bX M q0 q1).mp mp with rfl|rfl
     · rwa [← bB M Aw]
     · rwa [← bB M qK]
 · subst e;have sa:aq R a:= ⟨A,ha⟩;have sb:aq R b:= ⟨A,hb⟩;have q0:=bt M s0 sa;have q1:=bt M s1 sb
   refine⟨lY M sa sb,fun p mp=>?_,fun x hx=>?_⟩
   · rcases(bX M q0 q1).mp mp with rfl|rfl
     · exact⟨_,a,m2.mpr (aR rfl),ha,a8 M s0 sa⟩
     · exact⟨_,b,m2.mpr (aU rfl),hb,a8 M s1 sb⟩
   · rcases m2.mp hx with rfl|rfl
     · refine⟨a,ha,⟨_,a8 M s0 sa,(bX M q0 q1).mpr (aR rfl)⟩,fun y ⟨p,hp,mp⟩=>?_⟩
       rcases(bX M q0 q1).mp mp with rfl|rfl
       · exact(bo M hp (a8 M s0 sa)).2
       · exact aD (w6 (bo M hp (a8 M s1 sb)).1)
     · refine⟨b,hb,⟨_,a8 M s1 sb,(bX M q0 q1).mpr (aU rfl)⟩,fun y ⟨p,hp,mp⟩=>?_⟩
       rcases(bX M q0 q1).mp mp with rfl|rfl
       · exact aD (w6 (bo M hp (a8 M s0 sa)).1.symm)
       · exact(bo M hp (a8 M s1 sb)).2
private theorem n4(M:bi U R){π:U}:IsFuncComp R π (be M 0) (bg M) (bg M):=
 fun i _ _ hi=>aD (bE M i hi)
private theorem lH(M:bi U R){π A B a a':U}(hπ:ay R π A B) (ha:R a A) (qh:R a' B):
 IsFuncComp R π (be M 1) (gH M a) (gH M a')↔aY M π a=a':=by
 have s0:=bb M 0;have sa:aq R a:= ⟨A,ha⟩;have I3:aq R a':= ⟨B,qh⟩
 have mt: ∀ {u y},aq R u->(au R (gH M u) (be M 0) y↔y=u):=fun{u y} su=>⟨fun⟨p,hp,mp⟩=>
   (bo M hp ((dq M (bt M s0 su)).mp mp ▸ a8 M s0 su)).2,
   fun e=>by subst e;exact⟨_,a8 M s0 su,(dq M (bt M s0 su)).mpr rfl⟩⟩
 exact⟨fun H=> (mt I3).mp (H _ a _ (cJ M) ((mt sa).mpr rfl) (aV M hπ ha).2),
  fun e i u v hi mu mv=>by
   obtain⟨j,hj,rfl⟩:= (fl M 1 i).mp hi;obtain rfl:j=0:=by omega
   rcases(mt sa).mp mu with rfl;rw [(aW M hπ ha).mp mv,e];exact(mt I3).mpr rfl⟩
private theorem l9(M:bi U R){π A B a b a' b':U}
 (hπ:ay R π A B) (ha:R a A) (hb:R b A) (qh:R a' B) (rL:R b' B):
 IsFuncComp R π (be M 2) (jq M a b) (jq M a' b')↔(aY M π a=a'∧aY M π b=b'):=by
 have fa:ay R (jq M a b) (be M 2) A:= (eT M).mpr ⟨a,b,ha,hb,rfl⟩
 have fb:ay R (jq M a' b') (be M 2) B:= (eT M).mpr ⟨a',b',qh,rL,rfl⟩
 have h0:R (be M 0) (be M 2):=cJ M;have h1:R (be M 1) (be M 2):=cJ M
 have m0: ∀ {u v:U},R u A∨R u B->aq R u->aq R v →
  au R (jq M u v) (be M 0) u∧au R (jq M u v) (be M 1) v:=fun _ su sv=>by
   have q0:=bt M (bb M 0) su;have q1:=bt M (bb M 1) sv
   exact⟨⟨_,a8 M (bb M 0) su,(bX M q0 q1).mpr (aR rfl)⟩,
    ⟨_,a8 M (bb M 1) sv,(bX M q0 q1).mpr (aU rfl)⟩⟩
 obtain⟨Ay,Gz⟩:=m0 (aR ha) ⟨A,ha⟩ ⟨A,hb⟩;obtain⟨I4,I5⟩:=m0 (aU qh) ⟨B,qh⟩ ⟨B,rL⟩
 have u0: ∀ {y},au R (jq M a b) (be M 0) y↔y=a:=
  ⟨fun m=> ((aW M fa h0).mp m).trans ((aW M fa h0).mp Ay).symm,fun e=>e ▸ Ay⟩
 have u1: ∀ {y},au R (jq M a b) (be M 1) y↔y=b:=
  ⟨fun m=> ((aW M fa h1).mp m).trans ((aW M fa h1).mp Gz).symm,fun e=>e ▸ Gz⟩
 have v0: ∀ {y},au R (jq M a' b') (be M 0) y↔y=a':=
  ⟨fun m=> ((aW M fb h0).mp m).trans ((aW M fb h0).mp I4).symm,fun e=>e ▸ I4⟩
 have v1: ∀ {y},au R (jq M a' b') (be M 1) y↔y=b':=
  ⟨fun m=> ((aW M fb h1).mp m).trans ((aW M fb h1).mp I5).symm,fun e=>e ▸ I5⟩
 exact⟨fun H=> ⟨v0.mp (H _ a _ h0 Ay (aV M hπ ha).2),v1.mp (H _ b _ h1 Gz (aV M hπ hb).2)⟩,
  fun⟨ea,eb⟩ i u v hi mu mv=>by
   obtain⟨j,hj,rfl⟩:= (fl M 2 i).mp hi;rcases(show j=0∨j=1 by omega) with rfl|rfl
   · rcases u0.mp mu with rfl;exact v0.mpr (((aW M hπ ha).mp mv).trans ea)
   · rcases u1.mp mu with rfl;exact v1.mpr (((aW M hπ hb).mp mv).trans eb)⟩
private theorem gp(M:bi U R): ∀ (n:Nat) (F:Nat->U) {B:U},(∀k,k<n->R (F k) B) →
 ∃f,ay R f (be M n) B∧ ∀k,k<n->aY M f (be M k)=F k
 | 0,_,_,_=> ⟨bg M,(e7 M).mpr rfl,fun _ h=>by omega⟩
 | n+1,F,_,hF=>by
  obtain⟨f,hf,hv⟩:=gp M n F (fun k hk=>hF k (by omega))
  obtain⟨f',en,eo⟩:=gZ M hf (bb M n) (ch M _) (hF n (by omega))
  exact⟨_,f',fun k hk=>by
   rcases(show k<n∨k=n by omega) with l|rfl
   · exact(eo _ (cJ M l)).trans (hv k l)
   · exact en⟩
private theorem kA(M:bi U R){n:Nat}{f g vA GA:U}(hf:ay R f (be M n) vA) (hg:ay R g (be M n) GA)
 (hv: ∀k,k<n->aY M f (be M k)=aY M g (be M k)):f=g:=dV M (bP M hf) (bP M hg)
  ((bq M hf).trans (bq M hg).symm) fun x hx=>by
   rw [bq M hf]at hx;obtain⟨k,hk,rfl⟩:= (fl M n x).mp hx;exact hv k hk
private def o9:Nat->Nat|0=>2|_=>1
private def oO:Nat->Nat|0=>0|1=>0|8=>2|_=>1
private def ka(M:bi U R):U:=aA (gp M 5 (fun k=>be M (o9 k)) (B:=a4 M) fun k _=>bm M (o9 k))
private theorem b3(M:bi U R):ay R (ka M) (be M 5) (a4 M)∧
 ∀k,k<5->aY M (ka M) (be M k)=be M (o9 k):=az (gp M 5 (fun k=>be M (o9 k))
  (B:=a4 M) fun k _=>bm M (o9 k))
private def jS(M:bi U R):U:=aA (gp M 9 (fun k=>be M (oO k)) (B:=a4 M) fun k _=>bm M (oO k))
private theorem bW(M:bi U R):ay R (jS M) (be M 9) (a4 M)∧
 ∀k,k<9->aY M (jS M) (be M k)=be M (oO k):=az (gp M 9 (fun k=>be M (oO k))
  (B:=a4 M) fun k _=>bm M (oO k))
private def jL(M:bi U R):U:=dc M (ka M) (jS M)
private theorem nD(M:bi U R):aq R (jL M):=bt M (b3 M).1.1 (bW M).1.1
private theorem os(M:bi U R):IsSignature R (jL M):=⟨nD M,ka M,jS M,be M 5,be M 9,a4 M,
  (ie M _).mpr rfl,a8 M (b3 M).1.1 (bW M).1.1,bb M 5,(b3 M).1,bb M 9,(bW M).1⟩
private def jr(M:bi U R)(A rI fI:U):U:=dc M A (dc M rI fI)
private theorem bU(M:bi U R){A rI fI A' r' f':U}(hA:aq R A) (hr:aq R rI) (hf:aq R fI):
 UnpackStruct R (jr M A rI fI) A' r' f'↔ (A'=A∧r'=rI∧f'=fI):=⟨fun⟨p,hp,hq⟩=>by
  obtain⟨eA,ep⟩:=bo M hq (a8 M hA (bt M hr hf));obtain⟨er,ef⟩:=bo M (ep ▸ hp) (a8 M hr hf)
  exact⟨eA,er,ef⟩,fun⟨eA,er,ef⟩=>by subst eA;subst er;subst ef;exact
   ⟨_,a8 M hr hf,a8 M hA (bt M hr hf)⟩⟩
private theorem dB(M:bi U R){σ pn:U}(h:IsStruct R σ pn): ∃th sO vE vG A rI fI rRng fRng,
  aL R th sO σ∧aq R vE∧ay R th vE (a4 M)∧aq R vG∧ay R sO vG (a4 M)∧
  aq R A∧ (∃a,R a A)∧pn=jr M A rI fI∧aq R rRng∧ay R rI vE rRng∧
  (∀r t,R r vE->R t (aY M rI r)->ay R t (aY M th r) A)∧aq R fRng∧ay R fI vG fRng∧
  (∀f,R f vG->ay R (aY M fI f) (bV M (aY M sO f) A) A):=by
 rcases h with⟨_,th,sO,vE,vG,w,A,rI,fI,hw,qB,sr,fr,sf,ff,
  sA,GB,⟨p,hp,hq⟩,⟨rR,vo,frI⟩,hrT,⟨fR,t4,ffI⟩,hfT⟩
 rcases(ie M w).mp hw with rfl
 refine⟨th,sO,vE,vG,A,rI,fI,rR,fR,qB,sr,fr,sf,ff,sA,GB,(bB M hq).trans (by rw [bB M hp];rfl),
  vo,frI,fun r t hr ht=>hrT r _ _ hr (aV M fr hr).2 (aV M frI hr).2 t ht,t4,ffI,fun f hf=>?_⟩
 obtain⟨An,_,D3,hF⟩:=hfT f _ _ hf (aV M ff hf).2 (aV M ffI hf).2
 have eq:An=bV M (aY M sO f) A:=jK M fun t=> (D3 t).trans
  (bl M ⟨_,(aV M ff hf).1⟩ sA).symm
 exact eq ▸ hF
private theorem eZ(M:bi U R){π A B n t t':U}(hπ:ay R π A B) (ht:ay R t n A) (ht':ay R t' n B):
 IsFuncComp R π n t t'↔ ∀i,R i n->aY M π (aY M t i)=aY M t' i:=
 ⟨fun H i hi=> (aW M ht' hi).mp (H i _ _ hi (aV M ht hi).2 (aV M hπ (aV M ht hi).1).2),
  fun H i a b hi ma mb=>by
   rcases(aW M ht hi).mp ma with rfl;rcases(aW M hπ (aV M ht hi).1).mp mb with rfl
   rw [H i hi];exact(aV M ht' hi).2⟩
private theorem o7(M:bi U R){σ pn:U}(h:IsStruct R σ pn): ∃π,IsStructIsoVia R σ pn pn π:=by
 obtain⟨th,sO,_,fD,A,rI,fI,_,_,qB,_,_,_,_,sA,_,CO,_,frI,_,_,ffI,Li⟩:=dB M h
 rcases iy M sA sA id (fun _ m=>m) (P:=fun x y=>y=x)
  (dX M (a6 1) (a6 0)) (fun _ _ _ _=>aQ) with⟨π,xx,vX⟩
 have bπ:IsBijFunc R π A A:=⟨⟨xx,fun px pw y h1 h2 m1 m2=>by
   exact(vX px h1).symm.trans (((aW M xx h1).mp m1).symm.trans (((aW M xx h2).mp m2).trans (vX pw
     h2)))⟩,fun y hy=> ⟨y,hy,by have m:= (aV M xx hy).2;rwa [vX y hy]at m⟩⟩
 refine⟨π,h,h,fun ra fa A1 r1 f1 A2 r2 f2 uO u1 u2=>?_⟩
 obtain⟨ea,eb⟩:=bo M uO qB;subst ra;subst fa;rw [CO]at u1 u2
 obtain⟨e1,e2,e3⟩:= (bU M sA frI.1 ffI.1).mp u1;subst A1;subst r1;subst f1
 obtain⟨e1,e2,e3⟩:= (bU M sA frI.1 ffI.1).mp u2;subst A2;subst r2;subst f2
 have I6: ∀ {n t t'},ay R t n A->ay R t' n A->IsFuncComp R π n t t'->t=t':=
  fun ht ht' hc=>dV M (bP M ht) (bP M ht') ((bq M ht).trans (bq M ht').symm) fun i hi=>by
    rw [bq M ht]at hi;exact(vX _ (aV M ht hi).1).symm.trans ((eZ M xx ht ht').mp hc i hi)
 refine⟨bπ,fun r n SA SB t t' _ mA mB ht ht' hc=>?_,
  fun f n FA FB t t' y y' _ mA mB ht ht' hc my my'=>?_⟩
 · have eS:SA=SB:=by have p:=bP M frI;exact p.2.2 r SA SB mA mB
   rw [eS,I6 ht ht' hc]
 · have eF:FA=FB:= (bP M ffI).2.2 f FA FB mA mB
   have hy:R y A:=by
    have I7:R f fD:=by rw [← bq M ffI];exact((cv M ffI.1).2 f).mpr ⟨FA,mA⟩
    have hFA:=Li f I7;rw [← (aW M ffI I7).mp mA]at hFA
    obtain⟨p,hp,mp⟩:=my;obtain⟨_,y0,_,yN,Aw⟩:=hFA.2.1 p mp;rwa [(bo M hp Aw).2]
   rw [← eF, ← I6 ht ht' hc,(aW M xx hy).mp my',vX y hy];exact my
private theorem nF(M:bi U R){σ pn pR π:U}
 (h:IsStructIsoVia R σ pn pR π): ∃ro,IsStructIsoVia R σ pR pn ro:=by
 obtain⟨ra,fa,_,fD,A,rA,fA,_,_,qB,_,_,_,ffa,sA,_,eA,_,frA,_,_,ffA,w7⟩:=dB M h.1
 obtain⟨D4,fa',_,Lj,B,rB,fB,_,_,uO,_,_,_,_,sB,_,eB,_,frB,_,_,ffB,Lk⟩:=dB M h.2.1
 obtain⟨ea,eb⟩:=bo M uO qB;subst D4;subst fa'
 have uA:UnpackStruct R pn A rA fA:=eA ▸ (bU M sA frA.1 ffA.1).mpr ⟨rfl,rfl,rfl⟩
 have uB:UnpackStruct R pR B rB fB:=eB ▸ (bU M sB frB.1 ffB.1).mpr ⟨rfl,rfl,rfl⟩
 obtain⟨bπ,hR,hF⟩:=h.2.2 ra fa A rA fA B rB fB qB uA uB;obtain⟨ro,bπ',h1,h2⟩:=io M sA sB bπ
 refine⟨ro,h.2.1,h.1,fun CP vH B1 r1 f1 A1 r2 f2 uQ u1 u2=>?_⟩
 obtain⟨ea,eb⟩:=bo M uQ qB;subst CP;subst vH;rw [eB]at u1;rw [eA]at u2
 obtain⟨e1,e2,e3⟩:= (bU M sB frB.1 ffB.1).mp u1;subst B1;subst r1;subst f1
 obtain⟨e1,e2,e3⟩:= (bU M sA frA.1 ffA.1).mp u2;subst A1;subst r2;subst f2
 have cf: ∀ {n t' t},ay R t' n B->ay R t n A →
  IsFuncComp R ro n t' t->IsFuncComp R π n t t':=fun ht' ht hc=>
  (eZ M bπ.1.1 ht ht').mpr fun i hi=>by
   rw [← (eZ M bπ'.1.1 ht' ht).mp hc i hi];exact h2 _ (aV M ht' hi).1
 refine⟨bπ',fun r n SB SA t' t mr mB mA ht' ht hc=>
  (hR r n SA SB t t' mr mA mB ht ht' (cf ht' ht hc)).symm,
  fun f n FB FA t' t y' y mf mB mA ht' ht hc my' my=>?_⟩
 have fd:R f (fU M fA):= ((cv M ffA.1).2 f).mpr ⟨FA,mA⟩;rw [bq M ffA]at fd
 have en:n=aY M fa f:= (aW M ffa fd).mp mf
 have hFA:ay R FA (bV M n A) A:=by have q:=w7 f fd;rwa [← (aW M ffA fd).mp mA, ← en]at q
 have sN:aq R n:=en ▸ ⟨_,(aV M ffa fd).1⟩;have tm:R t (bV M n A):= (bl M sN sA).mpr ht
 obtain⟨za,I8⟩:=aV M hFA tm
 have mb:=hF f n FA FB t t' _ _ mf mA mB ht ht' (cf ht' ht hc) I8
  (aV M bπ.1.1 za).2
 have I9:R f Lj:=by rw [← bq M ffB];exact((cv M ffB.1).2 f).mpr ⟨FB,mB⟩
 have pfB:df R FB:= (aW M ffB I9).mp mB ▸ bP M (Lk f I9)
 have ez:aY M π (aY M FA t)=y':=pfB.2.2 t' _ _ mb my';have hy':R y' B:=ez ▸ (aV M bπ.1.1 za).1
 have ey:y=aY M FA t:=((aW M bπ'.1.1 hy').mp my).trans (by rw [← ez];exact h1 _ za);exact ey ▸ I8
private theorem lI(M:bi U R){σ pn pR ℭ qE qc:U}
 (h1:IsStructIsoVia R σ pn pR qE) (h2:IsStructIsoVia R σ pR ℭ qc): ∃π,IsStructIsoVia R σ pn ℭ π:=by
 obtain⟨ra,fa,rD,fD,A,rA,fA,_,_,qB,_,fra,_,ffa,sA,_,eA,_,frA,_,_,ffA,w7⟩:=dB M h1.1
 obtain⟨GC,xy,_,_,B,rB,fB,_,_,yg,_,Az,_,AA,sB,_,eB,_,frB,_,_,ffB,_⟩:=dB M h1.2.1
 obtain⟨GD,GF,_,_,C,rC,fC,_,_,AB,_,_,_,_,sC,_,eC,_,frC,_,_,ffC,_⟩:=dB M h2.2.1
 obtain⟨ea,eb⟩:=bo M yg qB;subst GC;subst xy;obtain⟨ea,eb⟩:=bo M AB qB;subst GD;subst GF
 have uA:UnpackStruct R pn A rA fA:=eA ▸ (bU M sA frA.1 ffA.1).mpr ⟨rfl,rfl,rfl⟩
 have uB:UnpackStruct R pR B rB fB:=eB ▸ (bU M sB frB.1 ffB.1).mpr ⟨rfl,rfl,rfl⟩
 have uC:UnpackStruct R ℭ C rC fC:=eC ▸ (bU M sC frC.1 ffC.1).mpr ⟨rfl,rfl,rfl⟩
 obtain⟨b1,Ll,D5⟩:=h1.2.2 ra fa A rA fA B rB fB qB uA uB
 obtain⟨b2,Lm,D6⟩:=h2.2.2 ra fa B rB fB C rC fC qB uB uC;obtain⟨π,xx,vX⟩:=iE M sA sC b1.1.1 b2.1.1
 have iπ:IsInjFunc R π A C:= ⟨xx,fun x1 x2 y h1 h2 m1 m2=>by
  have e:aY M qc (aY M qE x1)=aY M qc (aY M qE x2):=
   (vX x1 h1).symm.trans (((aW M xx h1).mp m1).symm.trans (((aW M xx h2).mp m2).trans (vX x2 h2)))
  have p1:=aV M b1.1.1 h1;have p2:=aV M b1.1.1 h2
  have e1:=b2.1.2 _ _ _ p1.1 p2.1 (aV M b2.1.1 p1.1).2 (e ▸ (aV M b2.1.1 p2.1).2)
  exact b1.1.2 _ _ _ h1 h2 p1.2 (e1 ▸ p2.2)⟩
 have bπ:IsBijFunc R π A C:= ⟨iπ,fun c hc=>by
  obtain⟨b,hb,mb⟩:=b2.2 c hc;obtain⟨a,ha,ma⟩:=b1.2 b hb;refine⟨a,ha,?_⟩;have m:= (aV M iπ.1 ha).2
  rw [vX a ha, ← (aW M b1.1.1 ha).mp ma, ← (aW M b2.1.1 hb).mp mb]at m;exact m⟩
 refine⟨π,h1.1,h2.2.1,fun D4 fa' A' CQ CR C' Ln Lo uO CS Ja=>?_⟩
 obtain⟨ea,eb⟩:=bo M uO qB;subst D4;subst fa';rw [eA]at CS;rw [eC]at Ja
 obtain⟨e1,e2,e3⟩:= (bU M sA frA.1 ffA.1).mp CS;subst A';subst CQ;subst CR
 obtain⟨e1,e2,e3⟩:= (bU M sC frC.1 ffC.1).mp Ja;subst C';subst Ln;subst Lo
 refine⟨bπ,fun r n SA SC t CT mr mA mC ht uR hc=>?_,
  fun f n FA FC t CT y Jb mf mA mC ht uR hc my GG=>?_⟩
 · have rd:R r rD:=by rw [← bq M fra];exact((cv M fra.1).2 r).mpr ⟨n,mr⟩
   have sn:aq R n:= ⟨_,(aW M fra rd).mp mr ▸ (aV M fra rd).1⟩
   obtain⟨t',ht',w8⟩:=iE M sn sB ht b1.1.1
   have c1:IsFuncComp R qE n t t':= (eZ M b1.1.1 ht ht').mpr fun i hi=> (w8 i hi).symm
   have c2:IsFuncComp R qc n t' CT:= (eZ M b2.1.1 ht' uR).mpr fun i hi=>by
    rw [w8 i hi, ← vX _ (aV M ht hi).1];exact(eZ M iπ.1 ht uR).mp hc i hi
   have GH:R r (fU M rB):=by
    rw [bq M frB, ← bq M Az,bq M fra, ← bq M frA];exact((cv M frA.1).2 r).mpr ⟨SA,mA⟩
   rw [bq M frB]at GH
   exact(Ll r n SA _ t t' mr mA (aV M frB GH).2 ht ht' c1).trans
    (Lm r n _ SC t' CT mr (aV M frB GH).2 mC ht' uR c2)
 · have fd:R f fD:=by rw [← bq M ffa];exact((cv M ffa.1).2 f).mpr ⟨n,mf⟩
   have sn:aq R n:= ⟨_,(aW M ffa fd).mp mf ▸ (aV M ffa fd).1⟩
   obtain⟨t',ht',w8⟩:=iE M sn sB ht b1.1.1
   have c1:IsFuncComp R qE n t t':= (eZ M b1.1.1 ht ht').mpr fun i hi=> (w8 i hi).symm
   have c2:IsFuncComp R qc n t' CT:= (eZ M b2.1.1 ht' uR).mpr fun i hi=>by
    rw [w8 i hi, ← vX _ (aV M ht hi).1];exact(eZ M iπ.1 ht uR).mp hc i hi
   have hFA:ay R FA (bV M n A) A:=by
    have q:=w7 f fd;rwa [← (aW M ffA fd).mp mA, ← (aW M ffa fd).mp mf]at q
   have hy:R y A:=by
    obtain⟨p,hp,mp⟩:=my;obtain⟨_,y0,_,yN,Aw⟩:=hFA.2.1 p mp;rwa [(bo M hp Aw).2]
   have mb:=aV M b1.1.1 hy
   have mc:au R qc (aY M qE y) Jb:=by rw [(aW M iπ.1 hy).mp GG,vX y hy];exact(aV M b2.1.1 mb.1).2
   have GI:R f (fU M fB):=by rw [bq M ffB, ← bq M AA];exact((cv M ffa.1).2 f).mpr ⟨n,mf⟩
   rw [bq M ffB]at GI
   exact D6 f n _ FC t' CT _ Jb mf (aV M ffB GI).2 mC ht' uR c2
    (D5 f n FA _ t t' y _ mf mA (aV M ffB GI).2 ht ht' c1 my mb.2) mc
private theorem ko(M:bi U R){A b:U}(hA:aq R A) (hb:aq R b): ¬R (dc M A b) A:=fun hm=>by
 have s1:=cT M hA;have sp:=bt M hA hb;let D:=ga M (lQ M A) (gr M (lQ M A) (dc M A b))
 have mD: ∀ {z},R z D↔ (z=A∨z=lQ M A∨z=dc M A b):=fun{_}=>(cC M s1 (dv M s1 sp)).trans
   (or_congr (dq M hA) (bX M s1 sp))
 obtain⟨y,hy,vY⟩:=nH M ⟨A,mD.mpr (aR rfl)⟩;rcases mD.mp hy with rfl|rfl|rfl
 · exact vY _ hm (mD.mpr (aU (aU rfl)))
 · exact vY _ ((dq M hA).mpr rfl) (mD.mpr (aR rfl))
 · exact vY _ ((bX M s1 (dv M hA hb)).mpr (aR rfl)) (mD.mpr (aU (aR rfl)))
private theorem mT(M:bi U R){σ pn w9 xb π:U}
 (hi:IsStructIsoVia R σ pn w9 π) (hs:IsSubstructure R σ w9 xb):
 ∃pR ro,IsSubstructure R σ pn pR∧IsStructIsoVia R σ pR xb ro:=by
 obtain⟨ra,fa,rD,fD,A,rA,fA,_,_,qB,GJ,fra,GK,ffa,sA,GB,eA,_,frA,_,_,ffA,w7⟩:=dB M hi.1
 obtain⟨GC,xy,Lp,Lq,A',CQ,CR,_,_,yg,_,Az,_,AA,D7,_,Lr,_,frA',_,_,ffA',_⟩:=dB M hi.2.1
 obtain⟨GD,GF,Ls,Lu,B',xz,uS,_,_,AB,_,CU,_,CV,tI,_,Jc,_,frB',GL,_,ffB',rP⟩:=dB M hs.2.1
 obtain⟨ea,eb⟩:=bo M yg qB;subst GC;subst xy;obtain⟨ea,eb⟩:=bo M AB qB;subst GD;subst GF
 have Lv:Lp=rD:= (bq M Az).symm.trans (bq M fra);rw [Lv]at frA'
 have Lw:Lq=fD:= (bq M AA).symm.trans (bq M ffa);rw [Lw]at ffA'
 have Lx:Ls=rD:= (bq M CU).symm.trans (bq M fra);rw [Lx]at CU frB' GL
 have Ly:Lu=fD:= (bq M CV).symm.trans (bq M ffa);rw [Ly]at CV ffB' rP
 have uA:UnpackStruct R pn A rA fA:=eA ▸ (bU M sA frA.1 ffA.1).mpr ⟨rfl,rfl,rfl⟩
 have CS:UnpackStruct R w9 A' CQ CR:=Lr ▸ (bU M D7 frA'.1 ffA'.1).mpr ⟨rfl,rfl,rfl⟩
 have Lz:UnpackStruct R xb B' xz uS:=Jc ▸ (bU M tI frB'.1 ffB'.1).mpr ⟨rfl,rfl,rfl⟩
 obtain⟨bπ,iR,iF⟩:=hi.2.2 ra fa A rA fA A' CQ CR qB uA CS
 obtain⟨qq,sR,sF⟩:=hs.2.2 ra fa A' CQ CR B' xz uS qB CS Lz;obtain⟨D8,bπi,rF,LA⟩:=io M sA D7 bπ
 let J:U->U:=fun b=>gk (R b A') (fun _=>aY M D8 b) (fun _=>dc M A b)
 let LB:=nL M B' A';have AD:=lk M A' tI
 rcases ii M AD (fun b=>dc M A b) (fun _ h=>bt M sA h)
  (P:=fun x y=>aL R A x y) (dJ M (bH A) (a6 0) (a6 1))
  (fun _ _ hx _=> ⟨bB M,fun e=>e ▸ a8 M sA hx⟩) with⟨E,sE,hE⟩
 let B:=ga M A E;have sB:=cD M sA sE;have pV: ∀a,R a A->R a B:=fun a ha=> (cC M sA sE).mpr (aR ha)
 have LC: ∀b,R b B'->R (J b) B:=fun b hb=>by
  dsimp [J];by_cases c:R b A'
  · rw [bG c];exact pV _ (aV M bπi.1.1 c).1
  · rw [bQ c];exact(cC M sA sE).mpr (aU ((hE _).mpr ⟨b,(fz M).mpr ⟨hb,c⟩,rfl⟩))
 rcases iy M tI sB J LC (P:=fun x y=> (R x A'->au R D8 x y)∧ (¬R x A'->aL R A x y))
  (bC (bz (b8 M (a6 0) (bH A')) (bw M (bH D8) (a6 0) (a6 1)))
   (bz (eG (b8 M (a6 0) (bH A'))) (dJ M (bH A) (a6 0) (a6 1))))
  (fun x y hx _=>by
   dsimp [J];by_cases c:R x A'
   · rw [bG c];exact⟨fun⟨h1,_⟩=> (aW M bπi.1.1 c).mp (h1 c),
      fun e=> ⟨fun _=>e ▸ (aV M bπi.1.1 c).2,fun n=>aD (n c)⟩⟩
   · rw [bQ c];exact⟨fun⟨_,h2⟩=>bB M (h2 c),fun e=> ⟨fun m=>aD (c m),fun _=>e ▸ a8 M sA ⟨B',hx⟩⟩⟩)
  with⟨jf,fj,vj⟩
 have bj:IsBijFunc R jf B' B:=by
  refine⟨⟨fj,fun px pw y h1 h2 m1 m2=>?_⟩,fun y hy=>?_⟩
  · have e:J px=J pw:= ((vj px h1).symm.trans ((aW M fj h1).mp m1).symm).trans
     (((aW M fj h2).mp m2).trans (vj pw h2))
    dsimp [J]at e
    by_cases c1:R px A'<;> by_cases c2:R pw A'
    · rw [bG c1,bG c2]at e
      exact bπi.1.2 px pw _ c1 c2 (aV M bπi.1.1 c1).2 (e ▸ (aV M bπi.1.1 c2).2)
    · rw [bG c1,bQ c2]at e;exact aD (ko M sA ⟨B',h2⟩ (e ▸ (aV M bπi.1.1 c1).1))
    · rw [bQ c1,bG c2]at e;exact aD (ko M sA ⟨B',h1⟩ (e.symm ▸ (aV M bπi.1.1 c2).1))
    · rw [bQ c1,bQ c2]at e;exact(fZ M sA ⟨B',h1⟩ sA ⟨B',h2⟩ e).2
  · rcases(cC M sA sE).mp hy with ya|ye
    · have pa:= (aV M bπ.1.1 ya).1;refine⟨aY M π y,qq _ pa,?_⟩
      have m:= (aV M fj (qq _ pa)).2
      rw [vj _ (qq _ pa)]at m;dsimp [J]at m;rw [bG pa,rF y ya]at m;exact m
    · obtain⟨b,bd,rfl⟩:= (hE y).mp ye;obtain⟨hb,na⟩:= (fz M).mp bd
      refine⟨b,hb,?_⟩;have m:= (aV M fj hb).2
      rw [vj b hb]at m;dsimp [J]at m;rwa [bQ na]at m
 obtain⟨ro,bπ',j1,j2⟩:=io M tI sB bj
 have CW: ∀a,R a A->aY M ro a=aY M π a:=fun a ha=>by
  have pa:= (aV M bπ.1.1 ha).1
  have e:aY M jf (aY M π a)=a:=by rw [vj _ (qq _ pa)];dsimp [J];rw [bG pa];exact rF a ha
  exact(congrArg (aY M ro) e.symm).trans (j1 _ (qq _ pa))
 have GM: ∃rB, ∃rR,aq R rR∧ay R rB rD rR∧ ∀r,R r rD->(∀t,R t (aY M rB r)↔(ay R t (aY M ra r) B∧
    ∃t',ay R t' (aY M ra r) B'∧IsFuncComp R ro (aY M ra r) t t'∧R t' (aY M xz r))):=by
  let G:U->U:=fun r=>gk (R r rD) (fun hr=>let n:=aY M ra r;have sn:aq R n:= ⟨_,(aV M fra hr).1⟩
   aA (iP M (cU M sn sB)
    (P:=fun t=> ∃t',R t' (bV M n B')∧ (∀i,R i n → ∀a b,au R t i a->au R ro a b->au R t' i b)∧
     R t' (aY M xz r))
    (cX M (bH (bV M n B')) (bC (ci M (bH n) (b7 (b7 (bz (bw M (a6 4) (a6 2) (a6 1))
      (bz (bw M (bH ro) (a6 1) (a6 0)) (bw M (a6 3) (a6 2) (a6 0)))))))
     (b8 M (a6 0) (bH (aY M xz r))))))) (fun _=>bg M)
  have hG: ∀r,R r rD->aq R (G r)∧ ∀t,R t (G r)↔(ay R t (aY M ra r) B∧ ∃t',ay R t' (aY M ra r) B'∧
    IsFuncComp R ro (aY M ra r) t t'∧R t' (aY M xz r)):=fun r hr=>by
   dsimp [G];rw [bG hr];have sn:aq R (aY M ra r):= ⟨_,(aV M fra hr).1⟩
   obtain⟨sS,hS⟩:=az (iP M (cU M sn sB) (P:=fun t=> ∃t',R t' (bV M (aY M ra r) B')∧
     (∀i,R i (aY M ra r) → ∀a b,au R t i a->au R ro a b->au R t' i b)∧R t' (aY M xz r))
    (cX M (bH (bV M (aY M ra r) B')) (bC (ci M (bH (aY M ra r)) (b7 (b7 (bz
      (bw M (a6 4) (a6 2) (a6 1))
      (bz (bw M (bH ro) (a6 1) (a6 0)) (bw M (a6 3) (a6 2) (a6 0)))))))
     (b8 M (a6 0) (bH (aY M xz r))))))
   exact⟨sS,fun t=> (hS t).trans (and_congr (bl M sn sB) (aJ fun t'=>and_congr (bl M sn tI)
     (and_congr ⟨fun H i a b hi=>H i hi a b,fun H i hi a b=>H i a b hi⟩ aQ)))⟩
  have dG:cr M (fun N=>R (N 0) rD->aq R (N 1)->N 1=G (N 0)):=by
   refine ck (bz (b8 M (a6 0) (bH rD)) (bz (d8 M (a6 1)) (dS (dS (bC (bw M (bH ra) (a6 2) (a6 1))
     (bC (bw M (bH xz) (a6 2) (a6 0)) (b7 (gw (b8 M (a6 0) (a6 4)) (bC (kz M (a6 0) (a6 2) (bH B))
        (dS (bC (kz M (a6 0) (a6 3) (bH B')) (bC (ci M (a6 3) (b7 (b7 (bz
          (bw M (a6 4) (a6 2) (a6 1))
          (bz (bw M (bH ro) (a6 1) (a6 0)) (bw M (a6 3) (a6 2) (a6 0)))))))
         (b8 M (a6 0) (a6 2)))))))))))))) fun N=>aH fun hr=>aH fun _=>?_
   have sn:aq R (aY M ra (N 0)):= ⟨_,(aV M fra hr).1⟩
   have ss:aq R (aY M xz (N 0)):= ⟨_,(aV M frB' hr).1⟩
   exact⟨fun⟨n,_,sb,_,mn,ms,h⟩=>by
    dsimp [ca]at mn ms h;rcases(aW M fra hr).mp mn with rfl;rcases(aW M frB' hr).mp ms with rfl
    exact jK M fun t=> (h t).trans
     ((aG fun _=> ⟨fun⟨t',_,f,c,m⟩=> ⟨t',f,fun i a b hi=>c i hi a b,m⟩,
      fun⟨t',f,c,m⟩=> ⟨t',f.1,f,fun i hi a b=>c i a b hi,m⟩⟩).trans ((hG _ hr).2 t).symm),
    fun e=> ⟨_,sn,_,ss,(aV M fra hr).2,(aV M frB' hr).2,
     fun t=>by dsimp [ca];rw [e];exact((hG _ hr).2 t).trans (aG fun _=>
      ⟨fun⟨t',f,c,m⟩=> ⟨t',f.1,f,fun i hi a b=>c i a b hi,m⟩,fun⟨t',_,f,c,m⟩=> ⟨t',f,fun i a b
        hi=>c i hi a b,m⟩⟩)⟩⟩
  rcases ii M GJ G (fun r _=>by
   by_cases c:R r rD;exact(hG r c).1;dsimp [G];rw [bQ c];exact bn M)
   (P:=fun x y=> (R x rD->aq R y->y=G x)∧ (¬R x rD->y=bg M))
   (bC dG (bz (eG (b8 M (a6 0) (bH rD))) (dX M (a6 1) (bH (bg M)))))
   (fun x y _ hy=> ⟨fun⟨g1,g2⟩=>by
     by_cases c:R x rD;exact g1 c hy;have e:=g2 c;dsimp [G];rwa [bQ c],
    fun e=> ⟨fun _ _=>e,fun c=>by rw [e];dsimp [G];rw [bQ c]⟩⟩) with⟨rR,vo,LD⟩
  rcases iy M GJ vo G (fun r hr=> (LD _).mpr ⟨r,hr,rfl⟩) (P:=fun x y=>R x rD->aq R y->y=G x) dG
   (fun _ _ hx hy=> ⟨fun g=>g hx ⟨rR,hy⟩,fun e _ _=>e⟩) with⟨rB,frB,yO⟩
  exact⟨rB,rR,vo,frB,fun r hr t=> (yO r hr).symm ▸ (hG r hr).2 t⟩
 have GN: ∃fB, ∃fR,aq R fR∧ay R fB fD fR∧ ∀f,R f fD->ay R (aY M fB f) (bV M (aY M fa f) B) B∧
   ∀t t',ay R t (aY M fa f) B->ay R t' (aY M fa f) B' → IsFuncComp R ro (aY M fa f) t t' →
    aY M (aY M fB f) t=aY M jf (aY M (aY M uS f) t'):=by
  let t5:U->U->U->U->Prop:=fun n Jd t y=> ∃t',ay R t' n B'∧IsFuncComp R ro n t t'∧
    ∃y',au R Jd t' y'∧au R jf y' y
  have yP: ∀ {f t},R f fD->ay R t (aY M fa f) B →
   ∃y,R y B∧ ∀z,t5 (aY M fa f) (aY M uS f) t z↔z=y:=fun{f t} hf ht=>by
    have sn:aq R (aY M fa f):= ⟨_,(aV M ffa hf).1⟩;obtain⟨t0,Bc,Je⟩:=iE M sn tI ht bπ'.1.1
    have c0:IsFuncComp R ro _ t t0:=(eZ M bπ'.1.1 ht Bc).mpr fun i hi=> (Je i hi).symm
    have y0m:=aV M (rP f hf) ((bl M sn tI).mpr Bc);have zm:=aV M fj y0m.1
    refine⟨_,zm.1,fun z=> ⟨fun⟨t',ft',hc,y',my',mz⟩=>?_,fun e=>e ▸ ⟨t0,Bc,c0,_,y0m.2,zm.2⟩⟩⟩
    have et:t'=t0:=dV M (bP M ft') (bP M Bc)
     ((bq M ft').trans (bq M Bc).symm) fun i hi=>by
      rw [bq M ft']at hi;exact((eZ M bπ'.1.1 ht ft').mp hc i hi).symm.trans (Je i hi).symm
    subst et;rcases(aW M (rP f hf) ((bl M sn tI).mpr Bc)).mp my' with rfl
    exact(aW M fj y0m.1).mp mz
  have GP: ∀f:U,R f fD->cr M (fun N=> ∃t,R t (bV M (aY M fa f) B)∧ ∃y,R y B∧aL R t y (N 0)∧
    t5 (aY M fa f) (aY M uS f) t y):=fun f hf=>let sn:aq R (aY M fa f):= ⟨_,(aV M ffa hf).1⟩
   ck (cX M (bH (bV M (aY M fa f) B)) (cX M (bH B) (bC (dJ M (a6 1) (a6 0) (a6 2))
     (dS (bC (kz M (a6 0) (bH (aY M fa f)) (bH B')) (bC (ci M (bH (aY M fa f)) (b7 (b7 (bz
       (bw M (a6 5) (a6 2) (a6 1))
       (bz (bw M (bH ro) (a6 1) (a6 0)) (bw M (a6 3) (a6 2) (a6 0)))))))
      (cX M (bH B') (bC (bw M (bH (aY M uS f)) (a6 1) (a6 0))
       (bw M (bH jf) (a6 0) (a6 2)))))))))) fun _=>aJ fun _=>aG fun _=>aJ fun _=>
     aG fun _=>aG fun _=>
      ⟨fun⟨t',_,ft',c,y',_,my',mz⟩=> ⟨t',ft',fun i a b hi=>c i hi a b,y',my',mz⟩,
       fun⟨t',ft',c,y',my',mz⟩=> ⟨t',ft'.1,ft',fun i hi a b=>c i a b hi,y',
        ((aW M (rP f hf) ((bl M sn tI).mpr ft')).mp my') ▸
         (aV M (rP f hf) ((bl M sn tI).mpr ft')).1,my',mz⟩⟩
  let H:U->U:=fun f=>gk (R f fD) (fun hf=>let sn:aq R (aY M fa f):= ⟨_,(aV M ffa hf).1⟩
   aA (iP M (b9 M (cU M sn sB) sB) (P:=fun p=> ∃t,R t (bV M (aY M fa f) B)∧ ∃y,R y B∧
     aL R t y p∧t5 (aY M fa f) (aY M uS f) t y) (GP f hf)))
   (fun _=>bg M)
  have hH: ∀f,R f fD->ay R (H f) (bV M (aY M fa f) B) B∧ ∀t y,ay R t (aY M fa f) B →
    (au R (H f) t y↔t5 (aY M fa f) (aY M uS f) t y):=fun f hf=>by
   dsimp [H];rw [bG hf];have sn:aq R (aY M fa f):= ⟨_,(aV M ffa hf).1⟩;have GQ:=cU M sn sB
   let F':=aA (iP M (b9 M GQ sB) (P:=fun p=> ∃t,R t (bV M (aY M fa f) B)∧ ∃y,R y B∧
     aL R t y p∧t5 (aY M fa f) (aY M uS f) t y) (GP f hf))
   obtain⟨LF,GR⟩:=az (iP M (b9 M GQ sB) (P:=fun p=> ∃t,R t (bV M (aY M fa f) B)∧ ∃y,R y B∧
     aL R t y p∧t5 (aY M fa f) (aY M uS f) t y) (GP f hf))
   have mt: ∀t y,ay R t (aY M fa f) B →
    (au R F' t y↔t5 (aY M fa f) (aY M uS f) t y):=fun t y ht=>⟨fun⟨p,hp,mp⟩=>by
     obtain⟨t1,_,y1,_,qK,pm⟩:= ((GR p).mp mp).2
     obtain⟨rfl,rfl⟩:=bo M hp qK;exact pm,fun pm=>by
      obtain⟨y0,yN,ey⟩:=yP hf ht;have ey':= (ey y).mp pm;subst y;have tm:= (bl M sn sB).mpr ht
      exact⟨_,a8 M ht.1 ⟨B,yN⟩,(GR _).mpr ⟨(bS M GQ sB).mpr ⟨t,y0,tm,yN,rfl⟩,
        t,tm,y0,yN,a8 M ht.1 ⟨B,yN⟩,pm⟩⟩⟩
   exact⟨⟨LF,fun p mp=>let⟨t,tm,y,ym,hp,_⟩:= ((GR p).mp mp).2;⟨t,y,tm,ym,hp⟩,fun t tm=>by
     have ht:= (bl M sn sB).mp tm;obtain⟨y0,yN,ey⟩:=yP hf ht
     exact⟨y0,yN,(mt t y0 ht).mpr ((ey y0).mpr rfl),
      fun y' my'=> (ey y').mp ((mt t y' ht).mp my')⟩⟩,mt⟩
  have dH:cr M (fun N=>R (N 0) fD->aq R (N 1)->N 1=H (N 0)):=by
   refine ck (bz (b8 M (a6 0) (bH fD)) (bz (d8 M (a6 1)) (dS (dS (bC (bw M (bH fa) (a6 2) (a6 1))
     (bC (bw M (bH uS) (a6 2) (a6 0)) (bC (b7 (bz (b8 M (a6 0) (a6 4))
       (dS (cX M (bH B) (bC (kz M (a6 1) (a6 4) (bH B)) (dJ M (a6 1) (a6 0) (a6 2)))))))
       (b7 (bz (kz M (a6 0) (a6 2) (bH B)) (b7 (gw (bw M (a6 5) (a6 1) (a6 0))
        (dS (bC (kz M (a6 0) (a6 4) (bH B')) (bC (ci M (a6 4) (b7 (b7 (bz
          (bw M (a6 5) (a6 2) (a6 1))
          (bz (bw M (bH ro) (a6 1) (a6 0)) (bw M (a6 3) (a6 2) (a6 0)))))))
         (cX M (bH B') (bC (bw M (a6 4) (a6 1) (a6 0))
          (bw M (bH jf) (a6 0) (a6 2)))))))))))))))))) fun N=>aH fun hf=>aH fun _=>?_
   have sn:aq R (aY M fa (N 0)):= ⟨_,(aV M ffa hf).1⟩
   have LG:aq R (aY M uS (N 0)):= ⟨_,(aV M ffB' hf).1⟩
   exact⟨fun⟨n,_,fb,_,mn,mf,h1,h2⟩=>by
    dsimp [ca]at mn mf h1 h2;rcases(aW M ffa hf).mp mn with rfl;rcases(aW M ffB' hf).mp mf with rfl
    have pm: ∀ {t y},ay R t (aY M fa (N 0)) B →
     (au R (N 1) t y↔au R (H (N 0)) t y):=fun{t y} ht=>(h2 t ht y).trans (Iff.trans
      ⟨fun⟨t',_,ft',c,y',_,my',mz⟩=> ⟨t',ft',fun i a b hi=>c i hi a b,y',my',mz⟩,
       fun⟨t',ft',c,y',my',mz⟩=> ⟨t',ft'.1,ft',fun i hi a b=>c i a b hi,y',
        ((aW M (rP _ hf) ((bl M sn tI).mpr ft')).mp my') ▸
         (aV M (rP _ hf) ((bl M sn tI).mpr ft')).1,my',mz⟩⟩
      ((hH _ hf).2 t y ht).symm)
    exact jK M fun p=> ⟨fun mp=>by
     obtain⟨t,_,y,_,ht,hp⟩:=h1 p mp;obtain⟨p',hp',LH⟩:= (pm ht).mp ⟨p,hp,mp⟩
     rwa [bB M hp, ← bB M hp'],fun mp=>by
      obtain⟨t,y,tm,_,hp⟩:= (hH _ hf).1.2.1 p mp
      obtain⟨p',hp',LH⟩:= (pm ((bl M sn sB).mp tm)).mpr ⟨p,hp,mp⟩
      rwa [bB M hp, ← bB M hp']⟩,fun e=> ⟨_,sn,_,LG,(aV M ffa hf).2,(aV M ffB' hf).2,fun p mp=>by
      dsimp [ca]at mp;rw [e]at mp;obtain⟨t,y,tm,ym,hp⟩:= (hH _ hf).1.2.1 p mp
      exact⟨t,⟨_,tm⟩,y,ym,(bl M sn sB).mp tm,hp⟩,fun t ht y=>by
      dsimp [ca]at ht ⊢;rw [e]
      exact((hH _ hf).2 t y ht).trans
       ⟨fun⟨t',ft',c,y',my',mz⟩=> ⟨t',ft'.1,ft',fun i hi a b=>c i a b hi,y',
        ((aW M (rP _ hf) ((bl M sn tI).mpr ft')).mp my') ▸
         (aV M (rP _ hf) ((bl M sn tI).mpr ft')).1,my',mz⟩,
        fun⟨t',_,ft',c,y',_,my',mz⟩=> ⟨t',ft',fun i a b hi=>c i hi a b,y',my',mz⟩⟩⟩⟩
  rcases ii M GK H (fun f _=>by
   by_cases c:R f fD;exact(hH f c).1.1;dsimp [H];rw [bQ c];exact bn M)
   (P:=fun x y=> (R x fD->aq R y->y=H x)∧ (¬R x fD->y=bg M))
   (bC dH (bz (eG (b8 M (a6 0) (bH fD))) (dX M (a6 1) (bH (bg M)))))
   (fun x y _ hy=> ⟨fun⟨g1,g2⟩=>by
     by_cases c:R x fD;exact g1 c hy;have e:=g2 c;dsimp [H];rwa [bQ c],
    fun e=> ⟨fun _ _=>e,fun c=>by rw [e];dsimp [H];rw [bQ c]⟩⟩) with⟨fR,t4,LI⟩
  rcases iy M GK t4 H (fun f hf=> (LI _).mpr ⟨f,hf,rfl⟩) (P:=fun x y=>R x fD->aq R y->y=H x) dH
   (fun _ _ hx hy=> ⟨fun g=>g hx ⟨fR,hy⟩,fun e _ _=>e⟩) with⟨fB,ffB,xA⟩
  refine⟨fB,fR,t4,ffB,fun f hf=> ⟨(xA f hf).symm ▸ (hH f hf).1,fun t t' ht ht' hc=>?_⟩⟩
  have sn:aq R (aY M fa f):= ⟨_,(aV M ffa hf).1⟩;have my':=aV M (rP f hf) ((bl M sn tI).mpr ht')
  have pm:t5 (aY M fa f) (aY M uS f) t
   (aY M jf (aY M (aY M uS f) t')):=⟨t',ht',hc,_,my'.2,(aV M fj my'.1).2⟩
  have mt:au R (aY M fB f) t _:= (xA f hf).symm ▸ ((hH f hf).2 t _ ht).mpr pm
  exact((aW M ((xA f hf).symm ▸ (hH f hf).1) ((bl M sn sB).mpr ht)).mp mt).symm
 obtain⟨rB,rR,vo,frB,yO⟩:=GM;obtain⟨fB,fR,t4,ffB,xA⟩:=GN;let pR:=jr M B rB fB
 have yQ:IsStruct R σ pR:=⟨bt M sB (bt M frB.1 ffB.1),ra,fa,rD,fD,a4 M,B,rB,fB,
   (ie M _).mpr rfl,qB,GJ,fra,GK,ffa,sB,let⟨a0,yf⟩:=GB;⟨a0,pV a0 yf⟩,
   (bU M sB frB.1 ffB.1).mpr ⟨rfl,rfl,rfl⟩,⟨rR,vo,frB⟩,fun r n S hr mn mS t ht=>by
    rw [(aW M fra hr).mp mn];rw [(aW M frB hr).mp mS]at ht
    exact((yO r hr t).mp ht).1,⟨fR,t4,ffB⟩,fun f n F hf mn mF=>by
    rw [(aW M ffa hf).mp mn];rw [(aW M ffB hf).mp mF]
    have sn:aq R (aY M fa f):= ⟨_,(aV M ffa hf).1⟩
    exact⟨_,cU M sn sB,fun _=>bl M sn sB,(xA f hf).1⟩⟩
 refine⟨pR,ro,⟨hi.1,yQ,fun CP vH A1 r1 f1 B1 r2 f2 uQ u1 u2=>?_⟩,
  ⟨yQ,hs.2.1,fun CP vH B1 r1 f1 B2 r2 f2 uQ u1 u2=>?_⟩⟩
 · obtain⟨ea,eb⟩:=bo M uQ qB;subst CP;subst vH;rw [eA]at u1
   obtain⟨e1,e2,e3⟩:= (bU M sA frA.1 ffA.1).mp u1;subst A1;subst r1;subst f1
   obtain⟨e1,e2,e3⟩:= (bU M sB frB.1 ffB.1).mp u2;subst B1;subst r2;subst f2
   refine⟨pV,fun r n SA SB t mr mA mB ht=>?_,fun f n FA FB t y mf mA mB ht my=>?_⟩
   · have hr:R r rD:=by rw [← bq M fra];exact((cv M fra.1).2 r).mpr ⟨n,mr⟩
     rw [(aW M fra hr).mp mr]at ht;rw [(aW M frA hr).mp mA,(aW M frB hr).mp mB]
     have sn:aq R (aY M ra r):= ⟨_,(aV M fra hr).1⟩
     have yR:ay R t _ B:= ⟨ht.1,fun p mp=>let⟨x,y,hx,hy,hp⟩:=ht.2.1 p mp;⟨x,y,hx,pV y hy,hp⟩,
      fun x hx=>let⟨y,hy,m,u⟩:=ht.2.2 x hx;⟨y,pV y hy,m,u⟩⟩
     obtain⟨t',ht',w8⟩:=iE M sn D7 ht bπ.1.1
     have tG:ay R t' _ B':= ⟨ht'.1,fun p mp=>let⟨x,y,hx,hy,hp⟩:=ht'.2.1 p mp;⟨x,y,hx,qq y hy,hp⟩,
      fun x hx=>let⟨y,hy,m,u⟩:=ht'.2.2 x hx;⟨y,qq y hy,m,u⟩⟩
     have cA:IsFuncComp R π _ t t':= (eZ M bπ.1.1 ht ht').mpr fun i hi=> (w8 i hi).symm
     have cB:IsFuncComp R ro _ t t':= (eZ M bπ'.1.1 yR tG).mpr fun i hi=>by
      rw [CW _ (aV M ht hi).1];exact(w8 i hi).symm
     exact((iR r _ _ _ t t' (aV M fra hr).2 (aV M frA hr).2 (aV M frA' hr).2 ht ht' cA).trans
      (sR r _ _ _ t' (aV M fra hr).2 (aV M frA' hr).2 (aV M frB' hr).2 ht')).trans
      ⟨fun m=> (yO r hr t).mpr ⟨yR,t',tG,cB,m⟩,fun m=>by
        obtain⟨_,t1,vI,c1,m1⟩:= (yO r hr t).mp m
        have et:t1=t':=dV M (bP M vI)
         (bP M tG) ((bq M vI).trans (bq M tG).symm)
         fun i hi=>by
          rw [bq M vI]at hi
          exact((eZ M bπ'.1.1 yR vI).mp c1 i hi).symm.trans ((eZ M bπ'.1.1 yR tG).mp cB i hi)
        exact et ▸ m1⟩
   · have hf:R f fD:=by rw [← bq M ffa];exact((cv M ffa.1).2 f).mpr ⟨n,mf⟩
     rw [(aW M ffa hf).mp mf]at ht;rw [(aW M ffA hf).mp mA]at my;rw [(aW M ffB hf).mp mB]
     have sn:aq R (aY M fa f):= ⟨_,(aV M ffa hf).1⟩
     have yR:ay R t _ B:= ⟨ht.1,fun p mp=>let⟨x,z,hx,hz,hp⟩:=ht.2.1 p mp;⟨x,z,hx,pV z hz,hp⟩,
      fun x hx=>let⟨z,hz,m,u⟩:=ht.2.2 x hx;⟨z,pV z hz,m,u⟩⟩
     obtain⟨t',ht',w8⟩:=iE M sn D7 ht bπ.1.1
     have tG:ay R t' _ B':= ⟨ht'.1,fun p mp=>let⟨x,z,hx,hz,hp⟩:=ht'.2.1 p mp;⟨x,z,hx,qq z hz,hp⟩,
      fun x hx=>let⟨z,hz,m,u⟩:=ht'.2.2 x hx;⟨z,qq z hz,m,u⟩⟩
     have cA:IsFuncComp R π _ t t':= (eZ M bπ.1.1 ht ht').mpr fun i hi=> (w8 i hi).symm
     have cB:IsFuncComp R ro _ t t':= (eZ M bπ'.1.1 yR tG).mpr fun i hi=>by
      rw [CW _ (aV M ht hi).1];exact(w8 i hi).symm
     have hy:R y A:=by
      have ey:= (aW M (w7 f hf) ((bl M sn sA).mpr ht)).mp my
      exact ey ▸ (aV M (w7 f hf) ((bl M sn sA).mpr ht)).1
     have mpy:=aV M bπ.1.1 hy
     have LJ:=sF f _ _ _ t' _ (aV M ffa hf).2 (aV M ffA' hf).2
      (aV M ffB' hf).2 ht'
      (iF f _ _ _ t t' y _ (aV M ffa hf).2 (aV M ffA hf).2 (aV M ffA' hf).2 ht ht' cA my mpy.2)
     have LK:aY M (aY M fB f) t=y:=by
      rw [(xA f hf).2 t t' yR tG cB, ← (aW M (rP f hf) ((bl M sn tI).mpr tG)).mp LJ,
       vj _ (qq _ mpy.1)]
      dsimp [J];rw [bG mpy.1];exact rF y hy
     exact LK ▸ (aV M (xA f hf).1 ((bl M sn sB).mpr yR)).2
 · obtain⟨ea,eb⟩:=bo M uQ qB;subst CP;subst vH;rw [Jc]at u2
   obtain⟨e1,e2,e3⟩:= (bU M sB frB.1 ffB.1).mp u1;subst B1;subst r1;subst f1
   obtain⟨e1,e2,e3⟩:= (bU M tI frB'.1 ffB'.1).mp u2;subst B2;subst r2;subst f2
   refine⟨bπ',fun r n SB SB' t t' mr mB GS ht ht' hc=>?_,
    fun f n FB Jd t t' y y' mf mB GS ht ht' hc my my'=>?_⟩
   · have hr:R r rD:=by rw [← bq M fra];exact((cv M fra.1).2 r).mpr ⟨n,mr⟩
     rw [(aW M fra hr).mp mr]at ht ht' hc;rw [(aW M frB hr).mp mB,(aW M frB' hr).mp GS]
     exact(yO r hr t).trans ⟨fun⟨_,t1,vI,c1,m1⟩=>by
      have et:t1=t':=dV M (bP M vI)
       (bP M ht') ((bq M vI).trans (bq M ht').symm)
       fun i hi=>by
        rw [bq M vI]at hi
        exact((eZ M bπ'.1.1 ht vI).mp c1 i hi).symm.trans ((eZ M bπ'.1.1 ht ht').mp hc i hi)
      exact et ▸ m1,fun m=> ⟨ht,t',ht',hc,m⟩⟩
   · have hf:R f fD:=by rw [← bq M ffa];exact((cv M ffa.1).2 f).mpr ⟨n,mf⟩
     rw [(aW M ffa hf).mp mf]at ht ht' hc;rw [(aW M ffB hf).mp mB]at my;rw [(aW M ffB' hf).mp GS]
     have sn:aq R (aY M fa f):= ⟨_,(aV M ffa hf).1⟩
     rw [(aW M (xA f hf).1 ((bl M sn sB).mpr ht)).mp my]at my'
     have hy:R (aY M (aY M fB f) t) B:=(aV M (xA f hf).1 ((bl M sn sB).mpr ht)).1
     rw [(aW M bπ'.1.1 hy).mp my'];have m':=aV M (rP f hf) ((bl M sn tI).mpr ht')
     rw [(xA f hf).2 t t' ht ht' hc,j1 _ m'.1];exact m'.2
private def fh(M:bi U R)(m α x:U):Prop:=R m (a4 M)∧(∃qf,aq R qf∧ay R α m qf)∧
 (∃qg,aq R qg∧ay R x m qg)∧(∀i,R i m->aE R (aY M α i)∧
  (R (cP M (a4 M)) (aY M α i)∨cP M (a4 M)=aY M α i)∧R (aY M x i) (cG M (aY M α i)))∧
 ∀i j,R i m->R j m->R i j → (R (cP M (aY M α i)) (aY M α j)∨cP M (aY M α i)=aY M α j)
private theorem iA(M:bi U R){k:U}(hk:aE R k):f9 M (bf M k)=k:=jK M fun z=> (db M (cp M hk.1)).trans
  ⟨fun⟨y,hy,zy⟩=> ((a5 M hk.1).mp hy).elim (fun yk=>hk.2.1 y z yk zy) (· ▸ zy),
   fun zk=> ⟨k,(a5 M hk.1).mpr (aU rfl),zk⟩⟩
private def dU(M:bi U R)(m α:U):U:=gk (m=bg M) (fun _=>cP M (a4 M)) (fun _=>cP M (aY M α (f9 M m)))
private theorem gf(_M:bi U R){a b c:U}(hc:aE R c) (h1:R a b) (h2:R b c∨b=c):R a c:=
 h2.elim (fun bc=>hc.2.1 b a bc h1) (fun e=>e ▸ h1)
private theorem fO(M:bi U R){m α x:U}(hs:fh M m α x):
 let po:=dU M m α
 dn M po∧R (a4 M) po∧(∀i,R i m->R (aY M α i) po)∧(∀i,R i m->R (aY M x i) (cG M po))∧iL R m α:=by
 intro po;have wo:=d1 M;have aw:=cq M wo;have Jf:R (a4 M) (cP M (a4 M)):=e8 M wo
 have CX:iL R m α:= ⟨hs.2.1,fun i y hi my=>by
   obtain⟨_,_,fα⟩:=hs.2.1;rw [(aW M fα hi).mp my];exact(hs.2.2.2.1 i hi).1,
  fun i j u v hi hj ij mu mv=>by
   obtain⟨_,_,fα⟩:=hs.2.1;rcases(aW M fα hi).mp mu with rfl;rcases(aW M fα hj).mp mv with rfl
   exact gf M (hs.2.2.2.1 j hj).1 (e8 M (hs.2.2.2.1 i hi).1) (hs.2.2.2.2 i j hi hj ij)⟩
 rcases jB M hs.1 with rfl| ⟨k,hk,rfl⟩
 · have el:po=cP M (a4 M):=bG rfl
   exact⟨el ▸ aw,el ▸ Jf,fun _ h=>aD (bE M _ h),fun _ h=>aD (bE M _ h),CX⟩
 · have ne:bf M k≠bg M:=fun e=>bE M k (e ▸ (a5 M ⟨_,hk⟩).mpr (aU rfl))
   have km:R k (bf M k):= (a5 M ⟨_,hk⟩).mpr (aU rfl);obtain⟨ok,wk,_⟩:=hs.2.2.2.1 k km
   have el:po=cP M (aY M α k):=(bQ ne).trans (by rw [iA M (bA M hk)]);have hl:dn M po:=el ▸ cq M ok
   have kl:R (aY M α k) po:=el ▸ e8 M ok
   have vZ: ∀i,R i (bf M k)->R (aY M α i) po:=fun i hi=>((a5 M ⟨_,hk⟩).mp hi).elim
     (fun ik=>hl.1.2.1 _ _ kl (gf M ok (e8 M (hs.2.2.2.1 i hi).1) (hs.2.2.2.2 i k hi km ik)))
     (fun e=>e ▸ kl)
   exact⟨hl,hl.1.2.1 _ _ kl (gf M ok Jf wk),vZ,
    fun i hi=>fQ M hl.1 (aR (vZ i hi)) _ (hs.2.2.2.1 i hi).2.2,CX⟩
private theorem fP(M:bi U R){po g z:U}(hl:dn M po) (hg:R g (cG M po)) (hpf:df R g)
 (hz:R z (fU M g)):R (aY M g z) (cG M po)∧au R g z (aY M g z)∧ ∀y,au R g z y->y=aY M g z:=by
 have tr:=cz M hl.1;obtain⟨y,p,hp,mp⟩:= ((cv M hpf.1).2 z).mp hz
 have eq:aY M g z=y:=m6 M ⟨p,hp,mp⟩ (fun y' m'=>hpf.2.2 z y' y m' ⟨p,hp,mp⟩)
 have mt:au R g z (aY M g z):=eq.symm ▸ ⟨p,hp,mp⟩;rw [← eq]at hp
 have sy:= (b5 hp).2;have sz:= (b5 hp).1
 have pA:R (dc M z (aY M g z)) (cG M po):=bB M hp ▸ tr g p hg mp
 have tA:R (gr M z (aY M g z)) (cG M po):=tr _ _ pA ((bX M (cT M sz) (dv M sz sy)).mpr (aU rfl))
 exact⟨tr _ _ tA ((bX M sz sy).mpr (aU rfl)),mt,fun y' m'=>hpf.2.2 z y' _ m' mt⟩
private def kG(M:bi U R)(m α x po:U):Nat->U->Prop
 | 0,t=> ∃a b,R a (cG M po)∧R b (cG M po)∧R a b∧t=jq M a b
 | 1,t=> ∃γ,R γ po∧ (¬ ∃i,R i m∧aY M α i=γ)∧t=gH M γ
 | 2,t=> ∃i,R i m∧t=gH M (dc M (aY M α i) (aY M x i))
 | 3,t=> ∃g,R g (cG M po)∧df R g∧t=gH M g
 | _,t=> ∃γ,R γ po∧t=gH M γ
private def fX(M:bi U R)(po:U)(k:Nat)(a:U):U:=
 if k=0 then bg M else if k=1 then a4 M else if k=2 then bf M a
 else if k=3 then dk M a else if k=4 then f9 M a else if k=5 then fU M a else if k=6 then g5 M a
 else if k=7 then gk (R a po) (fun _=>cG M a) (fun _=>bg M) else bg M
private def jN(M:bi U R)(g z:U):U:=gk (df R g∧R z (fU M g)) (fun _=>aY M g z) (fun _=>bg M)
private theorem iZ(M:bi U R){m α x:U}(hs:fh M m α x):
 let po:=dU M m α;let A:=cG M po
 ∃pn,IsStruct R (jL M) pn∧ ∃rI fI,pn=jr M A rI fI∧(∃rR,aq R rR∧ay R rI (be M 5) rR)∧
   (∀k,k<5 → ∀t,R t (aY M rI (be M k))↔kG M m α x po k t)∧(∃fR,aq R fR∧ay R fI (be M 9) fR)∧
   (∀k,k<2->ay R (aY M fI (be M k)) (bV M (be M 0) A) A∧
    aY M (aY M fI (be M k)) (bg M)=fX M po k (bg M))∧
   (∀k,2≤k->k<8->ay R (aY M fI (be M k)) (bV M (be M 1) A) A∧
    ∀a,R a A->aY M (aY M fI (be M k)) (gH M a)=fX M po k a)∧
   (ay R (aY M fI (be M 8)) (bV M (be M 2) A) A∧ ∀g z,R g A->R z A →
     aY M (aY M fI (be M 8)) (jq M g z)=jN M g z):=by
 intro po A;obtain⟨hl,hw,vZ,yS,_⟩:=fO M hs;obtain⟨_,_,fα⟩:=hs.2.1;obtain⟨_,_,fx⟩:=hs.2.2.1
 have sA:=cs M hl.1;have sA0:=cU M (bb M 0) sA;have xC:=cU M (bb M 1) sA;have yh:=cU M (bb M 2) sA
 have vp: ∀ {a t: (Nat->U)->U},c9 a->c9 t →
  cr M (fun N=>aq R (a N)->t N=gH M (a N)):=fun ha ht=>ck (bz (d8 M ha) (dS (bC
   (dJ M (bH (be M 0)) (bO ha) (a6 0)) (oX M (a6 0) (bO ht)))))
   fun _=>aH fun sa=>
    ⟨fun⟨p,_,hp,hs'⟩=>jK M fun z=> (hs' z).trans (by rw [bB M hp];exact(dq M (bt M (bb M 0)
      sa)).symm),fun e=> ⟨_,bt M (bb M 0) sa,a8 M (bb M 0) sa,e ▸ fun _=>dq M (bt M (bb M 0) sa)⟩⟩
 have CY: ∀ {a b t: (Nat->U)->U},c9 a->c9 b->c9 t →
  cr M (fun N=>aq R (a N)->aq R (b N)->t N=jq M (a N) (b N)):=
  fun ha hb ht=>ck (bz (d8 M ha) (bz (d8 M hb) (dS (dS (bC (dJ M (bH (be M 0)) (bO (bO ha)) (a6 1))
    (bC (dJ M (bH (be M 1)) (bO (bO hb)) (a6 0)) (ny M (a6 1) (a6 0) (bO (bO ht))))))))) fun _=>
   aH fun sa=>aH fun sb=>by
    have q0:=bt M (bb M 0) sa;have q1:=bt M (bb M 1) sb
    exact⟨fun⟨_,_,_,_,p0,p1,hu⟩=>
     jK M fun z=> (hu z).trans (by rw [bB M p0,bB M p1];exact(bX M q0 q1).symm),
     fun e=> ⟨_,q0,_,q1,a8 M (bb M 0) sa,a8 M (bb M 1) sb,e ▸ fun _=>bX M q0 q1⟩⟩
 have xc: ∀ {g: (Nat->U)->U},c9 g->cr M (fun N=>df R (g N)):=fun hg=>ck (bC (d8 M hg) (bC
   (ci M hg (dS (dS (dJ M (a6 1) (a6 0) (a6 2)))))
   (b7 (b7 (b7 (bz (bw M (bO (bO (bO hg))) (a6 2) (a6 1))
    (bz (bw M (bO (bO (bO hg))) (a6 2) (a6 0)) (dX M (a6 1) (a6 0))))))))) fun _=>
   aG fun _=>and_congr (aI fun _=>aH fun _=>⟨fun⟨x,_,y,_,p⟩=> ⟨x,y,p⟩,
     fun⟨x,y,p⟩=> ⟨x,(b5 p).1,y,(b5 p).2,p⟩⟩) aQ
 have vJ: ∀k,k<5 → ∀t,kG M m α x po k t->R t (bV M (be M (o9 k)) A):=by
  intro k hk t ht
  match k with
  | 0=>
   obtain⟨a,b,ha,hb,_,rfl⟩:=ht
   exact(bl M (bb M 2) sA).mpr ((eT M).mpr ⟨a,b,ha,hb,rfl⟩)
  | 1=>
   obtain⟨γ,pJ,_,rfl⟩:=ht
   exact(bl M (bb M 1) sA).mpr ((dE M).mpr ⟨γ,da M hl.1 pJ,rfl⟩)
  | 2=>
   obtain⟨i,hi,rfl⟩:=ht
   exact(bl M (bb M 1) sA).mpr ((dE M).mpr ⟨_,eh M hl (da M hl.1 (vZ i hi)) (yS i hi),rfl⟩)
  | 3=>
   obtain⟨g,hg,_,rfl⟩:=ht
   exact(bl M (bb M 1) sA).mpr ((dE M).mpr ⟨g,hg,rfl⟩)
  | 4=>
   obtain⟨γ,pJ,rfl⟩:=ht
   exact(bl M (bb M 1) sA).mpr ((dE M).mpr ⟨γ,da M hl.1 pJ,rfl⟩)
  | n+5=>omega
 have D9: ∀k,k<5 → ∃S,R S (dk M (bV M (be M (o9 k)) A))∧ ∀t,R t S↔kG M m α x po k t:=by
  intro k hk
  have CZ: ∀ {n:Nat} (hd:cr M (fun N=>kG M m α x po k (N 0)))
   (hs': ∀t,kG M m α x po k t->R t (bV M (be M n) A)),
   ∃S,R S (dk M (bV M (be M n) A))∧ ∀t,R t S↔kG M m α x po k t:=fun{n} hd hs'=>by
    obtain⟨S,sS,hS⟩:=iP M (cU M (bb M n) sA) hd
    exact⟨S,(cc M (cU M (bb M n) sA)).mpr ⟨sS,fun _ m=> ((hS _).mp m).1⟩,
     fun t=> (hS t).trans ⟨And.right,fun h=> ⟨hs' t h,h⟩⟩⟩
  match k with
  | 0=>
   exact CZ (ck (cX M (bH A) (cX M (bH A) (bC
   (b8 M (a6 1) (a6 0)) (CY (a6 1) (a6 0) (a6 2))))) fun _=>
   ⟨fun⟨a,ha,b,hb,m,e⟩=> ⟨a,b,ha,hb,m,e ⟨A,ha⟩ ⟨A,hb⟩⟩,
    fun⟨a,b,ha,hb,m,e⟩=> ⟨a,ha,b,hb,m,fun _ _=>e⟩⟩) (vJ 0 hk)
  | 1=>
   exact CZ (ck (cX M (bH po) (bC (eG (cX M (bH m) (bw M (bH α) (a6 0) (a6 1))))
   (vp (a6 0) (a6 1)))) fun _=>⟨fun⟨γ,pJ,n,e⟩=> ⟨γ,pJ,fun⟨i,hi,ei⟩=>
    n ⟨i,hi,ei ▸ (aV M fα hi).2⟩,e ⟨po,pJ⟩⟩,fun⟨γ,pJ,n,e⟩=> ⟨γ,pJ,fun⟨i,hi,mi⟩=>
     n ⟨i,hi,((aW M fα hi).mp mi).symm⟩,fun _=>e⟩⟩) (vJ 1 hk)
  | 2=>
    exact CZ (ck (cX M (bH m) (dS (dS (dS (bC (bw M (bH α) (a6 3) (a6 2))
    (bC (bw M (bH x) (a6 3) (a6 1)) (bC (dJ M (a6 2) (a6 1) (a6 0))
      (vp (a6 0) (a6 4))))))))) fun _=>⟨fun⟨i,hi,u,_,v,_,p,sp,mu,mv,hp,e⟩=> ⟨i,hi,by
    dsimp [ca]at mu mv hp e;rcases(aW M fα hi).mp mu with rfl;rcases(aW M fx hi).mp mv with rfl
    exact(e sp).trans (by rw [bB M hp])⟩,fun⟨i,hi,e⟩=>have su:aq R (aY M α i):= ⟨_,vZ i hi⟩
     have sv:aq R (aY M x i):= ⟨_,yS i hi⟩
     ⟨i,hi,_,su,_,sv,_,bt M su sv,(aV M fα hi).2,(aV M fx hi).2,a8 M su sv,fun _=>e⟩⟩) (vJ 2 hk)
  | 3=>exact CZ (ck (cX M (bH A) (bC (xc (a6 0)) (vp (a6 0) (a6 1)))) fun _=>
   ⟨fun⟨g,hg,p,e⟩=> ⟨g,hg,p,e ⟨A,hg⟩⟩,fun⟨g,hg,p,e⟩=> ⟨g,hg,p,fun _=>e⟩⟩) (vJ 3 hk)
  | 4=>
    exact CZ (ck (cX M (bH po) (vp (a6 0) (a6 1))) fun _=>⟨fun⟨γ,pJ,e⟩=> ⟨γ,pJ,e ⟨po,pJ⟩⟩,
    fun⟨γ,pJ,e⟩=> ⟨γ,pJ,fun _=>e⟩⟩) (vJ 4 hk)
  | n+5=>omega
 let rR:=ga M (dk M (bV M (be M 1) A)) (dk M (bV M (be M 2) A));have C0:=cD M (cQ M xC) (cQ M yh)
 let RF:Nat->U:=fun k=>if h:k<5 then aA (D9 k h) else bg M
 rcases gp M 5 RF (B:=ga M (dk M (bV M (be M 1) A)) (dk M (bV M (be M 2) A))) (fun k hk=>by
  have sp:= (az (D9 k hk)).1;dsimp [RF];rw [dif_pos hk];refine(cC M (cQ M xC) (cQ M yh)).mpr ?_
  cases k with
  | zero=>exact aU sp
  | succ _=>exact aR sp) with⟨rI,frI,Jg⟩
 have Jh: ∀c:U,R c A → ∃F,ay R F (bV M (be M 0) A) A∧aY M F (bg M)=c:=fun c hc=>by
  rcases iy M sA0 sA (fun _=>c) (fun _ _=>hc) (P:=fun _ y=>y=c)
   (dX M (a6 1) (bH c)) (fun _ _ _ _=>aQ) with⟨F,fF,vF⟩
  exact⟨F,fF,vF _ ((bl M (bb M 0) sA).mpr ((e7 M).mpr rfl))⟩
 have v5: ∀op:U->U,(∀a,R a A->R (op a) A) →
  cr M (fun N=>R (N 0) A->R (N 1) A->N 1=op (N 0)) →
  ∃F,ay R F (bV M (be M 1) A) A∧ ∀a,R a A->aY M F (gH M a)=op a:=fun op C3 hd=>by
  rcases iy M xC sA (fun t=>op (aY M t (be M 0))) (fun t ht=>C3 _ (aV M ((bl M (bb M 1) sA).mp ht)
    (cJ M (a:=0) (b:=1) (by omega))).1)
   (P:=fun t y=> ∃a,R a A∧au R t (be M 0) a∧(R a A->R y A->y=op a))
   (ck (cX M (bH A) (bC (bw M (a6 1) (bH (be M 0)) (a6 0)) (by
     obtain⟨Z,ps,hφ⟩:=hd
     have Au:cr M (fun N=>R (N 0) A->R (N 2) A->N 2=op (N 0)):=by
      let n:=ps.length;let g:Nat->Nat:=fun k=>if k<n+1 then k else k+1
      have ig: ∀u v,g u=g v->u=v:=fun u v e=>by
       dsimp [g]at e;by_cases c1:u<n+1<;> by_cases c2:v<n+1<;>
        simp [c1,c2]at e<;> omega
      refine⟨nJ g Z,ps,fun N=> (i5 ig Z _).trans ?_⟩
      have eq: (fun k=>eP M.1 ps N (g k))=eP M.1 ps (fun j=>if j=0 then N 0 else N (j+1)):=by
       funext k;dsimp [g,n,eP]
       by_cases c1:k<ps.length;· simp [c1,show k<ps.length+1 by omega]
       by_cases c2:k=ps.length;· subst c2;simp
       have c3: ¬k<ps.length+1:=by omega
       have c4: ¬k+1<ps.length:=by omega
       have c5:k - ps.length≠0:=by omega
       rw [if_neg c3,if_neg c4,if_neg c1,if_neg c5];congr 1;omega
      rw [eq];exact hφ _
     exact Au))) fun _=>aQ)
   (fun t y ht hy=>by
    have ft:= (bl M (bb M 1) sA).mp ht;have m0:=aV M ft (cJ M (a:=0) (b:=1) (by omega))
    exact⟨fun⟨a,ha,ma,g⟩=> (aW M ft (cJ M (a:=0) (b:=1) (by omega))).mp ma ▸ g ha hy,
     fun e=> ⟨_,m0.1,m0.2,fun _ _=>e⟩⟩) with⟨F,fF,vF⟩
  refine⟨F,fF,fun a ha=>?_⟩
  have ft:ay R (gH M a) (be M 1) A:= (dE M).mpr ⟨a,ha,rfl⟩
  have ea:aY M (gH M a) (be M 0)=a:=((aW M ft (cJ M (a:=0) (b:=1) (by omega))).mp
    ⟨_,a8 M (bb M 0) ⟨A,ha⟩,(dq M (bt M (bb M 0) ⟨A,ha⟩)).mpr rfl⟩).symm
  exact(vF _ ((bl M (bb M 1) sA).mpr ft)).trans (congrArg op ea)
 obtain⟨F0,D0,LL⟩:=Jh (bg M) (gb M hl);obtain⟨F1,D5,AE⟩:=Jh (a4 M) (da M hl.1 hw)
 rcases v5 (bf M) (fun _=>lf M hl) (ck (bz (b8 M (a6 0) (bH A)) (bz (b8 M (a6 1) (bH A))
   (lD M (a6 0) (a6 1)))) fun _=>aH fun ha=>aH fun _=>bN M ⟨A,ha⟩)
  with⟨F2,D6,LM⟩
 rcases v5 (dk M) (fun _=>jG M hl) (ck (bz (b8 M (a6 0) (bH A)) (bz (b8 M (a6 1) (bH A))
   (b7 (gw (b8 M (a6 0) (a6 2)) (bC (d8 M (a6 0)) (ci M (a6 0) (b8 M (a6 0) (a6 2)))))))) fun _=>
   aH fun ha=>aH fun _=>⟨fun H=>jK M fun z=> (H z).trans (cc M ⟨A,ha⟩).symm,
     fun e z=>by dsimp [ca];rw [e];exact cc M ⟨A,ha⟩⟩) with⟨F3,Ji,LN⟩
 rcases v5 (f9 M) (fun _=>fL M hl) (ck (bz (b8 M (a6 0) (bH A)) (bz (b8 M (a6 1) (bH A))
   (b7 (gw (b8 M (a6 0) (a6 2)) (cX M (a6 1) (b8 M (a6 1) (a6 0))))))) fun _=>aH fun ha=>aH fun _=>
    ⟨fun H=>jK M fun z=> (H z).trans (db M ⟨A,ha⟩).symm,
     fun e z=>by dsimp [ca];rw [e];exact db M ⟨A,ha⟩⟩) with⟨F4,Jj,LO⟩
 rcases v5 (fU M) (fun _=>ns M hl) (ck (bz (b8 M (a6 0) (bH A)) (bz (b8 M (a6 1) (bH A))
   (b7 (gw (b8 M (a6 0) (a6 2)) (ky (bw M (a6 2) (a6 1) (a6 0))))))) fun _=>aH fun ha=>aH fun _=>
    ⟨fun H=>jK M fun z=> (H z).trans ((cv M ⟨A,ha⟩).2 z).symm,
     fun e z=>by dsimp [ca];rw [e];exact(cv M ⟨A,ha⟩).2 z⟩) with⟨F5,Jk,LP⟩
 rcases v5 (g5 M) (fun _=>lp M hl) (ck (bz (b8 M (a6 0) (bH A)) (bz (b8 M (a6 1) (bH A))
   (b7 (gw (b8 M (a6 0) (a6 2)) (ky (bw M (a6 2) (a6 0) (a6 1))))))) fun _=>aH fun ha=>aH fun _=>
    ⟨fun H=>jK M fun z=> (H z).trans ((dy M ⟨A,ha⟩).2 z).symm,
     fun e z=>by dsimp [ca];rw [e];exact(dy M ⟨A,ha⟩).2 z⟩) with⟨F6,Jl,LQ⟩
 obtain⟨vg,hvg⟩:=fT M hl.1;obtain⟨_,_,C4⟩:=hvg.2.1
 rcases v5 (fX M po 7) (fun a _=>by
  dsimp [fX];by_cases c:R a po
  · rw [bG c];exact lM M hl.1 c
  · rw [bQ c];exact gb M hl)
  (ck (bz (b8 M (a6 0) (bH A)) (bz (b8 M (a6 1) (bH A))
   (bC (bz (b8 M (a6 0) (bH po)) (bw M (bH vg) (a6 0) (a6 1))) (bz (eG (b8 M (a6 0) (bH po)))
     (dX M (a6 1) (bH (bg M))))))) fun N=>aH fun _=>aH fun _=>by
    dsimp [fX];by_cases c:R (N 0) po
    · rw [bG c]
      exact⟨fun⟨h1,_⟩=> ((aW M C4 c).mp (h1 c)).trans (dW M hvg c),
       fun e=> ⟨fun _=>by rw [e, ← dW M hvg c];exact(aV M C4 c).2,fun n=>aD (n c)⟩⟩
    · rw [bQ c];exact⟨fun⟨_,h2⟩=>h2 c,fun e=> ⟨fun m=>aD (c m),fun _=>e⟩⟩)
  with⟨F7,Jm,LR⟩
 have GU: ∀g z,R g A->R z A->R (jN M g z) A:=fun g z hg _=>by
  dsimp [jN];by_cases c:df R g∧R z (fU M g)
  · rw [bG c];exact(fP M hl hg c.1 c.2).1
  · rw [bQ c];exact gb M hl
 rcases iy M yh sA (fun t=>jN M (aY M t (be M 0)) (aY M t (be M 1))) (fun t ht=>by
   have ft:= (bl M (bb M 2) sA).mp ht
   exact GU _ _ (aV M ft (cJ M (a:=0) (b:=2) (by omega))).1
    (aV M ft (cJ M (a:=1) (b:=2) (by omega))).1)
  (P:=fun t y=> ∃g,R g A∧ ∃z,R z A∧au R t (be M 0) g∧au R t (be M 1) z∧
   ((df R g∧ (∃u,au R g z u)∧au R g z y)∨(¬ (df R g∧ ∃u,au R g z u)∧y=bg M)))
  (cX M (bH A) (cX M (bH A) (bC (bw M (a6 2) (bH (be M 0)) (a6 1))
   (bC (bw M (a6 2) (bH (be M 1)) (a6 0)) (jC (bC (xc (a6 1)) (bC (ky (bw M (a6 2) (a6 1) (a6 0)))
     (bw M (a6 1) (a6 0) (a6 3))))
    (bC (eG (bC (xc (a6 1)) (ky (bw M (a6 2) (a6 1) (a6 0))))) (dX M (a6 3) (bH (bg M)))))))))
  (fun t y ht _=>by
   have ft:= (bl M (bb M 2) sA).mp ht;have m0:=aV M ft (cJ M (a:=0) (b:=2) (by omega))
   have m1:=aV M ft (cJ M (a:=1) (b:=2) (by omega));refine⟨fun⟨g,hg,z,_,mg,mz,o⟩=>?_,fun e=>?_⟩
   · rcases(aW M ft (cJ M (a:=0) (b:=2) (by omega))).mp mg with rfl
     rcases(aW M ft (cJ M (a:=1) (b:=2) (by omega))).mp mz with rfl
     dsimp [jN];rcases o with⟨pf,dm,my⟩| ⟨nd,ey⟩
     · have c:df R _∧R _ (fU M _):= ⟨pf,((cv M pf.1).2 _).mpr dm⟩
       rw [bG c];exact(fP M hl hg c.1 c.2).2.2 y my
     · have nc: ¬ (df R _∧R _ (fU M _)):=fun⟨pf,dm⟩=>nd ⟨pf,((cv M pf.1).2 _).mp dm⟩
       rw [bQ nc];exact ey
   · subst e;refine⟨_,m0.1,_,m1.1,m0.2,m1.2,?_⟩;dsimp [jN]
     by_cases c:df R (aY M t (be M 0))∧R (aY M t (be M 1)) (fU M (aY M t (be M 0)))
     · rw [bG c];exact aR ⟨c.1,((cv M c.1.1).2 _).mp c.2,(fP M hl m0.1 c.1 c.2).2.1⟩
     · rw [bQ c];exact aU ⟨fun⟨pf,dm⟩=>c ⟨pf,((cv M pf.1).2 _).mpr dm⟩,rfl⟩)
  with⟨F8,Jn,LS⟩
 have GV: ∀g z,R g A->R z A->aY M F8 (jq M g z)=jN M g z:=fun g z hg hz=>by
   have ft:ay R (jq M g z) (be M 2) A:= (eT M).mpr ⟨g,z,hg,hz,rfl⟩;have q0:=bt M (bb M 0) ⟨A,hg⟩
   have q1:=bt M (bb M 1) ⟨A,hz⟩
   have e0:aY M (jq M g z) (be M 0)=g:=((aW M ft (cJ M (a:=0) (b:=2) (by omega))).mp
     ⟨_,a8 M (bb M 0) ⟨A,hg⟩,(bX M q0 q1).mpr (aR rfl)⟩).symm
   have e1:aY M (jq M g z) (be M 1)=z:=((aW M ft (cJ M (a:=1) (b:=2) (by omega))).mp
     ⟨_,a8 M (bb M 1) ⟨A,hz⟩,(bX M q0 q1).mpr (aU rfl)⟩).symm
   rw [LS _ ((bl M (bb M 2) sA).mpr ft),e0,e1]
 let FF:Nat->U:=fun
  | 0=>F0|1=>F1|2=>F2|3=>F3|4=>F4|5=>F5|6=>F6|7=>F7|_=>F8
 let fR:=ga M (bV M (bV M (be M 0) A) A)
  (ga M (bV M (bV M (be M 1) A) A) (bV M (bV M (be M 2) A) A))
 have Jo:=cU M sA0 sA;have Ea:=cU M xC sA;have Eb:=cU M yh sA;have t4:=cD M Jo (cD M Ea Eb)
 have Jp: ∀k,k<9->ay R (FF k) (bV M (be M (oO k)) A) A:=fun k hk=>by
  match k with
  | 0=>exact D0|1=>exact D5|2=>exact D6|3=>exact Ji|4=>exact Jj
  | 5=>exact Jk|6=>exact Jl|7=>exact Jm|8=>exact Jn|n+9=>omega
 rcases gp M 9 FF (B:=fR) (fun k hk=>by
  have hf:=Jp k hk;refine(cC M Jo (cD M Ea Eb)).mpr ?_
  match k with
  | 0|1=>exact aR ((bl M sA0 sA).mpr hf)
  | 2|3|4|5|6|7=>exact aU ((cC M Ea Eb).mpr (aR ((bl M xC sA).mpr hf)))
  | 8=>exact aU ((cC M Ea Eb).mpr (aU ((bl M yh sA).mpr hf)))
  | n+9=>omega) with⟨fI,ffI,xD⟩
 have LU:IsStruct R (jL M) (jr M A rI fI):=⟨bt M sA (bt M frI.1 ffI.1),ka M,jS M,be M 5,be M 9,
   a4 M,A,rI,fI,(ie M _).mpr rfl,a8 M (b3 M).1.1 (bW M).1.1,bb M 5,(b3 M).1,bb M 9,(bW M).1,
   sA,⟨bg M,gb M hl⟩,(bU M sA frI.1 ffI.1).mpr ⟨rfl,rfl,rfl⟩,
   ⟨rR,C0,frI⟩,fun r n S hr mn mS t ht=>by
    obtain⟨k,hk,rfl⟩:= (fl M 5 r).mp hr;rcases(aW M (b3 M).1 hr).mp mn with rfl
    rcases(aW M frI hr).mp mS with rfl;rw [(b3 M).2 k hk];rw [Jg k hk]at ht
    dsimp [RF]at ht;rw [dif_pos hk]at ht
    exact(bl M (bb M (o9 k)) sA).mp (vJ k hk t (((az (D9 k hk)).2 t).mp ht)),
   ⟨fR,t4,ffI⟩,fun f n F hf mn mF=>by
    obtain⟨k,hk,rfl⟩:= (fl M 9 f).mp hf;rcases(aW M (bW M).1 hf).mp mn with rfl
    rcases(aW M ffI hf).mp mF with rfl;rw [(bW M).2 k hk,xD k hk]
    exact⟨_,cU M (bb M (oO k)) sA,fun _=>bl M (bb M (oO k)) sA,Jp k hk⟩⟩
 refine⟨jr M A rI fI,LU,rI,fI,rfl,⟨rR,C0,frI⟩,fun k hk t=>by
   rw [Jg k hk];dsimp [RF];rw [dif_pos hk];exact(az (D9 k hk)).2 t,⟨fR,t4,ffI⟩,fun k hk=>by
   match k with
   | 0=>rw [xD 0 (by omega)];exact⟨D0,LL⟩
   | 1=>rw [xD 1 (by omega)];exact⟨D5,AE⟩
   | n+2=>omega,fun k h1 h2=>by
   match k with
   | 2=>rw [xD 2 (by omega)];exact⟨D6,LM⟩|3=>rw [xD 3 (by omega)];exact⟨Ji,LN⟩
   | 4=>rw [xD 4 (by omega)];exact⟨Jj,LO⟩|5=>rw [xD 5 (by omega)];exact⟨Jk,LP⟩
   | 6=>rw [xD 6 (by omega)];exact⟨Jl,LQ⟩|7=>rw [xD 7 (by omega)];exact⟨Jm,LR⟩
   | 0|1|n+8=>omega,by rw [xD 8 (by omega)];exact⟨Jn,GV⟩⟩
private def dw(M:bi U R)(m α x:U):U:=gk (fh M m α x) (fun h=>aA (iZ M h)) (fun _=>bg M)
private theorem e5(M:bi U R){m α x:U}(hs:fh M m α x):
 let po:=dU M m α;let A:=cG M po
 IsStruct R (jL M) (dw M m α x)∧ ∃rI fI,dw M m α x=jr M A rI fI∧(∃rR,aq R rR∧ay R rI (be M 5) rR)∧
   (∀k,k<5 → ∀t,R t (aY M rI (be M k))↔kG M m α x po k t)∧(∃fR,aq R fR∧ay R fI (be M 9) fR)∧
   (∀k,k<2->ay R (aY M fI (be M k)) (bV M (be M 0) A) A∧
    aY M (aY M fI (be M k)) (bg M)=fX M po k (bg M))∧
   (∀k,2≤k->k<8->ay R (aY M fI (be M k)) (bV M (be M 1) A) A∧
    ∀a,R a A->aY M (aY M fI (be M k)) (gH M a)=fX M po k a)∧
   (ay R (aY M fI (be M 8)) (bV M (be M 2) A) A∧ ∀g z,R g A->R z A →
     aY M (aY M fI (be M 8)) (jq M g z)=jN M g z):=by
 have sp:=az (iZ M hs);have eq:dw M m α x=aA (iZ M hs):=bG hs;exact eq.symm ▸ sp
private theorem nG(M:bi U R){m α x pn:U}(hs:fh M m α x)
 {rI fI:U} (C5:pn=jr M (cG M (dU M m α)) rI fI) (hr: ∃rR,aq R rR∧ay R rI (be M 5) rR)
 (vr: ∀k,k<5 → ∀t,R t (aY M rI (be M k))↔kG M m α x (dU M m α) k t)
 (hf: ∃fR,aq R fR∧ay R fI (be M 9) fR) (Ec: ∀k,k<2 →
  ay R (aY M fI (be M k)) (bV M (be M 0) (cG M (dU M m α))) (cG M (dU M m α))∧
  aY M (aY M fI (be M k)) (bg M)=fX M (dU M m α) k (bg M)) (Ed: ∀k,2≤k->k<8 →
  ay R (aY M fI (be M k)) (bV M (be M 1) (cG M (dU M m α))) (cG M (dU M m α))∧
  ∀a,R a (cG M (dU M m α)) → aY M (aY M fI (be M k)) (gH M a)=fX M (dU M m α) k a)
 (vf2:ay R (aY M fI (be M 8)) (bV M (be M 2) (cG M (dU M m α))) (cG M (dU M m α))∧
  ∀g z,R g (cG M (dU M m α))->R z (cG M (dU M m α)) → aY M (aY M fI (be M 8)) (jq M g z)=jN M g z):
 pn=dw M m α x:=by
 obtain⟨_,r0,f0,e0,⟨_,_,Ee⟩,vr0,⟨_,_,ff0⟩,u0,u1,u2⟩:=e5 M hs;obtain⟨_,_,fr⟩:=hr;obtain⟨_,_,ff⟩:=hf
 have sA:=cs M (fO M hs).1.1
 have er:rI=r0:=kA M fr Ee fun k hk=>jK M fun t=> (vr k hk t).trans (vr0 k hk t).symm
 have ef:fI=f0:=kA M ff ff0 fun k hk=>by
  by_cases k2:k<2
  · exact dV M (bP M (Ec k k2).1) (bP M (u0 k k2).1)
     ((bq M (Ec k k2).1).trans (bq M (u0 k k2).1).symm) fun t ht=>by
      rw [bq M (Ec k k2).1]at ht;rcases(e7 M).mp ((bl M (bb M 0) sA).mp ht) with rfl
      exact(Ec k k2).2.trans (u0 k k2).2.symm
  · by_cases k8:k<8
    · have g2:2≤k:=by omega
      exact dV M (bP M (Ed k g2 k8).1) (bP M (u1 k g2 k8).1)
       ((bq M (Ed k g2 k8).1).trans (bq M (u1 k g2 k8).1).symm)
       fun t ht=>by
        rw [bq M (Ed k g2 k8).1]at ht;obtain⟨a,ha,rfl⟩:= (dE M).mp ((bl M (bb M 1) sA).mp ht)
        exact((Ed k g2 k8).2 a ha).trans ((u1 k g2 k8).2 a ha).symm
    · obtain rfl:k=8:=by omega
      exact dV M (bP M vf2.1) (bP M u2.1) ((bq M vf2.1).trans (bq M u2.1).symm) fun t ht=>by
        rw [bq M vf2.1]at ht
        rcases(eT M).mp ((bl M (bb M 2) sA).mp ht) with
         ⟨g,z,hg,hz,rfl⟩
        exact(vf2.2 g z hg hz).trans (u2.2 g z hg hz).symm
 rw [C5,e0,er,ef]
private theorem oQ(M:bi U R){m α x a:U}(hs:fh M m α x) (ha:aq R a):
 ∃ul x',fh M (bf M m) ul x'∧aY M x' m=a∧(∀i,R i m->aY M x' i=aY M x i)∧
  IsSubstructure R (jL M) (dw M m α x) (dw M (bf M m) ul x'):=by
 let po:=dU M m α;obtain⟨hl,hw,vZ,yS,_⟩:=fO M hs
 obtain⟨r1,Ef,fα⟩:=hs.2.1;obtain⟨r2,Jq,fx⟩:=hs.2.2.1;obtain⟨omv,LV,_⟩:=dZ M ha
 let am:=dL M po (bf M (eY M a));obtain⟨oam,lam_le,mv_le⟩:=eE M hl.1 (bR M omv)
 have yT: ∀ {f r y},aq R r->aq R y->ay R f m r →
  ay R (cY M f m y) (bf M m) (ga M r (lQ M y))∧aY M (cY M f m y) m=y∧
  ∀i,R i m->aY M (cY M f m y) i=aY M f i:=fun sr sy hf=>
  gZ M ⟨hf.1,fun p mp=>let⟨u,v,hu,hv,hp⟩:=hf.2.1 p mp
   ⟨u,v,hu,(cC M sr (cT M sy)).mpr (aR hv),hp⟩,fun u hu=>let⟨v,hv,mt,un⟩:=hf.2.2 u hu
    ⟨v,(cC M sr (cT M sy)).mpr (aR hv),mt,un⟩⟩
   ⟨_,hs.1⟩ (ch M m)
   ((cC M sr (cT M sy)).mpr (aU ((dq M sy).mpr rfl)))
 let ul:=cY M α m am;let x':=cY M x m a;obtain⟨fα',xd,t6⟩:=yT Ef oam.1 fα
 obtain⟨LW,GW,Eg⟩:=yT Jq ha fx
 have aw_le:R (cP M (a4 M)) am∨cP M (a4 M)=am:=by
  have h2:R (cP M (a4 M)) po∨cP M (a4 M)=po:=by
   rcases b6 M (cq M (d1 M)).1 hl.1 with l|e|g
   · exact aR l
   · exact aU e
   · rcases jB M hs.1 with em| ⟨k,hk,em⟩
     · have el0:po=cP M (a4 M):=bG em;exact aU el0.symm
     · have km:R k m:=em ▸ (a5 M ⟨_,hk⟩).mpr (aU rfl);have kl:=vZ k km
       rcases(hs.2.2.2.1 k km).2.1 with l|e
       · exact aD (fY M g (hl.1.2.1 _ _ kl l))
       · exact aD (fY M g (e.symm ▸ kl))
  exact h2.elim (fun l=>aR (gf M oam l lam_le)) (fun e=>e ▸ lam_le)
 have _ :True:=trivial
 have hs':fh M (bf M m) ul x':=⟨br M hs.1,⟨_,cD M Ef (cT M oam.1),fα'⟩,⟨_,cD M Jq (cT M ha),LW⟩,
   fun i hi=>by
    rcases(a5 M ⟨_,hs.1⟩).mp hi with im|rfl
    · rw [t6 i im,Eg i im];exact hs.2.2.2.1 i im
    · rw [xd,GW];refine⟨oam,aw_le,fQ M oam (aR (gf M oam ((a5 M omv.1).mpr (aU rfl)) mv_le)) a LV⟩,
   fun i j hi hj ij=>by
    rcases(a5 M ⟨_,hs.1⟩).mp hj with jm|ej
    · have im:R i m:= (bA M hs.1).2.1 j i jm ij;rw [t6 i im,t6 j jm];exact hs.2.2.2.2 i j im jm ij
    · subst j;have im:R i m:=ij;rw [t6 i im,xd];have ne:m≠bg M:=fun e=>bE M i (e ▸ im)
      rcases jB M hs.1 with em| ⟨k,hk,em⟩
      · exact aD (ne em)
      · have el:po=cP M (aY M α k):=(bQ ne).trans (by rw [em,iA M (bA M hk)])
        have km:R k m:=em ▸ (a5 M ⟨_,hk⟩).mpr (aU rfl);rcases(a5 M ⟨_,hk⟩).mp (em ▸ im) with ik|LX
        · have kl:R (aY M α k) po:=el ▸ e8 M (hs.2.2.2.1 k km).1
          have LY:R (cP M (aY M α i)) po:=
           (hs.2.2.2.2 i k im km ik).elim (fun l=>hl.1.2.1 _ _ kl l) (fun e=>e ▸ kl)
          exact aR (gf M oam LY lam_le)
        · rw [LX, ← el];exact lam_le⟩
 let vL:=dU M (bf M m) ul;have LZ:bf M m≠bg M:=fun e=>bE M m (e ▸ (a5 M ⟨_,hs.1⟩).mpr (aU rfl))
 have L0:vL=cP M am:=(bQ LZ).trans (by rw [iA M (bA M hs.1),xd]);obtain⟨hl',_,_,_,_⟩:=fO M hs'
 have L1:R am vL:=L0 ▸ e8 M oam
 have Eh:R po vL:=lam_le.elim (fun l=>hl'.1.2.1 _ _ L1 l) (fun e=>by change R (dU M m α) vL;rwa
   [e])
 have qq: ∀z,R z (cG M po)->R z (cG M vL):=fQ M hl'.1 (aR Eh)
 obtain⟨sS,rA,fA,eA,⟨_,_,frA⟩,vrA,⟨_,_,ffA⟩,u0,u1,u2⟩:=e5 M hs
 obtain⟨GX,rB,fB,eB,⟨_,_,frB⟩,yO,⟨_,_,ffB⟩,w0,w1,w2⟩:=e5 M hs'
 have Ei:=cs M hl.1;have Ej:=cs M hl'.1
 refine⟨ul,x',hs',GW,Eg,sS,GX,fun ra fa A1 r1 f1 B1 r2 f2 qB uA uB=>?_⟩
 obtain⟨rfl,rfl⟩:=bo M qB (a8 M (b3 M).1.1 (bW M).1.1);rw [eA]at uA;rw [eB]at uB
 obtain⟨L2,L3,L4⟩:= (bU M Ei frA.1 ffA.1).mp uA;subst L2;rw [L3,L4]at *
 obtain⟨eb1,eb2,L5⟩:= (bU M Ej frB.1 ffB.1).mp uB;subst eb1;rw [eb2,L5]at *
 refine⟨qq,fun r n SA SB t mr mA mB ht=>?_,fun f n FA FB t y mf mA mB ht my=>?_⟩
 · have hr:R r (be M 5):=by
    rw [← bq M (b3 M).1];exact((cv M (b3 M).1.1).2 r).mpr ⟨n,mr⟩
   obtain⟨k,hk,rfl⟩:= (fl M 5 r).mp hr;rcases(aW M (b3 M).1 hr).mp mr with rfl
   rcases(aW M frA hr).mp mA with rfl;rcases(aW M frB hr).mp mB with rfl;rw [(b3 M).2 k hk]at ht
   refine(vrA k hk t).trans (Iff.trans ?_ (yO k hk t).symm)
   match k with
   | 0=>exact⟨fun⟨u,v,hu,hv,uv,e⟩=> ⟨u,v,qq u hu,qq v hv,uv,e⟩,fun⟨u,v,hu,hv,uv,e⟩=>by
     obtain⟨u',v',ue,s6,et⟩:= (eT M).mp ht
     obtain⟨rfl,rfl⟩:=lA M ⟨_,ue⟩ ⟨_,s6⟩ ⟨_,hu⟩ ⟨_,hv⟩ (et.symm.trans e);exact⟨u',v',ue,s6,uv,e⟩⟩
   | 1=>exact⟨fun⟨γ,pJ,n,e⟩=> ⟨γ,hl'.1.2.1 _ _ Eh pJ,fun⟨i,hi,ei⟩=>by
    rcases(a5 M ⟨_,hs.1⟩).mp hi with im|rfl
    · exact n ⟨i,im,(t6 i im).symm.trans ei⟩
    · rw [xd]at ei;have hlt:R (dL M po (bf M (eY M a))) po:=ei ▸ pJ
      exact lam_le.elim (fun h=>fY M h hlt) (fun h=>ch M po (by
       dsimp [po]at hlt ⊢;rwa [← h]at hlt)),e⟩,fun⟨γ,pJ,n,e⟩=>by
     obtain⟨c,hc,et⟩:= (dE M).mp ht;rcases iY M ⟨_,hc⟩ ⟨_,pJ⟩ (et.symm.trans e) with rfl
     exact⟨c,(i3 M (bk hl'.1 pJ) hl.1).mp hc,fun⟨i,im,ei⟩=>n ⟨i,(a5 M ⟨_,hs.1⟩).mpr (aR im),
       (t6 i im).trans ei⟩,e⟩⟩
   | 2=>exact⟨fun⟨i,im,e⟩=> ⟨i,(a5 M ⟨_,hs.1⟩).mpr (aR im),by
    rw [t6 i im,Eg i im];exact e⟩,fun⟨i,hi,e⟩=>by
     obtain⟨c,hc,et⟩:= (dE M).mp ht;have so:= (hs'.2.2.2.1 i hi).1.1
     have sx:aq R (aY M x' i):= ⟨_,(hs'.2.2.2.1 i hi).2.2⟩
     rcases iY M ⟨_,hc⟩ (bt M so sx) (et.symm.trans e) with rfl
     rcases(a5 M ⟨_,hs.1⟩).mp hi with im|rfl
     · exact⟨i,im,by rwa [t6 i im,Eg i im]at e⟩
     · rw [xd,GW]at hc;have L6:= (iK M hl hc oam.1 ha).1;have hlt:= (i3 M oam hl.1).mp L6
       exact aD (lam_le.elim (fun h=>fY M h hlt) (fun h=>ch M po (by
         dsimp [po]at hlt ⊢;rwa [← h]at hlt)))⟩
   | 3=>exact⟨fun⟨g,hg,pf,e⟩=> ⟨g,qq g hg,pf,e⟩,fun⟨g,hg,pf,e⟩=>by
     obtain⟨c,hc,et⟩:= (dE M).mp ht;rcases iY M ⟨_,hc⟩ ⟨_,hg⟩ (et.symm.trans e) with rfl
     exact⟨c,hc,pf,e⟩⟩
   | 4=>exact⟨fun⟨γ,pJ,e⟩=> ⟨γ,hl'.1.2.1 _ _ Eh pJ,e⟩,fun⟨γ,pJ,e⟩=>by
     obtain⟨c,hc,et⟩:= (dE M).mp ht;rcases iY M ⟨_,hc⟩ ⟨_,pJ⟩ (et.symm.trans e) with rfl
     exact⟨c,(i3 M (bk hl'.1 pJ) hl.1).mp hc,e⟩⟩
   | d+5=>omega
 · have hf:R f (be M 9):=by
    rw [← bq M (bW M).1];exact((cv M (bW M).1.1).2 f).mpr ⟨n,mf⟩
   obtain⟨k,hk,rfl⟩:= (fl M 9 f).mp hf;have e1:= (aW M (bW M).1 hf).mp mf;subst n
   rw [(aW M ffA hf).mp mA]at my;rw [(aW M ffB hf).mp mB];rw [(bW M).2 k hk]at ht
   by_cases k2:k<2
   · have ef:oO k=0:=by match k with|0|1=>rfl|d+2=>omega
     rw [ef]at ht;have et:= (e7 M).mp ht;subst et
     have ey:= (aW M (u0 k k2).1 ((bl M (bb M 0) Ei).mpr ht)).mp my;rw [ey]
     have eq:aY M (aY M fB (be M k)) (bg M)=aY M (aY M fA (be M k)) (bg M):=by
      rw [(w0 k k2).2,(u0 k k2).2];match k with|0|1=>rfl|d+2=>omega
     rw [← eq];exact(aV M (w0 k k2).1 ((bl M (bb M 0) Ej).mpr ((e7 M).mpr rfl))).2
   · by_cases k8:k<8
     · have g2:2≤k:=by omega
       have ef:oO k=1:=by match k with|2|3|4|5|6|7=>rfl|0|1=>omega|d+8=>omega
       rw [ef]at ht;obtain⟨c,hc,et⟩:= (dE M).mp ht;subst et
       have ey:= (aW M (u1 k g2 k8).1 ((bl M (bb M 1) Ei).mpr ht)).mp my;rw [ey]
       have eq:aY M (aY M fB (be M k)) (gH M c)=aY M (aY M fA (be M k)) (gH M c):=by
        rw [(w1 k g2 k8).2 c (qq c hc),(u1 k g2 k8).2 c hc]
        match k with
        | 2|3|4|5|6=>rfl
        | 7=>
         dsimp [fX];by_cases cl:R c po
         · rw [bG (hl'.1.2.1 _ _ Eh cl),bG cl]
         · have L7: ¬R c vL:=fun h=>cl ((i3 M (bk hl'.1 h) hl.1).mp hc);rw [bQ L7,bQ cl]
        | 0|1|d+8=>omega
       rw [← eq];exact(aV M (w1 k g2 k8).1 ((bl M (bb M 1) Ej).mpr ((dE M).mpr ⟨c,qq c hc,rfl⟩))).2
     · obtain rfl:k=8:=by omega
       obtain⟨g,z,hg,hz,rfl⟩:= (eT M).mp ht
       rcases(aW M u2.1 ((bl M (bb M 2) Ei).mpr ht)).mp my with rfl
       rw [u2.2 g z hg hz, ← w2.2 g z (qq g hg) (qq z hz)]
       exact(aV M w2.1 ((bl M (bb M 2) Ej).mpr ((eT M).mpr ⟨g,z,qq g hg,qq z hz,rfl⟩))).2
private theorem mh(M:bi U R){qn pp px qz pz pw π:U}(h1:fh M qn pp px) (h2:fh M qz pz pw)
 (hi:IsStructIsoVia R (jL M) (dw M qn pp px) (dw M qz pz pw) π):
 qn=qz∧ ∀i,R i qn->aY M pp i=aY M pz i∧aY M px i=aY M pw i:=by
 let l1:=dU M qn pp;let l2:=dU M qz pz;obtain⟨hl1,_,a1,x1,sq1⟩:=fO M h1
 obtain⟨hl2,_,a2,x2,sq2⟩:=fO M h2;obtain⟨_,r1,f1,e1,⟨_,_,fr1⟩,vr1,⟨_,_,ff1⟩,_,_,_⟩:=e5 M h1
 obtain⟨_,r2,f2,e2,⟨_,_,fr2⟩,vr2,⟨_,_,ff2⟩,_,_,_⟩:=e5 M h2;have xC:=cs M hl1.1;have yh:=cs M hl2.1
 obtain⟨bπ,iR,_⟩:=hi.2.2 (ka M) (jS M) (cG M l1) r1 f1 (cG M l2) r2 f2 (a8 M (b3 M).1.1 (bW M).1.1)
  (e1 ▸ (bU M xC fr1.1 ff1.1).mpr ⟨rfl,rfl,rfl⟩)
  (e2 ▸ (bU M yh fr2.1 ff2.1).mpr ⟨rfl,rfl,rfl⟩)
 have rE: ∀ {u v},R u (cG M l1)->R v (cG M l1) →
  (R u v↔R (aY M π u) (aY M π v)):=fun{u v} hu hv=>by
  have h0:R (be M 0) (be M 5):=cJ M;have mr:=aV M (b3 M).1 h0
  have pu:= (aV M bπ.1.1 hu).1;have pv:= (aV M bπ.1.1 hv).1
  have eq:=iR _ _ _ _ (jq M u v) (jq M (aY M π u) (aY M π v))
   ((b3 M).2 0 (by omega) ▸ mr.2)
   (aV M fr1 h0).2 (aV M fr2 h0).2
   ((eT M).mpr ⟨u,v,hu,hv,rfl⟩) ((eT M).mpr ⟨_,_,pu,pv,rfl⟩)
   ((l9 M bπ.1.1 hu hv pu pv).mpr ⟨rfl,rfl⟩)
  exact⟨fun uv=>by
   rcases(vr2 0 (by omega) _).mp (eq.mp ((vr1 0 (by omega) _).mpr ⟨u,v,hu,hv,uv,rfl⟩))
    with⟨u',v',ue,s6,GY,et⟩
   obtain⟨rfl,rfl⟩:=lA M ⟨_,pu⟩ ⟨_,pv⟩ ⟨_,ue⟩ ⟨_,s6⟩ et;exact GY,fun uv=>by
    rcases(vr1 0 (by omega) _).mp (eq.mpr ((vr2 0 (by omega) _).mpr ⟨_,_,pu,pv,uv,rfl⟩))
     with⟨u',v',ue,s6,GY,et⟩
    obtain⟨rfl,rfl⟩:=lA M ⟨_,hu⟩ ⟨_,hv⟩ ⟨_,ue⟩ ⟨_,s6⟩ et;exact GY⟩
 have Ek: ∀z,R z (cG M l1)->aY M π z=z:=fun z hz=>aB fun p3=>by
   rcases iP M xC (P:=fun u=> ¬au R π u u) (eG (bw M (bH π) (a6 0) (a6 0))) with⟨D,_,hD⟩
   have mD: ∀ {u},R u D↔ (R u (cG M l1)∧aY M π u≠u):=fun{u}=>
    (hD u).trans (aG fun hu=>not_congr ((aW M bπ.1.1 hu).trans eq_comm))
   obtain⟨y,hy,vY⟩:=nH M ⟨z,mD.mpr ⟨hz,p3⟩⟩;obtain⟨y1,L8⟩:=mD.mp hy
   refine L8 (jK M fun w=> ⟨fun wp=>?_,fun wy=>?_⟩)
   · have w2:=cz M hl2.1 _ _ (aV M bπ.1.1 y1).1 wp;obtain⟨u,u1,mu⟩:=bπ.2 w w2
     have eu:= ((aW M bπ.1.1 u1).mp mu).symm;have uy:R u y:= (rE u1 y1).mpr (eu ▸ wp)
     have uu:aY M π u=u:=aB fun n=>vY u uy (mD.mpr ⟨u1,n⟩);exact eu.symm.trans uu ▸ uy
   · have w1:=cz M hl1.1 _ _ y1 wy;have ww:aY M π w=w:=aB fun n=>vY w wy (mD.mpr ⟨w1,n⟩)
     exact ww ▸ (rE w1 y1).mp wy
 have GZ: ∀p,(∃i,R i qn∧p=dc M (aY M pp i) (aY M px i))↔
  (∃j,R j qz∧p=dc M (aY M pz j) (aY M pw j)):=by
  have AF:R (be M 2) (be M 5):=cJ M
  have mr:au R (ka M) (be M 2) (be M 1):=(b3 M).2 2 (by omega) ▸ (aV M (b3 M).1 AF).2
  intro p;refine⟨fun⟨i,hi,ep⟩=>?_,fun⟨j,hj,ep⟩=>?_⟩
  · subst ep;have p1:=eh M hl1 (da M hl1.1 (a1 i hi)) (x1 i hi)
    have p2:R (dc M (aY M pp i) (aY M px i)) (cG M l2):=Ek _ p1 ▸ (aV M bπ.1.1 p1).1
    have mq:= (iR _ _ _ _ (gH M _) (gH M _) mr (aV M fr1 AF).2 (aV M fr2 AF).2
     ((dE M).mpr ⟨_,p1,rfl⟩) ((dE M).mpr ⟨_,p2,rfl⟩)
     ((lH M bπ.1.1 p1 p2).mpr (Ek _ p1))).mp ((vr1 2 (by omega) _).mpr ⟨i,hi,rfl⟩)
    obtain⟨j,hj,et⟩:= (vr2 2 (by omega) _).mp mq;have q2:=eh M hl2 (da M hl2.1 (a2 j hj)) (x2 j hj)
    exact⟨j,hj,iY M ⟨_,p2⟩ ⟨_,q2⟩ et⟩
  · subst ep;have p2:=eh M hl2 (da M hl2.1 (a2 j hj)) (x2 j hj);obtain⟨u,u1,mu⟩:=bπ.2 _ p2
    have eu:u=_:= (Ek u u1).symm.trans ((aW M bπ.1.1 u1).mp mu).symm;rw [← eu]at p2
    have mq:= (iR _ _ _ _ (gH M u) (gH M u) mr (aV M fr1 AF).2 (aV M fr2 AF).2
     ((dE M).mpr ⟨u,u1,rfl⟩) ((dE M).mpr ⟨u,p2,rfl⟩)
     ((lH M bπ.1.1 u1 p2).mpr (Ek u u1))).mpr
     ((vr2 2 (by omega) _).mpr ⟨j,hj,by rw [eu]⟩)
    obtain⟨i,hi,et⟩:= (vr1 2 (by omega) _).mp mq;have q1:=eh M hl1 (da M hl1.1 (a1 i hi)) (x1 i hi)
    exact⟨i,hi,eu.symm.trans (iY M ⟨_,u1⟩ ⟨_,q1⟩ et)⟩
 have El: ∀γ,(∃i,R i qn∧aY M pp i=γ)↔ (∃j,R j qz∧aY M pz j=γ):=fun γ=> ⟨fun⟨i,hi,e⟩=>by
   obtain⟨j,hj,ep⟩:= (GZ _).mp ⟨i,hi,rfl⟩
   exact⟨j,hj,(fZ M ⟨_,a1 i hi⟩ ⟨_,x1 i hi⟩ ⟨_,a2 j hj⟩ ⟨_,x2 j hj⟩ ep).1.symm.trans e⟩,
   fun⟨j,hj,e⟩=>by
    obtain⟨i,hi,ep⟩:= (GZ _).mpr ⟨j,hj,rfl⟩
    exact⟨i,hi,(fZ M ⟨_,a1 i hi⟩ ⟨_,x1 i hi⟩ ⟨_,a2 j hj⟩ ⟨_,x2 j hj⟩ ep.symm).1.trans e⟩⟩
 obtain⟨_,_,vM⟩:=h1.2.1;obtain⟨_,_,vN⟩:=h2.2.1
 have G0: ∀ {i j},R i qn->R j qn->R i j->R (aY M pp i) (aY M pp j):=
  fun hi hj ij=>sq1.2.2 _ _ _ _ hi hj ij (aV M vM hi).2 (aV M vM hj).2
 have G1: ∀ {i j},R i qz->R j qz->R i j->R (aY M pz i) (aY M pz j):=
  fun hi hj ij=>sq2.2.2 _ _ _ _ hi hj ij (aV M vN hi).2 (aV M vN hj).2
 have G2: ∀n,R n (a4 M) → ∀i,R i n->R i qn->R i qz →
  ∀u,au R pp i u->au R pz i u:=eN M (P:=fun n=> ∀i,R i n->R i qn->R i qz →
   ∀u,au R pp i u->au R pz i u)
   (ci M (a6 0) (bz (b8 M (a6 0) (bH qn)) (bz (b8 M (a6 0) (bH qz)) (b7
     (bz (bw M (bH pp) (a6 1) (a6 0)) (bw M (bH pz) (a6 1) (a6 0)))))))
   (fun _ h=>aD (bE M _ h))
   (fun k hk ih i hi i1 i2 u mu=>by
    rcases(a5 M ⟨_,hk⟩).mp hi with ik|rfl
    · exact ih i ik i1 i2 u mu
    · rcases(aW M vM i1).mp mu with rfl
      have eq:aY M pp i=aY M pz i:=by
       rcases b6 M (h1.2.2.2.1 i i1).1 (h2.2.2.2.1 i i2).1 with l|e|g
       · obtain⟨j,j2,ej⟩:= (El _).mp ⟨i,i1,rfl⟩
         rcases b6 M (bA M (cH M _ _ h2.1 j2)) (bA M hk) with ji|rfl|ij
         · have j1:= (bA M h1.1).2.1 i j i1 ji
           have eqj:= ((aW M vN j2).mp (ih j ji j1 j2 _ (aV M vM j1).2)).symm
           exact aD (ch M _ (ej ▸ eqj ▸ G0 j1 i1 ji))
         · exact aD (ch M _ (ej ▸ l))
         · exact aD (fY M l (ej ▸ G1 i2 j2 ij))
       · exact e
       · obtain⟨j,j1,ej⟩:= (El _).mpr ⟨i,i2,rfl⟩
         rcases b6 M (bA M (cH M _ _ h1.1 j1)) (bA M hk) with ji|rfl|ij
         · have j2:= (bA M h2.1).2.1 i j i2 ji
           have eqj:= ((aW M vN j2).mp (ih j ji j1 j2 _ (aV M vM j1).2)).symm
           exact aD (ch M _ (ej ▸ eqj.symm ▸ G1 j2 i2 ji))
         · exact aD (ch M _ (ej ▸ g))
         · exact aD (fY M g (ej ▸ G0 i1 j1 ij))
      rw [eq];exact(aV M vN i2).2)
 have C6: ∀n,R n (a4 M) → ∀i,R i n->R i qn->R i qz →
  aY M pp i=aY M pz i:=fun n hn i hi i1 i2=>(aW M vN i2).mp (G2 n hn i hi i1 i2 _ (aV M vM i1).2)
 have em:qn=qz:=by
  rcases b6 M (bA M h1.1) (bA M h2.1) with l|e|g
  · obtain⟨i,i1,ei⟩:= (El _).mpr ⟨qn,l,rfl⟩;have i2:= (bA M h2.1).2.1 qn i l i1
    rw [C6 qn h1.1 i i1 i1 i2]at ei;exact aD (ch M _ (ei ▸ G1 i2 l i1))
  · exact e
  · obtain⟨j,j2,ej⟩:= (El _).mp ⟨qz,g,rfl⟩;have j1:= (bA M h1.1).2.1 qz j g j2
    rw [← C6 qz h2.1 j j2 j1 j2]at ej;exact aD (ch M _ (ej ▸ G0 j1 g j2))
 subst em;refine⟨rfl,fun i hi=>?_⟩
 have ea:=C6 qn h1.1 i hi hi hi;obtain⟨j,hj,ep⟩:= (GZ _).mp ⟨i,hi,rfl⟩
 obtain⟨xE,L9⟩:=fZ M ⟨_,a1 i hi⟩ ⟨_,x1 i hi⟩ ⟨_,a2 j hj⟩ ⟨_,x2 j hj⟩ ep
 obtain rfl:i=j:=hU M sq2 (bA M h1.1) hi hj (ea.symm.trans xE);exact⟨ea,L9⟩
private theorem nl(M:bi U R)(Cq: ∀κ, ¬dr M κ){m α x β y pn pR qE qc:U}
 (h1:fh M m α x) (h2:fh M (bf M m) β y) (hi1:IsStructIsoVia R (jL M) pn (dw M m α x) qE)
 (hi2:IsStructIsoVia R (jL M) pR (dw M (bf M m) β y) qc) (hsub:IsSubstructure R (jL M) pn pR):
 ∀i,R i m->aY M y i=aY M x i:=by
 let l1:=dU M m α;let l2:=dU M (bf M m) β;obtain⟨hl1,hw1,a1,x1,sq1⟩:=fO M h1
 obtain⟨hl2,_,a2,x2,sq2⟩:=fO M h2;let V1:=cG M l1;let V2:=cG M l2
 have C7:=cs M hl1.1;have En:=cs M hl2.1
 obtain⟨_,r1,f1,e1,⟨_,_,fr1⟩,vr1,⟨_,_,ff1⟩,u0,u1,u2⟩:=e5 M h1
 obtain⟨_,r2,f2,e2,⟨_,_,fr2⟩,vr2,⟨_,_,ff2⟩,w0,w1,w2⟩:=e5 M h2
 obtain⟨Ma,Mb,Mc,Me,A,rA,fA,_,_,G3,_,G4,_,G5,sA,_,eA,_,frA,_,_,ffA,w7⟩:=dB M hi1.1
 obtain⟨Mf,Mg,Mh,Mi,B,rB,fB,_,_,G6,_,G7,_,G8,sB,_,eB,_,frB,_,_,ffB,_⟩:=dB M hi2.1
 have qB:=a8 M (b3 M).1.1 (bW M).1.1;obtain⟨ea,eb⟩:=bo M G3 qB;subst Ma;subst Mb
 obtain⟨ea,eb⟩:=bo M G6 qB;subst Mf;subst Mg
 have Mj:Mc=be M 5:= (bq M G4).symm.trans (bq M (b3 M).1);rw [Mj]at frA
 have Ml:Me=be M 9:= (bq M G5).symm.trans (bq M (bW M).1);rw [Ml]at ffA w7
 have Mm:Mh=be M 5:= (bq M G7).symm.trans (bq M (b3 M).1);rw [Mm]at frB
 have Mn:Mi=be M 9:= (bq M G8).symm.trans (bq M (bW M).1);rw [Mn]at ffB
 have Jr:UnpackStruct R pn A rA fA:=eA ▸ (bU M sA frA.1 ffA.1).mpr ⟨rfl,rfl,rfl⟩
 have Js:UnpackStruct R pR B rB fB:=eB ▸ (bU M sB frB.1 ffB.1).mpr ⟨rfl,rfl,rfl⟩
 have Mo:UnpackStruct R (dw M m α x) V1 r1 f1:=e1 ▸ (bU M C7 fr1.1 ff1.1).mpr ⟨rfl,rfl,rfl⟩
 have Mq:UnpackStruct R (dw M (bf M m) β y) V2 r2 f2:=e2 ▸ (bU M En fr2.1 ff2.1).mpr ⟨rfl,rfl,rfl⟩
 obtain⟨b1,Jt,G9⟩:=hi1.2.2 _ _ A rA fA V1 r1 f1 qB Jr Mo
 obtain⟨b2,Ju,Ha⟩:=hi2.2.2 _ _ B rB fB V2 r2 f2 qB Js Mq
 obtain⟨pV,sR,sF⟩:=hsub.2.2 _ _ A rA fA B rB fB qB Jr Js;obtain⟨Bd,bp1i,_,rF⟩:=io M sA C7 b1
 let g:U->U:=fun z=>aY M Bd z;let F:U->U:=fun z=>aY M qc (g z)
 have gA: ∀ {z},R z V1->R (g z) A:=fun hz=> (aV M bp1i.1.1 hz).1
 have fV: ∀ {z},R z V1->R (F z) V2:=fun hz=> (aV M b2.1.1 (pV _ (gA hz))).1
 have yi: ∀ (k:Nat) (hk:1≤k∧k<5) {z:U} (hz:R z V1),
  kG M m α x l1 k (gH M z)↔kG M (bf M m) β y l2 k (gH M (F z)):=fun k ⟨h1k,hk⟩ {z} hz=>by
   have rk:R (be M k) (be M 5):=cJ M hk;have ek:o9 k=1:=by match k with|1|2|3|4=>rfl|0|d+5=>omega
   have mr:au R (ka M) (be M k) (be M 1):=ek ▸ (b3 M).2 k hk ▸ (aV M (b3 M).1 rk).2
   have c1:IsFuncComp R qE (be M 1) (gH M (g z)) (gH M z):=(lH M b1.1.1 (gA hz) hz).mpr (rF z hz)
   have c2:IsFuncComp R qc (be M 1) (gH M (g z)) (gH M (F z)):=
    (lH M b2.1.1 (pV _ (gA hz)) (fV hz)).mpr rfl
   exact(vr1 k hk _).symm.trans (((Jt _ _ _ _ _ _ mr (aV M frA rk).2 (aV M fr1 rk).2
    ((dE M).mpr ⟨_,gA hz,rfl⟩) ((dE M).mpr ⟨z,hz,rfl⟩) c1).symm.trans
    ((sR _ _ _ _ _ mr (aV M frA rk).2 (aV M frB rk).2 ((dE M).mpr ⟨_,gA hz,rfl⟩)).trans
    (Ju _ _ _ _ _ _ mr (aV M frB rk).2 (aV M fr2 rk).2
     ((dE M).mpr ⟨_,pV _ (gA hz),rfl⟩) ((dE M).mpr ⟨_,fV hz,rfl⟩) c2))).trans
    (vr2 k hk _))
 have AG: ∀ {u v},R u V1->R v V1->(R u v↔R (F u) (F v)):=fun{u v} hu hv=>by
  have r0:R (be M 0) (be M 5):=cJ M
  have mr:au R (ka M) (be M 0) (be M 2):=(b3 M).2 0 (by omega) ▸ (aV M (b3 M).1 r0).2
  have eq:= (vr1 0 (by omega) (jq M u v)).symm.trans (((Jt _ _ _ _ _ _ mr
   (aV M frA r0).2 (aV M fr1 r0).2
   ((eT M).mpr ⟨_,_,gA hu,gA hv,rfl⟩) ((eT M).mpr ⟨u,v,hu,hv,rfl⟩)
   ((l9 M b1.1.1 (gA hu) (gA hv) hu hv).mpr ⟨rF u hu,rF v hv⟩)).symm.trans
   ((sR _ _ _ _ _ mr (aV M frA r0).2 (aV M frB r0).2 ((eT M).mpr ⟨_,_,gA hu,gA hv,rfl⟩)).trans
   (Ju _ _ _ _ _ _ mr (aV M frB r0).2 (aV M fr2 r0).2
    ((eT M).mpr ⟨_,_,pV _ (gA hu),pV _ (gA hv),rfl⟩)
    ((eT M).mpr ⟨_,_,fV hu,fV hv,rfl⟩)
    ((l9 M b2.1.1 (pV _ (gA hu)) (pV _ (gA hv)) (fV hu) (fV hv)).mpr
     ⟨rfl,rfl⟩)))).trans (vr2 0 (by omega) _))
  exact⟨fun uv=>by
   obtain⟨a,b,ha,hb,ab,et⟩:=eq.mp ⟨u,v,hu,hv,uv,rfl⟩
   obtain⟨rfl,rfl⟩:=lA M ⟨_,fV hu⟩ ⟨_,fV hv⟩ ⟨_,ha⟩ ⟨_,hb⟩ et;exact ab,fun uv=>by
    obtain⟨a,b,ha,hb,ab,et⟩:=eq.mpr ⟨_,_,fV hu,fV hv,uv,rfl⟩
    obtain⟨rfl,rfl⟩:=lA M ⟨_,hu⟩ ⟨_,hv⟩ ⟨_,ha⟩ ⟨_,hb⟩ et;exact ab⟩
 have Hb: ∀ (k:Nat) (hk:k<2),F (fX M l1 k (bg M))=fX M l2 k (bg M):=fun k hk=>by
  have fk:R (be M k) (be M 9):=cJ M;have ek:oO k=0:=by match k with|0|1=>rfl|d+2=>omega
  have mf:au R (jS M) (be M k) (be M 0):=ek ▸ (bW M).2 k (by omega) ▸ (aV M (bW M).1 fk).2
  have hFA:ay R (aY M fA (be M k)) (bV M (be M 0) A) A:=ek ▸ (bW M).2 k (by omega) ▸ w7 _ fk
  have ym:=aV M hFA ((bl M (bb M 0) sA).mpr ((e7 M).mpr rfl))
  have m1:=G9 _ _ _ _ _ _ _ _ mf (aV M ffA fk).2 (aV M ff1 fk).2
   ((e7 M).mpr rfl) ((e7 M).mpr rfl) (n4 M) ym.2 (aV M b1.1.1 ym.1).2
  have xE:aY M qE _ =fX M l1 k (bg M):=((aW M (u0 k hk).1 ((bl M (bb M 0) C7).mpr
    ((e7 M).mpr rfl))).mp m1).trans (u0 k hk).2
  have eg:g (fX M l1 k (bg M))=aY M (aY M fA (be M k)) (bg M):=by
   have cV:R (fX M l1 k (bg M)) V1:=xE ▸ (aV M b1.1.1 ym.1).1
   exact b1.1.2 _ _ _ (gA cV) ym.1 (rF _ cV ▸ (aV M b1.1.1 (gA cV)).2) (xE ▸ (aV M b1.1.1 ym.1).2)
  have m2:=Ha _ _ _ _ _ _ _ _ mf (aV M ffB fk).2 (aV M ff2 fk).2
   ((e7 M).mpr rfl) ((e7 M).mpr rfl) (n4 M)
   (sF _ _ _ _ _ _ mf (aV M ffA fk).2 (aV M ffB fk).2
    ((e7 M).mpr rfl) ym.2) (aV M b2.1.1 (pV _ ym.1)).2
  dsimp [F];rw [eg]
  exact((aW M (w0 k hk).1 ((bl M (bb M 0) En).mpr ((e7 M).mpr rfl))).mp m2).trans (w0 k hk).2
 have yU: ∀ (k:Nat) (hk:2≤k∧k<8) {a:U} (ha:R a V1),
  F (fX M l1 k a)=fX M l2 k (F a):=fun k ⟨Eo,hk⟩ {a} ha=>by
  have fk:R (be M k) (be M 9):=cJ M;have ek:oO k=1:=by match k with|2|3|4|5|6|7=>rfl|0|1|d+8=>omega
  have mf:au R (jS M) (be M k) (be M 1):=ek ▸ (bW M).2 k (by omega) ▸ (aV M (bW M).1 fk).2
  have hFA:ay R (aY M fA (be M k)) (bV M (be M 1) A) A:=ek ▸ (bW M).2 k (by omega) ▸ w7 _ fk
  have tA:ay R (gH M (g a)) (be M 1) A:= (dE M).mpr ⟨_,gA ha,rfl⟩
  have ym:=aV M hFA ((bl M (bb M 1) sA).mpr tA)
  have m1:=G9 _ _ _ _ _ _ _ _ mf (aV M ffA fk).2 (aV M ff1 fk).2
   tA ((dE M).mpr ⟨a,ha,rfl⟩) ((lH M b1.1.1 (gA ha) ha).mpr (rF a ha))
   ym.2 (aV M b1.1.1 ym.1).2
  have xE:aY M qE _ =fX M l1 k a:=((aW M (u1 k Eo hk).1 ((bl M (bb M 1) C7).mpr
    ((dE M).mpr ⟨a,ha,rfl⟩))).mp m1).trans ((u1 k Eo hk).2 a ha)
  have cV:R (fX M l1 k a) V1:=xE ▸ (aV M b1.1.1 ym.1).1
  have eg:g (fX M l1 k a)=_:=b1.1.2 _ _ _ (gA cV) ym.1 (rF _ cV ▸ (aV M b1.1.1 (gA cV)).2)
    (xE ▸ (aV M b1.1.1 ym.1).2)
  have m2:=Ha _ _ _ _ _ _ _ _ mf (aV M ffB fk).2 (aV M ff2 fk).2
   ((dE M).mpr ⟨_,pV _ (gA ha),rfl⟩) ((dE M).mpr ⟨_,fV ha,rfl⟩)
   ((lH M b2.1.1 (pV _ (gA ha)) (fV ha)).mpr rfl)
   (sF _ _ _ _ _ _ mf (aV M ffA fk).2 (aV M ffB fk).2 tA ym.2)
   (aV M b2.1.1 (pV _ ym.1)).2
  dsimp [F];rw [eg]
  exact((aW M (w1 k Eo hk).1 ((bl M (bb M 1) En).mpr
   ((dE M).mpr ⟨_,fV ha,rfl⟩))).mp m2).trans ((w1 k Eo hk).2 _ (fV ha))
 have Mr: ∀ {q z},R q V1->R z V1->F (jN M q z)=jN M (F q) (F z):=fun{q z} hq hz=>by
   have f8:R (be M 8) (be M 9):=cJ M
   have mf:au R (jS M) (be M 8) (be M 2):=(bW M).2 8 (by omega) ▸ (aV M (bW M).1 f8).2
   have hFA:ay R (aY M fA (be M 8)) (bV M (be M 2) A) A:=(bW M).2 8 (by omega) ▸ w7 _ f8
   have tA:ay R (jq M (g q) (g z)) (be M 2) A:=(eT M).mpr ⟨_,_,gA hq,gA hz,rfl⟩
   have ym:=aV M hFA ((bl M (bb M 2) sA).mpr tA)
   have m1:=G9 _ _ _ _ _ _ _ _ mf (aV M ffA f8).2 (aV M ff1 f8).2
    tA ((eT M).mpr ⟨q,z,hq,hz,rfl⟩)
    ((l9 M b1.1.1 (gA hq) (gA hz) hq hz).mpr ⟨rF q hq,rF z hz⟩)
    ym.2 (aV M b1.1.1 ym.1).2
   have xE:aY M qE _ =jN M q z:=((aW M u2.1 ((bl M (bb M 2) C7).mpr
     ((eT M).mpr ⟨q,z,hq,hz,rfl⟩))).mp m1).trans (u2.2 q z hq hz)
   have cV:R (jN M q z) V1:=xE ▸ (aV M b1.1.1 ym.1).1
   have eg:g (jN M q z)=_:=b1.1.2 _ _ _ (gA cV) ym.1 (rF _ cV ▸ (aV M b1.1.1 (gA cV)).2)
     (xE ▸ (aV M b1.1.1 ym.1).2)
   have m2:=Ha _ _ _ _ _ _ _ _ mf (aV M ffB f8).2 (aV M ff2 f8).2
    ((eT M).mpr ⟨_,_,pV _ (gA hq),pV _ (gA hz),rfl⟩)
    ((eT M).mpr ⟨_,_,fV hq,fV hz,rfl⟩)
    ((l9 M b2.1.1 (pV _ (gA hq)) (pV _ (gA hz)) (fV hq) (fV hz)).mpr ⟨rfl,rfl⟩)
    (sF _ _ _ _ _ _ mf (aV M ffA f8).2 (aV M ffB f8).2 tA ym.2)
    (aV M b2.1.1 (pV _ ym.1)).2
   dsimp [F];rw [eg]
   exact((aW M w2.1 ((bl M (bb M 2) En).mpr
    ((eT M).mpr ⟨_,_,fV hq,fV hz,rfl⟩))).mp m2).trans (w2.2 _ _ (fV hq) (fV hz))
 have Jv: ∀ {γ},R γ l1->R (F γ) l2:=fun{γ} pJ=>by
  obtain⟨δ,py,et⟩:= (yi 4 ⟨by omega,by omega⟩ (da M hl1.1 pJ)).mp ⟨γ,pJ,rfl⟩
  rwa [iY M ⟨_,fV (da M hl1.1 pJ)⟩ ⟨_,py⟩ et]
 have Ms: ∀ {q},R q V1->df R q->df R (F q):=fun{q} hq pf=>by
  obtain⟨q',DM,Hc,et⟩:= (yi 3 ⟨by omega,by omega⟩ hq).mp ⟨q,hq,pf,rfl⟩
  rwa [iY M ⟨_,fV hq⟩ ⟨_,DM⟩ et]
 have dF: ∀ {z},R z V1 →
  ∀ {w},((∃u,R u A∧au R Bd z u∧au R qc u w)↔w=F z):=fun{z} hz {w}=>⟨fun⟨u,_,mu,mw⟩=>by
   rcases(aW M bp1i.1.1 hz).mp mu with rfl
   exact(aW M b2.1.1 (pV _ (gA hz))).mp mw,fun e=>e ▸ ⟨_,gA hz,(aV M bp1i.1.1 hz).2,
    (aV M b2.1.1 (pV _ (gA hz))).2⟩⟩
 have C8: ∀ {θ},(R θ l1∨θ=l1)->(∀γ,R γ θ->F γ=γ) →
  ∀z,R z (cG M θ)->F z=z:=fun{θ} hθ pJ z hz=>aB fun p3=>by
   have oθ:aE R θ:=hθ.elim (bk hl1.1) (· ▸ hl1.1)
   obtain⟨vg,hvg⟩:=fT M hl1.1;obtain⟨_,_,C4⟩:=hvg.2.1
   rcases iP M oθ.1 (P:=fun δ=> ∃W,au R vg δ W∧ ∃u,R u V1∧ (∀c,R c u->R c W)∧
     ∃v,(∃a,R a A∧au R Bd u a∧au R qc a v)∧v≠u)
    (ky (bC (bw M (bH vg) (a6 1) (a6 0)) (cX M (bH V1) (bC (ci M (a6 0) (b8 M (a6 0) (a6 2)))
      (ky (bC (cX M (bH A) (bC (bw M (bH Bd) (a6 2) (a6 0))
       (bw M (bH qc) (a6 0) (a6 1)))) (eG (dX M (a6 0) (a6 1)))))))))
    with⟨D,_,hD⟩
   have mD: ∀ {δ},R δ D↔ (R δ θ∧ ∃u,R u (dk M (cG M δ))∧F u≠u):=fun{δ}=>(hD δ).trans (aG fun C9=>by
     have dl:R δ l1:=gf M hl1.1 C9 hθ
     have Da: ∀ {u},R u (dk M (cG M δ))->R u V1:=fun hu=>
      fQ M hl1.1 (aR (hl1.2.2 δ dl)) _ ((gV M (bk hl1.1 dl)).symm ▸ hu)
     exact⟨fun⟨W,mW,u,uV,su,v,mv,ne⟩=>by
      rw [(aW M C4 dl).mp mW,dW M hvg dl]at su
      have up:= (cc M (cs M (bk hl1.1 dl))).mpr ⟨⟨V1,uV⟩,su⟩
      exact⟨u,up,(dF uV).mp mv ▸ ne⟩,fun⟨u,up,ne⟩=> ⟨_,(aV M C4 dl).2,u,Da up,
       fun c cu=> (dW M hvg dl).symm ▸ ((cc M (cs M (bk hl1.1 dl))).mp up).2 c cu,
       F u,(dF (Da up)).mpr rfl,ne⟩⟩)
   obtain⟨sz,Mt,d0,Hd⟩:= (g0 M oθ).mp hz
   rcases nH M ⟨Mt,mD.mpr ⟨d0,z,(cc M (cs M (bk oθ d0))).mpr ⟨sz,Hd⟩,p3⟩⟩with⟨δ,py,vY⟩
   obtain⟨C9,u,up,Mu⟩:=mD.mp py;have dl:R δ l1:=gf M hl1.1 C9 hθ;have Db:=bk hl1.1 dl
   have wU: ∀c,R c (cG M δ)->F c=c:=fun c hc=>aB fun cn=>by
     obtain⟨sc,ξ,hξ,Fx⟩:= (g0 M Db).mp hc
     exact vY ξ hξ (mD.mpr ⟨oθ.2.1 δ ξ C9 hξ,c,(cc M (cs M (bk Db hξ))).mpr ⟨sc,Fx⟩,cn⟩)
   have Jw:R (cG M δ) V1:=lM M hl1.1 dl
   have Mv:F (cG M δ)=cG M δ:=by
    have h7:=yU 7 ⟨by omega,by omega⟩ (da M hl1.1 dl)
    dsimp [fX]at h7;rw [bG dl,bG (Jv dl),pJ δ C9]at h7;exact h7
   have Hf:F (dk M (cG M δ))=dk M (cG M δ):=
    (yU 3 ⟨by omega,by omega⟩ Jw).trans (congrArg (dk M) Mv)
   have uV:R u V1:=fQ M hl1.1 (aR (hl1.2.2 δ dl)) u ((gV M Db).symm ▸ up)
   have Mw:R (F u) (dk M (cG M δ)):=Hf ▸ (AG uV (jG M hl1 Jw)).mp up
   refine Mu (jK M fun c=> ⟨fun cf=>?_,fun cu=>?_⟩)
   · have cd:= ((cc M (cs M Db)).mp Mw).2 c cf;have cV:=fQ M hl1.1 (aR dl) c cd
     exact(AG cV uV).mpr ((wU c cd).symm ▸ cf)
   · have cd:= ((cc M (cs M Db)).mp up).2 c cu;have cV:=fQ M hl1.1 (aR dl) c cd
     exact wU c cd ▸ (AG cV uV).mp cu
 have uT: ∀γ,R γ l1->F γ=γ:=fun γ pJ=>aB fun p3=>by
   rcases iP M hl1.1.1 (P:=fun δ=> ∃v,(∃a,R a A∧au R Bd δ a∧au R qc a v)∧v≠δ)
    (ky (bC (cX M (bH A) (bC (bw M (bH Bd) (a6 2) (a6 0))
     (bw M (bH qc) (a6 0) (a6 1)))) (eG (dX M (a6 0) (a6 1)))))
    with⟨D,_,hD⟩
   have mD: ∀ {δ},R δ D↔ (R δ l1∧F δ≠δ):=fun{δ}=>(hD δ).trans (aG fun dl=>
     ⟨fun⟨v,mv,ne⟩=> (dF (da M hl1.1 dl)).mp mv ▸ ne,
      fun ne=> ⟨F δ,(dF (da M hl1.1 dl)).mpr rfl,ne⟩⟩)
   obtain⟨κ,hκ,vY⟩:=nH M ⟨γ,mD.mpr ⟨pJ,p3⟩⟩;obtain⟨AH,uU⟩:=mD.mp hκ
   have ih: ∀δ,R δ κ->F δ=δ:=fun δ yV=>aB fun n=>vY δ yV (mD.mpr ⟨hl1.1.2.1 κ δ AH yV,n⟩)
   have yj: ∀z,R z (cG M κ)->F z=z:=C8 (aR AH) ih
   have hlκ:dn M κ:=gM M (bk hl1.1 AH)
    (fun e=>uU (e ▸ Hb 0 (by omega)))
    (fun δ yV e=>uU (e ▸ (yU 2 ⟨by omega,by omega⟩
     (da M hl1.1 (hl1.1.2.1 κ δ AH yV))).trans (congrArg (bf M) (ih δ yV))))
   have Hg:R (a4 M) κ:=by
    rcases b6 M (d1 M) hlκ.1 with l|e|g
    · exact l
    · exact aD (uU (e ▸ Hb 1 (by omega)))
    · rcases jB M g with e| ⟨d,hd,e⟩
      · exact aD (uU (e ▸ Hb 0 (by omega)))
      · have yV:R d κ:=e ▸ (a5 M ⟨_,hd⟩).mpr (aU rfl)
        exact aD (uU (e ▸ (yU 2 ⟨by omega,by omega⟩
         (da M hl1.1 (hl1.1.2.1 κ d AH yV))).trans (congrArg (bf M) (ih d yV))))
   have yW: ∀ {Dc q},R Dc (cG M κ)->ay R q Dc κ->F q=q∧R q V1:=fun{Dc q} AI hq=>by
     have Hh: ∀p,R p q->R p (cG M κ):=fun p mp=>by
      obtain⟨u,v,hu,hv,hp⟩:=hq.2.1 p mp
      exact bB M hp ▸ eh M hlκ (cz M hlκ.1 _ _ AI hu) (da M hlκ.1 hv)
     have qV:R q V1:=fQ M hl1.1 (aR (hl1.2.2 κ AH)) q
      ((gV M hlκ.1).symm ▸ (cc M (cs M hlκ.1)).mpr ⟨hq.1,Hh⟩)
     have pf:=bP M hq;have Hc:=Ms qV pf
     have ed:fU M (F q)=Dc:=(yU 5 ⟨by omega,by omega⟩ qV).symm.trans
       (by dsimp [fX];rw [bq M hq];exact yj Dc AI)
     refine⟨dV M Hc pf (ed.trans (bq M hq).symm) fun u hu=>?_,qV⟩
     rw [ed]at hu;have Hi:=cz M hlκ.1 _ _ AI hu;have uV:=fQ M hl1.1 (aR AH) u Hi
     have h8:=Mr qV uV;dsimp [jN]at h8;have c1:df R q∧R u (fU M q):= ⟨pf,(bq M hq).symm ▸ hu⟩
     have c2:df R (F q)∧R (F u) (fU M (F q)):=⟨Hc,by rw [yj u Hi,ed];exact hu⟩
     rw [bG c1,bG c2,yj u Hi,yj _ (da M hlκ.1 (aV M hq hu).1)]at h8;exact h8.symm
   rcases kL M hlκ Hg (Cq κ) with
    ⟨μ,q,hμ,hq,Mx⟩| ⟨μ,q,hμ,hq,My⟩
   · obtain⟨eq,qV⟩:=yW (da M hlκ.1 hμ) hq
     have er:F (g5 M q)=g5 M q:=(yU 6 ⟨by omega,by omega⟩ qV).trans (congrArg (g5 M) eq)
     exact uU (Mx ▸ (yU 4 ⟨by omega,by omega⟩ (lp M hl1 qV)).trans (congrArg (f9 M) er))
   · obtain⟨eq,qV⟩:=yW (jG M hlκ (da M hlκ.1 hμ)) hq
     exact uU (My ▸ (yU 6 ⟨by omega,by omega⟩ qV).trans (congrArg (g5 M) eq))
 have AJ: ∀z,R z V1->F z=z:=C8 (aU rfl) uT
 have wR: ∀γ,R γ l1 →
  ((∃j,R j (bf M m)∧aY M β j=γ)↔ (∃i,R i m∧aY M α i=γ)):=fun γ pJ=>by
   have p1:=yi 1 ⟨by omega,by omega⟩ (da M hl1.1 pJ);have g2:R γ l2:=uT γ pJ ▸ Jv pJ
   rw [uT γ pJ]at p1
   have niff: (¬ ∃i,R i m∧aY M α i=γ)↔(¬ ∃j,R j (bf M m)∧aY M β j=γ):=⟨fun n=>by
     obtain⟨δ,py,n',et⟩:=p1.mp ⟨γ,pJ,n,rfl⟩
     rwa [← iY M ⟨_,g2⟩ ⟨_,py⟩ et]at n',fun n'=>by
      obtain⟨δ,py,n,et⟩:=p1.mpr ⟨γ,g2,n',rfl⟩;rwa [← iY M ⟨_,pJ⟩ ⟨_,py⟩ et]at n⟩
   exact⟨fun h=>aB fun n=>niff.mp n h,fun h=>aB fun n'=>niff.mpr n' h⟩
 obtain⟨ba,Mz⟩:=lK M h1.1 hl1.1 sq1 sq2 a1 wR;intro i hi
 have Hj:=eh M hl1 (da M hl1.1 (a1 i hi)) (x1 i hi)
 have q1:= (yi 2 ⟨by omega,by omega⟩ Hj).mp ⟨i,hi,rfl⟩;rw [AJ _ Hj]at q1;obtain⟨j,hj,et⟩:=q1
 obtain⟨ea,ex⟩:=fZ M ⟨_,a1 i hi⟩ ⟨_,x1 i hi⟩ ⟨_,a2 j hj⟩ ⟨_,x2 j hj⟩
  (iY M ⟨_,Hj⟩ ⟨_,eh M hl2 (da M hl2.1 (a2 j hj)) (x2 j hj)⟩ et)
 rcases(a5 M ⟨_,h1.1⟩).mp hj with jm|rfl
 · obtain rfl:j=i:=hU M sq1 (bA M h1.1) jm hi ((ba j jm).symm.trans ea.symm);exact ex.symm
 · exact aD (Mz (ea ▸ a1 i hi))
private theorem lJ(M:bi U R)(a t:Nat):cR R (fun N=>N t=gH M (N a)):=
 cN (bT (bD (nB M 0 (a+1) 0) (o5 0 (t+1)))) fun N hs=>by
  have sp:=bt M (bb M 0) (hs a)
  exact⟨fun⟨_,_,ep,h⟩=>jK M fun z=> (by dsimp [ca]at ep h;rw [ep]at h;exact(h z).trans (dq M
    sp).symm),fun e=> ⟨_,sp,rfl,by dsimp [ca];rw [e];exact fun _=>dq M sp⟩⟩
private theorem oE(M:bi U R)(a b t:Nat):cR R (fun N=>N t=jq M (N a) (N b)):=
 cN (bT (bT (bD (nB M 0 (a+2) 1) (bD (nB M 1 (b+2) 0) (nA 1 0 (t+2)))))) fun N hs=>by
  have q0:=bt M (bb M 0) (hs a);have q1:=bt M (bb M 1) (hs b)
  exact⟨fun⟨_,_,_,_,e0,e1,h⟩=>jK M fun z=> (by
   dsimp [ca]at e0 e1 h;rw [e0,e1]at h;exact(h z).trans (bX M q0 q1).symm),
   fun e=> ⟨_,q0,_,q1,rfl,rfl,by dsimp [ca];rw [e];exact fun _=>bX M q0 q1⟩⟩
private theorem pd(a b:Nat):cR R (fun N=>R (N a) (N b)∨N a=N b):=m8 (dT a b) (lj a b)
private theorem la(g:Nat):cR R (fun N=>df R (N g)):=cN (bD (ee g (bT (bT (gn 1 0 2))))
  (cZ (cZ (cZ (d6 (cF (g+3) 2 1) (d6 (cF (g+3) 2 0) (lj 1 0))))))) fun _ hs=>
  ⟨fun⟨h1,h2⟩=> ⟨hs g,fun p mp=>let⟨u,_,v,_,hp⟩:=h1 p mp;⟨u,v,hp⟩,fun u y1 y2 m1 m2=>
    have⟨_,p1,_⟩:=m1;have⟨_,p2,_⟩:=m2
    h2 u (b5 p1).1 y1 (b5 p1).2 y2 (b5 p2).2 m1 m2⟩,fun⟨_,h1,h2⟩=> ⟨fun p mp=>let⟨u,v,hp⟩:=h1 p mp
    ⟨u,(b5 hp).1,v,(b5 hp).2,hp⟩,fun u _ y1 _ y2 _ m1 m2=>h2 u y1 y2 m1 m2⟩⟩
private theorem ot(M:bi U R)(m a x:Nat):cR R (fun N=>fh M (N m) (N a) (N x)):=
 cN (bT (bT (bD (ly M 1) (bD (iX M 1 0) (bD (dT (m+2) 1) (bD (bT (gG (a+3) (m+3) 0)) (bD
   (bT (gG (x+3) (m+3) 0)) (bD (ee (m+2) (bT (bT (bD (cF (a+5) 2 1) (bD
     (cF (x+5) 2 0) (bD (mR 1) (bD (pd 3 1) (k9 M 0 1)))))))) (ee (m+2) (ee (m+3) (d6 (dT 1 0)
     (bT (bT (bT (bD (cF (a+7) 4 2) (bD (cF (a+7) 3 1)
      (bD (iX M 2 0) (pd 0 1)))))))))))))))))) fun _ _=>by
  refine⟨fun⟨_,_,_,_,ew,⟨_,eaw⟩,hm,r1,r2,h1,h2⟩=>?_,fun⟨hm,r1,r2,h1,h2⟩=>?_⟩
  · dsimp [ca]at ew eaw hm r1 r2 h1 h2;rw [ew]at eaw hm;rw [eaw]at h1
    obtain⟨g1,Hk,fa⟩:=r1;obtain⟨g2,Hl,fx⟩:=r2
    exact⟨hm,⟨g1,Hk,fa⟩,⟨g2,Hl,fx⟩,fun i hi=>by
      obtain⟨_,_,_,_,mu,mv,ou,lu,vu⟩:=h1 i hi
      rw [(aW M fa hi).mp mu]at ou lu vu;rw [(aW M fx hi).mp mv]at vu;exact⟨ou,lu,vu.2⟩,
     fun i j hi hj ij=>by
      obtain⟨_,_,_,_,_,_,mu,mv,⟨_,ez⟩,lz⟩:=h2 i hi j hj ij
      rw [(aW M fa hi).mp mu]at ez;rw [(aW M fa hj).mp mv,ez]at lz;exact lz⟩
  · obtain⟨g1,Hk,fa⟩:=r1;obtain⟨g2,Hl,fx⟩:=r2
    exact⟨_,bK M,_,(cq M (d1 M)).1.1,rfl,⟨d1 M,rfl⟩,hm,⟨g1,Hk,fa⟩,⟨g2,Hl,fx⟩,fun i hi=>
      have⟨oi,li,vi⟩:=h1 i hi
      ⟨_,oi.1,_,⟨_,vi⟩,(aV M fa hi).2,(aV M fx hi).2,oi,li,oi,vi⟩,fun i hi j hj ij=>
      have oi:= (h1 i hi).1;have oj:= (h1 j hj).1
      ⟨_,oi.1,_,oj.1,_,(cq M oi).1.1,(aV M fa hi).2,(aV M fa hj).2,⟨oi,rfl⟩,h2 i j hi hj ij⟩⟩
private theorem gS(M:bi U R)(k f s:Nat):cR R (fun N=>au R (N f) (be M k) (N s)):=
 cN (bT (bD (k7 M k 0) (cF (f+1) 0 (s+1)))) fun _ _=>⟨fun⟨_,_,e,m⟩=>by dsimp [ca]at e m;rwa [← e],
   fun m=> ⟨_,bb M k,rfl,m⟩⟩
private theorem kp(M:bi U R)(k f:Nat):cR R (fun N=> ∃r,aq R r∧ay R (N f) (be M k) r):=
 cN (bT (bT (bD (k7 M k 1) (gG (f+2) 1 0)))) fun _ _=>
  ⟨fun⟨_,_,r,sr,ek,hf⟩=> ⟨r,sr,by dsimp [ca]at ek hf;rwa [ek]at hf⟩,
   fun⟨r,sr,hf⟩=> ⟨_,bb M k,r,sr,rfl,hf⟩⟩
private theorem ov(M:bi U R)(k d f:Nat):cR R (fun N=>N f=bV M (be M k) (N d)):=
 cN (bT (bD (k7 M k 0) (cZ (iH (dT 0 (f+2)) (gG 0 1 (d+2)))))) fun N hs=>⟨fun⟨_,_,ek,H⟩=>by
   dsimp [ca]at ek H;rw [ek]at H
   exact jK M fun t=>⟨fun mt=> (bl M (bb M k) (hs d)).mpr ((H t ⟨_,mt⟩).mp mt),
     fun mt=> (H t ((bl M (bb M k) (hs d)).mp mt).1).mpr ((bl M (bb M k) (hs d)).mp mt)⟩,
   fun e=> ⟨_,bb M k,rfl,fun t _=>by
    dsimp [ca];rw [e];exact bl M (bb M k) (hs d)⟩⟩
private theorem od(M:bi U R)(k l a y:Nat)(h1:2≤k)(h2:k<7):cR R (fun N=>N y=fX M (N l) k (N a)):=by
 match k with
 | 2=>exact cN (ju a y) fun _ hs=>bN M (hs a)
 | 3=>
  exact cN (cZ (iH (dT 0 (y+1)) (ee 0 (dT 0 (a+2)))))
   fun _ hs=> ⟨fun H=>jK M fun z=> ⟨fun m=> (cc M (hs a)).mpr ⟨⟨_,m⟩,(H z ⟨_,m⟩).mp m⟩,fun m=>
   let⟨sz,sb⟩:= (cc M (hs a)).mp m;(H z sz).mpr sb⟩,fun e z sz=>by
    dsimp [ca];rw [e];exact(cc M (hs a)).trans ⟨And.right,fun sb=> ⟨sz,sb⟩⟩⟩
 | 4=>
  exact cN (cZ (iH (dT 0 (y+1)) (hL (a+1) (dT 1 0))))
   fun _ hs=> ⟨fun H=>jK M fun z=> ⟨fun m=> (db M (hs a)).mpr ((H z ⟨_,m⟩).mp m),fun m=>
   let⟨u,ua,zu⟩:= (db M (hs a)).mp m;(H z ⟨u,zu⟩).mpr ⟨u,ua,zu⟩⟩,
   fun e z _=>by dsimp [ca];rw [e];exact db M (hs a)⟩
 | 5=>
  exact cN (cZ (iH (dT 0 (y+1)) (bT (cF (a+2) 1 0))))
   fun _ hs=> ⟨fun H=>jK M fun z=> ⟨fun m=> ((cv M (hs a)).2 z).mpr
   (let⟨v,_,mv⟩:= (H z ⟨_,m⟩).mp m;⟨v,mv⟩),fun m=>let⟨v,p,hp,mp⟩:= ((cv M (hs a)).2 z).mp m
   (H z (b5 hp).1).mpr ⟨v,(b5 hp).2,p,hp,mp⟩⟩,fun e z _=>by
    dsimp [ca];rw [e];exact((cv M (hs a)).2 z).trans ⟨fun⟨v,p,hp,mp⟩=> ⟨v,(b5 hp).2,p,hp,mp⟩,
      fun⟨v,_,mv⟩=> ⟨v,mv⟩⟩⟩
 | 6=>
  exact cN (cZ (iH (dT 0 (y+1)) (bT (cF (a+2) 0 1))))
   fun _ hs=> ⟨fun H=>jK M fun z=> ⟨fun m=> ((dy M (hs a)).2 z).mpr
   (let⟨u,_,mu⟩:= (H z ⟨_,m⟩).mp m;⟨u,mu⟩),fun m=>let⟨u,p,hp,mp⟩:= ((dy M (hs a)).2 z).mp m
   (H z (b5 hp).2).mpr ⟨u,(b5 hp).1,p,hp,mp⟩⟩,fun e z _=>by
    dsimp [ca];rw [e];exact((dy M (hs a)).2 z).trans ⟨fun⟨u,p,hp,mp⟩=> ⟨u,(b5 hp).1,p,hp,mp⟩,
      fun⟨u,_,mu⟩=> ⟨u,mu⟩⟩⟩
 | 0|1|d+7=>omega
private theorem nP(M:bi U R)(a y:Nat):cR R (fun N=>aE R (N a)∧N y=cG M (N a)):=
 cN (bD (mR a) (cZ (iH (dT 0 (y+1)) (k9 M 0 (a+1))))) fun _ _=>aG fun oa=>
   ⟨fun H=>jK M fun z=> ⟨fun m=> ((H z ⟨_,m⟩).mp m).2,fun m=> (H z ⟨_,m⟩).mpr ⟨oa,m⟩⟩,
    fun e z _=>by dsimp [ca];rw [e];exact⟨fun m=> ⟨oa,m⟩,And.right⟩⟩
private theorem kq(M:bi U R)(m a x st:Nat):cR R (fun N=>fh M (N m) (N a) (N x)∧
  N st=dw M (N m) (N a) (N x)):=by
 have Hm: ∀ (m0 a0 l0:Nat),cR R (fun N=>((IsEmpty R (N m0)∧ ∃w,aq R w∧w=a4 M∧aE R w∧N l0=cP M w)∨
   (∃k,aq R k∧IsSucc R k (N m0)∧ ∃u,aq R u∧au R (N a0) k u∧aE R u∧N l0=cP M u))):=fun m0 a0 l0=>
  m8 (bD (jp m0) (bT (bD (ly M 0) (iX M 0 (l0+1))))) (bT (bD (ju 0 (m0+1)) (bT (bD (cF (a0+2) 1 0)
    (iX M 0 (l0+2))))))
 have xe: ∀ {mv av xv lv},fh M mv av xv →
  (((IsEmpty R mv∧ ∃w,aq R w∧w=a4 M∧aE R w∧lv=cP M w)∨
   (∃k,aq R k∧IsSucc R k mv∧ ∃u,aq R u∧au R av k u∧
    aE R u∧lv=cP M u))↔lv=dU M mv av):=fun{mv av xv lv} hs=>by
  obtain⟨_,_,fa⟩:=hs.2.1;refine⟨fun o=>?_,fun el=>?_⟩
  · rcases o with⟨he,_,_,ew,_,el⟩| ⟨k,sk,hk,_,_,mu,_,el⟩
    · rw [el,ew];dsimp [dU];rw [bG ((di M mv).mp he)]
    · have em:= ((bN M sk).mp hk).symm
      have ok:aE R k:=bk (bA M hs.1)
       (em ▸ (a5 M sk).mpr (aU rfl))
      have ne:mv≠bg M:=fun e=>bE M k (e ▸ em ▸ (a5 M sk).mpr (aU rfl))
      rcases(aW M fa (em ▸ (a5 M sk).mpr (aU rfl))).mp mu with rfl
      rw [el];dsimp [dU];rw [bQ ne];rw [← em,iA M ok]
  · subst el;rcases jB M hs.1 with em| ⟨k,hk,em⟩
    · refine aR ⟨em ▸ bE M,_,bK M,rfl,d1 M,?_⟩
      dsimp [dU];rw [bG em]
    · have km:R k mv:=em ▸ (a5 M ⟨_,hk⟩).mpr (aU rfl);have ne:mv≠bg M:=fun e=>bE M k (e ▸ km)
      refine aU ⟨k,⟨_,hk⟩,em ▸ (bN M ⟨_,hk⟩).mpr rfl,_,(hs.2.2.2.1 k km).1.1,
       (aV M fa km).2,(hs.2.2.2.1 k km).1,?_⟩
      dsimp [dU];rw [bQ ne,em,iA M (bA M hk)]
 have Dd: ∀ (m0 a0 x0 l0 A0 r0:Nat),cR R (fun N=>(∃S,aq R S∧au R (N r0) (be M 0) S∧ ∀t,aq R t →
   (R t S↔ ∃u,R u (N A0)∧ ∃v,R v (N A0)∧R u v∧t=jq M u v))∧
  (∃S,aq R S∧au R (N r0) (be M 1) S∧ ∀t,aq R t →
   (R t S↔ ∃g,R g (N l0)∧ (¬ ∃i,R i (N m0)∧au R (N a0) i g)∧t=gH M g))∧
  (∃S,aq R S∧au R (N r0) (be M 2) S∧ ∀t,aq R t →
   (R t S↔ ∃i,R i (N m0)∧ ∃u,aq R u∧ ∃v,aq R v∧ ∃p,aq R p∧
    au R (N a0) i u∧au R (N x0) i v∧aL R u v p∧t=gH M p))∧
  (∃S,aq R S∧au R (N r0) (be M 3) S∧ ∀t,aq R t → (R t S↔ ∃g,R g (N A0)∧df R g∧t=gH M g))∧
  (∃S,aq R S∧au R (N r0) (be M 4) S∧ ∀t,aq R t →
   (R t S↔ ∃g,R g (N l0)∧t=gH M g))):=fun m0 a0 x0 l0 A0 r0=>
  bD (bT (bD (gS M 0 (r0+1) 0) (cZ (iH (dT 0 1)
   (hL (A0+2) (hL (A0+3) (bD (dT 1 0) (oE M 1 0 2))))))))
  (bD (bT (bD (gS M 1 (r0+1) 0) (cZ (iH (dT 0 1) (hL (l0+2) (bD (kk (hL (m0+3) (cF (a0+4) 0 1)))
    (lJ M 0 1)))))))
  (bD (bT (bD (gS M 2 (r0+1) 0) (cZ (iH (dT 0 1) (hL (m0+2) (bT (bT (bT (bD (cF (a0+6) 3 2)
    (bD (cF (x0+6) 3 1) (bD (gn 2 1 0) (lJ M 0 4))))))))))))
  (bD (bT (bD (gS M 3 (r0+1) 0) (cZ (iH (dT 0 1) (hL (A0+2) (bD (la 0) (lJ M 0 1)))))))
   (bT (bD (gS M 4 (r0+1) 0) (cZ (iH (dT 0 1) (hL (l0+2) (lJ M 0 1)))))))))
 have AE: ∀ (k:Nat) (h1:2≤k) (h2:k<7) (A0 A1 f0:Nat),
  cR R (fun N=> ∃F,aq R F∧au R (N f0) (be M k) F∧
   ay R F (N A1) (N A0)∧ ∀c,R c (N A0) → ∃t,aq R t∧t=gH M c∧
    ∃y,aq R y∧y=fX M (bg M) k c∧au R F t y):=fun k h1 h2 A0 A1 f0=>cN (bT (bD (gS M k (f0+1) 0)
   (bD (gG 0 (A1+1) (A0+1)) (ee (A0+1) (bT (bD (lJ M 1 0)
    (bT (bD (od M k 0 2 0 h1 h2) (cF 3 1 0))))))))) fun _ _=>
   aJ fun _=>aG fun _=>aG fun _=>aG fun _=>aI fun _=>aH fun _=>aJ fun _=>aG fun _=>
     aG fun _=>aJ fun _=>aG fun _=>
      and_congr (by match k with|2|3|4|5|6=>exact aQ|0|1=>omega|d+7=>omega) aQ
 have De: ∀ (l0 A0 f0:Nat),cR R (fun N=> ∃z0,aq R z0∧z0=bV M (be M 0) (N A0)∧
  ∃z1,aq R z1∧z1=bV M (be M 1) (N A0)∧ ∃z2,aq R z2∧z2=bV M (be M 2) (N A0)∧
  (∃F,aq R F∧au R (N f0) (be M 0) F∧ay R F z0 (N A0)∧ ∃e,aq R e∧IsEmpty R e∧au R F e e)∧
  (∃F,aq R F∧au R (N f0) (be M 1) F∧ay R F z0 (N A0)∧
   ∃e,aq R e∧IsEmpty R e∧ ∃w,aq R w∧w=a4 M∧au R F e w)∧
  (∃F,aq R F∧au R (N f0) (be M 2) F∧ay R F z1 (N A0)∧ ∀c,R c (N A0) → ∃t,aq R t∧t=gH M c∧
    ∃y,aq R y∧y=fX M (bg M) 2 c∧au R F t y)∧(∃F,aq R F∧au R (N f0) (be M 3) F∧ay R F z1 (N A0)∧
   ∀c,R c (N A0) → ∃t,aq R t∧t=gH M c∧ ∃y,aq R y∧y=fX M (bg M) 3 c∧au R F t y)∧
  (∃F,aq R F∧au R (N f0) (be M 4) F∧ay R F z1 (N A0)∧ ∀c,R c (N A0) → ∃t,aq R t∧t=gH M c∧
    ∃y,aq R y∧y=fX M (bg M) 4 c∧au R F t y)∧(∃F,aq R F∧au R (N f0) (be M 5) F∧ay R F z1 (N A0)∧
   ∀c,R c (N A0) → ∃t,aq R t∧t=gH M c∧ ∃y,aq R y∧y=fX M (bg M) 5 c∧au R F t y)∧
  (∃F,aq R F∧au R (N f0) (be M 6) F∧ay R F z1 (N A0)∧ ∀c,R c (N A0) → ∃t,aq R t∧t=gH M c∧
    ∃y,aq R y∧y=fX M (bg M) 6 c∧au R F t y)∧(∃F,aq R F∧au R (N f0) (be M 7) F∧ay R F z1 (N A0)∧
   ∀c,R c (N A0) → ∃t,aq R t∧t=gH M c∧ ∃y,aq R y∧
    ((R c (N l0)∧aE R c∧y=cG M c)∨ (¬R c (N l0)∧IsEmpty R y))∧au R F t y)∧
  (∃F,aq R F∧au R (N f0) (be M 8) F∧ay R F z2 (N A0)∧
   ∀q,R q (N A0) → ∀z,R z (N A0) → ∃t,aq R t∧t=jq M q z∧ ∃y,aq R y∧
     ((df R q∧ (∃u,aq R u∧au R q z u)∧au R q z y)∨(¬ (df R q∧ ∃u,aq R u∧au R q z u)∧IsEmpty R y))∧
     au R F t y)):=fun l0 A0 f0=>bT (bD (ov M 0 (A0+1) 0) (bT (bD (ov M 1 (A0+2) 0)
   (bT (bD (ov M 2 (A0+3) 0) (bD (bT (bD (gS M 0 (f0+4) 0) (bD (gG 0 3 (A0+4))
     (bT (bD (jp 0) (cF 1 0 0))))))
   (bD (bT (bD (gS M 1 (f0+4) 0) (bD (gG 0 3 (A0+4))
     (bT (bD (jp 0) (bT (bD (ly M 0) (cF 2 1 0))))))))
   (bD (AE 2 (by omega) (by omega) (A0+3) 1 (f0+3))
   (bD (AE 3 (by omega) (by omega) (A0+3) 1 (f0+3))
   (bD (AE 4 (by omega) (by omega) (A0+3) 1 (f0+3))
   (bD (AE 5 (by omega) (by omega) (A0+3) 1 (f0+3))
   (bD (AE 6 (by omega) (by omega) (A0+3) 1 (f0+3))
   (bD (bT (bD (gS M 7 (f0+4) 0) (bD (gG 0 2 (A0+4)) (ee (A0+4) (bT (bD (lJ M 1 0) (bT (bD
      (m8 (bD (dT 2 (l0+7)) (nP M 2 0)) (bD (kk (dT 2 (l0+7))) (jp 0))) (cF 3 1 0)))))))))
    (bT (bD (gS M 8 (f0+4) 0) (bD (gG 0 1 (A0+4))
     (ee (A0+4) (ee (A0+5) (bT (bD (oE M 2 1 0) (bT (bD
      (m8 (bD (la 3) (bD (bT (cF 4 3 0)) (cF 3 2 0))) (bD (kk (bD (la 3) (bT (cF 4 3 0)))) (jp 0)))
      (cF 4 1 0)))))))))))))))))))))))
 refine cN (bD (ot M m a x) (bT (bT (bT (bT (bT (bD (Hm (m+5) (a+5) 4)
   (bD (nP M 4 3) (bD (gn 2 1 0) (bD (gn 3 0 (st+5))
    (bD (kp M 5 2) (bD (Dd (m+5) (a+5) (x+5) 4 3 2)
     (bD (kp M 9 1) (De 4 3 1)))))))))))))) fun N _=>aG fun hs=>?_
 let po:=dU M (N m) (N a);let A:=cG M po;obtain⟨hl,hw,vZ,yS,_⟩:=fO M hs
 obtain⟨_,_,fa⟩:=hs.2.1;obtain⟨_,_,fx⟩:=hs.2.2.1;have sA:=cs M hl.1
 refine⟨fun⟨lv,_,Av,_,rI,srI,fI,sfI,pr,_,hlm,⟨_,eA⟩,qK,tj,fr,
  ⟨hr0,A7,hr2,hr3,hr4⟩,ff,hfall⟩=>?_,fun yl=>?_⟩
 · dsimp [ca]at hlm eA qK tj fr hr0 A7 hr2 hr3 hr4 ff hfall
   obtain rfl:lv=po:= (xe hs).mp hlm;subst eA;obtain⟨rR,vo,frI⟩:=fr;obtain⟨fR,t4,ffI⟩:=ff
   have Ep:N st=jr M A rI fI:=(bB M tj).trans (by rw [bB M qK];rfl)
   have Df: ∀ {k S},k<5->au R rI (be M k) S->S=aY M rI (be M k):=
    fun hk mS=> (aW M frI (cJ M hk)).mp mS
   have Dg: ∀ {k F},k<9->au R fI (be M k) F->F=aY M fI (be M k):=
    fun hk mF=> (aW M ffI (cJ M hk)).mp mF
   refine nG M hs Ep ⟨rR,vo,frI⟩ (fun k hk t=>?_) ⟨fR,t4,ffI⟩ ?_ ?_ ?_
   · match k with
     | 0=>
      obtain⟨S,_,mS,hS⟩:=hr0;rw [← Df hk mS]
      exact⟨fun m=>let⟨u,hu,v,hv,uv,e⟩:= (hS t ⟨_,m⟩).mp m;⟨u,v,hu,hv,uv,e⟩,
       fun⟨u,v,hu,hv,uv,e⟩=> (hS t (e ▸ lY M ⟨_,hu⟩ ⟨_,hv⟩)).mpr ⟨u,hu,v,hv,uv,e⟩⟩
     | 1=>
      obtain⟨S,_,mS,hS⟩:=A7;rw [← Df hk mS]
      exact⟨fun m=>let⟨g,hg,n,e⟩:= (hS t ⟨_,m⟩).mp m
       ⟨g,hg,fun⟨i,hi,ei⟩=>n ⟨i,hi,ei ▸ (aV M fa hi).2⟩,e⟩,
       fun⟨g,hg,n,e⟩=> (hS t (e ▸ jA M ⟨_,hg⟩)).mpr
        ⟨g,hg,fun⟨i,hi,mi⟩=>n ⟨i,hi,((aW M fa hi).mp mi).symm⟩,e⟩⟩
     | 2=>
      obtain⟨S,_,mS,hS⟩:=hr2;rw [← Df hk mS]
      exact⟨fun m=>by
       obtain⟨i,hi,u,_,v,_,p,_,mu,mv,hp,e⟩:= (hS t ⟨_,m⟩).mp m;rcases(aW M fa hi).mp mu with rfl
       rcases(aW M fx hi).mp mv with rfl
       exact⟨i,hi,e.trans (congrArg (gH M) (bB M hp))⟩,fun⟨i,hi,e⟩=>by
        have su:aq R (aY M (N a) i):= ⟨_,vZ i hi⟩;have sv:aq R (aY M (N x) i):= ⟨_,yS i hi⟩
        exact(hS t (e ▸ jA M (bt M su sv))).mpr ⟨i,hi,_,su,_,sv,_,bt M su sv,(aV M fa hi).2,
          (aV M fx hi).2,a8 M su sv,e⟩⟩
     | 3=>
      obtain⟨S,_,mS,hS⟩:=hr3;rw [← Df hk mS]
      exact⟨fun m=> (hS t ⟨_,m⟩).mp m,fun⟨g,hg,pf,e⟩=> (hS t (e ▸ jA M ⟨_,hg⟩)).mpr ⟨g,hg,pf,e⟩⟩
     | 4=>
      obtain⟨S,_,mS,hS⟩:=hr4;rw [← Df hk mS]
      exact⟨fun m=> (hS t ⟨_,m⟩).mp m,fun⟨g,hg,e⟩=> (hS t (e ▸ jA M ⟨_,hg⟩)).mpr ⟨g,hg,e⟩⟩
     | d+5=>omega
   · obtain⟨_,_,rfl,_,_,rfl,_,_,rfl,hf0,hf1,_⟩:=hfall;intro k hk;match k with
     | 0=>
      obtain⟨F,_,mF,fF,e,_,he,me⟩:=hf0;rw [← Dg (by omega) mF]
      rw [(di M e).mp he]at me
      exact⟨fF,((aW M fF ((bl M (bb M 0) sA).mpr ((e7 M).mpr rfl))).mp me).symm⟩
     | 1=>
      obtain⟨F,_,mF,fF,e,_,he,_,_,rfl,me⟩:=hf1;rw [← Dg (by omega) mF]
      rw [(di M e).mp he]at me
      exact⟨fF,((aW M fF ((bl M (bb M 0) sA).mpr ((e7 M).mpr rfl))).mp me).symm⟩
     | d+2=>omega
   · obtain⟨_,_,rfl,_,_,rfl,_,_,rfl,_,_,vt,MA,MB,MC,MD,ME,_⟩:=hfall
     have u1: ∀ {k} (hk:k<9)
      (h: ∃F,aq R F∧au R fI (be M k) F∧ay R F (bV M (be M 1) A) A∧ ∀c,R c A → ∃t,aq R t∧t=gH M c∧
        ∃y,aq R y∧y=fX M (bg M) k c∧au R F t y),ay R (aY M fI (be M k)) (bV M (be M 1) A) A∧
       ∀c,R c A->aY M (aY M fI (be M k)) (gH M c)=fX M (bg M) k c:=fun hk ⟨F,_,mF,fF,hF⟩=>by
      rw [← Dg hk mF];refine⟨fF,fun c hc=>?_⟩
      obtain⟨_,_,rfl,_,_,rfl,my⟩:=hF c hc
      exact((aW M fF ((bl M (bb M 1) sA).mpr ((dE M).mpr ⟨c,hc,rfl⟩))).mp my).symm
     intro k h1 h2;match k with
     | 2=>exact u1 (by omega) vt|3=>exact u1 (by omega) MA
     | 4=>exact u1 (by omega) MB|5=>exact u1 (by omega) MC
     | 6=>exact u1 (by omega) MD
     | 7=>
      obtain⟨F,_,mF,fF,hF⟩:=ME;rw [← Dg (by omega) mF]
      refine⟨fF,fun c hc=>?_⟩
      obtain⟨_,_,rfl,y,_,o,my⟩:=hF c hc
      have ey:y=fX M po 7 c:=by
       dsimp [fX];rcases o with⟨cl,_,ey⟩| ⟨MF,he⟩
       · rw [bG cl];exact ey
       · rw [bQ MF];exact(di M y).mp he
      rw [← ey];exact((aW M fF ((bl M (bb M 1) sA).mpr ((dE M).mpr ⟨c,hc,rfl⟩))).mp my).symm
     | 0|1|d+8=>omega
   · obtain⟨_,_,rfl,_,_,rfl,_,_,rfl,_,_,_,_,_,_,_,_,MG⟩:=hfall
     obtain⟨F,_,mF,fF,hF⟩:=MG;rw [← Dg (by omega) mF];refine⟨fF,fun q z hq hz=>?_⟩
     obtain⟨_,_,rfl,y,_,o,my⟩:=hF q hq z hz
     have ey:y=jN M q z:=by
      dsimp [jN];rcases o with⟨pf,⟨u,_,mu⟩,MH⟩| ⟨nd,he⟩
      · have c:df R q∧R z (fU M q):= ⟨pf,((cv M pf.1).2 z).mpr ⟨u,mu⟩⟩
        rw [bG c];exact(fP M hl hq pf c.2).2.2 y MH
      · have nc: ¬ (df R q∧R z (fU M q)):=fun⟨pf,dz⟩=>by
         obtain⟨u,p,hp,mp⟩:= ((cv M pf.1).2 z).mp dz;exact nd ⟨pf,u,(b5 hp).2,p,hp,mp⟩
        rw [bQ nc];exact(di M y).mp he
     rw [← ey];exact((aW M fF ((bl M (bb M 2) sA).mpr ((eT M).mpr ⟨q,z,hq,hz,rfl⟩))).mp my).symm
 · obtain⟨_,rI,fI,e0,⟨rR,vo,frI⟩,vr,⟨fR,t4,ffI⟩,u0,u1,u2⟩:=e5 M hs
   have rM: ∀k,k<5->aq R (aY M rI (be M k))∧au R rI (be M k) (aY M rI (be M k)):=fun k hk=>
    let m:=aV M frI (cJ M hk);⟨⟨rR,m.1⟩,m.2⟩
   have fM: ∀k,k<9->aq R (aY M fI (be M k))∧au R fI (be M k) (aY M fI (be M k)):=fun k hk=>
    let m:=aV M ffI (cJ M hk);⟨⟨fR,m.1⟩,m.2⟩
   have v5: ∀ (k:Nat) (h1:2≤k) (h2:k<7),(∀c,fX M po k c=fX M (bg M) k c) →
    ∃F,aq R F∧au R fI (be M k) F∧ay R F (bV M (be M 1) A) A∧ ∀c,R c A → ∃t,aq R t∧t=gH M c∧
      ∃y,aq R y∧y=fX M (bg M) k c∧au R F t y:=
    fun k h1 h2 rH=> ⟨_,(fM k (by omega)).1,(fM k (by omega)).2,(u1 k h1 (by omega)).1,fun c hc=>by
      have tm:= (bl M (bb M 1) sA).mpr ((dE M).mpr ⟨c,hc,rfl⟩)
      have ym:=aV M (u1 k h1 (by omega)).1 tm
      exact⟨_,jA M ⟨A,hc⟩,rfl,_,⟨A,ym.1⟩,((u1 k h1 (by omega)).2 c hc).trans (rH c),ym.2⟩⟩
   have sA0:=cU M (bb M 0) sA;have xC:=cU M (bb M 1) sA;have yh:=cU M (bb M 2) sA
   have Jx:= (bl M (bb M 0) sA).mpr ((e7 M).mpr rfl)
   refine⟨po,hl.1.1,A,sA,rI,frI.1,fI,ffI.1,_,bt M frI.1 ffI.1,
    (xe hs).mpr rfl,⟨hl.1,rfl⟩,a8 M frI.1 ffI.1,
    by dsimp [ca];rw [yl,e0];exact a8 M sA (bt M frI.1 ffI.1),⟨rR,vo,frI⟩,
    ⟨⟨_,(rM 0 (by omega)).1,(rM 0 (by omega)).2,fun t _=> (vr 0 (by omega) t).trans
     ⟨fun⟨u,v,hu,hv,uv,e⟩=> ⟨u,hu,v,hv,uv,e⟩,fun⟨u,hu,v,hv,uv,e⟩=> ⟨u,v,hu,hv,uv,e⟩⟩⟩,
     ⟨_,(rM 1 (by omega)).1,(rM 1 (by omega)).2,fun t _=> (vr 1 (by omega) t).trans
      (aJ fun g=>aG fun _=>and_congr (not_congr
       (aJ fun i=>aG fun hi=> ⟨fun e=>e ▸ (aV M fa hi).2,fun m=> ((aW M fa hi).mp m).symm⟩))
       aQ)⟩,⟨_,(rM 2 (by omega)).1,(rM 2 (by omega)).2,fun t _=> (vr 2 (by omega) t).trans
      (aJ fun i=>aG fun hi=>⟨fun e=> ⟨_,⟨_,vZ i hi⟩,_,⟨_,yS i hi⟩,_,
        bt M ⟨_,vZ i hi⟩ ⟨_,yS i hi⟩,(aV M fa hi).2,(aV M fx hi).2,a8 M ⟨_,vZ i hi⟩ ⟨_,yS i hi⟩,e⟩,
        fun⟨_,_,_,_,_,_,mu,mv,hp,e⟩=>by
         rcases(aW M fa hi).mp mu with rfl;rcases(aW M fx hi).mp mv with rfl
         exact e.trans (congrArg (gH M) (bB M hp))⟩)⟩,
     ⟨_,(rM 3 (by omega)).1,(rM 3 (by omega)).2,fun t _=>vr 3 (by omega) t⟩,
     ⟨_,(rM 4 (by omega)).1,(rM 4 (by omega)).2,fun t _=>vr 4 (by omega) t⟩⟩,
    ⟨fR,t4,ffI⟩,_,sA0,rfl,_,xC,rfl,_,yh,rfl,
    ⟨_,(fM 0 (by omega)).1,(fM 0 (by omega)).2,(u0 0 (by omega)).1,_,bn M,bE M,by
      have m:= (aV M (u0 0 (by omega)).1 Jx).2;rwa [(u0 0 (by omega)).2]at m⟩,
    ⟨_,(fM 1 (by omega)).1,(fM 1 (by omega)).2,(u0 1 (by omega)).1,_,bn M,bE M,_,bK M,rfl,by
      have m:= (aV M (u0 1 (by omega)).1 Jx).2;rwa [(u0 1 (by omega)).2]at m⟩,
    v5 2 (by omega) (by omega) (fun _=>rfl),v5 3 (by omega) (by omega) (fun _=>rfl),
    v5 4 (by omega) (by omega) (fun _=>rfl),v5 5 (by omega) (by omega) (fun _=>rfl),
    v5 6 (by omega) (by omega) (fun _=>rfl),
    ⟨_,(fM 7 (by omega)).1,(fM 7 (by omega)).2,(u1 7 (by omega) (by omega)).1,fun c hc=>by
     have tm:= (bl M (bb M 1) sA).mpr ((dE M).mpr ⟨c,hc,rfl⟩)
     have ym:=aV M (u1 7 (by omega) (by omega)).1 tm;refine⟨_,jA M ⟨A,hc⟩,rfl,_,⟨A,ym.1⟩,?_,ym.2⟩
     rw [(u1 7 (by omega) (by omega)).2 c hc];dsimp [fX]
     by_cases cl:R c po
     · rw [bG cl];exact aR ⟨cl,bk hl.1 cl,rfl⟩
     · rw [bQ cl];exact aU ⟨cl,bE M⟩⟩,
    ⟨_,(fM 8 (by omega)).1,(fM 8 (by omega)).2,u2.1,fun q hq z hz=>by
     have tm:= (bl M (bb M 2) sA).mpr
      ((eT M).mpr ⟨q,z,hq,hz,rfl⟩)
     have ym:=aV M u2.1 tm;refine⟨_,lY M ⟨A,hq⟩ ⟨A,hz⟩,rfl,_,⟨A,ym.1⟩,?_,ym.2⟩
     rw [u2.2 q z hq hz];dsimp [jN]
     by_cases c:df R q∧R z (fU M q)
     · rw [bG c];have ap:=fP M hl hq c.1 c.2;exact aR ⟨c.1,⟨_,⟨A,ap.1⟩,ap.2.1⟩,ap.2.1⟩
     · rw [bQ c];exact aU ⟨fun⟨pf,u,_,mu⟩=>c ⟨pf,((cv M pf.1).2 z).mpr ⟨u,mu⟩⟩,bE M⟩⟩⟩
private theorem oG(M:bi U R)(s:Nat):cR R (fun N=>N s=jL M):=by
 have Jy: ∀ (n:Nat) (ar:Nat->Nat) (f:Nat),cR R (fun N=> (∃r,aq R r∧ay R (N f) (be M n) r)∧
   ∀k,k<n->au R (N f) (be M k) (be M (ar k))):=by
  intro n ar f
  have go: ∀m,cR R (fun N=> ∀k,k<m->au R (N f) (be M k) (be M (ar k))):=by
   intro m;induction m with
   | zero=>exact cN (d6 oq oq) fun _ _=> ⟨fun _ _ h=>by omega,fun _=>id⟩
   | succ m ih=>exact cN (bD ih (bT (bD (k7 M (ar m) 0) (gS M m (f+1) 0)))) fun _ _=>
    ⟨fun⟨h1,_,_,e,mm⟩ k hk=>by
     rcases(show k<m∨k=m by omega) with l|rfl
     · exact h1 k l
     · dsimp [ca]at e mm;rwa [← e],
     fun H=> ⟨fun k hk=>H k (by omega),_,bb M (ar m),rfl,H m (by omega)⟩⟩
  exact bD (kp M n f) (go n)
 refine cN (bT (bT (bD (Jy 5 o9 1) (bD (Jy 9 oO 0) (gn 1 0 (s+2)))))) fun _ _=>
  ⟨fun⟨ra,_,fa,_,⟨⟨_,_,fra⟩,vra⟩,⟨⟨_,_,ffa⟩,vfa⟩,hp⟩=>by
   have e1:ra=ka M:=kA M fra (b3 M).1 fun k hk=>((aW M fra (cJ M hk)).mp (vra k hk)).symm.trans
     ((b3 M).2 k hk).symm
   have e2:fa=jS M:=kA M ffa (bW M).1 fun k hk=>((aW M ffa (cJ M hk)).mp (vfa k hk)).symm.trans
     ((bW M).2 k hk).symm
   exact(bB M hp).trans (by rw [e1,e2];rfl),fun e=> ⟨_,(b3 M).1.1,_,(bW M).1.1,
    ⟨⟨_,bK M,(b3 M).1⟩,fun k hk=>(b3 M).2 k hk ▸ (aV M (b3 M).1 (cJ M hk)).2⟩,
    ⟨⟨_,bK M,(bW M).1⟩,fun k hk=>(bW M).2 k hk ▸ (aV M (bW M).1 (cJ M hk)).2⟩,
    by dsimp [ca];rw [e];exact a8 M (b3 M).1.1 (bW M).1.1⟩⟩
private theorem mH(M:bi U R)(a:Nat):cR R (fun N=>IsStruct R (jL M) (N a)):=
 cN (bT (bT (bT (bT (bT (bD (bT (bD (gn 5 4 0) (oG M 0))) (bD (hL 2 (lj 0 0)) (bD
   (bT (bD (gn 2 1 0) (gn 3 0 (a+6)))) (bD (kp M 5 1) (bD (bT (bD (k7 M 5 0) (ee 0 (cZ (cZ
      (d6 (cF 8 2 1) (d6 (cF 5 2 0) (ee 0 (gG 0 2 7))))))))) (bD (kp M 9 0)
      (bT (bD (k7 M 9 0) (ee 0 (cZ (cZ (d6 (cF 7 2 1) (d6 (cF 4 2 0)
        (bT (bD (cZ (iH (dT 0 1) (gG 0 3 8))) (gG 1 0 7))))))))))))))))))))) fun N _=>
  ⟨fun⟨ra,_,fa,_,A,sA,rI,_,fI,_,⟨_,_,qB,eσ⟩,⟨a0,yf,_⟩,⟨p,_,qK,tj⟩,
   ⟨rR,vo,frI⟩,⟨_,_,ed5,hrT⟩,⟨fR,t4,ffI⟩,⟨_,_,ed9,hfT⟩⟩=>by
   dsimp [ca]at qB eσ qK tj ed5 ed9;subst eσ ed5 ed9
   obtain⟨rfl,rfl⟩:=bo M qB (a8 M (b3 M).1.1 (bW M).1.1)
   have Ep:N a=jr M A rI fI:=(bB M tj).trans (by rw [bB M qK];rfl);have sP:=bt M frI.1 ffI.1
   exact⟨Ep ▸ bt M sA sP,ka M,jS M,be M 5,be M 9,a4 M,A,rI,fI,(ie M _).mpr rfl,
    a8 M (b3 M).1.1 (bW M).1.1,bb M 5,(b3 M).1,bb M 9,(bW M).1,
    sA,⟨a0,yf⟩,⟨dc M rI fI,a8 M frI.1 ffI.1,Ep ▸ a8 M sA sP⟩,⟨rR,vo,frI⟩,fun r n S mr mn mS t mt=>
     hrT r mr n ⟨_,(aW M (b3 M).1 mr).mp mn ▸ (aV M (b3 M).1 mr).1⟩
      S ⟨rR,(aW M frI mr).mp mS ▸ (aV M frI mr).1⟩ mn mS t mt,⟨fR,t4,ffI⟩,fun f n F mf mn mF=>by
     have sn:aq R n:= ⟨_,(aW M (bW M).1 mf).mp mn ▸ (aV M (bW M).1 mf).1⟩
     have sF:aq R F:= ⟨fR,(aW M ffI mf).mp mF ▸ (aV M ffI mf).1⟩
     obtain⟨An,MI,D3,fF⟩:=hfT f mf n sn F sF mn mF
     exact⟨An,MI,fun t=> ⟨fun m=> (D3 t ⟨An,m⟩).mp m,fun ft=> (D3 t ft.1).mpr ft⟩,fF⟩⟩,fun h=>by
    obtain⟨ra,fa,rD,fD,A,rI,fI,rR,fR,qB,_,fra,_,ffa,sA,⟨a0,yf⟩,eA,vo,frI,hrT,t4,ffI,hfT⟩:=dB M h
    obtain⟨rfl,rfl⟩:=bo M qB (a8 M (b3 M).1.1 (bW M).1.1)
    obtain rfl:rD=be M 5:= (bq M fra).symm.trans (bq M (b3 M).1)
    obtain rfl:fD=be M 9:= (bq M ffa).symm.trans (bq M (bW M).1)
    exact⟨_,(b3 M).1.1,_,(bW M).1.1,A,sA,rI,frI.1,fI,ffI.1,
     ⟨jL M,bt M (b3 M).1.1 (bW M).1.1,qB,rfl⟩,⟨a0,yf,rfl⟩,⟨_,bt M frI.1 ffI.1,a8 M frI.1 ffI.1,
      by dsimp [ca];rw [eA];exact a8 M sA (bt M frI.1 ffI.1)⟩,
     ⟨rR,vo,frI⟩,⟨_,bb M 5,rfl,fun r mr n _ S _ mn mS t mt=>by
      dsimp [ca]at mn mS mt ⊢;rw [(aW M (b3 M).1 mr).mp mn]
      rw [(aW M frI mr).mp mS]at mt;exact hrT r t mr mt⟩,
     ⟨fR,t4,ffI⟩,⟨_,bb M 9,rfl,fun f mf n _ F _ mn mF=>by
      dsimp [ca]at mn mF ⊢;have sn:aq R (aY M (jS M) f):= ⟨_,(aV M (bW M).1 mf).1⟩
      rw [(aW M (bW M).1 mf).mp mn,(aW M ffI mf).mp mF]
      exact⟨_,cU M sn sA,fun t _=>bl M sn sA,hfT f mf⟩⟩⟩⟩
private theorem oH(M:bi U R)(a b p:Nat):cR R (fun N=>IsStructIsoVia R (jL M) (N a) (N b) (N p)):=by
 have Hn: ∀ (f u v:Nat),cR R (fun N=>IsBijFunc R (N f) (N u) (N v)):=
  fun f u v=>cN (bD (bD (gG f u v) (ee u (ee (u+1) (cZ (d6 (cF (f+3) 2 0)
    (d6 (cF (f+3) 1 0) (lj 2 1)))))))
   (ee v (hL (u+1) (cF (f+2) 0 1)))) fun _ _=>⟨fun⟨⟨p,q⟩,r⟩=> ⟨⟨p,fun x y z hx hy m1 m2=>
    let⟨_,hp,_⟩:=m1;q x hx y hy z (b5 hp).2 m1 m2⟩,r⟩,
    fun⟨⟨p,q⟩,r⟩=> ⟨⟨p,fun x hx y hy z _ m1 m2=>q x y z hx hy m1 m2⟩,r⟩⟩
 have Jz: ∀ (f n g h:Nat),cR R (fun N=>IsFuncComp R (N f) (N n) (N g) (N h)):=
  fun f n g h=>cN (ee n (cZ (cZ (d6 (cF (g+3) 2 1) (d6 (cF (f+3) 1 0) (cF (h+3) 2 0)))))) fun _ _=>
   ⟨fun H i u v hi mu mv=>have⟨_,q1,_⟩:=mu;have⟨_,q2,_⟩:=mv
    H i hi u (b5 q1).2 v (b5 q2).2 mu mv,fun H i hi u _ v _ mu mv=>H i u v hi mu mv⟩
 have JA: ∀ (st d r f:Nat),cR R (fun N=>UnpackStruct R (N st) (N d) (N r) (N f)):=
  fun st d r f=>cN (bT (bD (gn (r+1) (f+1) 0) (gn (d+1) 0 (st+1)))) fun _ _=>
   ⟨fun⟨q,_,h1,h2⟩=> ⟨q,h1,h2⟩,fun⟨q,h1,h2⟩=> ⟨q,(b5 h2).2,h1,h2⟩⟩
 refine cN (bD (mH M a) (bD (mH M b) (bT (bT (bT (bD (oG M 0) (bD (gn 2 1 0)
   (cZ (cZ (cZ (cZ (cZ (cZ (d6 (JA (a+9) 5 4 3) (d6 (JA (b+9) 2 1 0) (bD (Hn (p+9) 5 2) (bD
      (cZ (cZ (cZ (cZ (cZ (cZ (d6 (cF 14 5 4) (d6 (cF 10 5 3) (d6 (cF 7 5 2)
        (d6 (gG 1 4 11) (d6 (gG 0 4 8) (d6 (Jz (p+15) 4 1 0) (iH (dT 1 3) (dT 0 2))))))))))))))
      (cZ (cZ (cZ (cZ (cZ (cZ (cZ (cZ (d6 (cF 15 7 6) (d6 (cF 11 7 5) (d6 (cF 8 7 4)
        (d6 (gG 3 6 13) (d6 (gG 2 6 10) (d6 (Jz (p+17) 6 3 2) (d6 (cF 5 3 1)
          (d6 (cF (p+17) 1 0) (cF 4 2 0))))))))))))))))))))))))))))))))))
  fun _ _=>aG fun _=>aG fun _=>have s2: ∀ {f x y},au R f x y->aq R x∧aq R y:=fun⟨_,q,_⟩=>b5 q
   have sU: ∀ {st d r f},UnpackStruct R st d r f->aq R d∧aq R r∧aq R f:=
    fun⟨_,q1,q2⟩=> ⟨(b5 q2).1,b5 q1⟩
   ⟨fun⟨ra,_,fa,_,_,_,eσ,qB,H⟩ D4 fa' A rA fA B rB fB uO uA uB=>by
    dsimp [ca]at eσ qB H;rw [eσ]at qB;obtain⟨rfl,rfl⟩:=bo M uO qB
    obtain⟨bπ,hR,hF⟩:=H A (sU uA).1 rA (sU uA).2.1 fA (sU uA).2.2
     B (sU uB).1 rB (sU uB).2.1 fB (sU uB).2.2 uA uB
    exact⟨bπ,fun r n SA SB t t' mr mA mB ht ht' hc=>
      hR r (s2 mr).1 n (s2 mr).2 SA (s2 mA).2 SB (s2 mB).2 t ht.1 t' ht'.1 mr mA mB ht ht' hc,
     fun f n FA FB t t' y y' mf mA mB ht ht' hc my my'=>
      hF f (s2 mf).1 n (s2 mf).2 FA (s2 mA).2 FB (s2 mB).2 t ht.1 t' ht'.1
       y (s2 my).2 y' (s2 my').2 mf mA mB ht ht' hc my my'⟩,
    fun H=> ⟨_,(b3 M).1.1,_,(bW M).1.1,_,nD M,rfl,a8 M (b3 M).1.1 (bW M).1.1,
     fun A _ rA _ fA _ B _ rB _ fB _ uA uB=>by
      obtain⟨bπ,hR,hF⟩:=H _ _ A rA fA B rB fB (a8 M (b3 M).1.1 (bW M).1.1) uA uB
      exact⟨bπ,fun r _ n _ SA _ SB _ t _ t' _=>hR r n SA SB t t',
       fun f _ n _ FA _ FB _ t _ t' _ y _ y' _=>hF f n FA FB t t' y y'⟩⟩⟩
private theorem oS(M:bi U R): ∃J0:VLogic U,IsValidLogic R (jL M) J0∧
  (∀m,R m (a4 M)->IsSentence R J0 (fm M 0 m))∧(∀m i j,R m (a4 M)->R i m->R j m →
   IsSentence R J0 (eV M 1 m (dc M i j))∧IsSentence R J0 (eV M 2 m (dc M i j)))∧
  (∀m pn,R m (a4 M)->IsStruct R (jL M) pn → (ModelsSentence R J0 pn (fm M 0 m)↔
    ∃α x π,fh M m α x∧IsStructIsoVia R (jL M) pn (dw M m α x) π))∧
  (∀m i j pn,R m (a4 M)->R i m->R j m->IsStruct R (jL M) pn →
   (ModelsSentence R J0 pn (eV M 1 m (dc M i j))↔
    ∃α x π,fh M m α x∧IsStructIsoVia R (jL M) pn (dw M m α x) π∧R (aY M x i) (aY M x j))∧
   (ModelsSentence R J0 pn (eV M 2 m (dc M i j))↔
    ∃α x π,fh M m α x∧IsStructIsoVia R (jL M) pn (dw M m α x) π∧aY M x i=aY M x j)):=by
 let w:=a4 M;have sw:=bK M
 rcases ii M sw (fm M 0) (fun _=>eL M 0) (P:=fun m t=>IsTagged R 0 m t) (mO M 0 (a6 0) (a6 1))
  (fun _ _ hm _=>dP M 0 hm) with⟨S0,Be,hS0⟩
 let P3:=il M w (il M w w);have JB:=b9 M sw (b9 M sw sw);let JC:Nat->U->U:=fun k z=>fm M k z
 rcases ii M JB (JC 1) (fun _=>eL M 1) (P:=fun z t=>IsTagged R 1 z t) (mO M 1 (a6 0) (a6 1))
  (fun _ _ hz _=>dP M 1 hz) with⟨S1,Bf,MJ⟩
 rcases ii M JB (JC 2) (fun _=>eL M 2) (P:=fun z t=>IsTagged R 2 z t) (mO M 2 (a6 0) (a6 1))
  (fun _ _ hz _=>dP M 2 hz) with⟨S2,Bg,ML⟩
 let Fm:=ga M S0 (ga M S1 S2);have JD:=cD M Be (cD M Bf Bg)
 rcases iy M JD (cT M (bn M)) (fun _=>bg M) (fun _ _=> (dq M (bn M)).mpr rfl) (P:=fun _ y=>y=bg M)
  (dX M (a6 1) (bH (bg M))) (fun _ _ _ _=>aQ) with⟨fv,v6,_⟩
 let Ho:U->U->U->U->Prop:=fun Z pn _ _=> ∃m,aq R m∧ ∃α,aq R α∧ ∃x,aq R x∧ ∃st,aq R st∧ ∃π,aq R π∧
   (fh M m α x∧st=dw M m α x)∧IsStructIsoVia R (jL M) pn st π∧(Z=fm M 0 m∨
    (∃i,R i m∧ ∃j,R j m∧ ∃p,aq R p∧aL R i j p∧Z=eV M 1 m p∧
     ∃u,aq R u∧ ∃v,aq R v∧au R x i u∧au R x j v∧R u v)∨
    (∃i,R i m∧ ∃j,R j m∧ ∃p,aq R p∧aL R i j p∧Z=eV M 2 m p∧
     ∃u,aq R u∧ ∃v,aq R v∧au R x i u∧au R x j v∧u=v))
 rcases o6 M (P:=Ho) (bT (bT (bT (bT (bT (bD (kq M 4 3 2 1) (bD (oH M 6 1 0) (m8 (nB M 0 4 5) (m8
    (hL 4 (hL 5 (bT (bD (gn 2 1 0) (bD (oD M 1 7 0 8)
     (bT (bT (bD (cF 7 4 1) (bD (cF 7 3 0) (dT 1 0))))))))))
    (hL 4 (hL 5 (bT (bD (gn 2 1 0) (bD (oD M 2 7 0 8) (bT (bT (bD (cF 7 4 1) (bD (cF 7 3 0)
      (lj 1 0))))))))))))))))))) with⟨vD,Dh,Di⟩
 let J0:VLogic U:= ⟨Fm,fv,vD,bg M⟩
 have xf: ∀ {Z pn u v},aq R Z->aq R pn->aq R u->aq R v →
  (SatV4 R vD Z pn u v↔ ∃m α x π,fh M m α x∧IsStructIsoVia R (jL M) pn (dw M m α x) π∧(Z=fm M 0 m∨
    (∃i j,R i m∧R j m∧Z=eV M 1 m (dc M i j)∧R (aY M x i) (aY M x j))∨
    (∃i j,R i m∧R j m∧Z=eV M 2 m (dc M i j)∧aY M x i=aY M x j))):=fun{Z pn u v} vC sA su sv=>
  (Di Z pn u v vC sA su sv).trans ⟨fun⟨m,_,α,_,x,_,_,_,π,_,⟨hs,rfl⟩,hi,o⟩=>by
    obtain⟨_,_,fx⟩:=hs.2.2.1
    refine⟨m,α,x,π,hs,hi,o.elim aR fun o2=>o2.elim
     (fun⟨i,im,j,jm,p,_,hp,ep,a,_,b,_,ma,mb,ab⟩=>aU (aR ⟨i,j,im,jm,bB M hp ▸ ep,
       (aW M fx im).mp ma ▸ (aW M fx jm).mp mb ▸ ab⟩))
     (fun⟨i,im,j,jm,p,_,hp,ep,a,_,b,_,ma,mb,ab⟩=>aU (aU ⟨i,j,im,jm,bB M hp ▸ ep,
       (aW M fx im).mp ma ▸ (aW M fx jm).mp mb ▸ ab⟩))⟩,fun⟨m,α,x,π,hs,hi,o⟩=>by
     obtain⟨_,_,fα⟩:=hs.2.1;obtain⟨_,_,fx⟩:=hs.2.2.1
     obtain⟨_,_,_,_,A1,r1,f1,_,_,_,_,_,_,_,s1,_,e1,_,fr1,_,_,ff1,_⟩:=dB M hi.1
     obtain⟨_,_,_,_,A2,r2,f2,_,_,_,_,_,_,_,s2,_,e2,_,fr2,_,_,ff2,_⟩:=dB M hi.2.1
     have bπ:= (hi.2.2 (ka M) (jS M) A1 r1 f1 A2 r2 f2 (a8 M (b3 M).1.1 (bW M).1.1) (e1 ▸ (bU M s1
       fr1.1 ff1.1).mpr ⟨rfl,rfl,rfl⟩) (e2 ▸ (bU M s2 fr2.1 ff2.1).mpr ⟨rfl,rfl,rfl⟩)).1
     exact⟨m,⟨w,hs.1⟩,α,fα.1,x,fx.1,_,hi.2.1.1,π,bπ.1.1.1,⟨hs,rfl⟩,hi,o.elim aR fun o2=>o2.elim
       (fun⟨i,j,im,jm,ep,h⟩=>aU (aR ⟨i,im,j,jm,_,bt M ⟨m,im⟩ ⟨m,jm⟩,a8 M ⟨m,im⟩ ⟨m,jm⟩,ep,
        _,⟨_,(aV M fx im).1⟩,_,⟨_,(aV M fx jm).1⟩,(aV M fx im).2,(aV M fx jm).2,h⟩))
       (fun⟨i,j,im,jm,ep,h⟩=>aU (aU ⟨i,im,j,jm,_,bt M ⟨m,im⟩ ⟨m,jm⟩,a8 M ⟨m,im⟩ ⟨m,jm⟩,ep,
        _,⟨_,(aV M fx im).1⟩,_,⟨_,(aV M fx jm).1⟩,(aV M fx im).2,(aV M fx jm).2,h⟩))⟩⟩
 have AK: ∀ {Z},R Z Fm->IsSentence R J0 Z:=fun hφ=>⟨hφ,bg M,bE M,by
   have m:=aV M v6 hφ;have m2:=m.2;rwa [(dq M (bn M)).mp m.1]at m2⟩
 have xg: ∀ {Z pn},aq R Z->IsStruct R (jL M) pn →
  (ModelsSentence R J0 pn Z↔SatV4 R vD Z pn (bg M) (bg M)):=
  fun _ _=> ⟨fun⟨e,he,h⟩=>by rwa [(di M e).mp he]at h,fun h=> ⟨bg M,bE M,h⟩⟩
 have JE: ∀ {m i j},R m w->R i m->R j m->R (dc M m (dc M i j)) P3:=
  fun hm hi hj=> (bS M sw (b9 M sw sw)).mpr ⟨_,_,hm,(bS M sw sw).mpr ⟨_,_,cH M _ _ hm hi,
    cH M _ _ hm hj,rfl⟩,rfl⟩
 have Bh: ∀ {qZ q3:Nat} {a b:U},qZ≠q3->aq R a->aq R b →
  fm M qZ a≠fm M q3 b:=fun ne sa sb e=>ne (kU M sa sb e).1
 refine⟨J0,⟨os M,JD,⟨_,cT M (bn M),v6⟩,Dh,bn M,fun Z _ pn pR _ _ π α β hφ _ hπ _ _ hα hβ _=>
    (xf ⟨Fm,hφ⟩ hπ.1.1 hα.1 (bn M)).trans ((aJ fun m=>aJ fun a=>aJ fun x=> ⟨fun⟨p1,hs,hi,o⟩=>by
      obtain⟨D8,Hp⟩:=nF M hπ;obtain⟨p2,tj⟩:=lI M Hp hi
      exact⟨p2,hs,tj,o⟩,fun⟨p2,hs,hi,o⟩=>by
       obtain⟨p1,qK⟩:=lI M hπ hi;exact⟨p1,hs,qK,o⟩⟩).trans
     (xf ⟨Fm,hφ⟩ hπ.2.1.1 hβ.1 (bn M)).symm)⟩,fun m hm=>AK ((cC M Be (cD M Bf Bg)).mpr
   (aR ((hS0 _).mpr ⟨m,hm,rfl⟩))),fun m i j hm hi hj=>⟨AK ((cC M Be (cD M Bf Bg)).mpr (aU
    ((cC M Bf Bg).mpr (aR ((MJ _).mpr ⟨_,JE hm hi hj,rfl⟩))))),AK ((cC M Be (cD M Bf Bg)).mpr (aU
     ((cC M Bf Bg).mpr (aU ((ML _).mpr ⟨_,JE hm hi hj,rfl⟩)))))⟩,
  fun m pn hm hA=> (xg (eL M 0 ⟨w,hm⟩) hA).trans ((xf (eL M 0 ⟨w,hm⟩) hA.1 (bn M) (bn M)).trans
    ⟨fun⟨m',α,x,π,hs,hi,o⟩=>o.elim (fun e=> (kU M ⟨w,hm⟩ ⟨w,hs.1⟩ e).2 ▸ ⟨α,x,π,hs,hi⟩)
     fun o2=>o2.elim (fun⟨i,j,im,jm,e,_⟩=>aD (Bh (by omega) ⟨w,hm⟩
       (bt M ⟨w,hs.1⟩ (bt M ⟨m',im⟩ ⟨m',jm⟩)) e))
      (fun⟨i,j,im,jm,e,_⟩=>aD (Bh (by omega) ⟨w,hm⟩ (bt M ⟨w,hs.1⟩ (bt M ⟨m',im⟩ ⟨m',jm⟩)) e)),
     fun⟨α,x,π,hs,hi⟩=> ⟨m,α,x,π,hs,hi,aR rfl⟩⟩),fun m i j pn hm hi hj hA=>by
   have yp:=bt M ⟨m,hi⟩ ⟨m,hj⟩
   have Dj: ∀ {k:Nat} {m' i' j'},R m' w->R i' m'->R j' m' →
    eV M k m (dc M i j)=eV M k m' (dc M i' j') →
    m=m'∧i=i'∧j=j':=fun{_ m' _ _} xI hi' JF e=>by
    obtain⟨_,em,ep⟩:=dI M ⟨w,hm⟩ yp ⟨w,xI⟩ (bt M ⟨m',hi'⟩ ⟨m',JF⟩) e
    exact⟨em,fZ M ⟨m,hi⟩ ⟨m,hj⟩ ⟨m',hi'⟩ ⟨m',JF⟩ ep⟩
   exact⟨(xg (gI M 1 ⟨w,hm⟩ yp) hA).trans ((xf (gI M 1 ⟨w,hm⟩ yp) hA.1 (bn M) (bn M)).trans
     ⟨fun⟨m',α,x,π,hs,hi',o⟩=>o.elim (fun e=>aD (Bh (by omega) (bt M ⟨w,hm⟩ yp) ⟨w,hs.1⟩ e))
      fun o2=>o2.elim (fun⟨i',j',im,jm,e,h⟩=>by
        obtain⟨rfl,rfl,rfl⟩:=Dj hs.1 im jm e;exact⟨α,x,π,hs,hi',h⟩)
       (fun⟨i',j',im,jm,e,_⟩=>aD (Bh (by omega) (bt M ⟨w,hm⟩ yp)
        (bt M ⟨w,hs.1⟩ (bt M ⟨m',im⟩ ⟨m',jm⟩)) e)),fun⟨α,x,π,hs,hi',h⟩=>
       ⟨m,α,x,π,hs,hi',aU (aR ⟨i,j,hi,hj,rfl,h⟩)⟩⟩),(xg (gI M 2 ⟨w,hm⟩ yp) hA).trans
    ((xf (gI M 2 ⟨w,hm⟩ yp) hA.1 (bn M) (bn M)).trans ⟨fun⟨m',α,x,π,hs,hi',o⟩=>o.elim
      (fun e=>aD (Bh (by omega) (bt M ⟨w,hm⟩ yp) ⟨w,hs.1⟩ e))
      fun o2=>o2.elim (fun⟨i',j',im,jm,e,_⟩=>aD (Bh (by omega) (bt M ⟨w,hm⟩ yp)
        (bt M ⟨w,hs.1⟩ (bt M ⟨m',im⟩ ⟨m',jm⟩)) e))
       (fun⟨i',j',im,jm,e,h⟩=>by
        obtain⟨rfl,rfl,rfl⟩:=Dj hs.1 im jm e;exact⟨α,x,π,hs,hi',h⟩),fun⟨α,x,π,hs,hi',h⟩=>
       ⟨m,α,x,π,hs,hi',aU (aU ⟨i,j,hi,hj,rfl,h⟩)⟩⟩)⟩⟩
private theorem oz(M:bi U R){σ:U}{K Md Ik:VLogic U}
 (hK:IsValidLogic R σ K) (hM:IsModalization R σ K Md) (hI:IsInfinitarization R σ (a4 M) K Ik)
 (eM:LogicEquiv R σ K Md) (eI:LogicEquiv R σ K Ik):
 (∀s pn pR π,IsSentence R K s->IsStructIsoVia R σ pn pR π →
  (ModelsSentence R K pn s↔ModelsSentence R K pR s))∧(∀s,IsSentence R K s → ∃t,IsSentence R K t∧
  ∀pn,IsStruct R σ pn->(ModelsSentence R K pn t↔ ¬ModelsSentence R K pn s))∧
 (∀qi rq,IsSentence R K qi->IsSentence R K rq → ∃t,IsSentence R K t∧ ∀pn,IsStruct R σ pn →
   (ModelsSentence R K pn t↔ (ModelsSentence R K pn qi∧ModelsSentence R K pn rq)))∧
 (∀s,IsSentence R K s → ∃t,IsSentence R K t∧ ∀pn,IsStruct R σ pn →
   (ModelsSentence R K pn t↔ ∀pR,IsSubstructure R σ pn pR->ModelsSentence R K pR s)):=by
 have vO:=bE M
 have sm: ∀ {L:VLogic U} {pn s},ModelsSentence R L pn s↔SatV4 R L.satCode s pn (bg M) L.param:=
  ⟨fun⟨e,he,h⟩=>by rwa [(di M e).mp he]at h,fun h=> ⟨_,vO,h⟩⟩
 have sc: ∀ {pn},IsStruct R σ pn → ∃A,StructCarrier R pn A:=fun h=>by
  obtain⟨_,_,_,_,A,rI,fI,_,_,_,_,_,_,_,sA,_,eA,_,fr,_,_,ff,_⟩:=dB M h
  exact⟨A,rI,fI,eA ▸ (bU M sA fr.1 ff.1).mpr ⟨rfl,rfl,rfl⟩⟩
 have hIR:IsInfinitarizationReg R σ (a4 M) K Ik:=hI.elim And.right fun⟨hs,_⟩=>aD (hs.2 (kK M))
 have Hq: ∀ {s},IsSentence R K s->R (fm M 0 s) Ik.formulas∧au R Ik.freeVars (fm M 0 s) (bg M)∧
  ∀ {pn},IsStruct R σ pn →
   (SatV4 R Ik.satCode (fm M 0 s) pn (bg M) Ik.param↔ModelsSentence R K pn s):=
  fun{s} ⟨hs,e,he,me⟩=>by
   rw [(di M e).mp he]at me;have ht:= (dP M 0 ⟨_,hs⟩).mpr rfl
   exact⟨(hIR.2.1 _).mpr ⟨eL M 0 ⟨_,hs⟩,fun C hC=>hC.1 s _ hs ht⟩,
    hIR.2.2.1 s _ _ hs me ht,fun{pn} hA=>let⟨A,cA⟩:=sc hA
     ((hIR.2.2.2.2.2.2 pn A hA cA).1 s _ _ _ hs me ht ((e7 M).mpr rfl)).trans sm.symm⟩
 refine⟨fun s pn pR π ⟨hs,e,he,me⟩ hπ=>by
  rw [(di M e).mp he]at me;obtain⟨A,cA⟩:=sc hπ.1;obtain⟨B,cB⟩:=sc hπ.2.1
  exact sm.trans ((hK.2.2.2.2.2 s _ pn pR A B π _ _ hs me hπ cA cB
   ((e7 M).mpr rfl) ((e7 M).mpr rfl) (n4 M)).trans sm.symm),
  fun s hs=>?_,fun qi rq h1 h2=>?_,fun s ⟨hs,e,he,me⟩=>?_⟩
 · obtain⟨f0,m0,MM⟩:=Hq hs;have ht:= (dP M 1 ⟨_,f0⟩).mpr rfl
   have f1:R (fm M 1 (fm M 0 s)) Ik.formulas:=
    (hIR.2.1 _).mpr ⟨eL M 1 ⟨_,f0⟩,fun C hC=>hC.2.1 _ _ (((hIR.2.1 _).mp f0).2 C hC) ht⟩
   obtain⟨t,ht',eq⟩:=eI.2 _ ⟨f1,_,vO,hIR.2.2.2.1 _ _ _ f0 m0 ht⟩
   exact⟨t,ht',fun pn hA=> (eq pn hA).symm.trans (sm.trans (let⟨A,cA⟩:=sc hA
    ((hIR.2.2.2.2.2.2 pn A hA cA).2.1 _ _ _ _ f0 m0 ht ((e7 M).mpr rfl)).trans
     (not_congr (MM hA))))⟩
 · obtain⟨fa,ma,JG⟩:=Hq h1;obtain⟨fb,mb,JH⟩:=Hq h2;let a:=fm M 0 qi;let b:=fm M 0 rq
   have sa:aq R a:= ⟨_,fa⟩;have sb:aq R b:= ⟨_,fb⟩;let S:=gr M a b;have sS:=dv M sa sb
   have AL: ∀ψ,R ψ S->R ψ Ik.formulas:=fun ψ m=>((bX M sa sb).mp m).elim (· ▸ fa) (· ▸ fb)
   have cS:=lU M sa sb;have ht:= (dP M 2 sS).mpr rfl
   have f2:R (fm M 2 S) Ik.formulas:= (hIR.2.1 _).mpr ⟨eL M 2 sS,
    fun C hC=>hC.2.2.1 S _ sS (fun ψ m=> ((hIR.2.1 ψ).mp (AL ψ m)).2 C hC) cS ht⟩
   obtain⟨_,_,v6⟩:=hIR.1.2.2.1;have mW:= (aV M v6 f2).2
   have eW:aY M Ik.freeVars (fm M 2 S)=bg M:=jK M fun v=>⟨fun mv=>by
     obtain⟨ψ,W,mS,Dk,Er⟩:= (hIR.2.2.2.2.1 S _ _ sS AL cS ht mW v).mp mv
     rcases(bX M sa sb).mp mS with rfl|rfl
     · rw [(aW M v6 fa).mp Dk, ← (aW M v6 fa).mp ma]at Er;exact Er
     · rw [(aW M v6 fb).mp Dk, ← (aW M v6 fb).mp mb]at Er;exact Er,fun mv=>aD (vO v mv)⟩
   rw [eW]at mW;obtain⟨t,ht',eq⟩:=eI.2 _ ⟨f2,_,vO,mW⟩
   have r0:IsFuncRestrict R (bg M) (bg M) (bg M):=
    ⟨bn M,fun _ m=>aD (vO _ m),fun _ _ m=>aD (vO _ m)⟩
   refine⟨t,ht',fun pn hA=> (eq pn hA).symm.trans (sm.trans (let⟨A,cA⟩:=sc hA
    ((hIR.2.2.2.2.2.2 pn A hA cA).2.2.1 S _ _ _ sS AL cS ht mW ((e7 M).mpr rfl)).trans ?_))⟩
   exact⟨fun H=> ⟨(JG hA).mp (H a _ _ ((bX M sa sb).mpr (aR rfl)) ma r0),
    (JH hA).mp (H b _ _ ((bX M sa sb).mpr (aU rfl)) mb r0)⟩,fun⟨p,q⟩ ψ W α mS Dk mr=>by
     rcases(bX M sa sb).mp mS with rfl|rfl
     · have ew:W=bg M:=((aW M v6 fa).mp Dk).trans ((aW M v6 fa).mp ma).symm
       subst ew;rw [jZ M mr];exact(JG hA).mpr p
     · have ew:W=bg M:=((aW M v6 fb).mp Dk).trans ((aW M v6 fb).mp mb).symm
       subst ew;rw [jZ M mr];exact(JH hA).mpr q⟩
 · rw [(di M e).mp he]at me;have Es:= (dP M 0 ⟨_,hs⟩).mpr rfl
   have f0:R (fm M 0 s) Md.formulas:=(hM.2.1 _).mpr ⟨eL M 0 ⟨_,hs⟩,fun C hC=>hC.1 s _ hs Es⟩
   have s0:IsSentence R Md (fm M 0 s):= ⟨f0,_,vO,hM.2.2.1 s _ _ hs me Es⟩
   have vI:= (dP M 1 ⟨_,f0⟩).mpr rfl
   have f1:R (fm M 1 (fm M 0 s)) Md.formulas:= (hM.2.1 _).mpr
    ⟨eL M 1 ⟨_,f0⟩,fun C hC=>hC.2 _ _ (((hM.2.1 _).mp f0).2 C hC) (aR ⟨s,⟨hs,_,vO,me⟩,Es⟩) vI⟩
   obtain⟨t,ht',eq⟩:=eM.2 _ ⟨f1,_,vO,hM.2.2.2.1 _ _ _ s0 vI vO⟩
   exact⟨t,ht',fun pn hA=> (eq pn hA).symm.trans ((hM.2.2.2.2.2 _ _ pn s0 vI hA).trans
    (aI fun pR=>aH fun hsub=>let⟨B,cB⟩:=sc hsub.2.1
     sm.trans ((hM.2.2.2.2.1 s _ _ pR B _ hs me Es hsub.2.1 cB ((e7 M).mpr rfl)).trans sm.symm)))⟩
private theorem kH(M:bi U R){m x:U}(hm:R m (a4 M)) (hx: ∃r,aq R r∧ay R x m r):
 ∃N,IsVEnv R N∧ (∀i,R i m->aY M N i=aY M x i)∧(∀i,R i (a4 M) → ¬R i m->aY M N i=bg M):=by
 obtain⟨r,sr,fx⟩:=hx;let B:=ga M r (lQ M (bg M));have sB:=cD M sr (cT M (bn M))
 let F:U->U:=fun i=>gk (R i m) (fun _=>aY M x i) (fun _=>bg M)
 rcases iy M (bK M) sB F (fun i _=>by
  dsimp [F];by_cases c:R i m
  · rw [bG c];exact(cC M sr (cT M (bn M))).mpr (aR (aV M fx c).1)
  · rw [bQ c];exact(cC M sr (cT M (bn M))).mpr (aU ((dq M (bn M)).mpr rfl)))
  (P:=fun i y=> (R i m∧au R x i y)∨ (¬R i m∧y=bg M))
  (jC (bC (b8 M (a6 0) (bH m)) (bw M (bH x) (a6 0) (a6 1)))
   (bC (eG (b8 M (a6 0) (bH m))) (dX M (a6 1) (bH (bg M)))))
  (fun i y _ _=>by
   dsimp [F];by_cases c:R i m
   · rw [bG c];exact⟨fun o=>o.elim (fun⟨_,my⟩=> (aW M fx c).mp my) (fun⟨n,_⟩=>aD (n c)),
      fun e=>aR ⟨c,e ▸ (aV M fx c).2⟩⟩
   · rw [bQ c];exact⟨fun o=>o.elim (fun⟨h,_⟩=>aD (c h)) And.right,fun e=>aU ⟨c,e⟩⟩) with⟨N,MN,yq⟩
 exact⟨N,(gR M N).mpr ⟨B,sB,MN⟩,fun i hi=> (yq i (cH M _ _ hm hi)).trans (bG hi),
  fun i hi ni=> (yq i hi).trans (bQ ni)⟩
private def mI:Nat->ah->ah
 | 0,θ=>θ
 | k+1,θ=>mI k (af (k+4) θ)
private theorem lO: ∀ (k:Nat) (θ:ah) {v:Nat},aN v (mI k θ)->aN v θ∧ ¬ (4≤v∧v<k+4)
 | 0,_,_,hf=> ⟨hf,by omega⟩
 | k+1,θ,v,hf=>by
  obtain⟨⟨ne,f0⟩,h1⟩:=lO k (af (k+4) θ) hf;exact⟨f0,by omega⟩
private theorem lP(M:bi U R){P:U->U->U->U->Prop}: ∀ (k:Nat) {θ:ah},
  (∀N,(∀j,aq R (N j))->(kb R θ N↔P (N 0) (N 1) (N 2) (N 3))) →
  ∀N,(∀j,aq R (N j))->(kb R (mI k θ) N↔P (N 0) (N 1) (N 2) (N 3))
 | 0,_,hθ,N,hs=>hθ N hs
 | k+1,θ,hθ,N,hs=>lP M k (θ:=af (k+4) θ) (fun r hr=>⟨fun H=>by
   have q:= (hθ (updateEnv r (k+4) (bg M)) fun j=>by
    by_cases c:j=k+4
    · subst c;simp [updateEnv,bn M]
    · simp [updateEnv,c,hr j]).mp (H (bg M) (bn M))
   simp only [updateEnv,show(0:Nat)≠k+4 by omega,show(1:Nat)≠k+4 by omega,
    show(2:Nat)≠k+4 by omega,show(3:Nat)≠k+4 by omega,ite_false]at q
   exact q,fun hp a ha=> (hθ (updateEnv r (k+4) a) fun j=>by
    by_cases c:j=k+4
    · subst c;simp [updateEnv,ha]
    · simp [updateEnv,c,hr j]).mpr (by
    simp only [updateEnv,show(0:Nat)≠k+4 by omega,show(1:Nat)≠k+4 by omega,
     show(2:Nat)≠k+4 by omega,show(3:Nat)≠k+4 by omega,ite_false]
    exact hp)⟩) N hs
private theorem nQ(M:bi U R){P:U->U->Prop}
 (h:cR R (fun N=>P (N 0) (N 1))) {a b: (Nat->U)->U} (ha:c9 a) (hb:c9 b):
 cr M (fun N=>aq R (a N)∧aq R (b N)∧P (a N) (b N)):=by
 obtain⟨θ,hθ⟩:=h
 exact ck (bC (d8 M ha) (bC (d8 M hb) (ky (bC (gF M (a6 0)) (bC
   (bw M (a6 0) (bH (be M 0)) (bO ha)) (bC (bw M (a6 0) (bH (be M 1)) (bO hb))
    (bw M (bH (fg M)) (bH (fw M θ)) (a6 0)))))))) fun N=>aG fun s0=>aG fun s1=>
   ⟨fun⟨r,vr,m0,m1,ms⟩=>by
    have q:= (hθ _ fun k=>g3 M vr (bm M k)).mp ((gJ M θ vr).mp ms);dsimp at q
    rwa [← (bL M vr (bm M 0)).mp m0, ← (bL M vr (bm M 1)).mp m1]at q,fun q=>by
     obtain⟨vr,e0,e1,_,_,_⟩:=i8 M s0 s1 (bn M) (bn M)
     exact⟨_,vr,(bL M vr (bm M 0)).mpr e0.symm,(bL M vr (bm M 1)).mpr e1.symm,
      (gJ M θ vr).mpr ((hθ _ fun k=>g3 M vr (bm M k)).mpr (by dsimp;rwa [e0,e1]))⟩⟩
private theorem mJ(M:bi U R){B s q:U}(hB:R B (a4 M)) (h3:R (be M 3) B) (hs:aq R s) (hq:aq R q):
 let b1:=bf M B;let b2:=bf M b1;let m:=bf M b2
 ∃α x,fh M m α x∧(∀k,R k B->aY M x k=bg M)∧aY M x B=s∧aY M x b1=q∧aY M x b2=B∧
  aY M α (bg M)=cP M (a4 M)∧(∀k,R k (a4 M)->R (bf M k) m->aY M α (bf M k)=
   dL M (cP M (aY M α k)) (bf M (eY M (aY M x (bf M k))))):=by
 intro b1 b2 m;let w:=a4 M;have oB:=bA M hB;have qr:=br M hB;have qt:=br M qr;have hm:=br M qt
 have ob1:=bA M qr;have ob2:=bA M qt;have om:=bA M hm;let XR:=ga M (gr M (bg M) B) (gr M s q)
 let XR:=ga M (gr M (bg M) B) (gr M s q);have JI:aq R XR:=cD M (dv M (bn M) ⟨w,hB⟩) (dv M hs hq)
 let XF:U->U:=fun k=>gk (R k B) (fun _=>bg M)
  (fun _=>gk (k=B) (fun _=>s) (fun _=>gk (k=b1) (fun _=>q) (fun _=>B)))
 rcases iy M ⟨w,hm⟩ JI XF (fun k _=>by
  have mU: ∀ {z},R z XR↔R z (gr M (bg M) B)∨R z (gr M s q):=fun{_}=>
   cC M (dv M (bn M) ⟨w,hB⟩) (dv M hs hq)
  have u1: ∀ {z},R z (gr M (bg M) B)↔z=bg M∨z=B:=fun{_}=>bX M (bn M) ⟨w,hB⟩
  have u2: ∀ {z},R z (gr M s q)↔z=s∨z=q:=fun{_}=>bX M hs hq;dsimp [XF];by_cases c1:R k B
  · rw [bG c1];exact mU.mpr (aR (u1.mpr (aR rfl)))
  · rw [bQ c1];by_cases c2:k=B
    · rw [bG c2];exact mU.mpr (aU (u2.mpr (aR rfl)))
    · rw [bQ c2];by_cases c3:k=b1
      · rw [bG c3];exact mU.mpr (aU (u2.mpr (aU rfl)))
      · rw [bQ c3];exact mU.mpr (aR (u1.mpr (aU rfl))))
  (P:=fun k y=> (R k B∧y=bg M)∨ (k=B∧y=s)∨(k=b1∧y=q)∨ (¬R k B∧k≠B∧k≠b1∧y=B))
  (jC (bC (b8 M (a6 0) (bH B)) (dX M (a6 1) (bH (bg M))))
   (jC (bC (dX M (a6 0) (bH B)) (dX M (a6 1) (bH s)))
    (jC (bC (dX M (a6 0) (bH b1)) (dX M (a6 1) (bH q))) (bC (eG (b8 M (a6 0) (bH B))) (bC
      (eG (dX M (a6 0) (bH B))) (bC (eG (dX M (a6 0) (bH b1))) (dX M (a6 1) (bH B))))))))
  (fun k y _ _=>by
   dsimp [XF];by_cases c1:R k B
   · have n2:k≠B:=fun e=>ch M B (e ▸ c1)
     have n3:k≠b1:=fun e=>fY M c1 (e.symm ▸ (a5 M ⟨w,hB⟩).mpr (aU rfl));rw [bG c1];simp [c1,n2,n3]
   · rw [bQ c1];by_cases c2:k=B
     · have Hr:B≠b1:=fun e=>ch M B (by
        have q:R B b1:= (a5 M ⟨w,hB⟩).mpr (aU rfl);rwa [← e]at q)
       rw [bG c2];simp [c2,ch M B,Hr]
     · rw [bQ c2];by_cases c3:k=b1
       · have Hr:b1≠B:=fun e=>c2 (c3.trans e);have MO: ¬R b1 B:=fun h=>c1 (c3 ▸ h)
         rw [bG c3];simp [c3,Hr,MO]
       · rw [bQ c3];simp [c1,c2,c3]) with⟨x,fx,vx⟩
 have xk: ∀k,R k B->aY M x k=bg M:=fun k hk=>(vx k (om.2.1 b2 k ((a5 M ⟨w,qt⟩).mpr (aU rfl))
   (ob2.2.1 b1 k ((a5 M ⟨w,qr⟩).mpr (aU rfl))
    (ob1.2.1 B k ((a5 M ⟨w,hB⟩).mpr (aU rfl)) hk)))).trans (bG hk)
 have xB:aY M x B=s:=by
  have Bm:R B m:=om.2.1 b2 B ((a5 M ⟨w,qt⟩).mpr (aU rfl))
   (ob2.2.1 b1 B ((a5 M ⟨w,qr⟩).mpr (aU rfl)) ((a5 M ⟨w,hB⟩).mpr (aU rfl)))
  rw [vx B Bm];dsimp [XF];rw [bQ (ch M B),bG rfl]
 have yX:aY M x b1=q:=by
  have v7:R b1 m:=om.2.1 b2 b1 ((a5 M ⟨w,qt⟩).mpr (aU rfl))
   ((a5 M ⟨w,qr⟩).mpr (aU rfl))
  have n1: ¬R b1 B:=fun h=>fY M h ((a5 M ⟨w,hB⟩).mpr (aU rfl))
  have n2:b1≠B:=fun e=>ch M B (by have q:R B b1:= (a5 M ⟨w,hB⟩).mpr (aU rfl);rwa [e]at q)
  rw [vx b1 v7];dsimp [XF];rw [bQ n1,bQ n2,bG rfl]
 have yY:aY M x b2=B:=by
  have v8:R b2 m:= (a5 M ⟨w,qt⟩).mpr (aU rfl)
  have JJ:R B b2:=ob2.2.1 b1 B ((a5 M ⟨w,qr⟩).mpr (aU rfl))
   ((a5 M ⟨w,hB⟩).mpr (aU rfl))
  have n1: ¬R b2 B:=fY M JJ;have n2:b2≠B:=fun e=>ch M B (e ▸ JJ)
  have n3:b2≠b1:=fun e=>ch M b1 (by have q:R b1 b2:= (a5 M ⟨w,qr⟩).mpr (aU rfl);rwa [e]at q)
  rw [vx b2 v8];dsimp [XF];rw [bQ n1,bQ n2,bQ n3]
 let Dl:U->U->U:=fun sk g=>dL M (cP M g) (bf M (eY M (aY M x sk)))
 have JK: ∀ {a b: (Nat->U)->U},c9 a->c9 b->_:=fun ha hb=>
  nQ M (P:=fun x y=>aE R x∧y=cP M x) (iX M 0 1) ha hb
 have MQ: ∀ {a b: (Nat->U)->U},c9 a->c9 b->_:=fun ha hb=>
  nQ M (P:=fun x y=>y=eY M x) (nC M 0 1) ha hb
 have MR: ∀ {a b c: (Nat->U)->U},c9 a->c9 b->c9 c →
  cr M (fun N=>c N=dL M (a N) (b N)):=fun{a b c} ha hb hc=>ck (bC (bz (b8 M ha hb) (dX M hc hb))
   (bz (eG (b8 M ha hb)) (dX M hc ha))) fun N=>by
   dsimp [dL];by_cases h:R (a N) (b N)
   · rw [bG h];exact⟨fun⟨p,_⟩=>p h,fun e=> ⟨fun _=>e,fun n=>aD (n h)⟩⟩
   · rw [bQ h];exact⟨fun⟨_,q⟩=>q h,fun e=> ⟨fun p=>aD (h p),fun _=>e⟩⟩
 have MS: ∀ {sk g u: (Nat->U)->U},c9 sk->c9 g->c9 u →
  cr M (fun N=>R (sk N) m∧aE R (g N)∧u N=Dl (sk N) (g N)):=fun hsk hg hu=>ck (bC (b8 M hsk (bH m))
   (dS (dS (dS (dS (bC (JK (bO (bO (bO (bO hg)))) (a6 3))
    (bC (bw M (bH x) (bO (bO (bO (bO hsk)))) (a6 2))
     (bC (MQ (a6 2) (a6 1)) (bC (lD M (a6 1) (a6 0))
      (MR (a6 3) (a6 0) (bO (bO (bO (bO hu)))))))))))))) fun _=>aG fun sm=>
    ⟨fun⟨_,_,_,_,_,_,_,_,⟨_,_,og,e1⟩,mx,⟨_,_,e2⟩,hs',e3⟩=>by
     dsimp [ca]at e1 mx e2 hs' e3;rcases(aW M fx sm).mp mx with rfl;rw [e2]at hs'
     rw [(bN M (dZ M ⟨XR,(aV M fx sm).1⟩).1.1).mp hs',e1]at e3
     exact⟨og,e3⟩,fun⟨og,e⟩=>by
      have sx:=aV M fx sm;have omv:= (dZ M ⟨XR,sx.1⟩).1
      exact⟨_,(cq M og).1.1,_,⟨XR,sx.1⟩,_,omv.1,_,cp M omv.1,
       ⟨og.1,(cq M og).1.1,og,rfl⟩,sx.2,⟨⟨XR,sx.1⟩,omv.1,rfl⟩,(bN M omv.1).mpr rfl,e⟩⟩
 have Hs: ∀ {g: (Nat->U)->U},c9 g->cr M (fun N=>aE R (g N)):=
  fun hg=>ck (b8 M hg (bH (fK M))) fun _=>co M _
 have dA: ∀n,R n w->R n m → ∃α,(∃r,aq R r∧ay R α (bf M n) r)∧aY M α (bg M)=cP M w∧
  (∀i,R i (bf M n)->aE R (aY M α i))∧(∀k,R k n->aY M α (bf M k)=Dl (bf M k) (aY M α k)):=by
  let Q:U->Prop:=fun n=>R n m → ∀sn,aq R sn->IsSucc R n sn →
   ∃α,aq R α∧ (∃r,aq R r∧ay R α sn r)∧au R α (bg M) (cP M w)∧(∀i,R i sn → ∀g,au R α i g->aE R g)∧
    (∀k,R k n → ∀sk,aq R sk->IsSucc R k sk → ∀g,aq R g->au R α k g →
     ∀u,aq R u->(R sk m∧aE R g∧u=Dl sk g)->au R α sk u)
  have qH:=eN M (P:=Q)
   (bz (b8 M (a6 0) (bH m)) (fW (bz (lD M (a6 1) (a6 0))
    (dS (bC (dS (kz M (a6 1) (a6 2) (a6 0))) (bC (bw M (a6 0) (bH (bg M)) (bH (cP M w))) (bC
      (ci M (a6 1) (b7 (bz (bw M (a6 2) (a6 1) (a6 0)) (Hs (a6 0)))))
      (ci M (a6 2) (fW (bz (lD M (a6 1) (a6 0)) (fW (bz (bw M (a6 3) (a6 2) (a6 0))
        (fW (bz (MS (a6 2) (a6 1) (a6 0)) (bw M (a6 4) (a6 2) (a6 0))))))))))))))))
   (fun _ sn _ hsn=>by
    rcases(bN M (bn M)).mp hsn with rfl;have JL:= (cq M (d1 M)).1.1
    rcases gp M 1 (fun _=>cP M w) (B:=lQ M (cP M w)) (fun _ _=> (dq M JL).mpr rfl) with⟨α,fα,A6⟩
    have z1:R (be M 0) (be M 1):=cJ M (a:=0) (b:=1) (by omega)
    exact⟨α,fα.1,⟨_,cT M JL,fα⟩,by have q:= (aV M fα z1).2;rwa [A6 0 (by omega)]at q,
     fun i hi g mg=>by
      rcases(a5 M (bn M)).mp hi with h|rfl
      · exact aD (bE M i h)
      · rw [(aW M fα z1).mp mg,A6 0 (by omega)];exact(cq M (d1 M)).1,fun _ h=>aD (bE M _ h)⟩)
   (fun k hk ih rG sn _ hsn=>by
    rcases(bN M ⟨w,br M hk⟩).mp hsn with rfl
    have km:R k m:=om.2.1 _ k rG ((a5 M ⟨w,hk⟩).mpr (aU rfl))
    rcases ih km _ (cp M ⟨w,hk⟩) ((bN M ⟨w,hk⟩).mpr rfl) with⟨α,_,⟨r,sr,fα⟩,m0,ho,hst⟩
    have Et:R k (bf M k):= (a5 M ⟨w,hk⟩).mpr (aU rfl)
    have ok:aE R (aY M α k):=ho k Et _ (aV M fα Et).2;let y:=Dl (bf M k) (aY M α k)
    have oy:aE R y:= (eE M (cq M ok).1 (bR M (dZ M ⟨XR,(aV M fx rG).1⟩).1)).1
    let r':=ga M r (lQ M y);have MT:=cD M sr (cT M oy.1)
    obtain⟨fα',en,eo⟩:=gZ M (b:=r') ⟨fα.1,fun p mp=>let⟨u,v,hu,hv,hp⟩:=fα.2.1 p mp
      ⟨u,v,hu,(cC M sr (cT M oy.1)).mpr (aR hv),hp⟩,fun u hu=>let⟨v,hv,mt,un⟩:=fα.2.2 u hu
       ⟨v,(cC M sr (cT M oy.1)).mpr (aR hv),mt,un⟩⟩
     (cp M ⟨w,hk⟩) (ch M _)
     ((cC M sr (cT M oy.1)).mpr (aU ((dq M oy.1).mpr rfl)))
    have Ht:R (bg M) (bf M k):=by
     rcases b6 M (bA M (bF M)) (bA M (br M hk)) with l|e|g
     · exact l
     · exact aD (bE M k (e.symm ▸ Et))
     · exact aD (bE M _ g)
    have MU:R (bg M) (bf M (bf M k)):=(a5 M (cp M ⟨w,hk⟩)).mpr (aR Ht)
    refine⟨_,fα'.1,⟨r',MT,fα'⟩,?_,fun i hi g mg=>?_,fun j hj sj _ MV g _ mg u _ ⟨_,_,eu⟩=>?_⟩
    · have ez:aY M (cY M α (bf M k) y) (bg M)=cP M w:=(eo _ Ht).trans ((aW M fα Ht).mp m0).symm
      have q:= (aV M fα' MU).2;rwa [ez]at q
    · rw [(aW M fα' hi).mp mg];rcases(a5 M (cp M ⟨w,hk⟩)).mp hi with is|rfl
      · rw [eo i is];exact ho i is _ (aV M fα is).2
      · rw [en];exact oy
    · have MW:R j (bf M (bf M k)):=(a5 M (cp M ⟨w,hk⟩)).mpr (aR hj)
      have eg:g=aY M α j:= ((aW M fα' MW).mp mg).trans (eo j hj);have jw:=cH M _ j (br M hk) hj
      rcases(bN M ⟨w,jw⟩).mp MV with rfl;subst eg;subst eu;rcases(a5 M ⟨w,hk⟩).mp hj with jk|rfl
      · have yr:R (bf M j) (bf M k):=by
         rcases b6 M (bA M (br M jw)) (bA M hk) with l|rfl|g
         · exact(a5 M ⟨w,hk⟩).mpr (aR l)
         · exact Et
         · exact aD (fY M jk (((a5 M ⟨w,jw⟩).mp g).elim id (fun e=>aD (ch M j (e ▸ jk)))))
        have yZ:R (bf M j) m:=om.2.1 _ _ rG yr;have oj:=ho j hj _ (aV M fα hj).2
        have onx:= (eE M (cq M oj).1 (bR M (dZ M ⟨XR,(aV M fx yZ).1⟩).1)).1
        have Hu:=hst j jk _ (cp M ⟨w,jw⟩) ((bN M ⟨w,jw⟩).mpr rfl)
         _ oj.1 (aV M fα hj).2 _ onx.1 ⟨yZ,oj,rfl⟩
        have MX:= (eo _ yr).trans ((aW M fα yr).mp Hu).symm
        have Hv:R (bf M j) (bf M (bf M k)):=(a5 M (cp M ⟨w,hk⟩)).mpr (aR yr)
        have q:= (aV M fα' Hv).2;rwa [MX]at q
      · have Hw:R (bf M j) (bf M (bf M j)):=(a5 M (cp M ⟨w,hk⟩)).mpr (aU rfl)
        have q:= (aV M fα' Hw).2;rwa [en]at q)
  intro n hn nm
  rcases qH n hn nm _ (cp M ⟨w,hn⟩) ((bN M ⟨w,hn⟩).mpr rfl) with⟨α,_,⟨r,sr,fα⟩,m0,ho,hst⟩
  have MY:R (bg M) (bf M n):=by
   rcases b6 M (bA M (bF M)) (bA M (br M hn)) with l|e|g
   · exact l
   · exact aD (bE M n (e.symm ▸ (a5 M ⟨w,hn⟩).mpr (aU rfl)))
   · exact aD (bE M _ g)
  exact⟨α,⟨r,sr,fα⟩,((aW M fα MY).mp m0).symm,fun i hi=>ho i hi _ (aV M fα hi).2,fun k kn=>by
    have kw:=cH M n k hn kn;have Hx:R k (bf M n):= (a5 M ⟨w,hn⟩).mpr (aR kn)
    have Dm:R (bf M k) (bf M n):=by
     rcases b6 M (bA M (br M kw)) (bA M hn) with l|rfl|g
     · exact(a5 M ⟨w,hn⟩).mpr (aR l)
     · exact(a5 M ⟨w,hn⟩).mpr (aU rfl)
     · exact aD (fY M kn (((a5 M ⟨w,kw⟩).mp g).elim id (fun e=>aD (ch M k (e ▸ kn)))))
    have Dn:R (bf M k) m:= ((a5 M ⟨w,hn⟩).mp Dm).elim
     (fun l=>om.2.1 n _ nm l) (fun e=>e ▸ nm)
    have ok:=ho k Hx _ (aV M fα Hx).2
    have onx:= (eE M (cq M ok).1 (bR M (dZ M ⟨XR,(aV M fx Dn).1⟩).1)).1
    exact((aW M fα Dm).mp (hst k kn _ (cp M ⟨w,kw⟩) ((bN M ⟨w,kw⟩).mpr rfl) _ ok.1 (aV M fα Hx).2
     _ onx.1 ⟨Dn,ok,rfl⟩)).symm⟩
 obtain⟨α,⟨r1,Ef,fα⟩,a0e,ao,ast0⟩:=dA b2 qt ((a5 M ⟨w,qt⟩).mpr (aU rfl))
 have Bi: ∀k,R k w->R (bf M k) m->aY M α (bf M k)=Dl (bf M k) (aY M α k):=
  fun k kw rG=>ast0 k (((a5 M ⟨w,qt⟩).mp rG).elim
   (fun l=>ob2.2.1 _ k l ((a5 M ⟨w,kw⟩).mpr (aU rfl)))
   (fun e=>by dsimp [b2];rw [← e];exact(a5 M ⟨w,kw⟩).mpr (aU rfl)))
 have aw:=cq M (d1 M);have JM:R (bg M) B:=oB.2.1 _ _ h3 (cJ M (a:=0) (b:=3) (by omega))
 have z0m:R (bg M) m:=om.2.1 b2 _ ((a5 M ⟨w,qt⟩).mpr (aU rfl))
  (ob2.2.1 b1 _ ((a5 M ⟨w,qr⟩).mpr (aU rfl)) (ob1.2.1 B _ ((a5 M ⟨w,hB⟩).mpr (aU rfl)) JM))
 have y3: ∀ {k},R k w->R (bf M k) m →
  R (cP M (aY M α k)) (aY M α (bf M k))∨cP M (aY M α k)=aY M α (bf M k):=fun{k} kw rG=>by
  have km:R k m:=om.2.1 _ k rG ((a5 M ⟨w,kw⟩).mpr (aU rfl));rw [Bi k kw rG]
  exact(eE M (cq M (ao k km)).1 (bR M (dZ M ⟨XR,(aV M fx rG).1⟩).1)).2.1
 have Dp:=eN M (P:=fun j=>R j m → ∀i,R i j → ∀u,aq R u->au R α i u → ∀v,aq R v->au R α j v →
   ∀z,aq R z->(aq R u∧aq R z∧aE R u∧z=cP M u) → (R z v∨z=v))
  (bz (b8 M (a6 0) (bH m)) (ci M (a6 0) (fW (bz (bw M (bH α) (a6 1) (a6 0))
    (fW (bz (bw M (bH α) (a6 3) (a6 0)) (fW (bz (JK (a6 2) (a6 0))
      (jC (b8 M (a6 0) (a6 1)) (dX M (a6 0) (a6 1)))))))))))
  (fun _ _ h=>aD (bE M _ h))
  (fun k hk ih rG i hi u _ mu v _ mv z _ ⟨_,_,_,ez⟩=>by
   have km:R k m:=om.2.1 _ k rG ((a5 M ⟨w,hk⟩).mpr (aU rfl));have im:R i m:=om.2.1 _ i rG hi
   rcases(aW M fα im).mp mu with rfl;rcases(aW M fα rG).mp mv with rfl;subst ez
   rcases(a5 M ⟨w,hk⟩).mp hi with ik|rfl
   · have ok:=ao k km;have oi:=ao i im
     have l1:=ih km i ik _ oi.1 (aV M fα im).2 _ ok.1 (aV M fα km).2
      _ (cq M oi).1.1 ⟨oi.1,(cq M oi).1.1,oi,rfl⟩
     have l2:=e8 M ok
     exact aR (gf M (ao _ rG) (l1.elim (fun l=> (cq M ok).1.2.1 _ _ l2 l) (fun e=>e ▸ l2))
      (y3 hk rG))
   · exact y3 hk rG)
 have Dq: ∀j,R j w->R j m → ∀i,R i j →
  R (cP M (aY M α i)) (aY M α j)∨cP M (aY M α i)=aY M α j:=fun j hj jm i ij=>by
  have im:=om.2.1 j i jm ij;have oi:=ao i im
  exact Dp j hj jm i ij _ oi.1 (aV M fα im).2 _ (ao j jm).1 (aV M fα jm).2 _ (cq M oi).1.1
   ⟨oi.1,(cq M oi).1.1,oi,rfl⟩
 refine⟨α,x,⟨hm,⟨r1,Ef,fα⟩,⟨XR,JI,fx⟩,fun i hi=> ⟨ao i hi,?_,?_⟩,
  fun i j _ hj ij=>Dq j (cH M m j hm hj) hj i ij⟩,xk,xB,yX,yY,a0e,Bi⟩
 · rcases jB M (cH M m i hm hi) with rfl| ⟨k,hk,rfl⟩
   · rw [a0e];exact aU rfl
   · have z0:R (bg M) (bf M k):=by
      rcases b6 M (bA M (bF M)) (bA M (br M hk)) with l|e|g
      · exact l
      · exact aD (bE M k (e.symm ▸ (a5 M ⟨w,hk⟩).mpr (aU rfl)))
      · exact aD (bE M _ g)
     have l:=Dq _ (br M hk) hi _ z0;rw [a0e]at l;exact aR (gf M (ao _ hi) (e8 M aw.1) l)
 · rcases jB M (cH M m i hm hi) with rfl| ⟨k,hk,rfl⟩
   · rw [a0e,xk _ JM];exact gb M aw
   · have omv:=dZ M ⟨XR,(aV M fx hi).1⟩;have km:R k m:=om.2.1 _ k hi ((a5 M ⟨w,hk⟩).mpr (aU rfl))
     have sp:=eE M (cq M (ao k km)).1 (bR M omv.1);rw [Bi k hk hi]
     exact fQ M sp.1 (aR (gf M sp.1 ((a5 M omv.1.1).mpr (aU rfl)) sp.2.2)) _ omv.2.1
private theorem oh(M:bi U R)(Hy:ModalDefinabilityPrinciple R): ∃κ,dr M κ:=by
 apply aB;intro p3;have Cq: ∀κ, ¬dr M κ:=fun κ h=>p3 ⟨κ,h⟩;let w:=a4 M
 obtain⟨J0,MZ,JN,Dr,JO,Ds⟩:=oS M;obtain⟨K,Md,Ik,vK,M2,M3,ys,M4,M5⟩:=Hy (jL M) J0 w MZ (jg M)
 obtain⟨M6,AM,Dt,Hz⟩:=oz M vK M2 M3 M4 M5
 have Du: ∀ {qi rq},IsSentence R K qi->IsSentence R K rq → ∃t,IsSentence R K t∧
  ∀pn,IsStruct R (jL M) pn →
   (ModelsSentence R K pn t↔ (ModelsSentence R K pn qi->ModelsSentence R K pn rq)):=fun h1 h2=>by
   obtain⟨n2,M7,M8⟩:=AM _ h2;obtain⟨c,sc,ec⟩:=Dt _ _ h1 M7;obtain⟨t,st,et⟩:=AM _ sc
   exact⟨t,st,fun pn hA=> (et pn hA).trans ((not_congr ((ec pn hA).trans
    (aG fun _=>M8 pn hA))).trans
    ⟨fun H p=>aB fun q=>H ⟨p,q⟩,fun H ⟨p,q⟩=>q (H p)⟩)⟩
 let uW:U->U->U->Prop:=fun m Z s=>IsSentence R K s∧
  ∀α x pn π,fh M m α x->IsStructIsoVia R (jL M) pn (dw M m α x) π →
   ∀N,IsVEnv R N->(∀i,R i m->aY M N i=aY M x i) → (∀i,R i w → ¬R i m->aY M N i=bg M) →
    (ModelsSentence R K pn s↔i7 M Z N)
 have AN: ∀ {Z m},aF R Z->R m w →
  (∀v,aK R v Z->R v m) → ∃s,uW m Z s:=by
  have oc:=d5 M
  have D2: ∀d,R d w → ∀Z,R Z (bJ M d) → ∀m,R m w →
   (∀v,aK R v Z->R v m) → ∃s,uW m Z s:=by
   obtain⟨HA,Dv⟩:=kq M 0 1 2 3;obtain⟨HB,Dw⟩:=oH M 0 1 2
   have M9: ∀ {m a x st: (Nat->U)->U},c9 m->c9 a->c9 x->c9 st →
    cr M (fun N=>aq R (m N)∧aq R (a N)∧aq R (x N)∧aq R (st N)∧
     fh M (m N) (a N) (x N)∧st N=dw M (m N) (a N) (x N)):=
    fun hm ha hx hst=>ck (bC (d8 M hm) (bC (d8 M ha) (bC (d8 M hx) (bC (d8 M hst)
      (ky (bC (gF M (a6 0)) (bC (bw M (a6 0) (bH (be M 0)) (bO hm)) (bC
        (bw M (a6 0) (bH (be M 1)) (bO ha)) (bC (bw M (a6 0) (bH (be M 2)) (bO hx)) (bC
          (bw M (a6 0) (bH (be M 3)) (bO hst))
          (bw M (bH (fg M)) (bH (fw M HA)) (a6 0)))))))))))) fun N=>aG fun s0=>aG fun s1=>
      aG fun s2=>aG fun s3=>⟨fun⟨r,vr,m0,m1,m2,m3,ms⟩=>by
        have h:= (Dv _ fun k=>g3 M vr (bm M k)).mp
         ((gJ M HA vr).mp ms)
        dsimp at h
        rwa [← (bL M vr (bm M 0)).mp m0, ← (bL M vr (bm M 1)).mp m1, ← (bL M vr (bm M 2)).mp m2,
         ← (bL M vr (bm M 3)).mp m3]at h,fun h=>by
         obtain⟨vr,e0,e1,e2,e3,_⟩:=i8 M s0 s1 s2 s3
         exact⟨_,vr,(bL M vr (bm M 0)).mpr e0.symm,(bL M vr (bm M 1)).mpr e1.symm,
          (bL M vr (bm M 2)).mpr e2.symm,(bL M vr (bm M 3)).mpr e3.symm,
          (gJ M HA vr).mpr ((Dv _ fun k=>g3 M vr (bm M k)).mpr (by
           dsimp;rwa [e0,e1,e2,e3]))⟩⟩
   have Na: ∀ {a b p: (Nat->U)->U},c9 a->c9 b->c9 p →
    cr M (fun N=>aq R (a N)∧aq R (b N)∧aq R (p N)∧IsStructIsoVia R (jL M) (a N) (b N) (p N)):=
    fun ha hb hp=>ck (bC (d8 M ha) (bC (d8 M hb) (bC (d8 M hp) (ky (bC (gF M (a6 0)) (bC
      (bw M (a6 0) (bH (be M 0)) (bO ha)) (bC (bw M (a6 0) (bH (be M 1)) (bO hb)) (bC
        (bw M (a6 0) (bH (be M 2)) (bO hp))
        (bw M (bH (fg M)) (bH (fw M HB)) (a6 0)))))))))) fun N=>aG fun s0=>aG fun s1=>aG fun s2=>
      ⟨fun⟨r,vr,m0,m1,m2,ms⟩=>by
       have h:= (Dw _ fun k=>g3 M vr (bm M k)).mp
        ((gJ M HB vr).mp ms)
       dsimp at h
       rwa [← (bL M vr (bm M 0)).mp m0, ← (bL M vr (bm M 1)).mp m1,
        ← (bL M vr (bm M 2)).mp m2]at h,fun h=>by
        obtain⟨vr,e0,e1,e2,_,_⟩:=i8 M s0 s1 s2 (bn M)
        exact⟨_,vr,(bL M vr (bm M 0)).mpr e0.symm,(bL M vr (bm M 1)).mpr e1.symm,
         (bL M vr (bm M 2)).mpr e2.symm,(gJ M HB vr).mpr ((Dw _ fun k=>
          g3 M vr (bm M k)).mpr (by dsimp;rwa [e0,e1,e2]))⟩⟩
   have HC: ∀ {a s: (Nat->U)->U},c9 a->c9 s →
    cr M (fun N=>aq R (a N)->aq R (s N)->ModelsSentence R K (a N) (s N)):=
    fun{a s} ha hs=>ck (bz (d8 M ha) (bz (d8 M hs) (ky (bC (gF M (a6 0)) (bC
      (bw M (a6 0) (bH (be M 0)) (bO hs)) (bC (bw M (a6 0) (bH (be M 1)) (bO ha)) (bC
        (bw M (a6 0) (bH (be M 2)) (bH (bg M))) (bC (bw M (a6 0) (bH (be M 3)) (bH K.param)) (bC
          (ci M (bH w) (bz (bC (eG (dX M (a6 0) (bH (be M 0))))
           (bC (eG (dX M (a6 0) (bH (be M 1)))) (bC (eG (dX M (a6 0) (bH (be M 2))))
             (eG (dX M (a6 0) (bH (be M 3)))))))
           (bw M (a6 1) (a6 0) (bH (bg M)))))
          (bw M (bH (fg M)) (bH K.satCode) (a6 0)))))))))))
     fun N=>aH fun sa=>aH fun ss=>⟨fun⟨r,vr,m0,m1,m2,m3,mo,ms⟩=> ⟨bg M,bE M,
       (kQ M ss sa (bn M) vK.2.2.2.2.1).mpr (by
        obtain⟨ve,e0,e1,e2,e3,eo⟩:=i8 M ss sa (bn M) vK.2.2.2.2.1
        have HD:r=mQ M (s N) (a N) (bg M) K.param:=by
         obtain⟨_,_,fr⟩:= (gR M r).mp vr;obtain⟨_,_,fe⟩:= (gR M _).mp ve
         exact dV M (bP M fr) (bP M fe) ((bq M fr).trans (bq M fe).symm) fun j hj=>by
           rw [bq M fr]at hj
           by_cases j0:j=be M 0
           · subst j0;exact((bL M vr hj).mp m0).symm.trans e0.symm
           by_cases j1:j=be M 1
           · subst j1;exact((bL M vr hj).mp m1).symm.trans e1.symm
           by_cases j2:j=be M 2
           · subst j2;exact((bL M vr hj).mp m2).symm.trans e2.symm
           by_cases j3:j=be M 3
           · subst j3;exact((bL M vr hj).mp m3).symm.trans e3.symm
           exact((bL M vr hj).mp (mo j hj ⟨j0,j1,j2,j3⟩)).symm.trans (eo j hj fun k hk=>by
             match k with
             | 0=>exact j0|1=>exact j1|2=>exact j2|3=>exact j3
             | d+4=>omega).symm
        exact HD ▸ ms)⟩,fun⟨e,he,h⟩=>by
        rw [(di M e).mp he]at h;obtain⟨ve,e0,e1,e2,e3,eo⟩:=i8 M ss sa (bn M) vK.2.2.2.2.1
        exact⟨_,ve,(bL M ve (bm M 0)).mpr e0.symm,(bL M ve (bm M 1)).mpr e1.symm,
         (bL M ve (bm M 2)).mpr e2.symm,(bL M ve (bm M 3)).mpr e3.symm,
         fun j hj ⟨j0,j1,j2,j3⟩=> (bL M ve hj).mpr ((eo j hj fun k hk=>by
          match k with
          | 0=>exact j0|1=>exact j1|2=>exact j2|3=>exact j3
          | d+4=>omega).symm),(kQ M ss sa (bn M) vK.2.2.2.2.1).mp h⟩⟩
   have Nb: ∀ {m f s: (Nat->U)->U},c9 m->c9 f->c9 s →
    cr M (fun N=>R (s N) K.formulas∧au R K.freeVars (s N) (bg M)∧
     uW (m N) (f N) (s N)):=fun hm hf hs=>ck (bC (b8 M hs (bH K.formulas))
     (bC (bw M (bH K.freeVars) hs (bH (bg M))) (b7 (b7 (b7 (b7 (b7
       (bz (M9 (bO (bO (bO (bO (bO hm))))) (a6 4) (a6 3) (a6 0)) (bz (Na (a6 2) (a6 0) (a6 1))
        (b7 (bz (gF M (a6 0)) (bz (ci M (bO (bO (bO (bO (bO (bO hm))))))
          (b7 (bz (bw M (a6 6) (a6 1) (a6 0)) (bw M (a6 2) (a6 1) (a6 0)))))
         (bz (ci M (bH w) (bz (eG (b8 M (a6 0) (bO (bO (bO (bO (bO (bO (bO hm)))))))))
          (bw M (a6 1) (a6 0) (bH (bg M)))))
         (gw (HC (a6 3) (bO (bO (bO (bO (bO (bO hs))))))) (bw M (bH (fg M))
           (bO (bO (bO (bO (bO (bO hf)))))) (a6 0))))))))))))))))
     fun N=>aG fun sf=>aG fun mf=>⟨fun H=> ⟨⟨sf,_,bE M,mf⟩,fun α x pn π hst hi r vr h1 h2=>by
       obtain⟨_,_,fα⟩:=hst.2.1;obtain⟨_,_,fx⟩:=hst.2.2.1
       have sp:aq R π:=by
        obtain⟨_,_,_,_,A1,r1,f1,_,_,uQ,_,_,_,_,s1,_,e1,_,fr1,_,_,ff1,_⟩:=dB M hi.1
        obtain⟨_,_,_,_,A2,r2,f2,_,_,yg,_,_,_,_,s2,_,e2,_,fr2,_,_,ff2,_⟩:=dB M hi.2.1
        exact(hi.2.2 _ _ A1 r1 f1 A2 r2 f2 uQ (e1 ▸ (bU M s1 fr1.1 ff1.1).mpr ⟨rfl,rfl,rfl⟩)
         (e2 ▸ (bU M s2 fr2.1 ff2.1).mpr ⟨rfl,rfl,rfl⟩)).1.1.1.1
       have:=H α x pn π _ ⟨⟨w,hst.1⟩,fα.1,fx.1,hi.2.1.1,hst,rfl⟩ ⟨hi.1.1,hi.2.1.1,sp,hi⟩ r vr
        (fun i im a ma=> (bL M vr (cH M _ _ hst.1 im)).mpr
         (((aW M fx im).mp ma).trans (h1 i im).symm))
        (fun i iw ni=> (bL M vr iw).mpr (h2 i iw ni).symm);exact⟨fun p=>this.mp (fun _ _=>p),fun
          q=> (this.mpr q) hi.1.1 ⟨_,sf⟩⟩⟩,
       fun⟨_,H⟩ α x pn π _ ⟨_,_,_,_,hst,yl⟩ ⟨_,_,_,hi⟩ r vr h1 h2=>by
        dsimp [ca]at yl hi h1 h2;rw [yl]at hi;obtain⟨_,_,fx⟩:=hst.2.2.1
        have q:=H α x pn π hst hi r vr
         (fun i im=> ((bL M vr (cH M _ _ hst.1 im)).mp (h1 i im _ (aV M fx im).2)).symm)
         (fun i iw ni=> ((bL M vr iw).mp (h2 i iw ni)).symm)
        exact⟨fun g=>q.mp (g hi.1.1 ⟨_,sf⟩),fun p _ _=>q.mpr p⟩⟩
   have dQ:cr M (fun N=> ∀X,au R (e9 M) (N 0) X → ∀Z,R Z X → ∀m,R m w->(∀v,aK R v Z->R v m) →
     ∃s,R s K.formulas∧au R K.freeVars s (bg M)∧uW m Z s):=
    ck (jt M (a6 0) (ci M (a6 0) (ci M (bH w)
     (bz (b7 (bz (g8 M (a6 0) (a6 2)) (b8 M (a6 0) (a6 1)))) (cX M (bH K.formulas) (bC
       (bw M (bH K.freeVars) (a6 0) (bH (bg M)))
       (ck (Nb (a6 1) (a6 2) (a6 0)) fun _=>aQ))))))) fun _=>aI fun _=>aH fun _=>
     aI fun _=>aH fun _=>aI fun _=>aH fun _=>aH fun _=>aJ fun _=> ⟨fun⟨a,b,_,_,c⟩=> ⟨a,b,c⟩,
        fun⟨a,b,c⟩=> ⟨a,b,a,b,c⟩⟩
   have trE: ∀ {m Z},(∃s,R s K.formulas∧au R K.freeVars s (bg M)∧uW m Z s)↔ ∃s,uW m Z s:=
    ⟨fun⟨s,_,_,h⟩=> ⟨s,h⟩,fun⟨s,h⟩=>let⟨e,he,me⟩:=h.1.2;⟨s,h.1.1,(di M e).mp he ▸ me,h⟩⟩
   intro d hd
   let QX:U->Prop:=fun X=> ∀Z,R Z X → ∀m,R m w →
    (∀v,aK R v Z->R v m) → ∃s,R s K.formulas∧au R K.freeVars s (bg M)∧uW m Z s
   refine(fun(H: ∀X,au R (e9 M) d X->QX X) Z hφ m hm uX=>
    trE.mp ((de M hd QX).mp H Z hφ m hm uX)) (eN M (P:=fun d=> ∀X,au R (e9 M) d X->QX X) dQ
    ((de M (bF M) _).mpr fun Z h0 m hm uX=>trE.mpr ?_)
    (fun k hk ih=> (de M (br M hk) _).mpr fun Z hs m hm uX=>trE.mpr ?_)
    d hd)
   · rw [(bZ M).2.1]at h0;rcases((cO M).2 Z).mp h0 with⟨i,j,hi,hj,rfl⟩| ⟨i,j,hi,hj,rfl⟩|rfl
     · have im:=uX i ((oc.1 i i j hi hj).mpr (aR rfl))
       have jm:=uX j ((oc.1 j i j hi hj).mpr (aU rfl));obtain⟨s,ss,es⟩:=ys _ (Dr m i j hm im jm).1
       refine⟨s,ss,fun α x pn π hst hi' r vr h1 _=>?_⟩
       rw [← es pn hi'.1,(Ds m i j pn hm im jm hi'.1).1,jl M hi hj vr,h1 i im,h1 j jm]
       exact⟨fun⟨ul,x',ro,hst',hi'',h⟩=>by
        obtain⟨p1,qK⟩:=nF M hi';obtain⟨p2,tj⟩:=lI M qK hi'';obtain⟨_,Dx⟩:=mh M hst hst' tj
        rwa [(Dx i im).2,(Dx j jm).2],fun h=> ⟨α,x,π,hst,hi',h⟩⟩
     · have im:=uX i ((oc.2.1 i i j hi hj).mpr (aR rfl))
       have jm:=uX j ((oc.2.1 j i j hi hj).mpr (aU rfl))
       obtain⟨s,ss,es⟩:=ys _ (Dr m i j hm im jm).2;refine⟨s,ss,fun α x pn π hst hi' r vr h1 _=>?_⟩
       rw [← es pn hi'.1,(Ds m i j pn hm im jm hi'.1).2,iJ M hi hj vr,h1 i im,h1 j jm]
       exact⟨fun⟨ul,x',ro,hst',hi'',h⟩=>by
        obtain⟨p1,qK⟩:=nF M hi';obtain⟨p2,tj⟩:=lI M qK hi'';obtain⟨_,Dx⟩:=mh M hst hst' tj
        rwa [(Dx i im).2,(Dx j jm).2],fun h=> ⟨α,x,π,hst,hi',h⟩⟩
     · obtain⟨s0,JP,_⟩:=ys _ (JN m hm);obtain⟨Nc,HF,en⟩:=AM s0 JP;obtain⟨s,ss,ea⟩:=Dt s0 Nc JP HF
       exact⟨s,ss,fun _ _ pn _ _ hi' r vr _ _=>
        ⟨fun ms=>by obtain⟨p,q⟩:= (ea pn hi'.1).mp ms;exact aD (((en pn hi'.1).mp q) p),
         fun h=>aD (jJ M vr h)⟩⟩
   · have rY:= (de M hk _).mp ih;rw [(bZ M).2.2 k hk]at hs
     rcases((ds M (c6 M hk)).2 Z).mp hs with
      m0| ⟨a,b,ha,hb,rfl⟩| ⟨i,a,hi,ha,rfl⟩
     · exact trE.mp (rY Z m0 m hm uX)
     · have fa:aF R a:= (bu M a).mp
        ((bI M a).mpr ⟨k,hk,ha⟩)
       have fb:aF R b:= (bu M b).mp
        ((bI M b).mpr ⟨k,hk,hb⟩)
       rcases trE.mp (rY a ha m hm fun v fv=>uX v ((oc.2.2.2.1 v a b fa fb).mpr (aR fv)))
        with⟨sa,HG,qh⟩
       rcases trE.mp (rY b hb m hm fun v fv=>uX v ((oc.2.2.2.1 v a b fa fb).mpr (aU fv)))
        with⟨sb,Nd,rL⟩
       obtain⟨s,ss,es⟩:=Du HG Nd
       exact⟨s,ss,fun α x pn π hst hi' r vr h1 h2=> (es pn hi'.1).trans
        ((imp_congr (qh α x pn π hst hi' r vr h1 h2) (rL α x pn π hst hi' r vr h1 h2)).trans
         (jn M fa fb vr).symm)⟩
     · have fa:aF R a:= (bu M a).mp
        ((bI M a).mpr ⟨k,hk,ha⟩)
       have sm:=br M hm;let a':=gm M i m a;have qh:R a' (bJ M k):= (kE M hi hm).2.1 k a hk ha
       have HH: ∀v,aK R v a'->R v (bf M m):=fun v fv=>by
        have nv:= (bM M v).mp fv.1;have fs:= (lL M hi hm fa v nv).mp fv
        by_cases vm:v=m
        · exact vm ▸ (a5 M ⟨w,hm⟩).mpr (aU rfl)
        · by_cases vi:v=i
          · subst vi;dsimp [c8]at fs;rw [bG rfl]at fs
            exact aD (ch M m (uX m ((oc.2.2.2.2 m v a hi fa).mpr ⟨hm,Ne.symm vm,fs⟩)))
          · dsimp [c8]at fs;rw [bQ vi,bQ vm]at fs
            exact(a5 M ⟨w,hm⟩).mpr (aR (uX v ((oc.2.2.2.2 v i a hi fa).mpr ⟨nv,vi,fs⟩)))
       obtain⟨sa,HG,JQ⟩:=trE.mp (rY a' qh (bf M m) sm HH);obtain⟨Nf,HI,JR⟩:=ys _ (JN (bf M m) sm)
       obtain⟨si,Ng,JS⟩:=Du HI HG;obtain⟨s,ss,es⟩:=Hz si Ng
       refine⟨s,ss,fun α x pn π hst hi' r vr h1 h2=>
        (es pn hi'.1).trans (Iff.trans ?_ (iW M hi fa vr).symm)⟩
       have Dy: ∀ {y z r'},(∃rg,aq R rg∧ay R y (bf M m) rg) →
        aY M y m=z->(∀j,R j m->aY M y j=aY M x j) →
        IsVEnv R r'->(∀j,R j (bf M m)->aY M r' j=aY M y j) →
        (∀j,R j w → ¬R j (bf M m)->aY M r' j=bg M) →
        aq R z->(i7 M a' r'↔i7 M a (cY M r i z)):=fun{y z r'} _ ym yo rb g1 g2 sz=>by
         obtain⟨vu,ui,uo⟩:=b4 M vr hi sz
         by_cases im:i=m
         · subst im;refine lN M hi hi fa rb vu fun v hv=>?_
           by_cases vi:v=i
           · subst vi;dsimp [c8];rw [bG rfl]
             exact ui.trans ((g1 v ((a5 M ⟨w,hm⟩).mpr (aU rfl))).trans ym).symm
           · dsimp [c8];rw [bQ vi,bQ vi,uo v hv vi]
             by_cases xh:R v i
             · exact(h1 v xh).trans ((g1 v ((a5 M ⟨w,hm⟩).mpr (aR xh))).trans (yo v xh)).symm
             · exact(h2 v hv xh).trans (g2 v hv fun h=> ((a5 M ⟨w,hm⟩).mp h).elim xh vi).symm
         have Nh:m≠i:=fun e=>im e.symm;obtain⟨JT,Ni,HJ⟩:=b4 M vu hm (g3 M rb hi)
         refine(lN M hi hm fa rb JT fun v hv=>?_).trans (lX M fa JT vu fun v fv=>by
           have hv:= (bM M v).mp fv.1
           by_cases vm:v=m
           · subst vm;exact aD (ch M v (uX v ((oc.2.2.2.2 v i a hi fa).mpr ⟨hv,Nh,fv⟩)))
           · exact HJ v hv vm)
         by_cases vi:v=i
         · subst vi;dsimp [c8];rw [bG rfl]
           exact((HJ v hi im).trans ui).trans ((g1 m ((a5 M ⟨w,hm⟩).mpr (aU rfl))).trans ym).symm
         · by_cases vm:v=m
           · subst vm;dsimp [c8];rw [bQ vi,bG rfl];exact Ni
           · rw [HJ v hv vm,uo v hv vi];dsimp [c8];rw [bQ vi,bQ vm]
             by_cases xh:R v m
             · exact(h1 v xh).trans ((g1 v ((a5 M ⟨w,hm⟩).mpr (aR xh))).trans (yo v xh)).symm
             · have Nj: ¬R v (bf M m):=fun h=>((a5 M ⟨w,hm⟩).mp h).elim xh vm
               exact(h2 v hv xh).trans (g2 v hv Nj).symm
       refine⟨fun H z sz=>?_,fun H pR hsub=> (JS pR hsub.2.1).mpr fun Nk=>?_⟩
       · obtain⟨ul,x',hst',xm,xo,HK⟩:=oQ M hst sz;obtain⟨pR,ro,subB,Dz⟩:=mT M hi' HK
         obtain⟨r',rb,g1,g2⟩:=kH M sm hst'.2.2.1
         have Nl:ModelsSentence R K pR Nf:=
          (JR pR subB.2.1).mp ((JO _ pR sm subB.2.1).mpr ⟨ul,x',ro,hst',Dz⟩)
         exact(Dy hst'.2.2.1 xm xo rb g1 g2 sz).mp
          ((JQ ul x' pR ro hst' Dz r' rb g1 g2).mp ((JS pR subB.2.1).mp (H pR subB) Nl))
       · obtain⟨β,y,qc,hs2,hi2⟩:= (JO _ pR sm hsub.2.1).mp ((JR pR hsub.2.1).mpr Nk)
         have yo:=nl M Cq hst hs2 hi' hi2 hsub;obtain⟨r',rb,g1,g2⟩:=kH M sm hs2.2.2.1
         have mm:R m (bf M m):= (a5 M ⟨w,hm⟩).mpr (aU rfl)
         have sz:aq R (aY M y m):= ⟨_,(hs2.2.2.2.1 m mm).2.2⟩
         exact(JQ β y pR qc hs2 hi2 r' rb g1 g2).mpr
          ((Dy hs2.2.2.1 rfl yo rb g1 g2 sz).mpr (H _ sz))
  intro Z m hφ hm uX;obtain⟨d,hd,md⟩:= (bI M Z).mp ((bu M Z).mpr hφ);exact D2 d hd Z md m hm uX
 let DA:U->U->U->U->Prop:=fun s pn B q=>R B w∧R (be M 3) B∧ ∃α x,fh M (bf M (bf M (bf M B))) α x∧
   (∀k,R k B->aY M x k=bg M)∧aY M x B=s∧aY M x (bf M B)=q∧aY M x (bf M (bf M B))=B∧
   aY M α (bg M)=cP M w∧(∀k,R k w->R (bf M k) (bf M (bf M (bf M B))) →
    aY M α (bf M k)=dL M (cP M (aY M α k)) (bf M (eY M (aY M x (bf M k)))))∧
   pn=dw M (bf M (bf M (bf M B))) α x
 have HL: ∀ {B s q pp px pz pw},R B w →
  let m:=bf M (bf M (bf M B))
  fh M m pp px->fh M m pz pw →
  (∀k,R k B->aY M px k=bg M∧aY M pw k=bg M) →
  aY M px B=s->aY M pw B=s →
  aY M px (bf M B)=q->aY M pw (bf M B)=q →
  aY M px (bf M (bf M B))=B->aY M pw (bf M (bf M B))=B →
  aY M pp (bg M)=cP M w->aY M pz (bg M)=cP M w →
  (∀k,R k w->R (bf M k) m → aY M pp (bf M k)=dL M (cP M (aY M pp k))
    (bf M (eY M (aY M px (bf M k))))∧aY M pz (bf M k)=dL M (cP M (aY M pz k))
    (bf M (eY M (aY M pw (bf M k))))) →
  pp=pz∧px=pw:=fun{B s q pp px pz pw} hB s1 s2 hk eB1 eB2 eb1 eb2 ec1 ec2 a1 a2 as=>by
  let m:=bf M (bf M (bf M B));obtain⟨_,_,vH⟩:=s1.2.1;obtain⟨_,_,xy⟩:=s2.2.1
  obtain⟨_,_,HM⟩:=s1.2.2.1;obtain⟨_,_,JU⟩:=s2.2.2.1
  have ex:px=pw:=dV M (bP M HM) (bP M JU)
   ((bq M HM).trans (bq M JU).symm) fun k km=>by
    rw [bq M HM]at km;rcases(a5 M ⟨w,br M (br M hB)⟩).mp km with k2|rfl
    · rcases(a5 M ⟨w,br M hB⟩).mp k2 with k1|rfl
      · rcases(a5 M ⟨w,hB⟩).mp k1 with k0|rfl
        · exact(hk k k0).1.trans (hk k k0).2.symm
        · exact eB1.trans eB2.symm
      · exact eb1.trans eb2.symm
    · exact ec1.trans ec2.symm
  subst ex
  have ea: ∀k,R k w->R k m->aY M pp k=aY M pz k:=fun k kw=>
   let H:=eN M (P:=fun k=>R k m → ∀u,au R pp k u->au R pz k u)
    (bz (b8 M (a6 0) (bH m)) (b7 (bz (bw M (bH pp) (a6 1) (a6 0)) (bw M (bH pz) (a6 1) (a6 0)))))
    (fun zm u mu=>by
     rw [(aW M vH zm).mp mu,a1, ← a2];exact(aV M xy zm).2)
    (fun j hj ih yZ u mu=>by
     have jm:R j m:= (bA M s1.1).2.1 _ j yZ
      ((a5 M ⟨w,hj⟩).mpr (aU rfl))
     have ej:= (aW M xy jm).mp (ih jm _ (aV M vH jm).2)
     rw [(aW M vH yZ).mp mu,(as j hj yZ).1,ej, ← (as j hj yZ).2];exact(aV M xy yZ).2) k kw
   fun km=> (aW M xy km).mp (H km _ (aV M vH km).2)
  exact⟨dV M (bP M vH) (bP M xy) ((bq M vH).trans (bq M xy).symm) fun k km=>by
    rw [bq M vH]at km;exact ea k (cH M m k s1.1 km) km,rfl⟩
 have DB:cR R (fun N=>DA (N 0) (N 1) (N 2) (N 3)):=by
  have Nm: ∀ (a b c:Nat),cR R (fun N=>N c=dL M (N a) (N b)):=fun a b c=>
   cN (bD (d6 (dT a b) (lj c b)) (d6 (kk (dT a b)) (lj c a))) fun N _=>by
     dsimp [dL];by_cases h:R (N a) (N b)
     · rw [bG h];exact⟨fun⟨p,_⟩=>p h,fun e=> ⟨fun _=>e,fun n=>aD (n h)⟩⟩
     · rw [bQ h];exact⟨fun⟨_,q⟩=>q h,fun e=> ⟨fun p=>aD (h p),fun _=>e⟩⟩
  exact cN (bT (bT (bT (bT (bT (bT (bT (bD (ly M 6) (bD (dT 9 6) (bD (bT (bD (k7 M 3 0) (dT 0 10)))
    (bD (ju 9 5) (bD (ju 5 4) (bD (ju 4 3) (bD (iX M 6 2) (bD (kq M 3 1 0 8)
      (bD (ee 9 (bT (bD (jp 0) (cF 2 1 0)))) (bD (cF 0 9 7) (bD (cF 0 5 10) (bD (cF 0 4 9)
        (bD (bT (bD (jp 0) (cF 2 0 3))) (ee 6 (bT (bD (ju 1 0) (d6 (dT 0 5)
          (bT (bT (bT (bT (bT (bD (cF 8 6 4) (bD (iX M 4 3) (bD (cF 7 5 2)
            (bD (nC M 2 1) (bD (ju 1 0)
             (bT (bD (Nm 4 1 0) (cF 9 6 0)))))))))))))))))))))))))))))))))))))
   fun N _=>⟨fun⟨_,_,_,_,_,_,_,_,_,_,α,_,x,_,ew,Bm,⟨_,_,e3,m3⟩,
     sb1,sb2,sm,⟨_,eaw⟩,⟨hst,yl⟩,hxk,mxB,mxb1,mxb2,⟨_,_,he,Ay⟩,hast⟩=>by
     dsimp [ca]at ew Bm e3 m3 sb1 sb2 sm eaw hst yl hxk mxB mxb1 mxb2 he Ay hast
     subst ew;rw [e3]at m3;rcases(bN M ⟨w,Bm⟩).mp sb1 with rfl
     rcases(bN M ⟨w,br M Bm⟩).mp sb2 with rfl;rcases(bN M ⟨w,br M (br M Bm)⟩).mp sm with rfl
     subst eaw;rw [(di M _).mp he]at Ay;obtain⟨_,_,fα⟩:=hst.2.1;obtain⟨_,_,fx⟩:=hst.2.2.1
     have qr:=br M Bm;have qt:=br M qr;have hm:=br M qt;have om:=bA M hm
     have v8:R (bf M (bf M (N 2))) _:= (a5 M ⟨w,qt⟩).mpr (aU rfl)
     have v7:=om.2.1 _ _ v8 ((a5 M ⟨w,qr⟩).mpr (aU rfl))
     have AO:=om.2.1 _ _ v7 ((a5 M ⟨w,Bm⟩).mpr (aU rfl))
     have zm:=om.2.1 _ _ AO ((bA M Bm).2.1 _ _ m3 (cJ M (a:=0) (b:=3) (by omega)))
     refine⟨Bm,m3,α,x,hst,fun k hk=>?_,((aW M fx AO).mp mxB).symm,((aW M fx v7).mp mxb1).symm,
      ((aW M fx v8).mp mxb2).symm,((aW M fα zm).mp Ay).symm,fun k kw rG=>?_,yl⟩
     · obtain⟨e,_,Nn,me⟩:=hxk k hk;rw [(di M e).mp Nn]at me
       exact((aW M fx (om.2.1 _ k AO hk)).mp me).symm
     · obtain⟨sk,_,hsk,H⟩:=hast k kw;rcases(bN M ⟨w,kw⟩).mp hsk with rfl
       rcases H rG with⟨_,_,_,_,_,_,_,_,_,_,Np,⟨_,HN⟩,mxk,Nq,hsmv,_,_,eu,mu⟩
       have km:=om.2.1 _ k rG ((a5 M ⟨w,kw⟩).mpr (aU rfl))
       rcases(aW M fα km).mp Np with rfl;subst HN;rcases(aW M fx rG).mp mxk with rfl;subst Nq
       rcases(bN M (dZ M ⟨_,(aV M fx rG).1⟩).1.1).mp hsmv with rfl
       exact((aW M fα rG).mp mu).symm.trans eu,fun⟨Bm,m3,α,x,hst,hxk,xB,yX,yY,a0,hast,yl⟩=>by
      obtain⟨_,_,fα⟩:=hst.2.1;obtain⟨_,_,fx⟩:=hst.2.2.1;have qr:=br M Bm;have qt:=br M qr
      have hm:=br M qt;have om:=bA M hm
      have v8:R (bf M (bf M (N 2))) _:= (a5 M ⟨w,qt⟩).mpr (aU rfl)
      have v7:=om.2.1 _ _ v8 ((a5 M ⟨w,qr⟩).mpr (aU rfl))
      have AO:=om.2.1 _ _ v7 ((a5 M ⟨w,Bm⟩).mpr (aU rfl))
      have zm:=om.2.1 _ _ AO ((bA M Bm).2.1 _ _ m3 (cJ M (a:=0) (b:=3) (by omega)))
      have mF: ∀ {f d r k y},ay R f d r->R k d->aY M f k=y->au R f k y:=
       fun hf hk e=>by have q:= (aV M hf hk).2;rwa [e]at q
      exact⟨_,bK M,_,⟨w,qr⟩,_,⟨w,qt⟩,_,⟨w,hm⟩,_,(cq M (d1 M)).1.1,α,fα.1,x,fx.1,
       rfl,Bm,⟨_,bb M 3,rfl,m3⟩,(bN M ⟨w,Bm⟩).mpr rfl,(bN M ⟨w,qr⟩).mpr rfl,
       (bN M ⟨w,qt⟩).mpr rfl,⟨d1 M,rfl⟩,⟨hst,yl⟩,
       fun k hk=> ⟨_,bn M,bE M,mF fx (om.2.1 _ k AO hk) (hxk k hk)⟩,
       mF fx AO xB,mF fx v7 yX,mF fx v8 yY,⟨_,bn M,bE M,mF fα zm a0⟩,
       fun k kw=> ⟨_,⟨w,br M kw⟩,(bN M ⟨w,kw⟩).mpr rfl,fun rG=>by
        have km:=om.2.1 _ k rG ((a5 M ⟨w,kw⟩).mpr (aU rfl))
        have ok:= (hst.2.2.2.1 k km).1;have sx:=aV M fx rG;have omv:= (dZ M ⟨_,sx.1⟩).1
        have onx:= (eE M (cq M ok).1 (bR M omv)).1
        exact⟨_,ok.1,_,(cq M ok).1.1,_,⟨_,sx.1⟩,_,omv.1,
         _,cp M omv.1,(aV M fα km).2,⟨ok,rfl⟩,sx.2,rfl,
         (bN M omv.1).mpr rfl,_,onx.1,rfl,mF fα rG (hast k kw rG)⟩⟩⟩⟩
 obtain⟨AP,HO⟩:=DB;let θ:=mI (gX AP) AP
 have hθ: ∀N,(∀k,aq R (N k))->(kb R θ N↔DA (N 0) (N 1) (N 2) (N 3)):=lP M (gX AP) HO
 have Nr: ∀ {v},aN v θ->v<4:=fun{v} fv=>by
  obtain⟨f0,nb⟩:=lO (gX AP) AP fv;have lt:v<gX AP:=aB fun h=>hN AP (by omega) f0;omega
 obtain⟨b0,D1,HP⟩:=lw M vK.2.2.2.1;let B:=dL M (be M 4) b0
 obtain⟨oB,l4,HQ⟩:=eE M (bA M (bm M 4)) (bA M D1)
 have hB:R B w:=by
  dsimp [B,dL];by_cases c:R (be M 4) b0
  · rw [bG c];exact D1
  · rw [bQ c];exact bm M 4
 have DC:R (be M 3) B:=gf M oB (cJ M (a:=3) (b:=4) (by omega)) l4
 let b1:=bf M B;let b2:=bf M b1;let m:=bf M b2;have qr:=br M hB;have qt:=br M qr;have hm:=br M qt
 have ob1:=bA M qr;have ob2:=bA M qt;have om:=bA M hm;have v8:R b2 m:= (a5 M ⟨w,qt⟩).mpr (aU rfl)
 have v7:R b1 m:=om.2.1 b2 b1 v8 ((a5 M ⟨w,qr⟩).mpr (aU rfl))
 have Bm:R B m:=om.2.1 b1 B v7 ((a5 M ⟨w,hB⟩).mpr (aU rfl));have JV:R (be M 3) m:=om.2.1 B _ Bm DC
 let n0:=be M 0;let n1:=be M 1;let n2:=be M 2;let n3:=be M 3;have wn: ∀k,R (be M k) w:=bm M
 let DD:=iv M (be M 4) (ng M (jQ M (be M 4) n2));let JW:=oY M n2 (nh M (l7 M n2 b2) (iV M m θ))
 let DE:=nh M (l7 M n0 B) (nh M (l7 M n3 b1) (nh M JW (nh M DD K.satCode)))
 let delta:=ng M (oY M n0 (oY M n1 (oY M n2 (oY M n3 DE))));have AQ:=dM M hm θ
 have vP:aF R DD:=j6 M (wn 4) (dK M (dp M (wn 4) (wn 2)))
 have Bj:aF R JW:=gu M (wn 2) (gB M (c7 M (wn 2) qt) AQ)
 have yt:aF R DE:=gB M (c7 M (wn 0) hB)
  (gB M (c7 M (wn 3) qr) (gB M Bj (gB M vP vK.2.2.2.1)))
 have Ns:aF R delta:=dK M
  (gu M (wn 0) (gu M (wn 1) (gu M (wn 2) (gu M (wn 3) yt))))
 have oc:=d5 M
 have ti: ∀ {v a},aF R a->(aK R v (ng M a)↔aK R v a):=fun fa=> (oc.2.2.2.1 _ _ _ fa (hW M)).trans
   ⟨fun o=>o.elim id fun h=>aD (oc.2.2.1 _ h),aR⟩
 have t7: ∀ {v a b},aF R a->aF R b →
  (aK R v (nh M a b)->aK R v a∨aK R v b):=
  fun fa fb h=> ((oc.2.2.2.1 _ _ _ fa (dK M fb)).mp ((ti (gg M fa
   (dK M fb))).mp h)).imp_right (ti fb).mp
 have xi: ∀ {v i a},R i w->aF R a →
  (aK R v (oY M i a)->v≠i∧aK R v a):=fun{v i a} hi fa h=>by
  obtain⟨_,ne,f⟩:= (oc.2.2.2.2 v i _ hi (dK M fa)).mp ((ti (j6 M hi (dK M fa))).mp h)
  exact⟨ne,(ti fa).mp f⟩
 have HR: ∀v,aK R v delta->R v m:=fun v fv=>by
  have f0:= (ti (gu M (wn 0) (gu M (wn 1) (gu M (wn 2) (gu M (wn 3) yt))))).mp fv
  obtain⟨vO,f1⟩:=xi (wn 0) (gu M (wn 1) (gu M (wn 2) (gu M (wn 3) yt))) f0
  obtain⟨Nt,f2⟩:=xi (wn 1) (gu M (wn 2) (gu M (wn 3) yt)) f1
  obtain⟨Nu,f3⟩:=xi (wn 2) (gu M (wn 3) yt) f2;obtain⟨JX,f4⟩:=xi (wn 3) yt f3
  have Bk:=gB M vP vK.2.2.2.1;have vQ:=gB M Bj Bk
  rcases t7 (c7 M (wn 0) hB) (gB M (c7 M (wn 3) qr) vQ) f4 with h|h
  · exact((oc.2.1 v n0 B (wn 0) hB).mp h).elim (fun e=>aD (vO e)) (· ▸ Bm)
  · rcases t7 (c7 M (wn 3) qr) vQ h with h|h
    · exact((oc.2.1 v n3 b1 (wn 3) qr).mp h).elim (fun e=>aD (JX e)) (· ▸ v7)
    · rcases t7 Bj Bk h with h|h
      · obtain⟨DF,h'⟩:=xi (wn 2) (gB M (c7 M (wn 2) qt) AQ) h
        rcases t7 (c7 M (wn 2) qt) AQ h' with h2|h2
        · exact((oc.2.1 v n2 b2 (wn 2) qt).mp h2).elim (fun e=>aD (DF e)) (· ▸ v8)
        · obtain⟨k,fk,ek⟩:=gD M hm θ h2;have kl:k<4:=Nr fk;dsimp [eO]at ek;rw [if_pos kl]at ek
          match k with
          | 0=>exact aD (vO ek)|1=>exact aD (Nt ek)
          | 2=>exact aD (DF ek)|3=>exact aD (JX ek)
          | d+4=>omega
      · rcases t7 vP vK.2.2.2.1 h with h|h
        · obtain⟨_,Nv,h'⟩:= (oc.2.2.2.2 v _ _ (wn 4) (dK M (dp M (wn 4) (wn 2)))).mp h
          rcases(oc.1 v _ n2 (wn 4) (wn 2)).mp ((ti (dp M (wn 4) (wn 2))).mp h') with e|e
          · exact aD (Nv e)
          · exact aD (Nu e)
        · exact om.2.1 B v Bm (gf M oB (HP v h) HQ)
 obtain⟨sd,ssd,Nw⟩:=AN Ns hm HR
 obtain⟨α,x,hst,xk,xB,yX,yY,a0,Bi⟩:=mJ M hB DC ⟨_,ssd.1⟩ vK.2.2.2.2.1;let A0:=dw M m α x
 have sA0:IsStruct R (jL M) A0:= (e5 M hst).1;obtain⟨Nx,HS⟩:=o7 M sA0
 obtain⟨N,yq,g1,g2⟩:=kH M hm hst.2.2.1;have iff1:=Nw α x A0 Nx hst HS N yq g1 g2
 have nb: ∀k,k<4->be M k≠B∧be M k≠b1∧be M k≠b2:=fun k hk=>by
  have kB:R (be M k) B:=by
   rcases(show k<3∨k=3 by omega) with l|rfl
   · exact oB.2.1 _ _ DC (cJ M l)
   · exact DC
  have JY:R (be M k) b1:=ob1.2.1 B _ ((a5 M ⟨w,hB⟩).mpr (aU rfl)) kB
  have Ny:R (be M k) b2:=ob2.2.1 b1 _ ((a5 M ⟨w,qr⟩).mpr (aU rfl)) JY
  exact⟨fun e=>ch M B (e ▸ kB),fun e=>ch M b1 (e ▸ JY),fun e=>ch M b2 (e ▸ Ny)⟩
 have nn: ∀ {a b:Nat},a≠b->be M a≠be M b:=fun ne e=>ne (g6 M e);have Bk:=gB M vP vK.2.2.2.1
 have vQ:=gB M Bj Bk;have y4:=gB M (c7 M (wn 3) qr) vQ;have HT:=gu M (wn 3) yt
 have HU:=gu M (wn 2) HT;have HV:=gu M (wn 1) HU
 have HW:i7 M delta N↔ ¬ModelsSentence R K A0 sd:=by
  refine(j7 M (gu M (wn 0) HV) yq).trans (not_congr ?_)
  refine⟨fun H=>?_,fun⟨e,he,hmK⟩=>?_⟩
  · obtain⟨u0,Nz,H⟩:= (jY M (wn 0) HV yq).mp H;obtain⟨v0,e0,o0⟩:=b4 M yq (wn 0) Nz
    obtain⟨u1,NA,H⟩:= (jY M (wn 1) HU v0).mp H;obtain⟨v1,e1,o1⟩:=b4 M v0 (wn 1) NA
    obtain⟨u2,NB,H⟩:= (jY M (wn 2) HT v1).mp H;obtain⟨v2,e2,o2⟩:=b4 M v1 (wn 2) NB
    obtain⟨u3,NC,H⟩:= (jY M (wn 3) yt v2).mp H;obtain⟨v3,e3,o3⟩:=b4 M v2 (wn 3) NC
    have r0:aY M _ n0=u0:=
     (o3 n0 (wn 0) (nn (by omega))).trans ((o2 n0 (wn 0) (nn (by omega))).trans
      ((o1 n0 (wn 0) (nn (by omega))).trans e0))
    have r1:aY M _ n1=u1:=
     (o3 n1 (wn 1) (nn (by omega))).trans ((o2 n1 (wn 1) (nn (by omega))).trans e1)
    have r2:aY M _ n2=u2:= (o3 n2 (wn 2) (nn (by omega))).trans e2
    have rB:aY M _ B=sd:=
     (o3 B hB (nb 3 (by omega)).1.symm).trans ((o2 B hB (nb 2 (by omega)).1.symm).trans
      ((o1 B hB (nb 1 (by omega)).1.symm).trans
       ((o0 B hB (nb 0 (by omega)).1.symm).trans ((g1 B Bm).trans xB))))
    have rb1:aY M _ b1=K.param:=
     (o3 b1 qr (nb 3 (by omega)).2.1.symm).trans ((o2 b1 qr (nb 2 (by omega)).2.1.symm).trans
      ((o1 b1 qr (nb 1 (by omega)).2.1.symm).trans
       ((o0 b1 qr (nb 0 (by omega)).2.1.symm).trans ((g1 b1 v7).trans yX))))
    have HX:aY M _ b2=B:=
     (o3 b2 qt (nb 3 (by omega)).2.2.symm).trans ((o2 b2 qt (nb 2 (by omega)).2.2.symm).trans
      ((o1 b2 qt (nb 1 (by omega)).2.2.symm).trans
       ((o0 b2 qt (nb 0 (by omega)).2.2.symm).trans ((g1 b2 v8).trans yY))))
    obtain⟨c0,H⟩:= (jo M (c7 M (wn 0) hB) y4 v3).mp H
    obtain⟨c3,H⟩:= (jo M (c7 M (wn 3) qr) vQ v3).mp H;obtain⟨cI,H⟩:= (jo M Bj Bk v3).mp H
    obtain⟨cE,cK⟩:= (jo M vP vK.2.2.2.1 v3).mp H
    have JZ:u0=sd:=r0.symm.trans (((iJ M (wn 0) hB v3).mp c0).trans rB)
    have J1:u3=K.param:=e3.symm.trans (((iJ M (wn 3) qr v3).mp c3).trans rb1)
    have ND:u2=bg M:= (di M u2).mp fun z mz=>by
     obtain⟨v4,e4,o4⟩:=b4 M v3 (wn 4) ⟨u2,mz⟩
     have nm:= (j7 M (dp M (wn 4) (wn 2)) v4).mp
      ((iW M (wn 4) (dK M (dp M (wn 4) (wn 2))) v3).mp cE z ⟨u2,mz⟩)
     exact nm ((jl M (wn 4) (wn 2) v4).mpr (by rw [e4,o4 n2 (wn 2) (nn (by omega)),r2];exact mz))
    obtain⟨w2,NF,NG⟩:= (jY M (wn 2) (gB M (c7 M (wn 2) qt) AQ) v3).mp cI
    obtain⟨vw,ew,ow⟩:=b4 M v3 (wn 2) NF;obtain⟨NH,cS⟩:= (jo M (c7 M (wn 2) qt) AQ vw).mp NG
    have NI:w2=B:=ew.symm.trans (((iJ M (wn 2) qt vw).mp NH).trans
     ((ow b2 qt (nb 2 (by omega)).2.2.symm).trans HX))
    have J2:= (hθ _ fun k=>g3 M vw (du M hm k)).mp
     ((h9 M hm JV θ vw).mp cS)
    have Bl:aY M _ (eO M m 0)=sd:= (ow n0 (wn 0) (nn (by omega))).trans (r0.trans JZ)
    have NJ:aY M _ (eO M m 1)=u1:= (ow n1 (wn 1) (nn (by omega))).trans r1
    have NK:aY M _ (eO M m 2)=B:=ew.trans NI
    have NL:aY M _ (eO M m 3)=K.param:=(ow n3 (wn 3) (nn (by omega))).trans (e3.trans J1)
    rw [Bl,NJ,NK,NL]at J2;obtain⟨_,_,ul,x',hst',NM,NN,HY,HZ,NP,H0,NQ⟩:=J2
    obtain⟨rfl,rfl⟩:=HL hB hst' hst (fun k hk=> ⟨NM k hk,xk k hk⟩)
     NN xB HY yX HZ yY NP a0 (fun k kw hk=> ⟨H0 k kw hk,Bi k kw hk⟩)
    obtain⟨ve,f0,f1,f2,f3,fo⟩:=i8 M ⟨_,ssd.1⟩ sA0.1 (bn M) vK.2.2.2.2.1
    refine⟨bg M,bE M,(kQ M ⟨_,ssd.1⟩ sA0.1
     (bn M) vK.2.2.2.2.1).mpr ((lX M vK.2.2.2.1 v3 ve fun v fv=>?_).mp cK)⟩
    have vB:R v B:=gf M oB (HP v fv) HQ;have xj:= (bM M v).mp fv.1
    by_cases AR:v=n0;· subst AR;exact(r0.trans JZ).trans f0.symm
    by_cases AU:v=n1;· subst AU;exact(r1.trans NQ).trans f1.symm
    by_cases AV:v=n2;· subst AV;exact(r2.trans ND).trans f2.symm
    by_cases AW:v=n3;· subst AW;exact(e3.trans J1).trans f3.symm
    exact((o3 v xj AW).trans ((o2 v xj AV).trans ((o1 v xj AU).trans
     ((o0 v xj AR).trans ((g1 v (om.2.1 B v Bm vB)).trans (xk v vB)))))).trans
     (fo v xj fun k hk=>by
      match k with
      | 0=>exact AR|1=>exact AU|2=>exact AV|3=>exact AW
      | d+4=>omega).symm
  · rw [(di M e).mp he]at hmK;obtain⟨v0,e0,o0⟩:=b4 M yq (wn 0) ⟨_,ssd.1⟩
    obtain⟨v1,e1,o1⟩:=b4 M v0 (wn 1) sA0.1;obtain⟨v2,e2,o2⟩:=b4 M v1 (wn 2) (bn M)
    obtain⟨v3,e3,o3⟩:=b4 M v2 (wn 3) vK.2.2.2.2.1
    have r0:aY M _ n0=sd:=
     (o3 n0 (wn 0) (nn (by omega))).trans ((o2 n0 (wn 0) (nn (by omega))).trans
      ((o1 n0 (wn 0) (nn (by omega))).trans e0))
    have r1:aY M _ n1=A0:=
     (o3 n1 (wn 1) (nn (by omega))).trans ((o2 n1 (wn 1) (nn (by omega))).trans e1)
    have r2:aY M _ n2=bg M:= (o3 n2 (wn 2) (nn (by omega))).trans e2
    have rB:aY M _ B=sd:=
     (o3 B hB (nb 3 (by omega)).1.symm).trans ((o2 B hB (nb 2 (by omega)).1.symm).trans
      ((o1 B hB (nb 1 (by omega)).1.symm).trans
       ((o0 B hB (nb 0 (by omega)).1.symm).trans ((g1 B Bm).trans xB))))
    have rb1:aY M _ b1=K.param:=
     (o3 b1 qr (nb 3 (by omega)).2.1.symm).trans ((o2 b1 qr (nb 2 (by omega)).2.1.symm).trans
      ((o1 b1 qr (nb 1 (by omega)).2.1.symm).trans
       ((o0 b1 qr (nb 0 (by omega)).2.1.symm).trans ((g1 b1 v7).trans yX))))
    have HX:aY M _ b2=B:=
     (o3 b2 qt (nb 3 (by omega)).2.2.symm).trans ((o2 b2 qt (nb 2 (by omega)).2.2.symm).trans
      ((o1 b2 qt (nb 1 (by omega)).2.2.symm).trans
       ((o0 b2 qt (nb 0 (by omega)).2.2.symm).trans ((g1 b2 v8).trans yY))))
    refine(jY M (wn 0) HV yq).mpr ⟨sd,⟨_,ssd.1⟩,(jY M (wn 1) HU v0).mpr ⟨A0,sA0.1,
     (jY M (wn 2) HT v1).mpr ⟨bg M,bn M,(jY M (wn 3) yt v2).mpr ⟨K.param,vK.2.2.2.2.1,
     (jo M (c7 M (wn 0) hB) y4 v3).mpr ⟨(iJ M (wn 0) hB v3).mpr (r0.trans rB.symm),
     (jo M (c7 M (wn 3) qr) vQ v3).mpr ⟨(iJ M (wn 3) qr v3).mpr (e3.trans rb1.symm),
     (jo M Bj Bk v3).mpr ⟨?_,(jo M vP vK.2.2.2.1 v3).mpr ⟨?_,?_⟩⟩⟩⟩⟩⟩⟩⟩
    · obtain⟨vw,ew,ow⟩:=b4 M v3 (wn 2) ⟨w,hB⟩
      refine(jY M (wn 2) (gB M (c7 M (wn 2) qt) AQ) v3).mpr ⟨B,⟨w,hB⟩,
       (jo M (c7 M (wn 2) qt) AQ vw).mpr ⟨(iJ M (wn 2) qt vw).mpr (ew.trans
         ((ow b2 qt (nb 2 (by omega)).2.2.symm).trans HX).symm),
         (h9 M hm JV θ vw).mpr ((hθ _ fun k=>g3 M vw (du M hm k)).mpr ?_)⟩⟩
      have s0:aY M _ (eO M m 0)=sd:= (ow n0 (wn 0) (nn (by omega))).trans r0
      have s1:aY M _ (eO M m 1)=A0:= (ow n1 (wn 1) (nn (by omega))).trans r1
      have s2:aY M _ (eO M m 2)=B:=ew
      have s3:aY M _ (eO M m 3)=K.param:= (ow n3 (wn 3) (nn (by omega))).trans e3;rw [s0,s1,s2,s3]
      exact⟨hB,DC,α,x,hst,xk,xB,yX,yY,a0,Bi,rfl⟩
    · refine(iW M (wn 4) (dK M (dp M (wn 4) (wn 2))) v3).mpr fun z sz=>
       (j7 M (dp M (wn 4) (wn 2)) (b4 M v3 (wn 4) sz).1).mpr fun mz=>?_
      obtain⟨v4,e4,o4⟩:=b4 M v3 (wn 4) sz;have h:= (jl M (wn 4) (wn 2) v4).mp mz
      rw [e4,o4 n2 (wn 2) (nn (by omega)),r2]at h;exact bE M z h
    · obtain⟨ve,f0,f1,f2,f3,fo⟩:=i8 M ⟨_,ssd.1⟩ sA0.1 (bn M) vK.2.2.2.2.1
      exact(lX M vK.2.2.2.1 ve v3 fun v fv=>by
       have vB:R v B:=gf M oB (HP v fv) HQ;have xj:= (bM M v).mp fv.1
       by_cases AR:v=n0;· subst AR;exact f0.trans r0.symm
       by_cases AU:v=n1;· subst AU;exact f1.trans r1.symm
       by_cases AV:v=n2;· subst AV;exact f2.trans r2.symm
       by_cases AW:v=n3;· subst AW;exact f3.trans e3.symm
       exact(fo v xj fun k hk=>by
        match k with
        | 0=>exact AR|1=>exact AU|2=>exact AV|3=>exact AW
        | d+4=>omega).trans
        ((o3 v xj AW).trans ((o2 v xj AV).trans ((o1 v xj AU).trans
         ((o0 v xj AR).trans ((g1 v (om.2.1 B v Bm vB)).trans (xk v vB)))))).symm).mp
       ((kQ M ⟨_,ssd.1⟩ sA0.1 (bn M) vK.2.2.2.2.1).mp hmK)
 have hiff:ModelsSentence R K A0 sd↔ ¬ModelsSentence R K A0 sd:=iff1.trans HW
 have hn: ¬ModelsSentence R K A0 sd:=fun h=>hiff.mp h h;exact hn (hiff.mpr hn)
end Sec4
noncomputable section Sec5
variable {U:Type} {R:U->U->Prop}
private def i0(D:U)(R:U->U->Prop):ah->(Nat->U)->Prop
 | Formula.mem i j,N=>R (N i) (N j)
 | Formula.eq i j,N=>N i=N j
 | Formula.bot,_=>False
 | Formula.imp Z ψ,N=>i0 D R Z N->i0 D R ψ N
 | Formula.all i Z,N=> ∀a,R a D->i0 D R Z (updateEnv N i a)
private theorem o8{D:U}{Z ψ:ah}{N:Nat->U}:i0 D R (for_ Z ψ) N↔ (i0 D R Z N∨i0 D R ψ N):=
 ⟨fun h=>Classical.byCases aR (aU ∘ h),fun h n=>h.elim (fun p=>aD (n p)) id⟩
private theorem gq{D:U}{Z ψ:ah}{N:Nat->U}:i0 D R (al Z ψ) N↔ (i0 D R Z N∧i0 D R ψ N):=
 ⟨fun h=> ⟨aB fun n=>h fun p _=>n p,aB fun n=>h fun _ q=>n q⟩,fun⟨p,q⟩ h=>h p q⟩
private theorem lB{D:U}{Z ψ:ah}{N:Nat->U}:i0 D R (fiff Z ψ) N↔ (i0 D R Z N↔i0 D R ψ N):=
 gq.trans ⟨fun⟨a,b⟩=> ⟨a,b⟩,fun⟨a,b⟩=> ⟨a,b⟩⟩
private theorem i9{D:U}{i:Nat}{Z:ah}{N:Nat->U}:
 i0 D R (an i Z) N↔ ∃a,R a D∧i0 D R Z (updateEnv N i a):=
 ⟨fun h=>aB fun n=>h fun a ha p=>n ⟨a,ha,p⟩,fun⟨a,ha,p⟩ h=>h a ha p⟩
private theorem gU{D:U}{x w:Nat}{N:Nat->U}(p3:x≠w):i0 D R (aj x w) N↔ ∃Y,R Y D∧R (N x) Y:=
 i9.trans (aJ fun _=>aG fun _=>by simp [i0,updateEnv,p3])
private theorem kr{M:bi U R}{κ a b p:U}(hl:dn M κ){ia ib ip iz:Nat} {N:Nat->U}
 (ha:ia≠iz) (hb:ib≠iz) (hp:ip≠iz) (ea:N ia=a) (eb:N ib=b) (ep:N ip=p)
 (ma:R a (dk M (cG M κ))) (mb:R b (dk M (cG M κ))) (mp:R p (dk M (cG M κ))):
 i0 (dk M (cG M κ)) R (fIsUnordPair ia ib ip iz) N↔(R a (cG M κ)∧R b (cG M κ)∧p=gr M a b):=by
 let M0:=cG M κ;have s0:=cs M hl.1;let M1:=dk M M0
 have xF: ∀ {x},R x M0->R x M1:=fun{x} hx=>(cc M s0).mpr ⟨⟨M0,hx⟩,fun _ h=>cz M hl.1 _ _ hx h⟩
 have xG: ∀ {x Y},R Y M1->R x Y->R x M0:=fun{x _} hY hx=> ((cc M s0).mp hY).2 x hx
 have iff0:i0 M1 R (fIsUnordPair ia ib ip iz) N↔ ∀z,R z M1->(R z p↔ (z=a∨z=b)):=
  aI fun z=>aH fun _=>lB.trans (iff_congr (by simp [i0,updateEnv,hp,ep])
    (o8.trans (by simp [i0,updateEnv,ha,hb,ea,eb])))
 refine iff0.trans ⟨fun H=>?_,fun⟨a0,b0,e⟩ z _=>e ▸ bX M ⟨M0,a0⟩ ⟨M0,b0⟩⟩
 have a0:R a M0:=xG mp ((H a ma).mpr (aR rfl));have b0:R b M0:=xG mp ((H b mb).mpr (aU rfl))
 refine⟨a0,b0,jK M fun z=> ⟨fun zp=> (bX M ⟨M0,a0⟩ ⟨M0,b0⟩).mpr
  ((H z (xF (xG mp zp))).mp zp),fun zu=>?_⟩⟩
 rcases(bX M ⟨M0,a0⟩ ⟨M0,b0⟩).mp zu with ez|ez
 · rw [ez];exact(H a ma).mpr (aR rfl)
 · rw [ez];exact(H b mb).mpr (aU rfl)
private theorem lC{M:bi U R}{κ:U}(hl:dn M κ){ia ib ip s t z:Nat} {N:Nat->U}
 (hs:ia≠s∧ib≠s∧ip≠s) (ht:ia≠t∧ib≠t∧ip≠t∧s≠t) (hz:ia≠z∧ib≠z∧ip≠z∧s≠z∧t≠z)
 (ma:R (N ia) (dk M (cG M κ))) (mb:R (N ib) (dk M (cG M κ))) (mp:R (N ip) (dk M (cG M κ))):
 i0 (dk M (cG M κ)) R (ai ia ib ip s t z) N↔
  (R (N ia) (cG M κ)∧R (N ib) (cG M κ)∧N ip=dc M (N ia) (N ib)):=by
 let M0:=cG M κ;have s0:=cs M hl.1;let M1:=dk M M0
 have xF: ∀ {x},R x M0->R x M1:=fun{x} hx=>(cc M s0).mpr ⟨⟨M0,hx⟩,fun _ h=>cz M hl.1 _ _ hx h⟩
 refine i9.trans ⟨fun⟨sv,msv,h1⟩=>?_,fun⟨a0,b0,ep⟩=>?_⟩
 · obtain⟨tv,J3,h2⟩:=i9.mp h1;obtain⟨u1,h3⟩:=gq.mp h2;obtain⟨u2,u3⟩:=gq.mp h3
   have r1:= (kr hl hz.1 hz.1 hz.2.2.2.1
    (by simp [updateEnv,hs.1,ht.1]) (by simp [updateEnv,hs.1,ht.1])
    (by simp [updateEnv,ht.2.2.2]) ma ma msv).mp u1
   have r2:= (kr hl hz.1 hz.2.1 hz.2.2.2.2
    (by simp [updateEnv,hs.1,ht.1]) (by simp [updateEnv,hs.2.1,ht.2.1])
    (by simp [updateEnv]) ma mb J3).mp u2
   have r3:= (kr hl hz.2.2.2.1 hz.2.2.2.2 hz.2.2.1
    (by simp [updateEnv,ht.2.2.2]) (by simp [updateEnv])
    (by simp [updateEnv,hs.2.2,ht.2.2.1]) msv J3 mp).mp u3
   exact⟨r2.1,r2.2.1,r3.2.2.trans (by rw [r1.2.2,r2.2.2];rfl)⟩
 · have Bl:R (lQ M (N ia)) M0:=kh M hl a0;have Eu:R (gr M (N ia) (N ib)) M0:=gK M hl a0 b0
   refine⟨lQ M (N ia),xF Bl,i9.mpr ⟨gr M (N ia) (N ib),xF Eu,gq.mpr ⟨?_,gq.mpr ⟨?_,?_⟩⟩⟩⟩
   · exact(kr hl hz.1 hz.1 hz.2.2.2.1
      (by simp [updateEnv,hs.1,ht.1]) (by simp [updateEnv,hs.1,ht.1])
      (by simp [updateEnv,ht.2.2.2]) ma ma (xF Bl)).mpr ⟨a0,a0,rfl⟩
   · exact(kr hl hz.1 hz.2.1 hz.2.2.2.2
      (by simp [updateEnv,hs.1,ht.1]) (by simp [updateEnv,hs.2.1,ht.2.1])
      (by simp [updateEnv]) ma mb (xF Eu)).mpr ⟨a0,b0,rfl⟩
   · exact(kr hl hz.2.2.2.1 hz.2.2.2.2 hz.2.2.1
      (by simp [updateEnv,ht.2.2.2]) (by simp [updateEnv])
      (by simp [updateEnv,hs.2.2,ht.2.2.1]) (xF Bl) (xF Eu) mp).mpr ⟨Bl,Eu,ep⟩
private def ks(M:bi U R)(M1 E1 X S:U):Prop:=aq R S∧(∀z,R z S → ∃Z r,R Z X∧R r E1∧z=dc M Z r)∧
 (∀i j r,R i (a4 M)->R j (a4 M)->R (jQ M i j) X->R r E1 →
  (au R S (jQ M i j) r↔R (aY M r i) (aY M r j)))∧
 (∀i j r,R i (a4 M)->R j (a4 M)->R (l7 M i j) X->R r E1 → (au R S (l7 M i j) r↔aY M r i=aY M r j))∧
 (∀r,R (jz M) X->R r E1 → ¬au R S (jz M) r)∧(∀a b r,R a X->R b X->R (hV M a b) X->R r E1 →
  (au R S (hV M a b) r↔ (au R S a r->au R S b r)))∧
 (∀i a r,R i (a4 M)->R a X->R (iv M i a) X->R r E1 →
  (au R S (iv M i a) r↔ ∀z,R z M1->au R S a (cY M r i z)))
private theorem nR(M:bi U R)(M1:U)(s8:aq R M1){x s: (Nat->U)->U} (hx:c9 x) (hs:c9 s):
 cr M (fun N=>ks M M1 (bV M (a4 M) M1) (x N) (s N)):=by
 let w:=a4 M;let E1:=bV M w M1;have sX:=bO hx;have sS:=bO hs;have NR:=bO sX;have NS:=bO sS
 have DG:=bO NR;have NT:=bO NS;have s4X:=bO DG;have AY:=bO NT
 have mE: ∀ {f r u: (Nat->U)->U},c9 f->c9 r->c9 u->_:=fun hf hr hu=>bw M hf hr hu
 have NU: ∀ {r i z r': (Nat->U)->U},c9 r->c9 i->c9 z->c9 r' →
  cr M (fun N=>R (r' N) E1∧au R (r' N) (i N) (z N)∧
   ∀j,R j w->j≠i N → ∀a,au R (r N) j a->au R (r' N) j a):=
  fun hr hi hz tF=>bC (b8 M tF (bH E1)) (bC (bw M tF hi hz)
   (ci M (bH w) (bz (eG (dX M (a6 0) (bO hi))) (b7 (bz (bw M (bO (bO hr)) (a6 1) (a6 0))
     (bw M (bO (bO tF)) (a6 1) (a6 0)))))))
 have yu: ∀ {r i z r'},R r E1->R i w->R z M1 →
  ((R r' E1∧au R r' i z∧ ∀j,R j w->j≠i → ∀a,au R r j a->au R r' j a)↔
   r'=cY M r i z):=fun{r i z r'} hr hi hz=>by
  have fr:= (bl M (bK M) s8).mp hr;obtain⟨fu,u1,u2⟩:=fS M fr hi hz
  refine⟨fun⟨tF,mi,mo⟩=>?_,fun e=>e ▸ ⟨(bl M (bK M) s8).mpr fu,
   (by have h:= (aV M fu hi).2;rwa [u1]at h),fun j hj ne a ma=>
    ((aW M fr hj).mp ma).symm ▸ (by have h:= (aV M fu hj).2;rwa [u2 j hj ne]at h)⟩⟩
  have xl:= (bl M (bK M) s8).mp tF
  exact dV M (bP M xl) (bP M fu) ((bq M xl).trans (bq M fu).symm) fun j hj=>by
    rw [bq M xl]at hj
    by_cases ji:j=i
    · subst ji;exact((aW M xl hj).mp mi).symm.trans u1.symm
    · exact((aW M xl hj).mp (mo j hj ji _ (aV M fr hj).2)).symm.trans (u2 j hj ji).symm
 refine ck (bC (d8 M hs) (bC (ci M hs (cX M sX (cX M (bH E1) (dJ M (a6 1) (a6 0) (a6 2))))) (bC
   (ci M (bH w) (ci M (bH w) (ci M (bH E1) (ci M DG (bz (eR M 0 (a6 3) (a6 2) (a6 0))
     (gw (mE AY (a6 0) (a6 1)) (cX M (bH M1) (cX M (bH M1) (bC (bw M (a6 3) (a6 5) (a6 1))
        (bC (bw M (a6 3) (a6 4) (a6 0)) (b8 M (a6 1) (a6 0))))))))))))
   (bC (ci M (bH w) (ci M (bH w) (ci M (bH E1) (ci M DG (bz (eR M 1 (a6 3) (a6 2) (a6 0))
      (gw (mE AY (a6 0) (a6 1)) (cX M (bH M1) (cX M (bH M1) (bC (bw M (a6 3) (a6 5) (a6 1))
         (bC (bw M (a6 3) (a6 4) (a6 0)) (dX M (a6 1) (a6 0))))))))))))
    (bC (ci M (bH E1) (bz (b8 M (bH (jz M)) sX) (eG (mE sS (bH (jz M)) (a6 0))))) (bC
      (ci M hx (ci M sX (ci M (bH E1) (ci M DG (bz (eR M 3 (a6 3) (a6 2) (a6 0))
        (gw (mE AY (a6 0) (a6 1)) (bz (mE AY (a6 3) (a6 1)) (mE AY (a6 2) (a6 1)))))))))
      (ci M (bH w) (ci M sX (ci M (bH E1) (ci M DG (bz (eR M 4 (a6 3) (a6 2) (a6 0))
        (gw (mE AY (a6 0) (a6 1)) (ci M (bH M1) (ci M (bH E1) (bz (NU (a6 3) (a6 5) (a6 1) (a6 0))
           (mE (bO (bO AY)) (a6 4) (a6 0))))))))))))))))) fun N=>?_
 refine aG fun _=>and_congr (aI fun z=>aH fun _=>⟨fun⟨Z,m1,r,m2,hp⟩=> ⟨Z,r,m1,m2,bB M hp⟩,
    fun⟨Z,r,m1,m2,e⟩=> ⟨Z,m1,r,m2,e ▸ a8 M ⟨_,m1⟩ ⟨_,m2⟩⟩⟩)
  (and_congr ?_ (and_congr ?_ (and_congr (aI fun _=> ⟨fun h m1 m2=>h m2 m1,fun h m1 m2=>h m2 m1⟩)
   (and_congr ?_ ?_))))
 · refine⟨fun H i j r hi hj mx hr=>?_,fun H i hi j hj r hr Z mx ht=>?_⟩
   · have fr:= (bl M (bK M) s8).mp hr
     exact(H i hi j hj r hr _ mx ((bh M 0 ⟨_,hi⟩ ⟨_,hj⟩).mpr rfl)).trans ⟨fun⟨a,_,b,_,ma,mb,h⟩=>
       (aW M fr hi).mp ma ▸ (aW M fr hj).mp mb ▸ h,fun h=> ⟨_,(aV M fr hi).1,_,(aV M fr hj).1,
        (aV M fr hi).2,(aV M fr hj).2,h⟩⟩
   · have fr:= (bl M (bK M) s8).mp hr;dsimp [ca]at ht mx ⊢;rw [(bh M 0 ⟨_,hi⟩ ⟨_,hj⟩).mp ht]at mx ⊢
     exact(H i j r hi hj mx hr).trans ⟨fun h=> ⟨_,(aV M fr hi).1,_,(aV M fr hj).1,
       (aV M fr hi).2,(aV M fr hj).2,h⟩,fun⟨a,_,b,_,ma,mb,h⟩=>
        (aW M fr hi).mp ma ▸ (aW M fr hj).mp mb ▸ h⟩
 · refine⟨fun H i j r hi hj mx hr=>?_,fun H i hi j hj r hr Z mx ht=>?_⟩
   · have fr:= (bl M (bK M) s8).mp hr
     exact(H i hi j hj r hr _ mx ((bh M 1 ⟨_,hi⟩ ⟨_,hj⟩).mpr rfl)).trans ⟨fun⟨a,_,b,_,ma,mb,h⟩=>
       (aW M fr hi).mp ma ▸ (aW M fr hj).mp mb ▸ h,fun h=> ⟨_,(aV M fr hi).1,_,(aV M fr hj).1,
        (aV M fr hi).2,(aV M fr hj).2,h⟩⟩
   · have fr:= (bl M (bK M) s8).mp hr;dsimp [ca]at ht mx ⊢;rw [(bh M 1 ⟨_,hi⟩ ⟨_,hj⟩).mp ht]at mx ⊢
     exact(H i j r hi hj mx hr).trans ⟨fun h=> ⟨_,(aV M fr hi).1,_,(aV M fr hj).1,
       (aV M fr hi).2,(aV M fr hj).2,h⟩,fun⟨a,_,b,_,ma,mb,h⟩=>
        (aW M fr hi).mp ma ▸ (aW M fr hj).mp mb ▸ h⟩
 · exact⟨fun H a b r ha hb mx hr=>H a ha b hb r hr _ mx ((bh M 3 ⟨_,ha⟩ ⟨_,hb⟩).mpr rfl),
    fun H a ha b hb r hr Z mx ht=>by
     dsimp [ca]at ht mx ⊢;rw [(bh M 3 ⟨_,ha⟩ ⟨_,hb⟩).mp ht]at mx ⊢;exact H a b r ha hb mx hr⟩
 · refine⟨fun H i a r hi ha mx hr=>(H i hi a ha r hr _ mx ((bh M 4 ⟨_,hi⟩ ⟨_,ha⟩).mpr rfl)).trans
     (aI fun z=>aH fun hz=>?_),fun H i hi a ha r hr Z mx ht=>?_⟩
   · have fr:= (bl M (bK M) s8).mp hr
     have re:R (cY M r i z) E1:=(bl M (bK M) s8).mpr (fS M fr hi hz).1
     exact⟨fun g=>g _ re ((yu hr hi hz).mpr rfl),fun g r' _ u=> ((yu hr hi hz).mp u).symm ▸ g⟩
   · dsimp [ca]at ht mx ⊢;rw [(bh M 4 ⟨_,hi⟩ ⟨_,ha⟩).mp ht]at mx ⊢
     exact(H i a r hi ha mx hr).trans (aI fun z=>aH fun hz=>
      ⟨fun g r' _ u=> ((yu hr hi hz).mp u).symm ▸ g,fun g=>by
       have fr:= (bl M (bK M) s8).mp hr
       exact g _ ((bl M (bK M) s8).mpr (fS M fr hi hz).1) ((yu hr hi hz).mpr rfl)⟩)
private theorem oe(M:bi U R){M1:U}(s8:aq R M1):
 let E1:=bV M (a4 M) M1
 ∃T1,aq R T1∧(∀ {i j r},R i (a4 M)->R j (a4 M)->R r E1 →
   (au R T1 (jQ M i j) r↔R (aY M r i) (aY M r j)))∧(∀ {i j r},R i (a4 M)->R j (a4 M)->R r E1 →
   (au R T1 (l7 M i j) r↔aY M r i=aY M r j))∧(∀ {r},R r E1 → ¬au R T1 (jz M) r)∧
  (∀ {a b r},aF R a->aF R b->R r E1 → (au R T1 (hV M a b) r↔ (au R T1 a r->au R T1 b r)))∧
  (∀ {i a r},R i (a4 M)->aF R a->R r E1 →
   (au R T1 (iv M i a) r↔ ∀z,R z M1->au R T1 a (cY M r i z))):=by
 intro E1;let w:=a4 M;have AZ:=cU M (bK M) s8
 have qC: ∀ {r i},R r E1->R i w->ay R r w M1:=fun hr _=>(bl M (bK M) s8).mp hr
 have H3: ∀d,R d w → ∃S,ks M M1 E1 (bJ M d) S:=by
  intro d hd
  refine(de M hd _).mp (eN M (P:=fun d=> ∀X,au R (e9 M) d X → ∃S,ks M M1 E1 X S)
   (ck (jt M (a6 0) (dS (nR M M1 s8 (a6 1) (a6 0)))) fun _=>aI fun _=>aH fun _=>
    ⟨fun⟨S,_,p⟩=> ⟨S,p⟩,fun⟨S,p⟩=> ⟨S,p.1,p⟩⟩)
   ((de M (bF M) _).mpr ?_)
   (fun k hk ih=> (de M (br M hk) _).mpr ?_) d hd)
  · let X0:=bJ M (bg M);have J4:=c6 M (bF M)
    rcases iP M (b9 M J4 AZ) (P:=fun z=> ∃Z,R Z X0∧ ∃r,R r E1∧aL R Z r z∧
      ((∃i,R i w∧ ∃j,R j w∧IsTagged2 R 0 i j Z∧ ∃a,R a M1∧ ∃b,R b M1∧au R r i a∧au R r j b∧R a b)∨
       (∃i,R i w∧ ∃j,R j w∧IsTagged2 R 1 i j Z∧ ∃a,R a M1∧ ∃b,R b M1∧au R r i a∧au R r j b∧a=b)))
     (cX M (bH X0) (cX M (bH E1) (bC (dJ M (a6 1) (a6 0) (a6 2)) (jC
       (cX M (bH w) (cX M (bH w) (bC (eR M 0 (a6 1) (a6 0) (a6 3))
        (cX M (bH M1) (cX M (bH M1) (bC (bw M (a6 4) (a6 3) (a6 1))
         (bC (bw M (a6 4) (a6 2) (a6 0)) (b8 M (a6 1) (a6 0)))))))))
       (cX M (bH w) (cX M (bH w) (bC (eR M 1 (a6 1) (a6 0) (a6 3))
        (cX M (bH M1) (cX M (bH M1) (bC (bw M (a6 4) (a6 3) (a6 1))
         (bC (bw M (a6 4) (a6 2) (a6 0)) (dX M (a6 1) (a6 0)))))))))))))
     with⟨S0,Be,hS0⟩
    have m0: ∀ {Z r},R Z X0->R r E1->(au R S0 Z r↔
     ((∃i j,R i w∧R j w∧Z=jQ M i j∧R (aY M r i) (aY M r j))∨
      (∃i j,R i w∧R j w∧Z=l7 M i j∧aY M r i=aY M r j))):=
     fun{Z r} hφ hr=> (dg M ⟨X0,hφ⟩ ⟨E1,hr⟩).trans ((hS0 _).trans ⟨fun⟨_,Lg,_,r',_,hp,o⟩=>by
       obtain⟨rfl,rfl⟩:=bo M hp (a8 M ⟨X0,hφ⟩ ⟨E1,hr⟩)
       exact o.elim (fun⟨i,hi,j,hj,ht,a,_,b,_,ma,mb,h⟩=>aR ⟨i,j,hi,hj,(bh M 0 ⟨w,hi⟩ ⟨w,hj⟩).mp ht,
          (aW M (qC hr hi) hi).mp ma ▸ (aW M (qC hr hj) hj).mp mb ▸ h⟩)
        (fun⟨i,hi,j,hj,ht,a,_,b,_,ma,mb,h⟩=>aU ⟨i,j,hi,hj,(bh M 1 ⟨w,hi⟩ ⟨w,hj⟩).mp ht,
          (aW M (qC hr hi) hi).mp ma ▸ (aW M (qC hr hj) hj).mp mb ▸ h⟩),
       fun o=> ⟨(bS M J4 AZ).mpr ⟨Z,r,hφ,hr,rfl⟩,Z,hφ,r,hr,a8 M ⟨X0,hφ⟩ ⟨E1,hr⟩,o.elim
         (fun⟨i,j,hi,hj,e,h⟩=>aR ⟨i,hi,j,hj,e ▸ (bh M 0 ⟨w,hi⟩ ⟨w,hj⟩).mpr rfl,
          _,(aV M (qC hr hi) hi).1,_,(aV M (qC hr hj) hj).1,
          (aV M (qC hr hi) hi).2,(aV M (qC hr hj) hj).2,h⟩)
         (fun⟨i,j,hi,hj,e,h⟩=>aU ⟨i,hi,j,hj,e ▸ (bh M 1 ⟨w,hi⟩ ⟨w,hj⟩).mpr rfl,
          _,(aV M (qC hr hi) hi).1,_,(aV M (qC hr hj) hj).1,
          (aV M (qC hr hi) hi).2,(aV M (qC hr hj) hj).2,h⟩)⟩⟩)
    exact⟨S0,Be,fun z hz=>let⟨Z,hφ,r,hr,hp,_⟩:= ((hS0 z).mp hz).2;⟨Z,r,hφ,hr,bB M hp⟩,
     fun i j r hi hj mx hr=> (m0 mx hr).trans ⟨fun o=>o.elim (fun⟨a,b,ha,hb,e,h⟩=>by
       obtain⟨_,rfl,rfl⟩:=dI M ⟨w,hi⟩ ⟨w,hj⟩ ⟨w,ha⟩ ⟨w,hb⟩ e;exact h)
      (fun⟨a,b,ha,hb,e,_⟩=>aD (dD M ⟨w,hi⟩ ⟨w,hj⟩ ⟨w,ha⟩ ⟨w,hb⟩ e)),fun h=>aR ⟨i,j,hi,hj,rfl,h⟩⟩,
     fun i j r hi hj mx hr=> (m0 mx hr).trans ⟨fun o=>o.elim (fun⟨a,b,ha,hb,e,_⟩=>
       aD (dD M ⟨w,hi⟩ ⟨w,hj⟩ ⟨w,ha⟩ ⟨w,hb⟩ e))
      (fun⟨a,b,ha,hb,e,h⟩=>by
       obtain⟨_,rfl,rfl⟩:=dI M ⟨w,hi⟩ ⟨w,hj⟩ ⟨w,ha⟩ ⟨w,hb⟩ e;exact h),fun h=>aU ⟨i,j,hi,hj,rfl,h⟩⟩,
     fun r mx hr m=> ((m0 mx hr).mp m).elim (fun⟨a,b,ha,hb,e,_⟩=>
       dY M (by omega) ⟨w,ha⟩ ⟨w,hb⟩ (bn M) e.symm)
      (fun⟨a,b,ha,hb,e,_⟩=>dY M (by omega) ⟨w,ha⟩ ⟨w,hb⟩ (bn M) e.symm),fun a b _ ha hb mx _=>
      aD ((g7 M (bF M) ⟨X0,ha⟩ ⟨X0,hb⟩).1 mx),fun i a _ hi ha mx _=>
      aD ((ix M (bF M) ⟨w,hi⟩ ⟨X0,ha⟩).1 mx)⟩
  · obtain⟨S,hS⟩:= (de M hk _).mp ih;let X:=bJ M k;let Y:=bJ M (bf M k);have sY:=c6 M (br M hk)
    have xF:=fun{Z}=>ce M hk (Z:=Z)
    rcases iP M (b9 M sY AZ) (P:=fun z=> ∃Z,R Z Y∧ ∃r,R r E1∧aL R Z r z∧((R Z X∧au R S Z r)∨
       ((∃a,R a X∧ ∃b,R b X∧IsTagged2 R 3 a b Z∧(au R S a r->au R S b r))∨
        (∃i,R i w∧ ∃a,R a X∧IsTagged2 R 4 i a Z∧ ∀u,R u M1 → ∀r',R r' E1 →
          (au R r' i u∧ ∀j,R j w->j≠i → ∀c,au R r j c->au R r' j c) →
          au R S a r'))))
     (cX M (bH Y) (cX M (bH E1) (bC (dJ M (a6 1) (a6 0) (a6 2))
      (jC (bC (b8 M (a6 1) (bH X)) (bw M (bH S) (a6 1) (a6 0))) (jC
        (cX M (bH X) (cX M (bH X) (bC (eR M 3 (a6 1) (a6 0) (a6 3)) (bz (bw M (bH S) (a6 1) (a6 2))
          (bw M (bH S) (a6 0) (a6 2))))))
        (cX M (bH w) (cX M (bH X) (bC (eR M 4 (a6 1) (a6 0) (a6 3)) (ci M (bH M1) (ci M (bH E1)
          (bz (bC (bw M (a6 0) (a6 3) (a6 1)) (ci M (bH w) (bz (eG (dX M (a6 0) (a6 4)))
            (b7 (bz (bw M (a6 6) (a6 1) (a6 0)) (bw M (a6 2) (a6 1) (a6 0)))))))
           (bw M (bH S) (a6 2) (a6 0))))))))))))) with⟨S',GX,x7⟩
    have J5: ∀ {r i u r'},R r E1->R i w->R u M1->R r' E1 →
     ((au R r' i u∧ ∀j,R j w->j≠i → ∀c,au R r j c->au R r' j c)↔
      r'=cY M r i u):=fun{r i u r'} hr hi hu tF=>by
     have fr:=qC hr hi;have xl:=qC tF hi;obtain⟨fu,u1,u2⟩:=fS M fr hi hu
     exact⟨fun⟨mi,mo⟩=>dV M (bP M xl) (bP M fu) ((bq M xl).trans (bq M fu).symm) fun j hj=>by
       rw [bq M xl]at hj
       by_cases ji:j=i
       · subst ji;exact((aW M xl hj).mp mi).symm.trans u1.symm
       · exact((aW M xl hj).mp (mo j hj ji _ (aV M fr hj).2)).symm.trans (u2 j hj ji).symm,
      fun e=>e ▸ ⟨(by have h:= (aV M fu hi).2;rwa [u1]at h),fun j hj ne c mc=>
       ((aW M fr hj).mp mc).symm ▸ (by have h:= (aV M fu hj).2;rwa [u2 j hj ne]at h)⟩⟩
    have mS: ∀ {Z r},R Z Y->R r E1->(au R S' Z r↔((R Z X∧au R S Z r)∨
      (∃a b,R a X∧R b X∧Z=hV M a b∧ (au R S a r->au R S b r))∨(∃i a,R i w∧R a X∧Z=iv M i a∧
       ∀u,R u M1->au R S a (cY M r i u)))):=
     fun{Z r} hφ hr=> (dg M ⟨Y,hφ⟩ ⟨E1,hr⟩).trans ((x7 _).trans ⟨fun⟨_,_,_,_,_,hp,o⟩=>by
       obtain⟨rfl,rfl⟩:=bo M hp (a8 M ⟨Y,hφ⟩ ⟨E1,hr⟩)
       exact o.elim aR fun o2=>o2.elim (fun⟨a,ha,b,hb,ht,g⟩=>
         aU (aR ⟨a,b,ha,hb,(bh M 3 ⟨X,ha⟩ ⟨X,hb⟩).mp ht,g⟩))
        (fun⟨i,hi,a,ha,ht,g⟩=>aU (aU ⟨i,a,hi,ha,(bh M 4 ⟨w,hi⟩ ⟨X,ha⟩).mp ht,
          fun u hu=>g u hu _ ((bl M (bK M) s8).mpr (fS M (qC hr hi) hi hu).1) ((J5 hr hi hu
           ((bl M (bK M) s8).mpr (fS M (qC hr hi) hi hu).1)).mpr rfl)⟩)),
       fun o=> ⟨(bS M sY AZ).mpr ⟨Z,r,hφ,hr,rfl⟩,
        Z,hφ,r,hr,a8 M ⟨Y,hφ⟩ ⟨E1,hr⟩,o.elim aR fun o2=>o2.elim (fun⟨a,b,ha,hb,e,g⟩=>aU (aR
          ⟨a,ha,b,hb,e ▸ (bh M 3 ⟨X,ha⟩ ⟨X,hb⟩).mpr rfl,g⟩))
         (fun⟨i,a,hi,ha,e,g⟩=>aU (aU ⟨i,hi,a,ha,e ▸ (bh M 4 ⟨w,hi⟩ ⟨X,ha⟩).mpr rfl,
           fun u hu r' tF uo=> ((J5 hr hi hu tF).mp uo).symm ▸ g u hu⟩))⟩⟩)
    have vR: ∀ {Z r},R Z X->R r E1->(au R S' Z r↔au R S Z r):=
     fun{Z r} hφ hr=> (mS (xF hφ) hr).trans ⟨fun o=>o.elim And.right fun o2=>o2.elim
       (fun⟨a,b,ha,hb,e,g⟩=>e ▸ (hS.2.2.2.2.2.1 a b r ha hb (e ▸ hφ) hr).mpr g)
       (fun⟨i,a,hi,ha,e,g⟩=>e ▸ (hS.2.2.2.2.2.2 i a r hi ha (e ▸ hφ) hr).mpr g),fun m=>aR ⟨hφ,m⟩⟩
    have NV:R (bg M) k∨bg M=k:=by
     rcases jB M hk with rfl| ⟨d,hd,rfl⟩
     · exact aU rfl
     · rcases b6 M (bA M (bF M)) (bA M (br M hd)) with l|e|g
       · exact aR l
       · exact aU e
       · exact aD (bE M _ g)
    have H4: ∀ {Z},R Z (bJ M (bg M))->R Z X:=fun h=>gl M (bF M) hk NV _ h
    refine⟨S',GX,fun z hz=>let⟨Z,hφ,r,hr,hp,_⟩:= ((x7 z).mp hz).2;⟨Z,r,hφ,hr,bB M hp⟩,
     fun i j r hi hj _ hr=>by
      have mx:=H4 (by rw [(bZ M).2.1];exact
       ((cO M).2 _).mpr (aR ⟨i,j,hi,hj,rfl⟩))
      exact(vR mx hr).trans (hS.2.2.1 i j r hi hj mx hr),fun i j r hi hj _ hr=>by
      have mx:=H4 (by rw [(bZ M).2.1];exact
       ((cO M).2 _).mpr (aU (aR ⟨i,j,hi,hj,rfl⟩)))
      exact(vR mx hr).trans (hS.2.2.2.1 i j r hi hj mx hr),fun r _ hr=>by
      have mx:=H4 (by rw [(bZ M).2.1];exact
       ((cO M).2 _).mpr (aU (aU rfl)))
      exact(hS.2.2.2.2.1 r mx hr) ∘ (vR mx hr).mp,
     fun a b r ha hb mx hr=>?_,fun i a r hi ha mx hr=>?_⟩
    · obtain⟨ax,bx⟩:= (g7 M hk ⟨Y,ha⟩ ⟨Y,hb⟩).2 mx
      exact((mS mx hr).trans ⟨fun o=>o.elim (fun⟨cx,m⟩=> (hS.2.2.2.2.2.1 a b r ax bx cx hr).mp m)
       fun o2=>o2.elim (fun⟨a',b',qh,rL,e,g⟩=>by
         obtain⟨_,rfl,rfl⟩:=dI M ⟨X,ax⟩ ⟨X,bx⟩ ⟨X,qh⟩ ⟨X,rL⟩ e;exact g)
        (fun⟨i',a',hi',qh,e,_⟩=>aD (dD M ⟨X,ax⟩ ⟨X,bx⟩ ⟨w,hi'⟩ ⟨X,qh⟩ e)),
       fun g=>aU (aR ⟨a,b,ax,bx,rfl,g⟩)⟩).trans
       (imp_congr (vR ax hr).symm (vR bx hr).symm)
    · obtain⟨_,ax⟩:= (ix M hk ⟨w,hi⟩ ⟨Y,ha⟩).2 mx
      exact((mS mx hr).trans ⟨fun o=>o.elim (fun⟨cx,m⟩=> (hS.2.2.2.2.2.2 i a r hi ax cx hr).mp m)
       fun o2=>o2.elim (fun⟨a',b',qh,rL,e,_⟩=>aD (dD M ⟨w,hi⟩ ⟨X,ax⟩ ⟨X,qh⟩ ⟨X,rL⟩ e))
        (fun⟨i',a',hi',qh,e,g⟩=>by
         obtain⟨_,rfl,rfl⟩:=dI M ⟨w,hi⟩ ⟨X,ax⟩ ⟨w,hi'⟩ ⟨X,qh⟩ e;exact g),
       fun g=>aU (aU ⟨i,a,hi,ax,rfl,g⟩)⟩).trans
       (aI fun z=>aH fun hz=> (vR ax ((bl M (bK M) s8).mpr (fS M (qC hr hi) hi hz).1)).symm)
 have C6: ∀ {pQ p8 qP q9},R pQ w->R p8 w →
  ks M M1 E1 (bJ M pQ) qP->ks M M1 E1 (bJ M p8) q9 →
  ∀ {Z r},R Z (bJ M pQ)->R Z (bJ M p8)->R r E1 → (au R qP Z r↔au R q9 Z r):=by
  intro pQ p8 qP q9 h1 h2 p1 p2
  have hQ: ∀d,R d w → ∀Z,R Z (bJ M d) →
   R Z (bJ M pQ)->R Z (bJ M p8) → ∀r,R r E1 → (au R qP Z r↔au R q9 Z r):=fun d hd=>
   (de M hd _).mp (eN M (P:=fun d=> ∀X,au R (e9 M) d X → ∀Z,R Z X →
     R Z (bJ M pQ)->R Z (bJ M p8) → ∀r,R r E1 → (au R qP Z r↔au R q9 Z r))
    (jt M (a6 0) (ci M (a6 0) (bz (b8 M (a6 0) (bH (bJ M pQ)))
     (bz (b8 M (a6 0) (bH (bJ M p8))) (ci M (bH E1) (gw (bw M (bH qP) (a6 1) (a6 0))
       (bw M (bH q9) (a6 1) (a6 0))))))))
    ((de M (bF M) _).mpr fun Z h0 m1 m2 r hr=>by
     rw [(bZ M).2.1]at h0;rcases((cO M).2 Z).mp h0 with⟨i,j,hi,hj,rfl⟩| ⟨i,j,hi,hj,rfl⟩|rfl
     · exact(p1.2.2.1 i j r hi hj m1 hr).trans (p2.2.2.1 i j r hi hj m2 hr).symm
     · exact(p1.2.2.2.1 i j r hi hj m1 hr).trans (p2.2.2.2.1 i j r hi hj m2 hr).symm
     · exact⟨fun m=>aD (p1.2.2.2.2.1 r m1 hr m),fun m=>aD (p2.2.2.2.2.1 r m2 hr m)⟩)
    (fun k hk ih=> (de M (br M hk) _).mpr fun Z hs m1 m2 r hr=>by
     have rY:= (de M hk _).mp ih;rw [(bZ M).2.2 k hk]at hs
     rcases((ds M (c6 M hk)).2 Z).mp hs with
      m0| ⟨a,b,ha,hb,rfl⟩| ⟨i,a,hi,ha,rfl⟩
     · exact rY Z m0 m1 m2 r hr
     · obtain⟨a1,b1⟩:= (g7 M h1 ⟨_,ha⟩ ⟨_,hb⟩).2 (ce M h1 m1)
       obtain⟨a2,b2⟩:= (g7 M h2 ⟨_,ha⟩ ⟨_,hb⟩).2 (ce M h2 m2)
       exact((p1.2.2.2.2.2.1 a b r a1 b1 m1 hr).trans
        (imp_congr (rY a ha a1 a2 r hr) (rY b hb b1 b2 r hr))).trans
        (p2.2.2.2.2.2.1 a b r a2 b2 m2 hr).symm
     · obtain⟨_,a1⟩:= (ix M h1 ⟨_,hi⟩ ⟨_,ha⟩).2 (ce M h1 m1)
       obtain⟨_,a2⟩:= (ix M h2 ⟨_,hi⟩ ⟨_,ha⟩).2 (ce M h2 m2)
       exact((p1.2.2.2.2.2.2 i a r hi a1 m1 hr).trans (aI fun z=>aH fun hz=>rY a ha a1 a2 _
         ((bl M (bK M) s8).mpr (fS M (qC hr hi) hi hz).1))).trans
        (p2.2.2.2.2.2.2 i a r hi a2 m2 hr).symm) d hd)
  exact fun{Z r} m1 m2 hr=>hQ pQ h1 Z m1 m1 m2 r hr
 rcases iP M (b9 M (dt M) AZ) (P:=fun z=> ∃Z,R Z (eH M)∧ ∃r,R r E1∧aL R Z r z∧
   ∃d,R d w∧ ∃X,aq R X∧au R (e9 M) d X∧R Z X∧ ∃S,aq R S∧ks M M1 E1 X S∧au R S Z r)
  (cX M (bH (eH M)) (cX M (bH E1) (bC (dJ M (a6 1) (a6 0) (a6 2))
   (cX M (bH w) (dS (bC (bw M (bH (e9 M)) (a6 1) (a6 0)) (bC (b8 M (a6 3) (a6 0))
     (dS (bC (nR M M1 s8 (a6 1) (a6 0)) (bw M (a6 0) (a6 4) (a6 3))))))))))) with⟨T1,NW,NX⟩
 have lv: ∀ {d S Z r},R d w->ks M M1 E1 (bJ M d) S →
  R Z (bJ M d)->R r E1->(au R T1 Z r↔au R S Z r):=fun{d S Z r} hd hS hφ hr=>by
   have fi:R Z (eH M):= (bI M Z).mpr ⟨d,hd,hφ⟩
   refine(dg M ⟨_,fi⟩ ⟨E1,hr⟩).trans ((NX _).trans
    ⟨fun⟨_,_,_,_,_,hp,d',Au,X,_,mX,uN,S',_,x7,mS⟩=>?_,
     fun m=> ⟨(bS M (dt M) AZ).mpr ⟨Z,r,fi,hr,rfl⟩,Z,fi,r,hr,a8 M ⟨_,fi⟩ ⟨E1,hr⟩,d,hd,_,c6 M hd,
      (let⟨_,_,ff⟩:= (bZ M).1;(aV M ff hd).2),hφ,S,hS.1,hS,m⟩⟩)
   obtain⟨rfl,rfl⟩:=bo M hp (a8 M ⟨_,fi⟩ ⟨E1,hr⟩)
   rcases(let⟨_,_,ff⟩:= (bZ M).1;(aW M ff Au).mp mX) with rfl;exact(C6 Au hd x7 hS uN hφ hr).mp mS
 obtain⟨S0,hS0⟩:=H3 (bg M) (bF M);have f0:= (bZ M).2.1
 refine⟨T1,NW,fun{i j r} hi hj hr=>by
   have m:R (jQ M i j) (bJ M (bg M)):=f0 ▸ ((cO M).2 _).mpr (aR ⟨i,j,hi,hj,rfl⟩)
   exact(lv (bF M) hS0 m hr).trans (hS0.2.2.1 i j r hi hj m hr),fun{i j r} hi hj hr=>by
   have m:R (l7 M i j) (bJ M (bg M)):=f0 ▸ ((cO M).2 _).mpr (aU (aR ⟨i,j,hi,hj,rfl⟩))
   exact(lv (bF M) hS0 m hr).trans (hS0.2.2.2.1 i j r hi hj m hr),fun{r} hr=>by
   have m:R (jz M) (bJ M (bg M)):=f0 ▸ ((cO M).2 _).mpr (aU (aU rfl))
   exact(hS0.2.2.2.2.1 r m hr) ∘ (lv (bF M) hS0 m hr).mp,
  fun{a b r} ha hb hr=>?_,fun{i a r} hi ha hr=>?_⟩
 · obtain⟨pQ,h1,m1⟩:= (bI M a).mp ((bu M a).mpr ha)
   obtain⟨p8,h2,m2⟩:= (bI M b).mp ((bu M b).mpr hb);obtain⟨_,l1,l2⟩:=eE M (bA M h1) (bA M h2)
   have hd:R (dL M pQ p8) w:=by
    dsimp [dL];by_cases c:R pQ p8
    · rw [bG c];exact h2
    · rw [bQ c];exact h1
   have sd:=br M hd;obtain⟨S,hS⟩:=H3 _ sd;have n1:=gl M h1 hd l1 a m1;have n2:=gl M h2 hd l2 b m2
   have nc:R (hV M a b) (bJ M (bf M (dL M pQ p8))):=(bZ M).2.2 _ hd ▸ ((ds M (c6 M hd)).2 _).mpr
     (aU (aR ⟨a,b,n1,n2,rfl⟩))
   have k1:=ce M hd n1;have k2:=ce M hd n2
   exact(lv sd hS nc hr).trans ((hS.2.2.2.2.2.1 a b r k1 k2 nc hr).trans
    (imp_congr (lv sd hS k1 hr).symm (lv sd hS k2 hr).symm))
 · obtain⟨d,hd,m⟩:= (bI M a).mp ((bu M a).mpr ha);have sd:=br M hd;obtain⟨S,hS⟩:=H3 _ sd
   have k:=ce M hd m
   have nc:R (iv M i a) (bJ M (bf M d)):=(bZ M).2.2 _ hd ▸ ((ds M (c6 M hd)).2 _).mpr
     (aU (aU ⟨i,a,hi,m,rfl⟩))
   exact(lv sd hS nc hr).trans ((hS.2.2.2.2.2.2 i a r hi k nc hr).trans
    (aI fun z=>aH fun hz=> (lv sd hS k ((bl M (bK M) s8).mpr (fS M (qC hr hi) hi hz).1)).symm))
private theorem ol(M:bi U R){κ:U}(hκ:dr M κ):InternalConMK R:=by
 have hl:dn M κ:=jV M hκ;let w:=a4 M;have sw:=bK M;let M0:=cG M κ;have s0:aq R M0:=cs M hl.1
 let M1:=dk M M0;have s1:aq R M1:=cQ M s0
 have pK: ∀ {x},R x M0->R x M1:=fun{x} hx=>(cc M s0).mpr ⟨⟨M0,hx⟩,fun _ h=>cz M hl.1 _ _ hx h⟩
 have xG: ∀ {x Y},R Y M1->R x Y->R x M0:=fun{x _} hY hx=> ((cc M s0).mp hY).2 x hx
 have NY:R M0 M1:= (cc M s0).mpr ⟨s0,fun _ h=>h⟩
 have set1: ∀ {x},(∃Y,R Y M1∧R x Y)↔R x M0:=⟨fun⟨_,hY,hx⟩=>xG hY hx,fun hx=> ⟨M0,NY,hx⟩⟩
 let E1:=bV M w M1;have AZ:=cU M sw s1;have fE: ∀ {r},R r E1->ay R r w M1:= (bl M sw s1).mp
 have uE: ∀ {r i a},R r E1->R i w->R a M1 →
  R (cY M r i a) E1∧aY M (cY M r i a) i=a∧ ∀j,R j w->j≠i->aY M (cY M r i a) j=aY M r j:=
  fun hr hi ha=>let⟨f,e1,e2⟩:=fS M (fE hr) hi ha
   ⟨(bl M sw s1).mpr f,e1,e2⟩
 have A3: ∀ {r i},R r E1->R i w->R (aY M r i) M1:=fun hr hi=> (aV M (fE hr) hi).1
 obtain⟨T1,_,tH,vS,xn,pZ,sQ⟩:=oe M s1;let ub:U->U->Prop:=fun Z r=>au R T1 Z r
 have t8: ∀ {a r},aF R a->R r E1->(ub (ng M a) r↔ ¬ub a r):=fun ha hr=> (pZ ha (hW M) hr).trans
   ⟨fun g m=>xn hr (g m),fun g m=>aD (g m)⟩
 have DH: ∀ {a b r},aF R a->aF R b->R r E1 →
  (ub (nh M a b) r↔ (ub a r∧ub b r)):=fun ha hb hr=>(t8 (gg M ha (dK M hb)) hr).trans
   ⟨fun H=> ⟨aB fun n=>H ((pZ ha (dK M hb) hr).mpr fun p=>aD (n p)),
    aB fun n=>H ((pZ ha (dK M hb) hr).mpr fun _=> (t8 hb hr).mpr n)⟩,
    fun⟨p,q⟩ H=> (t8 hb hr).mp ((pZ ha (dK M hb) hr).mp H p) q⟩
 have H5: ∀ {a b r},aF R a->aF R b->R r E1 →
  (ub (pl M a b) r↔ (ub a r↔ub b r)):=fun ha hb hr=>(DH (gg M ha hb) (gg M hb ha) hr).trans
   ⟨fun⟨p,q⟩=> ⟨(pZ ha hb hr).mp p,(pZ hb ha hr).mp q⟩,
    fun⟨p,q⟩=> ⟨(pZ ha hb hr).mpr p,(pZ hb ha hr).mpr q⟩⟩
 have H6: ∀ {i a r},R i w->aF R a->R r E1 →
  (ub (oY M i a) r↔ ∃z,R z M1∧ub a (cY M r i z)):=fun hi ha hr=>(t8 (j6 M hi (dK M ha)) hr).trans
   ⟨fun H=>aB fun n=>H ((sQ hi (dK M ha) hr).mpr
    fun z hz=> (t8 ha (uE hr hi hz).1).mpr fun p=>n ⟨z,hz,p⟩),
    fun⟨z,hz,p⟩ H=> (t8 ha (uE hr hi hz).1).mp ((sQ hi (dK M ha) hr).mp H z hz) p⟩
 have oc:=d5 M
 have xp: ∀ {Z},aF R Z → ∀ {qf qg},R qf E1->R qg E1 →
  (∀v,aK R v Z->aY M qf v=aY M qg v) →
  (ub Z qf↔ub Z qg):=by
  have y5: ∀ {ψ qf qg},R qf E1->R qg E1 →
   ((∀v,aK R v ψ → ∀a,au R qf v a->au R qg v a)↔(∀v,aK R v ψ->aY M qf v=aY M qg v)):=fun h1 h2=>
   aI fun v=>aH fun fv=>by
    have nv:= (bM M v).mp fv.1
    exact⟨fun H=> (aW M (fE h2) nv).mp (H _ (aV M (fE h1) nv).2),
     fun H a m=>by rw [(aW M (fE h1) nv).mp m,H];exact(aV M (fE h2) nv).2⟩
  intro Z hφ qf qg h1 h2 hg
  exact jD M (P:=fun ψ=> ∀r1,R r1 E1 → ∀r2,R r2 E1 → (∀v,aK R v ψ → ∀a,au R r1 v a->au R r2 v a) →
    (au R T1 ψ r1↔au R T1 ψ r2))
   (ci M (bH E1) (ci M (bH E1) (bz (b7 (bz (g8 M (a6 0) (a6 3)) (b7 (bz (bw M (a6 3) (a6 1) (a6 0))
      (bw M (a6 2) (a6 1) (a6 0))))))
     (gw (bw M (bH T1) (a6 2) (a6 1)) (bw M (bH T1) (a6 2) (a6 0))))))
   (fun i j hi hj r1 w1 r2 w2 g=>by
    have g':= (y5 w1 w2).mp g
    rw [tH hi hj w1,tH hi hj w2,
     g' i ((oc.1 i i j hi hj).mpr (aR rfl)),g' j ((oc.1 j i j hi hj).mpr (aU rfl))])
   (fun i j hi hj r1 w1 r2 w2 g=>by
    have g':= (y5 w1 w2).mp g
    rw [vS hi hj w1,vS hi hj w2,g' i ((oc.2.1 i i j hi hj).mpr (aR rfl)),
     g' j ((oc.2.1 j i j hi hj).mpr (aU rfl))])
   (fun r1 w1 r2 w2 _=> ⟨aD ∘ xn w1,aD ∘ xn w2⟩)
   (fun a b fa fb ia ib r1 w1 r2 w2 g=>by
    have g':= (y5 w1 w2).mp g
    exact(pZ fa fb w1).trans ((imp_congr
     (ia r1 w1 r2 w2 ((y5 w1 w2).mpr fun v f=>g' v ((oc.2.2.2.1 v a b fa fb).mpr (aR f))))
     (ib r1 w1 r2 w2 ((y5 w1 w2).mpr fun v f=>g' v ((oc.2.2.2.1 v a b fa fb).mpr (aU f))))).trans
     (pZ fa fb w2).symm))
   (fun i a hi fa ia r1 w1 r2 w2 g=>by
    have g':= (y5 w1 w2).mp g
    refine(sQ hi fa w1).trans ((aI fun z=>aH fun hz=>?_).trans (sQ hi fa w2).symm)
    obtain⟨u1,e1,o1⟩:=uE w1 hi hz;obtain⟨u2,e2,o2⟩:=uE w2 hi hz
    exact ia _ u1 _ u2 ((y5 u1 u2).mpr fun v fv=>by
     have nv:= (bM M v).mp fv.1
     by_cases vi:v=i
     · subst vi;exact e1.trans e2.symm
     · exact(o1 v nv vi).trans ((g' v ((oc.2.2.2.2 v i a hi fa).mpr ⟨nv,vi,fv⟩)).trans
        (o2 v nv vi).symm)))
   Z hφ qf h1 qg h2 ((y5 h1 h2).mpr hg)
 have H7: ∀ (θ:ah) {r},R r E1 →
  (ub (fw M θ) r↔i0 M1 R θ (fun k=>aY M r (be M k))):=by
  intro θ;induction θ with
  | mem i j=>intro r hr;exact tH (bm M i) (bm M j) hr
  | eq i j=>intro r hr;exact vS (bm M i) (bm M j) hr
  | bot=>intro r hr;exact⟨fun m=>xn hr m,aD⟩
  | imp p q ip iq=>
   intro r hr
   exact(pZ (cM M p) (cM M q) hr).trans (imp_congr (ip hr) (iq hr))
  | all i p ip=>
   intro r hr
   refine(sQ (bm M i) (cM M p) hr).trans (aI fun z=>aH fun hz=>?_)
   obtain⟨ur,ei,eo⟩:=uE hr (bm M i) hz
   have NZ: (fun k=>aY M (cY M r (be M i) z) (be M k))=updateEnv (fun k=>aY M r (be M k)) i z:=by
    funext k;by_cases ki:k=i
    · subst ki;simp [updateEnv,ei]
    · simp [updateEnv,ki,eo _ (bm M k) (fun e=>ki (g6 M e))]
   exact(ip ur).trans (by rw [NZ])
 have H8: ∀ {θ},θ ∈ finiteMKAxioms → ∀N,(∀k,R (N k) M1)->i0 M1 R θ N:=by
  intro θ hθ _ _;simp only [finiteMKAxioms,List.mem_cons,List.not_mem_nil,or_false]at hθ
  rcases hθ with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · intro X hX Y hY H
    exact jK M fun z=> ⟨fun zx=> (lB.mp (H z (pK (xG hX zx)))).mp zx,
     fun zy=> (lB.mp (H z (pK (xG hY zy)))).mpr zy⟩
  · intro X hX p3;obtain⟨w0,_,H9⟩:=i9.mp p3;obtain⟨y,hy,vY⟩:=nH M ⟨w0,H9⟩
    exact i9.mpr ⟨y,pK (xG hX hy),gq.mpr ⟨hy,fun z _ zy zx=>vY z zy zx⟩⟩
  · intro a ha b hb sa sb;have a0:R a M0:=set1.mp ((gU (by omega)).mp sa)
    have b0:R b M0:=set1.mp ((gU (by omega)).mp sb);have p0:R (gr M a b) M0:=gK M hl a0 b0
    exact i9.mpr ⟨gr M a b,pK p0,gq.mpr ⟨(gU (by omega)).mpr (set1.mpr p0),
      (kr hl (by omega) (by omega) (by omega) rfl rfl rfl ha hb (pK p0)).mpr ⟨a0,b0,rfl⟩⟩⟩
  · intro a _ sa;have a0:R a M0:=set1.mp ((gU (by omega)).mp sa);have u0:R (f9 M a) M0:=fL M hl a0
    refine i9.mpr ⟨f9 M a,pK u0,gq.mpr ⟨(gU (by omega)).mpr (set1.mpr u0),fun z _=>lB.mpr ?_⟩⟩
    exact(db M ⟨M0,a0⟩).trans ⟨fun⟨y,ya,zy⟩=>i9.mpr ⟨y,pK (cz M hl.1 _ _ a0 ya),gq.mpr ⟨ya,zy⟩⟩,
      fun h=>let⟨y,_,h2⟩:=i9.mp h;⟨y,gq.mp h2⟩⟩
  · intro a _ sa;have a0:R a M0:=set1.mp ((gU (by omega)).mp sa);have p0:R (dk M a) M0:=jG M hl a0
    refine i9.mpr ⟨dk M a,pK p0,gq.mpr ⟨(gU (by omega)).mpr (set1.mpr p0),fun z _=>lB.mpr ?_⟩⟩
    refine⟨fun zp=>?_,fun h=>?_⟩
    · have z0:=cz M hl.1 _ _ p0 zp
      exact gq.mpr ⟨(gU (by omega)).mpr (set1.mpr z0),fun u _ uz=> ((cc M ⟨M0,a0⟩).mp zp).2 u uz⟩
    · obtain⟨sz,hsub⟩:=gq.mp h;have z0:R z M0:=set1.mp ((gU (by omega)).mp sz)
      exact(cc M ⟨M0,a0⟩).mpr ⟨⟨M0,z0⟩,fun u uz=>hsub u (pK (cz M hl.1 _ _ z0 uz)) uz⟩
  · have w0:R w M0:=da M hl.1 hκ.2.1;have e0:R (bg M) M0:=gb M hl
    refine i9.mpr ⟨w,pK w0,gq.mpr ⟨(gU (by omega)).mpr (set1.mpr w0),
     gq.mpr ⟨i9.mpr ⟨bg M,pK e0,gq.mpr ⟨fun z _ m=>bE M z m,bF M⟩⟩,fun n _ hn=>?_⟩⟩⟩
    have N0:R (bf M n) M0:=lf M hl (cz M hl.1 _ _ w0 hn)
    exact i9.mpr ⟨bf M n,pK N0,gq.mpr ⟨fun z _=>lB.mpr ((a5 M ⟨w,hn⟩).trans
      ⟨fun o=>o8.mpr o,fun h=>o8.mp h⟩),br M hn⟩⟩
  · intro F hF a _ sa xq;have a0:R a M0:=set1.mp ((gU (by omega)).mp sa)
    have N1: ∀x pF pG,R x a->au R F x pF->au R F x pG->pF=pG:=by
     intro x pF pG xa ⟨qa,qu,qn⟩ ⟨qb,qv,qz⟩;have Ev:=xG hF qn;have Ew:=xG hF qz
     rw [bB M qu]at Ev qn;rw [bB M qv]at Ew qz;obtain⟨x0,Ia⟩:=iK M hl Ev (b5 qu).1 (b5 qu).2
     obtain⟨_,Ib⟩:=iK M hl Ew (b5 qv).1 (b5 qv).2
     refine xq x (pK x0) pF (pK Ia) pG (pK Ib) _ (pK Ev) _ (pK Ew) xa ?_ qn ?_ qz
     · exact(lC hl (by omega) (by omega) (by omega) (pK x0) (pK Ia) (pK Ev)).mpr ⟨x0,Ia,rfl⟩
     · exact(lC hl (by omega) (by omega) (by omega) (pK x0) (pK Ib) (pK Ew)).mpr ⟨x0,Ib,rfl⟩
    obtain⟨b,b0,hb⟩:=m9 M hκ a0 N1
    refine i9.mpr ⟨b,pK b0,gq.mpr ⟨(gU (by omega)).mpr (set1.mpr b0),
     fun y hy=>lB.mpr ((hb y).trans ?_)⟩⟩
    refine⟨fun⟨y0,x,xa,p,hp,mp⟩=>gq.mpr ⟨(gU (by omega)).mpr (set1.mpr y0),?_⟩,fun h=>?_⟩
    · have x0:=cz M hl.1 _ _ a0 xa;have p0:=bB M hp ▸ eh M hl x0 y0
      exact i9.mpr ⟨x,pK x0,i9.mpr ⟨p,pK p0,gq.mpr ⟨xa,gq.mpr
       ⟨(lC hl (by omega) (by omega) (by omega) (pK x0) hy (pK p0)).mpr ⟨x0,y0,bB M hp⟩,mp⟩⟩⟩⟩
    · obtain⟨sy,h2⟩:=gq.mp h;have y0:R y M0:=set1.mp ((gU (by omega)).mp sy)
      obtain⟨x,hx,h3⟩:=i9.mp h2;obtain⟨p,hp,h4⟩:=i9.mp h3
      obtain⟨xa,h5⟩:=gq.mp h4;obtain⟨C3,mp⟩:=gq.mp h5
      obtain⟨x0,_,ep⟩:=(lC hl (by omega) (by omega) (by omega) hx hy hp).mp C3
      dsimp [updateEnv]at ep;exact⟨y0,x,xa,p,ep.symm ▸ a8 M ⟨M0,x0⟩ ⟨M0,y0⟩,mp⟩
  · let C1:=ja M M0 (i4 M)
    have N2:R C1 M1:= (cc M s0).mpr
     ⟨fJ M _ s0,fun _ h=> ((dd M s0).mp h).1⟩
    refine i9.mpr ⟨C1,N2,fun x hx h=>?_⟩
    obtain⟨sx,p3⟩:=gq.mp h;have x0:R x M0:=set1.mp ((gU (by omega)).mp sx)
    obtain⟨w0,_,H9⟩:=i9.mp p3;obtain⟨ym,J6⟩:=jy M ⟨M0,x0⟩ ⟨w0,H9⟩
    have y0:R (lg M x) M0:=cz M hl.1 _ _ x0 ym
    refine i9.mpr ⟨lg M x,pK y0,gq.mpr ⟨ym,fun z hz p hp C3=>lB.mpr ?_⟩⟩
    obtain⟨_,z0,ep⟩:= (lC hl (by omega) (by omega) (by omega) hx hz hp).mp C3
    dsimp [updateEnv]at ep;subst ep
    exact(dd M s0).trans ⟨fun⟨_,mg⟩=> (J6 z ⟨M0,z0⟩).mp mg,
     fun ez=> ⟨eh M hl x0 z0,(J6 z ⟨M0,z0⟩).mpr ez⟩⟩
 have N3: ∀ {Z},IsIntMKAxiom R Z → ∀ {r},R r E1->ub Z r:=by
  intro Z hφ r hr;rcases hφ with⟨θ,hθ,he⟩| ⟨ψ,c,x,u,fψ,nc,nx,nu,cx,xu,_,N4,hc⟩
  · rw [(gQ M θ Z).mp he,H7 θ hr];exact H8 hθ _ fun k=>A3 hr (bm M k)
  · have cw:= (bM M c).mp nc;have xw:= (bM M x).mp nx;have uw:= (bM M u).mp nu
    obtain⟨mxc,mxw,sx,cj,if1,al1,h1,h2,h3,h4,h5,h6,h7⟩:=hc;rw [(bh M 0 ⟨w,xw⟩ ⟨w,cw⟩).mp h1]at h5
    rw [(bh M 0 ⟨w,xw⟩ ⟨w,uw⟩).mp h2]at h3;rw [(lr M ⟨w,uw⟩ (iQ M ⟨w,xw⟩ ⟨w,uw⟩)).mp h3]at h4
    have fsx:=gu M uw (dp M xw uw);rw [(kY M fsx.1 fψ.1).mp h4]at h5
    have fcj:=gB M fsx fψ;have fmxc:=dp M xw cw;rw [(nX M fmxc.1 fcj.1).mp h5]at h6
    have fif:=oZ M fmxc fcj;rw [(bh M 4 ⟨w,xw⟩ fif.1).mp h6]at h7;have fal:=j6 M xw fif
    rw [(lr M ⟨w,cw⟩ fal.1).mp h7]
    rcases iP M s0 (P:=fun a=> ∃r',R r' E1∧au R r' x a∧
     (∀j,R j w->j≠x → ∀b,au R r j b->au R r' j b)∧au R T1 ψ r')
     (cX M (bH E1) (bC (bw M (a6 0) (bH x) (a6 1)) (bC (ci M (bH w) (bz (eG (dX M (a6 0) (bH x)))
       (b7 (bz (bw M (bH r) (a6 1) (a6 0)) (bw M (a6 2) (a6 1) (a6 0))))))
      (bw M (bH T1) (bH ψ) (a6 0))))) with⟨C,sC,hC⟩
    have mC: ∀ {a},R a M1->(R a C↔ (R a M0∧ub ψ (cY M r x a))):=fun{a} ha=>
     (hC a).trans (aG fun _=>by
      obtain⟨ur,e1,e2⟩:=uE hr xw ha
      refine⟨fun⟨r',tF,mx,mo,ms⟩=>?_,fun ms=> ⟨_,ur,
       (by have h:= (aV M (fE ur) xw).2;rwa [e1]at h),fun j hj ne b mb=>
        ((aW M (fE hr) hj).mp mb).symm ▸ (by have h:= (aV M (fE ur) hj).2;rwa [e2 j hj ne]at h),
          ms⟩⟩
      have HD:r'=cY M r x a:=dV M (bP M (fE tF)) (bP M (fE ur))
        ((bq M (fE tF)).trans (bq M (fE ur)).symm) fun j hj=>by
         rw [bq M (fE tF)]at hj
         by_cases jx:j=x
         · subst jx;exact((aW M (fE tF) hj).mp mx).symm.trans e1.symm
         · exact((aW M (fE tF) hj).mp
            (mo j hj jx _ (aV M (fE hr) hj).2)).symm.trans (e2 j hj jx).symm
      exact HD ▸ ms)
    have cm:R C M1:= (cc M s0).mpr ⟨sC,fun z hz=> ((hC z).mp hz).1⟩;obtain⟨rc,ec,N5⟩:=uE hr cw cm
    refine(H6 cw fal hr).mpr ⟨C,cm,(sQ xw fif rc).mpr fun a ha=>?_⟩
    obtain⟨rx,ex,ox⟩:=uE rc xw ha;refine(H5 fmxc fcj rx).mpr ((tH xw cw rx).trans ?_)
    rw [ex,ox c cw cx,ec];refine(mC ha).trans ((and_congr ?_ ?_).trans (DH fsx fψ rx).symm)
    · refine set1.symm.trans ((aJ fun Y=>aG fun hY=>?_).trans (H6 uw (dp M xw uw) rx).symm)
      obtain⟨ru,eu,ou⟩:=uE rx uw hY
      exact((by rw [ou x xw xu,ex,eu]:R a Y↔R (aY M _ x) (aY M _ u))).trans (tH xw uw ru).symm
    · obtain⟨ra,ea,oa⟩:=uE hr xw ha
      exact xp fψ ra rx fun v fv=>by
       have nv:= (bM M v).mp fv.1
       by_cases vx:v=x
       · subst vx;exact ea.trans ex.symm
       · have vc:v≠c:=fun e=>N4 (e ▸ fv)
         exact(oa v nv vx).trans ((N5 v nv vc).symm.trans (ox v nv vx).symm)
 have Ic: ∀ {θ},IsIntLogicalAxiom R θ → ∀ {r},R r E1->ub θ r:=by
  intro θ hθ r hr
  have t2: ∀ {k a b t},aq R a->aq R b->IsTagged2 R k a b t->t=eV M k a b:=
   fun{k _ _ _} ha hb h=> (bh M k ha hb).mp h
  have nw: ∀ {x},IsNat R x->R x w:=fun h=> (bM M _).mp h
  rcases hθ with
   ⟨p,q,a,fp,fq,h1,h2⟩|
   ⟨p,q,s,a,b,c,d,e,fp,fq,fs,h1,h2,h3,h4,h5,h6⟩|
   ⟨p,np,nnp,fp,h1,h2,h3⟩|
   ⟨x,p,q,i1,a1,a2,a3,i2,hx,fp,fq,h1,h2,h3,h4,h5,h6⟩|
   ⟨x,p,a,hx,fp,nf,h1,h2⟩|
   ⟨x,y,e1,hx,hy,ne,h1,h2⟩|
   ⟨x,hx,h1⟩|
   ⟨x,y,z,e1,e2,e3,i1,hx,hy,hz,h1,h2,h3,h4,h5⟩|
   ⟨x,y,z,e1,e2,e3,i1,hx,hy,hz,h1,h2,h3,h4,h5⟩|
   ⟨x,y,z,e1,m1,m2,i1,hx,hy,hz,h1,h2,h3,h4,h5⟩|
   ⟨x,y,z,e1,m1,m2,i1,hx,hy,hz,h1,h2,h3,h4,h5⟩
  · rw [t2 fq.1 fp.1 h1]at h2;rw [t2 fp.1 (gg M fq fp).1 h2]
    exact(pZ fp (gg M fq fp) hr).mpr fun hp=> (pZ fq fp hr).mpr fun _=>hp
  · rw [t2 fq.1 fs.1 h1]at h2;rw [t2 fp.1 (gg M fq fs).1 h2]at h6
    rw [t2 fp.1 fq.1 h3]at h5;rw [t2 fp.1 fs.1 h4]at h5
    rw [t2 (gg M fp fq).1 (gg M fp fs).1 h5]at h6
    rw [t2 (gg M fp (gg M fq fs)).1 (gg M (gg M fp fq) (gg M fp fs)).1 h6]
    exact(pZ (gg M fp (gg M fq fs)) (gg M (gg M fp fq) (gg M fp fs)) hr).mpr fun N6=>
     (pZ (gg M fp fq) (gg M fp fs) hr).mpr fun AF=>(pZ fp fs hr).mpr fun hp=>
       (pZ fq fs hr).mp ((pZ fp (gg M fq fs) hr).mp N6 hp) ((pZ fp fq hr).mp AF hp)
  · rw [(gj M fp.1).mp h1]at h2;rw [(gj M (dK M fp).1).mp h2]at h3
    rw [t2 (dK M (dK M fp)).1 fp.1 h3]
    exact(pZ (dK M (dK M fp)) fp hr).mpr fun h=>
     aB fun n=> (t8 (dK M fp) hr).mp h ((t8 fp hr).mpr n)
  · have xw:=nw hx;rw [t2 fp.1 fq.1 h1]at h2;rw [t2 ⟨w,xw⟩ (gg M fp fq).1 h2]at h6
    rw [t2 ⟨w,xw⟩ fp.1 h3]at h5;rw [t2 ⟨w,xw⟩ fq.1 h4]at h5
    rw [t2 (j6 M xw fp).1 (j6 M xw fq).1 h5]at h6
    rw [t2 (j6 M xw (gg M fp fq)).1 (gg M (j6 M xw fp) (j6 M xw fq)).1 h6]
    exact(pZ (j6 M xw (gg M fp fq)) (gg M (j6 M xw fp) (j6 M xw fq)) hr).mpr fun g1=>
     (pZ (j6 M xw fp) (j6 M xw fq) hr).mpr fun g2=>(sQ xw fq hr).mpr fun z hz=>
       (pZ fp fq (uE hr xw hz).1).mp ((sQ xw (gg M fp fq) hr).mp g1 z hz)
        ((sQ xw fp hr).mp g2 z hz)
  · have xw:=nw hx;rw [t2 ⟨w,xw⟩ fp.1 h1]at h2;rw [t2 fp.1 (j6 M xw fp).1 h2]
    exact(pZ fp (j6 M xw fp) hr).mpr fun hp=>(sQ xw fp hr).mpr fun z hz=>by
      obtain⟨ur,_,eo⟩:=uE hr xw hz
      exact(xp fp hr ur fun v fv=>(eo v (nw fv.1) fun e=>nf (e ▸ fv)).symm).mp hp
  · have xw:=nw hx;have yw:=nw hy;rw [t2 ⟨w,xw⟩ ⟨w,yw⟩ h1]at h2
    rw [(lr M ⟨w,xw⟩ (c7 M xw yw).1).mp h2];obtain⟨ur,ex,eo⟩:=uE hr xw (A3 hr yw)
    exact(H6 xw (c7 M xw yw) hr).mpr
     ⟨_,A3 hr yw,(vS xw yw ur).mpr (ex.trans (eo y yw ne.symm).symm)⟩
  · have xw:=nw hx;rw [t2 ⟨w,xw⟩ ⟨w,xw⟩ h1];exact(vS xw xw hr).mpr rfl
  · have xw:=nw hx;have yw:=nw hy;have zw:=nw hz
    rw [t2 ⟨w,xw⟩ ⟨w,yw⟩ h1]at h5;rw [t2 ⟨w,xw⟩ ⟨w,zw⟩ h2]at h4;rw [t2 ⟨w,yw⟩ ⟨w,zw⟩ h3]at h4
    rw [t2 (c7 M xw zw).1 (c7 M yw zw).1 h4]at h5
    rw [t2 (c7 M xw yw).1 (gg M (c7 M xw zw) (c7 M yw zw)).1 h5]
    exact(pZ (c7 M xw yw) (gg M (c7 M xw zw) (c7 M yw zw)) hr).mpr
     fun g1=> (pZ (c7 M xw zw) (c7 M yw zw) hr).mpr fun g2=>
      (vS yw zw hr).mpr (((vS xw yw hr).mp g1).symm.trans ((vS xw zw hr).mp g2))
  · have xw:=nw hx;have yw:=nw hy;have zw:=nw hz
    rw [t2 ⟨w,xw⟩ ⟨w,yw⟩ h1]at h5;rw [t2 ⟨w,zw⟩ ⟨w,xw⟩ h2]at h4;rw [t2 ⟨w,zw⟩ ⟨w,yw⟩ h3]at h4
    rw [t2 (c7 M zw xw).1 (c7 M zw yw).1 h4]at h5
    rw [t2 (c7 M xw yw).1 (gg M (c7 M zw xw) (c7 M zw yw)).1 h5]
    exact(pZ (c7 M xw yw) (gg M (c7 M zw xw) (c7 M zw yw)) hr).mpr
     fun g1=> (pZ (c7 M zw xw) (c7 M zw yw) hr).mpr fun g2=>
      (vS zw yw hr).mpr (((vS zw xw hr).mp g2).trans ((vS xw yw hr).mp g1))
  · have xw:=nw hx;have yw:=nw hy;have zw:=nw hz
    rw [t2 ⟨w,xw⟩ ⟨w,yw⟩ h1]at h5;rw [t2 ⟨w,xw⟩ ⟨w,zw⟩ h2]at h4;rw [t2 ⟨w,yw⟩ ⟨w,zw⟩ h3]at h4
    rw [t2 (dp M xw zw).1 (dp M yw zw).1 h4]at h5
    rw [t2 (c7 M xw yw).1 (gg M (dp M xw zw) (dp M yw zw)).1 h5]
    exact(pZ (c7 M xw yw) (gg M (dp M xw zw) (dp M yw zw)) hr).mpr
     fun g1=> (pZ (dp M xw zw) (dp M yw zw) hr).mpr fun g2=>
      (tH yw zw hr).mpr (((vS xw yw hr).mp g1) ▸ (tH xw zw hr).mp g2)
  · have xw:=nw hx;have yw:=nw hy;have zw:=nw hz
    rw [t2 ⟨w,xw⟩ ⟨w,yw⟩ h1]at h5;rw [t2 ⟨w,zw⟩ ⟨w,xw⟩ h2]at h4;rw [t2 ⟨w,zw⟩ ⟨w,yw⟩ h3]at h4
    rw [t2 (dp M zw xw).1 (dp M zw yw).1 h4]at h5
    rw [t2 (c7 M xw yw).1 (gg M (dp M zw xw) (dp M zw yw)).1 h5]
    exact(pZ (c7 M xw yw) (gg M (dp M zw xw) (dp M zw yw)) hr).mpr
     fun g1=> (pZ (dp M zw xw) (dp M zw yw) hr).mpr fun g2=>
      (tH zw yw hr).mpr (((vS xw yw hr).mp g1) ▸ (tH zw xw hr).mp g2)
 rcases iP M (dt M) (P:=fun Z=> ∀r,R r E1->au R T1 Z r)
  (ci M (bH E1) (bw M (bH T1) (a6 1) (a6 0))) with⟨P,_,hP⟩
 have hcl:IsMKTheoremClosed R P:=⟨fun Z hφ ha=> (hP Z).mpr ⟨(bu M Z).mpr hφ,fun _ hr=>N3 ha hr⟩,
   fun Z hφ hl'=> (hP Z).mpr ⟨(bu M Z).mpr hφ,fun _ hr=>Ic hl' hr⟩,fun Z ψ i uN hi mi=>by
    obtain⟨Ie,Ig⟩:= (hP Z).mp uN;obtain⟨fi,vi⟩:= (hP i).mp mi;have fφ':= (bu M Z).mp Ie
    have eqi:= (nU M 3 hi);rw [eqi.2.2]at fi vi
    have fψ:aF R ψ:=by
     obtain⟨d,hd,md⟩:= (bI M _).mp fi
     exact(bu M ψ).mp ((bI M ψ).mpr ⟨d,hd,((g7 M hd eqi.1 eqi.2.1).2 (ce M hd md)).2⟩)
    exact(hP ψ).mpr ⟨(bu M ψ).mpr fψ,fun r hr=> (pZ fφ' fψ hr).mp (vi r hr) (Ig r hr)⟩,
   fun x Z a hx uN ha=>by
    have xw:= (bM M x).mp hx;obtain⟨Ie,Ig⟩:= (hP Z).mp uN;have fφ':= (bu M Z).mp Ie
    rw [(bh M 4 ⟨w,xw⟩ fφ'.1).mp ha]
    exact(hP _).mpr ⟨(bu M _).mpr (j6 M xw fφ'),
     fun r hr=> (sQ xw fφ' hr).mpr fun z hz=>Ig _ (uE hr xw hz).1⟩⟩
 rcases iy M sw s1 (fun _=>bg M) (fun _ _=>pK (gb M hl)) (P:=fun _ y=>y=bg M)
  (dX M (a6 1) (bH (bg M))) (fun _ _ _ _=>aQ) with⟨r0,Ee,_⟩
 rintro⟨b,hb,qU⟩;rw [(i6 M b).mp hb]at qU
 exact xn ((bl M sw s1).mpr Ee) (((hP _).mp (qU P hcl)).2 r0 ((bl M sw s1).mpr Ee))
end Sec5
end Mo428896Proof
theorem OMA.solution : type_of% @OMA.S_mo_428896.main := by
  intro U R hMK hMDP
  by_cases h : Nonempty U
  · let ⟨u₀⟩ := h
    let M : Mo428896Proof.bi U R := ⟨u₀, hMK⟩
    obtain ⟨κ, hκ⟩ := Mo428896Proof.oh M hMDP
    exact Mo428896Proof.ol M hκ
  · intro ⟨φ, _⟩
    exact h ⟨φ⟩
