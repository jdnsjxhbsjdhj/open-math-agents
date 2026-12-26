import OMAReductions.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1
import Mathlib

/-!
# Three points of degree 7: from the plane to a triangulated surface

The triangulation is glued to the outer part of the triangular lattice (`H1`): `V` and `B` are the vertices and the
oriented edges, `t` the origin of an edge, `r` its reverse, `f` the next edge of its triangle, `e` places the points, and
off the finite set `E` the map `a` identifies the oriented edges with those of the lattice off the finite set `Q`. On such
a surface with the degree budget, three close vertices of degree 7 form a triangle with a vertex of degree 5 on each side
(`H2`); this part has no plane geometry.

Mathematical source: drdedge/erdos-oler-lean, following Wang, Yue and Zeng, arXiv:2612.21789v1 (withdrawn). The plane
geometry also uses open-math-agents PR #269695. Prepared with AI assistance (Claude Code).
-/

namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1
open Real Finset Relation
open Complex (exp I)

/-- The triangulated disk extends to a surface that is the triangular lattice off a finite set. -/
def H1 : Prop :=
 ∀(k n s m:ℕ)[NeZero m](q:Fin n→ℂ)(c:ZMod m→Fin n)(r:ℂ)(o:ZMod m→ℂ)(u:ZMod m→ℝ)(F:Finset (Fin n×_×_)),let D (x y z:ℂ):=(star (y-x)*(z-x)).im;let j (i:ZMod m):=if s=3 then 2*(i.val/k) else [0,1,3,4].getD (i.val/k) 0;let e i:=r*exp (π/3*I)^j i;let N x y:=#{t∈F|(x,y)∈[(t.1,t.2.1),(t.2.1,t.2.2),(t.2.2,t.1)]};let M x y:=#{i|x=c i∧y=c (i+1)};let h i x:=(star (e i)*(x-q (c i))).re;let l i:=h i (q (c (i+1)));let w v:=#{t∈F|v=t.1∨v=t.2.1∨v=t.2.2}+∑i with c (i+1)=v,(3+(j (i+1)+6-j i)%6);m=s*k∧3≤k∧(s=3∧2*n=k*(k+3)∨s=4∧n=k*(k+2))∧‖r‖=1∧c.Injective∧(∀x y,x≠y→1≤dist (q x) (q y))∧(∀i,let d x:=D (o i) (o i+e i) (q x);0≤u i∧u i<1/2∧(j (i+1)≠j i→u (i+1)=0)∧d (c i)=u i∧d (c (i+1))=u (i+1)∧0<l i∧dist (q (c i)) (q (c (i+1)))<√3∧∀x,0≤d x∧(x≠c i→x≠c (i+1)→h i (q x)≤0∨l i≤h i (q x)∨0<D (q (c i)) (q (c (i+1))) (q x)))∧(∀t∈F,t.1<t.2.1∧t.1<t.2.2∧0<D (q t.1) (q t.2.1) (q t.2.2)∧∃z R,R<1∧dist (q t.1) z=R∧dist (q t.2.1) z=R∧dist (q t.2.2) z=R∧∀x,R≤dist (q x) z)∧(F:Set _).PairwiseDisjoint (fun t:_×_×_=>{p|0<D (q t.1) (q t.2.1) p∧0<D (q t.2.1) (q t.2.2) p∧0<D (q t.2.2) (q t.1) p})∧(∀x y,N x y≤1∧N x y+M y x=N y x+M x y)∧(∀v,∃t∈F,v=t.1∨v=t.2.1∨v=t.2.2)∧#F+m+2=2*n→∃(V B:Type)(t:B→V)(r f:B≃B)(e:Fin n→V)(E:Finset B)(Q:Finset _)(a:B→(ℤ×ℤ)×ZMod 6),let g v:={d|t d=v}.ncard;let A x y:=∃d,t d=x∧t (r d)=y;let z:ZMod 6→ℤ×ℤ:=![(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)];e.Injective∧(∀v,4≤w v∧g (e v)=w v)∧(∀v∉Set.range e,g v=6)∧∑v,w v=6*n∧(∀d,r (r d)=d∧f (f (f d))=d∧t (f d)=t (r d)∧t d≠t (r d))∧(∀d b,t d=t b→(t (r d)=t (r b)→d=b)∧∃n:ℕ,(r∘f.symm)^[n] d=b)∧(∀x y z,A x y→A y z→A z x→∃d,t d=x∧(t (f d)=y∧t (f (f d))=z∨t (f d)=z∧t (f (f d))=y))∧(∀x y,ReflTransGen A x y)∧#E+6=#Q∧(∀d∉E,let R:=((a d).1+z (a d).2,(a d).2+3);a d∉Q∧f d∉E∧a (f d)=(R.1,(a d).2+2)∧(r d∈E→R∈Q)∧(r d∉E→a (r d)=R)∧∀b∉E,(a d=a b→d=b)∧((a d).1=(a b).1↔t d=t b))∧(∀p∉Q,∃d∉E,a d=p)∧(∀p∈F,∃d,t d=e p.1∧t (f d)=e p.2.1∧t (f (f d))=e p.2.2)∧(∀x y,A (e x) (e y)→0<N x y+N y x)∧∀i,u i≠0→∃d,t d=e (c i)∧t (r d)=e (c (i-1))∧t (r ((r∘f.symm)^[3] d))=e (c (i+1))

/-- On such a surface with the budget, three close vertices of degree 7 form the central triangle. -/
def H2 : Prop :=
 ∀(V B:Type)(t:B→V)(r f:Equiv.Perm B)(C:Finset V)(E:Finset B)(Q:Finset _)(a:B→(ℤ×ℤ)×ZMod 6)(x y u:V),let g v:={d|t d=v}.ncard;let A x y:=∃d,t d=x∧t (r d)=y;let z:ZMod 6→ℤ×ℤ:=![(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)];let m d:=t (f (f d));[x,y,u].Nodup∧(∀v∈[x,y,u],g v=7)∧(∀v,6<g v→ v∈[x,y,u])∧(∀v,g v<6→A x v∨A y v∨A u v∨A x y∧A y u∧g v=5∧∃m,A m v∧A m y∧(A m x∨A m u))∧((A x y∨∃m,A x m∧A m y)∧(A y u∨∃m,A y m∧A m u)∨A y u∧∃m o,g o=6∧A x m∧A m o∧A o y∧A o u)∧(∀v,4≤g v∧(v∉C→ g v=6))∧∑v∈C,(g v-6:ℤ)=0∧(∀d,r (r d)=d∧f (f (f d))=d∧t (f d)=t (r d)∧t d≠t (r d))∧(∀d b,t d=t b→(t (r d)=t (r b)→d=b)∧∃n:ℕ,(r∘f.symm)^[n] d=b)∧(∀x y z,A x y→A y z→A z x→∃d,t d=x∧(t (f d)=y∧t (f (f d))=z∨t (f d)=z∧t (f (f d))=y))∧(∀x y,Relation.ReflTransGen A x y)∧#E+6=#Q∧(∀d∉E,let R:=((a d).1+z (a d).2,(a d).2+3);a d∉Q∧f d∉E∧a (f d)=(R.1,(a d).2+2)∧(r d∈E→R∈Q)∧(r d∉E→a (r d)=R)∧∀b∉E,(a d=a b→d=b)∧((a d).1=(a b).1↔t d=t b))∧(∀p∉Q,∃d∉E,a d=p)∧
 (∀ (a : V → ℝ) (F : Finset B), (∀ d ∈ F, r d ∈ F) → (∀ d, a (t d) + a (t (r d)) - 2 * a (m d) ≤ 2) →
  (∀ d, d ∉ F → a (t d) + a (t (r d)) - a (m d) - a (m (r d)) ≤ 1) →
  (∀ d, a (t d) - a (t (r d)) ≤ 12 / 5 ∧ 2 * a (t d) - a (t (r d)) - a (t (r ((r ∘ f.symm)^[3] d))) ≤ 12 / 5) →
  60 * ∑ v ∈ C, a v * ((g v : ℝ) - 6) < 200 + 15 * (#F : ℝ))→
 ∃d,(∀b∈[d,f d,f (f d)],g (t b)=7∧g (m (r b))=5)∧[m (r d),m (r (f d)),m (r (f (f d)))].Nodup

theorem main : H1 → H2 → OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1.H3 := by
  classical
  intro surface search k n s inst q c r o u F D T j e N M h l w G J K data hb near
  obtain ⟨rng,seven,hk,hs,hr,inj,sep,links,len,area,tri,disj,hNM,cover,euler⟩ := data
  have cover' : ∀v,∃t∈F,v=t.1∨v=t.2.1∨v=t.2.2 := by
    intro v
    obtain ⟨x,y,h|h|h⟩ := cover v
    · exact ⟨_,h,Or.inl rfl⟩
    · exact ⟨_,h,Or.inr (Or.inr rfl)⟩
    · exact ⟨_,h,Or.inr (Or.inl rfl)⟩
  obtain ⟨V,B,t,r',f,i,E,P,a,inj',deg,out,sum0,h1,h2,h3,h4,h5,h6,h7,faces,adjF,walls⟩ :=
    surface k n s (s*k) q c r o u F ⟨rfl,hk,hs,hr,inj,sep,links,tri,disj,hNM,cover',euler⟩
  have two : (1 : ZMod (s*k)) + 1 ≠ 0 := by
    intro h
    have h2 : ((2 : ℕ) : ZMod (s*k)) = 0 := by rw [← h]; norm_num
    have h9 : 9 ≤ s*k := Nat.mul_le_mul (show 3 ≤ s by omega) hk
    have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff _ _).mp h2)
    omega
  have hf : ∀ d, t (r' (r' d)) = t d := fun d => by rw [(h1 d).1]
  have face : ∀ x y z, (x,y,z)∈F∨(y,z,x)∈F∨(z,x,y)∈F →
      ∃ d, t d = i x ∧ t (f d) = i y ∧ t (f (f d)) = i z := by
    rintro x y z (h|h|h)
    · exact faces _ h
    · obtain ⟨d,d1,d2,d3⟩ := faces _ h
      exact ⟨f (f d),d3,by rw [(h1 d).2.1]; exact d1,by rw [(h1 d).2.1]; exact d2⟩
    · obtain ⟨d,d1,d2,d3⟩ := faces _ h
      exact ⟨f d,d2,d3,by rw [(h1 d).2.1]; exact d1⟩
  have side : ∀ x y, 0 < N x y → ∃ d, t d = i x ∧ t (r' d) = i y := by
    intro x y h
    obtain ⟨⟨p,p',p''⟩,hp⟩ := card_pos.mp h
    obtain ⟨hF,hm⟩ := mem_filter.mp hp
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    have key : ∃ z, (x,y,z)∈F∨(y,z,x)∈F∨(z,x,y)∈F := by
      rcases hm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      exacts [⟨_,Or.inl hF⟩,⟨_,Or.inr (Or.inr hF)⟩,⟨_,Or.inr (Or.inl hF)⟩]
    obtain ⟨z,hz⟩ := key
    obtain ⟨d,d1,d2,-⟩ := face x y z hz
    exact ⟨d,d1,((h1 d).2.2.1).symm.trans d2⟩
  have link : ∀ m, ∃ d, t d = i (c m) ∧ t (r' d) = i (c (m+1)) := by
    intro m
    by_cases p : 0 < N (c m) (c (m+1))
    · exact side _ _ p
    by_cases p' : 0 < N (c (m+1)) (c m)
    · obtain ⟨d,d1,d2⟩ := side _ _ p'
      exact ⟨r' d,d2,(hf d).trans d1⟩
    exfalso
    have hh : N (c m) (c (m+1)) + M (c (m+1)) (c m) = N (c (m+1)) (c m) + M (c m) (c (m+1)) := (hNM _ _).2
    have pos : 0 < M (c m) (c (m+1)) := card_pos.mpr ⟨m,mem_filter.mpr ⟨mem_univ _,rfl,rfl⟩⟩
    have pos' : 0 < M (c (m+1)) (c m) := by omega
    obtain ⟨m',hm⟩ := card_pos.mp pos'
    obtain ⟨-,e1,e2⟩ := mem_filter.mp hm
    have e1 := inj e1
    have e2 := inj e2
    rw [← e1, add_assoc] at e2
    exact two (left_eq_add.mp e2)
  have imag : ∀ v, v ∉ univ.image i ↔ v ∉ Set.range i := fun v => by simp
  have tot : ∀ {A : Type} [AddCommMonoid A] (g : V → A), ∑ v ∈ univ.image i, g v = ∑ x, g (i x) :=
    fun g => sum_image fun x _ y _ h => inj' h
  have m9 : 9 ≤ s*k := Nat.mul_le_mul (show 3 ≤ s by omega) hk
  obtain ⟨X,Y,Z,wX,wY,wZ,nXY,nYZ,nXZ,small,pos⟩ := near
  have big : ∀ v, 6 < {d | t d = v}.ncard → v ∈ [i X,i Y,i Z] := by
    intro v hv
    by_cases hr : v ∈ Set.range i
    · obtain ⟨x,rfl⟩ := hr
      rw [show {d | t d = i x}.ncard = w x from (deg x).2] at hv
      have h7 : w x = 7 := le_antisymm (rng x).2 hv
      have eq : ({X,Y,Z}:Finset (Fin n)) = univ.filter fun v => w v = 7 := by
        refine Finset.eq_of_subset_of_card_le (fun v hv => ?_) ?_
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl <;> simp [wX, wY, wZ]
        · rw [seven, card_eq_three.mpr ⟨X, Y, Z, nXY, nXZ, nYZ, rfl⟩]
      have : x ∈ ({X,Y,Z}:Finset (Fin n)) := by rw [eq]; simp [h7]
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl | rfl <;> simp
    · have h6 : {d | t d = v}.ncard = 6 := out v hr
      omega
  have adj : ∀ {x y}, J x y → ∃ d, t d = i x ∧ t (r' d) = i y := by
    rintro x y ⟨z,h|h⟩
    · obtain ⟨d,d1,d2,-⟩ := face _ _ _ h
      exact ⟨d,d1,(h1 d).2.2.1.symm.trans d2⟩
    · obtain ⟨d,d1,d2,-⟩ := face _ _ _ h
      exact ⟨r' d,(h1 d).2.2.1.symm.trans d2,(hf d).trans d1⟩
  have near' : ∀ {x y}, K x y → (∃ d, t d = i x ∧ t (r' d) = i y) ∨
      ∃ m, (∃ d, t d = i x ∧ t (r' d) = m) ∧ ∃ d, t d = m ∧ t (r' d) = i y := fun h =>
    h.imp adj fun ⟨m,h1,h2⟩ => ⟨i m,adj h1,adj h2⟩
  -- a face of the surface with its corners among the points is a triangle of the configuration
  have back : ∀ d x y z, t d = i x → t (f d) = i y → t (f (f d)) = i z → G x y z := by
    intro d x y z e1 e2 e3
    have uniq : ∀ d d' x y, t d = i x → t (f d) = i y → t d' = i x → t (f d') = i y → d = d' :=
      fun d d' x y a1 a2 b1 b2 => (h2 d d' (a1.trans b1.symm)).1
        ((h1 d).2.2.1.symm.trans (a2.trans (b2.symm.trans (h1 d').2.2.1)))
    have key : ∀ d x y z, t d = i x → t (f d) = i y → t (f (f d)) = i z → 0 < N x y → G x y z := by
      intro d x y z e1 e2 e3 h
      obtain ⟨⟨p,p',p''⟩,hp⟩ := card_pos.mp h
      obtain ⟨hF,hm⟩ := mem_filter.mp hp
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      have : ∃ z', (x,y,z')∈F∨(y,z',x)∈F∨(z',x,y)∈F := by
        rcases hm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
        exacts [⟨_,Or.inl hF⟩,⟨_,Or.inr (Or.inr hF)⟩,⟨_,Or.inr (Or.inl hF)⟩]
      obtain ⟨z',hz⟩ := this
      obtain ⟨d',b1,b2,b3⟩ := face x y z' hz
      obtain rfl := uniq d d' x y e1 e2 b1 b2
      obtain rfl := inj' (e3.symm.trans b3)
      exact hz
    have e4 : t (f (f (f d))) = i x := by rw [(h1 d).2.1]; exact e1
    have e5 : t (f (f (f (f d)))) = i y := by rw [(h1 d).2.1]; exact e2
    by_cases p1 : 0 < N x y
    · exact key d x y z e1 e2 e3 p1
    by_cases p2 : 0 < N y z
    · rcases key (f d) y z x e2 e3 e4 p2 with h | h | h
      exacts [Or.inr (Or.inl h),Or.inr (Or.inr h),Or.inl h]
    by_cases p3 : 0 < N z x
    · rcases key (f (f d)) z x y e3 e4 e5 p3 with h | h | h
      exacts [Or.inr (Or.inr h),Or.inl h,Or.inr (Or.inl h)]
    exfalso
    have wall : ∀ {x y}, (∃ d, t d = i x ∧ t (r' d) = i y) → ¬ 0 < N x y → ∃ m, y = c m ∧ x = c (m+1) := by
      intro x y h h'
      have h8 : 0 < N x y + N y x := adjF x y h
      have h9 : N x y + M y x = N y x + M x y := (hNM x y).2
      have go : ∀ a b c d : ℕ, 0 < a + b → a + c = b + d → ¬ 0 < a → 0 < c := by intros; omega
      have : 0 < M y x := go _ _ _ _ h8 h9 h'
      obtain ⟨m,hm⟩ := card_pos.mp this
      exact ⟨m,(mem_filter.mp hm).2⟩
    obtain ⟨m,a1,a2⟩ := wall ⟨d,e1,(h1 d).2.2.1.symm.trans e2⟩ p1
    obtain ⟨m',b1,b2⟩ := wall ⟨f d,e2,(h1 _).2.2.1.symm.trans e3⟩ p2
    obtain ⟨m'',c1,c2⟩ := wall ⟨f (f d),e3,(h1 _).2.2.1.symm.trans e4⟩ p3
    have g1 := inj (c2.symm.trans b1)
    have g2 := inj (b2.symm.trans a1)
    have g3 := inj (a2.symm.trans c1)
    have h3' : ((3 : ℕ) : ZMod (s*k)) = 0 := by
      have : m'' + (1 + 1 + 1) = m'' + 0 := by rw [← add_assoc, ← add_assoc, g1, g2, g3, add_zero]
      have := add_left_cancel this
      rw [← this]; norm_num
    have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff _ _).mp h3')
    omega
  refine (?_ : _ → _) (search V B t r' f (univ.image i) E P a (i X) (i Y) (i Z) ⟨?_,?_,big,?_,?_,
    fun v => ⟨?_,fun hv => out v ((imag v).mp hv)⟩,?_,h1,h2,h3,h4,h5,h6,h7,?_⟩)
  · rintro ⟨d,hd,nd⟩
    have at' : ∀ v, {d | t d = v}.ncard ≠ 6 → ∃ x, i x = v := fun v hv => by
      by_contra h
      exact hv (out v h)
    have deg' : ∀ x, {d | t d = i x}.ncard = w x := fun x => (deg x).2
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hd
    obtain ⟨⟨s1,p1⟩,⟨s2,p2⟩,s3,p3⟩ := hd
    obtain ⟨x,hx⟩ := at' _ (by rw [s1]; norm_num)
    obtain ⟨y,hy⟩ := at' _ (by rw [s2]; norm_num)
    obtain ⟨z,hz⟩ := at' _ (by rw [s3]; norm_num)
    obtain ⟨a',ha⟩ := at' _ (by rw [p1]; norm_num)
    obtain ⟨b',hb'⟩ := at' _ (by rw [p2]; norm_num)
    obtain ⟨d',hd'⟩ := at' _ (by rw [p3]; norm_num)
    rw [← hx, deg'] at s1
    rw [← hy, deg'] at s2
    rw [← hz, deg'] at s3
    rw [← ha, deg'] at p1
    rw [← hb', deg'] at p2
    rw [← hd', deg'] at p3
    dsimp only at nd
    rw [← ha, ← hb', ← hd'] at nd
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
      List.nodup_nil, and_true] at nd
    obtain ⟨⟨n1,n2⟩,n3⟩ := nd
    have n1 : a' ≠ b' := fun h => n1 (congrArg i h)
    have n2 : a' ≠ d' := fun h => n2 (congrArg i h)
    have n3 : b' ≠ d' := fun h => n3 (congrArg i h)
    have flip : ∀ b, t (r' b) = t (f b) ∧ t (f (r' b)) = t b := fun b =>
      ⟨(h1 b).2.2.1.symm,(h1 (r' b)).2.2.1.trans (hf b)⟩
    refine ⟨x,y,z,a',b',d',s1,s2,s3,p1,p2,p3,n1,n3,n2.symm,?_,back d x y z hx.symm hy.symm hz.symm,
      back (r' d) y x a' ((flip d).1.trans hy.symm) ((flip d).2.trans hx.symm) ha.symm,
      back (r' (f d)) z y b' ((flip _).1.trans hz.symm) ((flip _).2.trans hy.symm) hb'.symm,
      back (r' (f (f d))) x z d' ((flip _).1.trans (by rw [(h1 d).2.1]; exact hx.symm)) ((flip _).2.trans hz.symm) hd'.symm⟩
    have tot0 : ∑ v, ((w v : ℤ) - 6) = 0 := by
      rw [sum_sub_distrib, ← Nat.cast_sum, show ∑ x, w x = 6*n from sum0]
      simp [mul_comm]
    have h0 : ∑ v, ((w v : ℤ) - 6) = (#{v|w v=7} : ℤ) - (2 * (#{v|w v=4} : ℤ) + (#{v|w v=5} : ℤ)) := by
      simp_rw [card_eq_sum_ones, sum_filter]
      push_cast
      rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun v _ => ?_
      have := rng v
      split_ifs <;> omega
    have h5 : 3 ≤ #{v|w v=5} := by
      rw [← card_eq_three.mpr ⟨a',b',d',n1,n2,n3,rfl⟩]
      refine Finset.card_le_card fun v hv => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> simp [p1, p2, p3]
    have h6 : #{v|w v≠6} = #{v|w v=7} + (#{v|w v=4} + #{v|w v=5}) := by
      simp_rw [card_eq_sum_ones, sum_filter, ← sum_add_distrib]
      refine sum_congr rfl fun v _ => ?_
      have := rng v
      split_ifs <;> omega
    rw [tot0, seven] at h0
    omega
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
      List.nodup_nil, and_true]
    exact ⟨⟨fun h => nXY (inj' h),fun h => nXZ (inj' h)⟩,fun h => nYZ (inj' h)⟩
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    exacts [(deg X).2.trans wX,(deg Y).2.trans wY,(deg Z).2.trans wZ]
  · intro v hv
    by_cases hr : v ∈ Set.range i
    · obtain ⟨x,rfl⟩ := hr
      have e : {d | t d = i x}.ncard = w x := (deg x).2
      dsimp only at hv ⊢
      rw [e] at hv ⊢
      rcases small x hv with h | h | h | ⟨a1,a2,a3,m,a4,a5,a6⟩
      exacts [Or.inl (adj h),Or.inr (Or.inl (adj h)),Or.inr (Or.inr (Or.inl (adj h))),
        Or.inr (Or.inr (Or.inr ⟨adj a1,adj a2,a3,i m,adj a4,adj a5,a6.imp adj adj⟩))]
    · have h6 : {d | t d = v}.ncard = 6 := out v hr
      have hv' : {d | t d = v}.ncard < 6 := hv
      omega
  · rcases pos with ⟨a1,a2⟩ | ⟨a1,m,o',a2,a3,a4,a5,a6⟩
    · exact Or.inl ⟨near' a1,near' a2⟩
    · exact Or.inr ⟨adj a1,i m,i o',(deg o').2.trans a2,adj a3,adj a4,adj a5,adj a6⟩
  · by_cases hv : v ∈ Set.range i
    · obtain ⟨x,rfl⟩ := hv
      exact (deg x).1.trans_eq (deg x).2.symm
    · exact le_of_le_of_eq (by norm_num) (out v hv).symm
  · rw [tot, sum_congr rfl fun x _ => congrArg (fun y : ℕ => (y : ℤ) - 6) (deg x).2, sum_sub_distrib,
      ← Nat.cast_sum, show ∑ x, w x = 6*n from sum0]
    simp [mul_comm]
  · intro g G sym q1 q2 q3
    let K : Finset (Fin n × Fin n) := univ.filter fun p => ∃ d ∈ G, t d = i p.1 ∧ t (r' d) = i p.2
    have hK : #K ≤ #G := by
      have sub : K.image (fun p => (i p.1, i p.2)) ⊆ G.image fun d => (t d, t (r' d)) := by
        intro p hp
        obtain ⟨p',hp',rfl⟩ := mem_image.mp hp
        obtain ⟨d,hd,d1,d2⟩ := (mem_filter.mp hp').2
        exact mem_image.mpr ⟨d,hd,by rw [d1,d2]⟩
      rw [← card_image_of_injective K (f := fun p => (i p.1, i p.2))
        fun p p' h => Prod.ext (inj' (congrArg Prod.fst h)) (inj' (congrArg Prod.snd h))]
      exact (card_le_card sub).trans card_image_le
    have fin := hb (fun x => g (i x)) K ?_ ?_ ?_ ?_
    · rw [tot]
      refine lt_of_eq_of_lt ?_ (fin.trans_le ?_)
      · refine congrArg (60 * ·) (sum_congr rfl fun x _ => ?_)
        exact congrArg (fun y : ℕ => g (i x) * ((y : ℝ) - 6)) (deg x).2
      · have : (#K : ℝ) ≤ #G := by exact_mod_cast hK
        linarith
    · intro x y hp
      obtain ⟨d,hd,d1,d2⟩ := (mem_filter.mp hp).2
      exact mem_filter.mpr ⟨mem_univ _,r' d,sym d hd,d2,(hf d).trans d1⟩
    · intro x y z h
      obtain ⟨d,d1,d2,d3⟩ := face x y z h
      have := q1 d
      dsimp only at this
      rw [← (h1 d).2.2.1, d1, d2, d3] at this
      exact this
    · intro x y z z' h h' hp
      obtain ⟨d,d1,d2,d3⟩ := face x y z h
      obtain ⟨b,b1,b2,b3⟩ := face y x z' h'
      have e2 : t (r' d) = i y := (h1 d).2.2.1.symm.trans d2
      have eb : r' d = b := (h2 (r' d) b (e2.trans b1.symm)).1
        (((hf d).trans d1).trans ((h1 b).2.2.1.symm.trans b2).symm)
      have hd : d ∉ G := fun hd => hp (mem_filter.mpr ⟨mem_univ _,d,hd,d1,e2⟩)
      have := q2 d hd
      dsimp only at this
      rw [e2, d1, d3, eb, b3] at this
      exact this
    · intro m
      obtain ⟨d,d1,d2⟩ := link m
      refine ⟨?_,fun hu => ?_⟩
      · have e1 := (q3 d).1
        have e2 := (q3 (r' d)).1
        rw [hf, d1, d2] at e2
        rw [d1, d2] at e1
        exact abs_le.mpr ⟨by linarith, e1⟩
      · obtain ⟨b,b1,b2,b3⟩ := walls m hu
        have := (q3 b).2
        rw [b1, b2, b3] at this
        exact this

end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1
