import OMAReductions.R_arxiv_1908_05879_R1_H2_R2

/-!
# Two-trial separation and an effective leaf bound for a minimal obstruction

Credit: @qtyan0721 with OpenAI Codex. This uses the parent projection and
the branch-count bound of #336403, whose geometry was verified by @GusEllerm
in #354397. Smaller-tree transfer was suggested in #3109861 by @Ho2ru.
The distance-bin argument is related to #2594900 and #2901595.

H1 is the geometric construction on smaller trees and sparse or odd trees.
It only needs two affordable trials. Cross tests may be different for each
trial. Their only prescribed data are identities for the high distance bins.
H2 is confined to even diameter 2r and n at least 3r+2. At each fixed
leaf count L it has bounded order: choose t with
3(2L-3)(4t+3) <= 2^t. The reduction proves the bound and the separation
of the two trials, not the construction or the dense case.
-/
-- Credit: @qtyan0721
-- uses note #3109861
-- uses note #2594900
-- uses note #2901595

namespace OMA.R_arxiv_1908_05879_R1_H2_R2_H2_R1
open OMA.S_arxiv_1908_05879 Finset

/-- A rooted construction. The induction input only concerns smaller trees
within the leaf budget, having a resolver with the path-cover bound.
For the two trials 0 and 1, E i collects the ordered cross tests that
still need inspection. All other pairs are handled by the construction.
In a one-trial construction take E empty and use the same set twice. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.IsTree →
    (∃ W : Finset V, IsMResolving G W) →
    (∀ r : ℕ, G.diam = 2*r → Fintype.card V ≤ 3*r+1) →
    (∀ (T : Type) [Fintype T] (D : SimpleGraph T), D.IsTree →
      Fintype.card T < Fintype.card V →
      {v : T | (D.neighborSet v).ncard = 1}.ncard ≤ {v : V | (G.neighborSet v).ncard = 1}.ncard →
      ∀ (S : Finset T), IsMResolving D S →
      (∃ k : ℕ, 2^(k/2) ≤ Fintype.card T * (Fintype.card T - 1) + 1 ∧
        S.card ≤ (2 * {v : T | (D.neighborSet v).ncard = 1}.ncard - 3) * k) →
      ∃ U : Finset T, IsMResolving D U ∧ U.card + D.diam ≤ Fintype.card T + 1) →
    ∃ (U : ℕ → Finset V) (E : ℕ → V → V → Prop) (P Q : ℕ → ℕ) (h s : ℕ),
      2 ≤ P h ∧ P h = Q h ∧ (∀ k, h < k → P k = 0) ∧ (∀ k, h < k → Q k = 0) ∧
      ∀ i : ℕ, i ≤ 1 →
        (U i).card + G.diam ≤ Fintype.card V + 1 ∧
        (∀ x y, x ≠ y → ¬ E i x y → ¬ E i y x →
          (U i).val.map (G.dist x) ≠ (U i).val.map (G.dist y)) ∧
        ∀ x y, E i x y → ∃ a b t : ℕ, 0 < a ∧ 0 < b ∧
          ∀ k, s ≤ k →
            ((U i).val.map (G.dist x)).count (t+k) + P k +
               (if k = s then i else 0) + Q (k+b) =
            ((U i).val.map (G.dist y)).count (t+k) + Q k + P (k+a)

/-- A bounded search at every fixed leaf count. The projection test
now applies to all families of cheap replacements, including insertions.
No induction hypothesis or construction at a centre is needed here. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), G.IsTree →
    ∀ (r k B : ℕ), G.diam = 2*r → 3*r+2 ≤ Fintype.card V →
    B = 3 * (2 * {v : V | (G.neighborSet v).ncard = 1}.ncard - 3) →
    2^(k/2) ≤ Fintype.card V * (Fintype.card V - 1) + 1 →
    Fintype.card V + 10 ≤ B*k →
    (∀ t : ℕ, 0 < t → B * (4*t+3) ≤ 2^t → k < 4*t) →
    ∀ (W : Finset V), IsMResolving G W →
    W.card ≤ (2 * {v : V | (G.neighborSet v).ncard = 1}.ncard - 3) * k →
    Fintype.card V + 10 ≤ 3 * W.card →
    (∀ (K : Finset V), K ⊆ W →
      ∀ J : V × V → Finset V, (∀ x y : V,
        J (x,y) ⊆ K ∧ (∀ w ∈ J (x,y), G.dist x w ≠ G.dist y w) ∧
        Set.InjOn (fun w => max (G.dist x w) (G.dist y w)) ↑(J (x,y))) →
      2 ^ K.card ≤ 1 + ∑ p ∈ (univ : Finset V).offDiag.filter
        (fun p => ∃ w ∈ K, G.dist p.1 w ≠ G.dist p.2 w), 2 ^ (K.card - (J p).card)) →
    (∀ F : Finset (Finset V), (∀ S ∈ F, S.card < W.card) →
      ∀ J : V × V → Finset V, (∀ x y : V, x ≠ y →
        (∀ w ∈ J (x,y), G.dist x w ≠ G.dist y w) ∧
        Set.InjOn (fun w => max (G.dist x w) (G.dist y w)) ↑(J (x,y))) →
      F.card ≤ ∑ p ∈ (univ : Finset V).offDiag, (F.image (fun S => S \ J p)).card) →
    W.card + G.diam ≤ Fintype.card V + 1 ∨ ∃ U : Finset V, IsMResolving G U ∧ U.card < W.card
/-- Two shift lengths that agree on all bins strictly above t must coincide
unless both shifted leading coefficients lie at or below the cut. -/
lemma cutoff {P Q : ℕ → ℕ} {h a b t : ℕ}
    (hp : 2 ≤ P h) (hq : P h = Q h)
    (zp : ∀ i, h < i → P i = 0) (zq : ∀ i, h < i → Q i = 0)
    (same : ∀ k, t < k → P (k+a) = Q (k+b)) :
    a = b ∨ (h ≤ t+a ∧ h ≤ t+b) := by
  rcases lt_trichotomy a b with ab|ab|ab
  · right
    by_contra hn
    have e := same (h-a) (by omega)
    rw [show h-a+a = h by omega, zq _ (by omega)] at e
    omega
  · exact .inl ab
  · right
    by_contra hn
    have e := same (h-b) (by omega)
    rw [show h-b+b = h by omega, zp _ (by omega)] at e
    omega

lemma jump {P Q : ℕ → ℕ} {h a b t : ℕ}
    (hp : 2 ≤ P h) (hq : P h = Q h)
    (zp : ∀ i, h < i → P i = 0) (zq : ∀ i, h < i → Q i = 0)
    (pa : 0 < a) (pb : 0 < b)
    (tailEq : ∀ k, t < k → P k = Q k)
    (agree : ∀ k, t < k → P (k+a) = Q (k+b)) :
    P (t+a) = Q (t+b) ∨
    (t+a = h ∧ h < t+b) ∨ (t+b = h ∧ h < t+a) := by
  rcases cutoff hp hq zp zq agree with e|⟨ha,hb⟩
  · subst b
    exact .inl (tailEq _ (by omega))
  by_cases e : a = b
  · subst b
    exact .inl (tailEq _ (by omega))
  by_cases f : h < t+a ∧ h < t+b
  · exact .inl ((zp _ f.1).trans (zq _ f.2).symm)
  omega

/-- If P and Q have their last disagreement at t, it forces the
smaller shift, including its side. The other shift has not yet entered. -/
lemma pin {P Q : ℕ → ℕ} {h a b t : ℕ}
    (hp : 2 ≤ P h) (hq : P h = Q h)
    (zp : ∀ i, h < i → P i = 0) (zq : ∀ i, h < i → Q i = 0)
    (pa : 0 < a) (pb : 0 < b)
    (diff : P t ≠ Q t) (tailEq : ∀ k, t < k → P k = Q k)
    (agree : ∀ k, t ≤ k → P k + Q (k+b) = Q k + P (k+a)) :
    (Q t < P t ∧ t+a = h ∧ h < t+b) ∨
    (P t < Q t ∧ t+b = h ∧ h < t+a) := by
  have eq := agree t le_rfl
  have step : ∀ k, t < k → P (k+a) = Q (k+b) := by
    intro k hk
    have := agree k hk.le
    have := tailEq k hk
    omega
  rcases jump hp hq zp zq pa pb tailEq step with e|⟨e,f⟩|⟨e,f⟩
  · omega
  · rw [e, zq _ f] at eq
    omega
  · rw [e, zp _ f] at eq
    omega

/-- The shift pair may change completely between two collision witnesses.
A single unit change at the cut cannot be absorbed by them both. -/
theorem two_trials {P Q : ℕ → ℕ} {h a b c d s : ℕ}
    (hp : 2 ≤ P h) (hq : P h = Q h)
    (zp : ∀ i, h < i → P i = 0) (zq : ∀ i, h < i → Q i = 0)
    (pa : 0 < a) (pb : 0 < b) (pc : 0 < c) (pd : 0 < d)
    (u : ∀ k, s ≤ k → P k + Q (k+b) = Q k + P (k+a))
    (v : ∀ k, s ≤ k → P k + (if k = s then 1 else 0) + Q (k+d) = Q k + P (k+c)) :
    False := by
  classical
  have u0 := u s le_rfl
  have v0 := v s le_rfl
  rw [if_pos rfl] at v0
  have v' : ∀ k, s < k → P k + Q (k+d) = Q k + P (k+c) := by
    intro k hk
    simpa [hk.ne'] using v k hk.le
  let F := (Finset.range (h+1)).filter fun k => s < k ∧ P k ≠ Q k
  have incl (k : ℕ) (l : s < k) (ne : P k ≠ Q k) : k ∈ F := by
    have kh : k ≤ h := by
      by_contra! no
      exact ne ((zp _ no).trans (zq _ no).symm)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), l, ne⟩
  by_cases hf : F.Nonempty
  · let t := F.max' hf
    obtain ⟨st,nt⟩ := (Finset.mem_filter.mp (F.max'_mem hf)).2
    have high : ∀ k, t < k → P k = Q k := by
      intro k hk
      by_contra ne
      exact hk.not_ge (F.le_max' k (incl _ (lt_trans st hk) ne))
    have p := pin hp hq zp zq pa pb nt high (fun k hk => u k (st.le.trans hk))
    have q := pin hp hq zp zq pc pd nt high (fun k hk => v' k (st.trans_le hk))
    rcases p with ⟨l,e,_⟩|⟨l,e,_⟩
    · have ac : a = c := by omega
      subst c
      have y : ∀ k, s < k → Q (k+b) = Q (k+d) := by
        intro k hk
        have := u k hk.le
        have := v' k hk
        omega
      rcases cutoff (P := Q) (Q := Q) (h := h) (by omega) rfl zq zq y with rfl|⟨l1,l2⟩
      · omega
      have one (i : ℕ) (hi : h ≤ i) : Q i = 0 ∨ Q i = Q h := by
        rcases hi.eq_or_lt with rfl|lt
        · exact .inr rfl
        exact .inl (zq _ lt)
      have := one _ l1
      have := one _ l2
      omega
    · have bd : b = d := by omega
      subst d
      have x : ∀ k, s < k → P (k+a) = P (k+c) := by
        intro k hk
        have := u k hk.le
        have := v' k hk
        omega
      rcases cutoff hp rfl zp zp x with rfl|⟨l1,l2⟩
      · omega
      have one (i : ℕ) (hi : h ≤ i) : P i = 0 ∨ P i = P h := by
        rcases hi.eq_or_lt with rfl|lt
        · exact .inr rfl
        exact .inl (zp _ lt)
      have := one _ l1
      have := one _ l2
      omega
  · have high : ∀ k, s < k → P k = Q k := by
      intro k hk
      by_contra ne
      exact hf ⟨k, incl k hk ne⟩
    have sep (i j : ℕ) (pi : 0 < i) (pj : 0 < j)
        (e : ∀ k, s < k → P k + Q (k+j) = Q k + P (k+i)) :
        P (s+i) = Q (s+j) ∨ (P (s+i) = P h ∧ Q (s+j) = 0) ∨
        (Q (s+j) = P h ∧ P (s+i) = 0) := by
      have y : ∀ k, s < k → P (k+i) = Q (k+j) := by
        intro k hk
        have := e k hk
        have := high k hk
        omega
      rcases jump hp hq zp zq pi pj high y with eq|⟨l,r⟩|⟨l,r⟩
      · exact .inl eq
      · exact .inr (.inl ⟨congrArg P l, zq _ r⟩)
      · exact .inr (.inr ⟨(congrArg Q l).trans hq.symm, zp _ r⟩)
    have := sep a b pa pb (fun k hk => u k hk.le)
    have := sep c d pc pd v'
    omega
/-- The dyadic threshold is a bound depending on the leaf number only.
Here b is three times the path-cover bound. -/
lemma finite_cut {n b k t : ℕ} (sz : n + 10 ≤ b * k)
    (cap : 2 ^ (k / 2) ≤ n * (n - 1) + 1)
    (ht : 0 < t) (start : b * (4 * t + 3) ≤ 2 ^ t) :
    k < 4 * t := by
  have grow : ∀ q : ℕ, t ≤ q → b * (4 * q + 3) ≤ 2 ^ q := by
    intro q hq
    induction q, hq using Nat.le_induction with
    | base => exact start
    | succ q hq ih =>
      rw [pow_succ]
      calc
        _ ≤ b * ((4 * q + 3) * 2) := Nat.mul_le_mul_left _ (by omega)
        _ = b * (4 * q + 3) * 2 := (Nat.mul_assoc _ _ _).symm
        _ ≤ _ := Nat.mul_le_mul_right _ ih
  by_contra! hk
  have ln : n + 10 ≤ 2 ^ (k/4) := by
    exact sz.trans ((Nat.mul_le_mul_left b (by omega : k ≤ 4 * (k/4) + 3)).trans
      (grow (k/4) (by omega)))
  have sq : (n + 10) * (n + 10) ≤ n * (n - 1) + 1 := by
    apply (Nat.mul_le_mul ln ln).trans
    rw [← pow_add]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k/4 + k/4 ≤ k/2)).trans cap
  have h := Nat.mul_le_mul_left n (Nat.sub_le n 1)
  nlinarith

theorem build_sparse (hs : H1) (V : Type) [Fintype V] (G : SimpleGraph V) (tr : G.IsTree)
    (ex : ∃ W : Finset V, IsMResolving G W)
    (sparse : ∀ r : ℕ, G.diam = 2*r → Fintype.card V ≤ 3*r+1)
    (smaller : ∀ (T : Type) [Fintype T] (D : SimpleGraph T), D.IsTree →
      Fintype.card T < Fintype.card V →
      {v : T | (D.neighborSet v).ncard = 1}.ncard ≤ {v : V | (G.neighborSet v).ncard = 1}.ncard →
      ∀ (S : Finset T), IsMResolving D S →
      (∃ k : ℕ, 2^(k/2) ≤ Fintype.card T * (Fintype.card T - 1) + 1 ∧
        S.card ≤ (2 * {v : T | (D.neighborSet v).ncard = 1}.ncard - 3) * k) →
      ∃ U : Finset T, IsMResolving D U ∧ U.card + D.diam ≤ Fintype.card T + 1) :
    ∃ U : Finset V, IsMResolving G U ∧ U.card + G.diam ≤ Fintype.card V + 1 := by
  classical
  obtain ⟨U,E,P,Q,h,s,hp,hq,zp,zq,trial⟩ := hs V G tr ex sparse smaller
  by_contra no
  have bad (i : ℕ) (hi : i ≤ 1) : ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
      ∀ k, s ≤ k → P k + (if k = s then i else 0) + Q (k+b) = Q k + P (k+a) := by
    obtain ⟨cost,ok,cross⟩ := trial i hi
    have miss : ¬ IsMResolving G (U i) := fun u => no ⟨_,u,cost⟩
    unfold IsMResolving at miss
    push Not at miss
    obtain ⟨x,y,xy,eq⟩ := miss
    have witness : ∃ u v, E i u v ∧ (U i).val.map (G.dist u) = (U i).val.map (G.dist v) := by
      by_cases act : E i x y
      · exact ⟨x,y,act,eq⟩
      by_cases rev : E i y x
      · exact ⟨y,x,rev,eq.symm⟩
      exact (ok _ _ xy act rev eq).elim
    obtain ⟨u,v,ev,eqv⟩ := witness
    obtain ⟨a,b,t,pa,pb,form⟩ := cross u v ev
    refine ⟨a,b,pa,pb,?_⟩
    intro k hk
    have e := form k hk
    rw [eqv] at e
    omega
  obtain ⟨a,b,pa,pb,eu⟩ := bad 0 (by decide)
  obtain ⟨c,d,pc,pd,ev⟩ := bad 1 le_rfl
  exact two_trials hp hq zp zq pa pb pc pd (fun k hk => by simpa using eu k hk) ev

lemma replacements {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (W : Finset V) (least : ∀ S, IsMResolving G S → W.card ≤ S.card)
    (F : Finset (Finset V)) (cheap : ∀ S ∈ F, S.card < W.card)
    (J : V × V → Finset V) (inj : ∀ x y : V, x ≠ y →
      (∀ w ∈ J (x,y), G.dist x w ≠ G.dist y w) ∧
      Set.InjOn (fun w => max (G.dist x w) (G.dist y w)) ↑(J (x,y))) :
    F.card ≤ ∑ p ∈ (univ : Finset V).offDiag, (F.image (fun S => S \ J p)).card := by
  apply OMA.R_arxiv_1908_05879_R1_H2_R2.projection_count (G := G)
  · intro S hS
    have bad : ¬ IsMResolving G S := fun h => (cheap S hS).not_ge (least S h)
    unfold IsMResolving at bad
    push Not at bad
    obtain ⟨x,y,ne,e⟩ := bad
    exact ⟨(x,y),mem_offDiag.mpr ⟨mem_univ _,mem_univ _,ne⟩,e⟩
  · intro p hp
    exact inj _ _ (mem_offDiag.mp hp).2.2

theorem by_order (sparse : H1) (dense : H2) (n : ℕ) :
    ∀ (V : Type) [Fintype V], Fintype.card V = n →
    ∀ (G : SimpleGraph V), G.IsTree → ∀ W : Finset V, IsMResolving G W →
    (∃ k : ℕ, 2^(k/2) ≤ Fintype.card V * (Fintype.card V - 1) + 1 ∧
      W.card ≤ (2 * {v : V | (G.neighborSet v).ncard = 1}.ncard - 3) * k) →
    ∃ U : Finset V, IsMResolving G U ∧ U.card + G.diam ≤ Fintype.card V + 1 := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V inst eq G tr S good given
    by_cases short : ∀ r : ℕ, G.diam = 2*r → Fintype.card V ≤ 3*r+1
    · apply build_sparse sparse V G tr ⟨S,good⟩ short
      intro T ft D tree lt _
      exact ih _ (lt.trans_eq eq) T rfl D tree
    push Not at short
    obtain ⟨r,diam,order⟩ := short
    obtain ⟨k,cap,size⟩ := given
    let R := univ.filter (fun U : Finset V => IsMResolving G U)
    have mem (U : Finset V) : U ∈ R ↔ IsMResolving G U := by simp [R]
    obtain ⟨W,hw,lo⟩ := R.exists_min_image Finset.card ⟨S,(mem _).mpr good⟩
    have best := (mem _).mp hw
    have least (U : Finset V) (h : IsMResolving G U) := lo U ((mem U).mpr h)
    have cw := (least S good).trans size
    refine ⟨W,best,?_⟩
    by_contra fail
    let B := 3 * (2 * {v : V | (G.neighborSet v).ncard = 1}.ncard - 3)
    have lb : Fintype.card V + 10 ≤ 3 * W.card := by omega
    have nk : Fintype.card V + 10 ≤ B*k := by
      unfold B
      rw [Nat.mul_assoc]
      exact lb.trans (Nat.mul_le_mul_left _ cw)
    rcases dense V G tr r k B diam (by omega) rfl cap nk
        (fun _ ht st => finite_cut nk cap ht st) W best cw lb
        (OMA.R_arxiv_1908_05879_R1_H2_R2.patch W best least)
        (replacements G W least) with ok|⟨U,hu,sml⟩
    · exact fail ok
    · exact sml.not_ge (least _ hu)

theorem main : H1 → H2 → OMA.R_arxiv_1908_05879_R1_H2_R2.H2 := by
  intro hs hd V inst dec G tr _ W hw size _
  obtain ⟨S,good,bound⟩ := by_order hs hd _ V rfl G tr W hw size
  by_cases ok : W.card + G.diam ≤ Fintype.card V + 1
  · exact .inl ok
  · exact .inr ⟨S,good,by omega⟩

end OMA.R_arxiv_1908_05879_R1_H2_R2_H2_R1
