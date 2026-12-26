import OMAReductions.R_Erdos813_erdos_813_R2_H2_R1

/-! The neighbourhood expansion argument of Bucić and Sudakov, §2.1, for k = 4. -/

open Finset Erdos813
namespace SevenBound
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n))

noncomputable def nb (S : Finset (Fin n)) (v : (Fin n)) := S.filter (Gᶜ.Adj v)

lemma mem {S : Finset (Fin n)} {v w : (Fin n)} : w ∈ nb G S v ↔ w ∈ S ∧ Gᶜ.Adj v w :=
  mem_filter

def Free (S : Finset (Fin n)) := ∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b

lemma one {S t : Finset (Fin n)} (h : Free G S) (ht : G.IsNClique 3 t) :
    (t ∩ S).card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  obtain ⟨ha, ha'⟩ := mem_inter.mp ha
  obtain ⟨hb, hb'⟩ := mem_inter.mp hb
  exact Classical.byContradiction fun e => h a ha' b hb' (ht.isClique ha hb e)

lemma split (hg : EverySevenHasTriangle G) (A B : Finset (Fin n)) (ha : Free G A)
    (hb : Free G B) (hd : Disjoint A B) (hc : A.card + B.card = 7) : False := by
  obtain ⟨t, ht, h⟩ := hg _ ((card_union_of_disjoint hd).trans hc)
  have he : t ⊆ t ∩ A ∪ t ∩ B := by
    intro i hi
    exact mem_union.mpr ((mem_union.mp (ht hi)).imp (fun u => mem_inter.mpr ⟨hi,u⟩)
      (fun u => mem_inter.mpr ⟨hi,u⟩))
  have := (card_le_card he).trans (card_union_le _ _)
  have := one G ha h
  have := one G hb h
  have := h.card_eq
  omega

lemma triple {a b c : (Fin n)} (ab : Gᶜ.Adj a b) (ac : Gᶜ.Adj a c) (bc : Gᶜ.Adj b c) :
    Free G {a,b,c} ∧ ({a,b,c} : Finset (Fin n)).card = 3 := by
  constructor
  · have h (x y : (Fin n)) (e : Gᶜ.Adj x y) : ¬ G.Adj x y := e.2
    simp [Free, h _ _ ab, h _ _ ac, h _ _ bc, h _ _ ab.symm, h _ _ ac.symm,
      h _ _ bc.symm]
  · simp [ab.ne, ac.ne, bc.ne]

lemma expand (S : Finset (Fin n)) (d : ℕ) :
    ∃ A ⊆ S, S.card ≤ A.card + G.cliqueNum * d + G.cliqueNum ∧
      ∀ T ⊆ A, G.IsClique (T : Set (Fin n)) →
        T.card * d ≤ (A.filter fun w => ∃ t ∈ T, Gᶜ.Adj t w).card := by
  suffices ∀ k : ℕ, (∀ T ⊆ S, G.IsClique (T : Set (Fin n)) → T.card ≤ k) →
      ∃ A ⊆ S, S.card ≤ A.card + k * d + k ∧
        ∀ T ⊆ A, G.IsClique (T : Set (Fin n)) →
          T.card * d ≤ (A.filter fun w => ∃ t ∈ T, Gᶜ.Adj t w).card from
    this _ fun _ _ h => h.card_le_cliqueNum
  intro k hk
  induction S using Finset.strongInductionOn generalizing k with
  | _ S ih =>
    by_cases h : ∀ T ⊆ S, G.IsClique (T : Set (Fin n)) →
        T.card * d ≤ (S.filter fun w => ∃ t ∈ T, Gᶜ.Adj t w).card
    · exact ⟨S, Subset.rfl, by omega, h⟩
    push Not at h
    obtain ⟨T, ts, tc, bad⟩ := h
    let U := S.filter fun w => ∃ t ∈ T, Gᶜ.Adj t w
    let B := S \ (T ∪ U)
    have bs : B ⊆ S := sdiff_subset
    have bt : Disjoint T B := disjoint_left.mpr fun x hx hy =>
      (mem_sdiff.mp hy).2 (mem_union_left _ hx)
    have pos : 0 < T.card := Nat.pos_of_ne_zero fun e => by simp [e] at bad
    have lt : B ⊂ S := ⟨bs, fun e => by
      obtain ⟨x,hx⟩ := card_pos.mp pos
      exact disjoint_left.mp bt hx (e (ts hx))⟩
    have bound (Y : Finset (Fin n)) (hy : Y ⊆ B) (cy : G.IsClique (Y : Set (Fin n))) :
        Y.card ≤ k - T.card := by
      have cross (a : (Fin n)) (ha : a ∈ T) (b : (Fin n)) (hb : b ∈ Y) : G.Adj a b := by
        have m := mem_sdiff.mp (hy hb)
        by_contra no
        exact m.2 (mem_union_right _ (mem_filter.mpr ⟨m.1,a,ha,
          show Gᶜ.Adj a b from ⟨fun e => disjoint_left.mp bt (e ▸ ha) (hy hb), no⟩⟩))
      have c : G.IsClique (↑(T ∪ Y) : Set (Fin n)) := by
        intro a ha b hb ne
        rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp hb with hb|hb
        · exact tc ha hb ne
        · exact cross a ha b hb
        · exact (cross b hb a ha).symm
        · exact cy ha hb ne
      have z := hk _ (union_subset ts (hy.trans bs)) c
      rw [card_union_of_disjoint (bt.mono_right hy)] at z
      omega
    obtain ⟨A, ab, size, ex⟩ := ih B lt _ bound
    refine ⟨A, ab.trans bs, ?_, ex⟩
    rw [Nat.sub_mul] at size
    have cover : S ⊆ B ∪ (T ∪ U) := by
      intro x hx
      by_cases e : x ∈ T ∪ U
      · exact mem_union_right _ e
      exact mem_union_left _ (mem_sdiff.mpr ⟨hx,e⟩)
    have := (card_le_card cover).trans (card_union_le _ _)
    have := card_union_le T U
    have := hk _ ts tc
    have := Nat.mul_le_mul_right d (hk _ ts tc)
    change U.card < T.card * d at bad
    -- Account for the removed clique separately.
    omega

def Fan (v x : (Fin n)) (A : Finset (Fin n)) :=
  Free G A ∧ A.card = 3 ∧ v ∉ A ∧ x ∈ A ∧ ∀ a ∈ A, G.Adj v a → a = x

lemma tips (hg : EverySevenHasTriangle G) {v x y : (Fin n)} {A B : Finset (Fin n)}
    (ha : Fan G v x A) (hb : Fan G v y B) (hd : Disjoint A B) : G.Adj x y := by
  obtain ⟨fa, ca, va, xa, ax⟩ := ha
  obtain ⟨fb, cb, vb, yb, by'⟩ := hb
  have size : (insert v (A ∪ B)).card = 7 := by
    rw [card_insert_of_notMem (by simp [va,vb]), card_union_of_disjoint hd, ca, cb]
  obtain ⟨t, sub, h⟩ := hg _ size
  have vt : v ∈ t := by
    by_contra no
    have he : t ⊆ t ∩ A ∪ t ∩ B := by
      intro i hi
      have u := (mem_insert.mp (sub hi)).resolve_left (fun e => no (e ▸ hi))
      exact mem_union.mpr ((mem_union.mp u).imp (fun z => mem_inter.mpr ⟨hi,z⟩)
        (fun z => mem_inter.mpr ⟨hi,z⟩))
    have := (card_le_card he).trans (card_union_le _ _)
    have := one G fa h
    have := one G fb h
    have := h.card_eq
    omega
  have sub' : t ⊆ {v,x,y} := by
    intro i hi
    rcases mem_insert.mp (sub hi) with e|u
    · exact mem_insert_self _ _ |> fun m => e.symm ▸ m
    rcases mem_union.mp u with a|b
    · have e := ax i a (h.isClique vt hi (fun e => va (e.symm ▸ a)))
      simp [e]
    · have e := by' i b (h.isClique vt hi (fun e => vb (e.symm ▸ b)))
      simp [e]
  have eq := eq_of_subset_of_card_le sub' (by
    rw [h.card_eq]
    have := card_insert_le v ({x,y} : Finset (Fin n))
    have := card_insert_le x ({y} : Finset (Fin n))
    simp only [card_singleton] at *
    omega)
  exact h.isClique (by change x ∈ t; simp [eq]) (by change y ∈ t; simp [eq])
    (fun e => disjoint_left.mp hd (e ▸ xa) yb)

lemma cover (hg : EverySevenHasTriangle G) (v : (Fin n)) :
    ∃ B : Finset (Fin n), B.card ≤ 3 * G.cliqueNum ∧
      ∀ x A, Fan G v x A → ¬ Disjoint A B := by
  let P (T : Finset (Fin n)) := G.IsClique (T : Set (Fin n)) ∧ ∃ B : Finset (Fin n),
    B.card ≤ 3 * T.card ∧ ∀ x ∈ T, ∃ A ⊆ B, Fan G v x A
  have p : P ∅ := ⟨by simp, ∅, by simp, by simp⟩
  obtain ⟨T, ht, mx⟩ := exists_max_image (univ.filter P) card
    ⟨∅,mem_filter.mpr ⟨mem_univ _,p⟩⟩
  obtain ⟨ct,B,sz,w⟩ := (mem_filter.mp ht).2
  refine ⟨B,sz.trans (Nat.mul_le_mul_left _ ct.card_le_cliqueNum), ?_⟩
  intro x A ha hd
  have cross (y : (Fin n)) (hy : y ∈ T) : G.Adj x y := by
    obtain ⟨C,cb,hc⟩ := w y hy
    exact tips G hg ha hc (hd.mono_right cb)
  have xt : x ∉ T := fun e => (cross x e).ne rfl
  have q : P (insert x T) := by
    refine ⟨?_, A ∪ B, ?_, ?_⟩
    · intro a ma b mb ne
      rcases mem_insert.mp ma with rfl|haT <;> rcases mem_insert.mp mb with rfl|hbT
      · contradiction
      · exact cross _ hbT
      · exact (cross _ haT).symm
      · exact ct haT hbT ne
    · rw [card_insert_of_notMem xt, card_union_of_disjoint hd, ha.2.1]
      omega
    · intro y hy
      rcases mem_insert.mp hy with rfl|hy
      · exact ⟨A,subset_union_left,ha⟩
      obtain ⟨C,cb,hc⟩ := w y hy
      exact ⟨C,cb.trans subset_union_right,hc⟩
  have := mx _ (mem_filter.mpr ⟨mem_univ _,q⟩)
  rw [card_insert_of_notMem xt] at this
  omega

lemma single {A : Finset (Fin n)} {d : ℕ}
    (ex : ∀ T ⊆ A, G.IsClique (T : Set (Fin n)) →
        T.card * d ≤ (A.filter fun w => ∃ t ∈ T, Gᶜ.Adj t w).card)
    {v : (Fin n)} (hv : v ∈ A) : d ≤ (nb G A v).card := by
  simpa [nb] using ex {v} (singleton_subset_iff.mpr hv) (by simp)

lemma common (hg : EverySevenHasTriangle G)
    (big : G.cliqueNum * (G.cliqueNum + 1) + G.cliqueNum + 4 < n)
    {v u : (Fin n)} (vu : Gᶜ.Adj v u) {S : Finset (Fin n)}
    (hs : ∀ w ∈ S, Gᶜ.Adj v w ∧ Gᶜ.Adj u w) : G.IsClique (S : Set (Fin n)) := by
  intro a ha b hb ne
  by_contra no
  have ab : Gᶜ.Adj a b := ⟨ne,no⟩
  obtain ⟨va, ua⟩ := hs a ha
  obtain ⟨vb, ub⟩ := hs b hb
  let F : Finset (Fin n) := {v,u,a,b}
  have cf : F.card = 4 := by simp [F,vu.ne,va.ne,vb.ne,ua.ne,ub.ne,ab.ne]
  have ff : Free G F := by
    have h (x y : (Fin n)) (e : Gᶜ.Adj x y) : ¬ G.Adj x y := e.2
    simp [Free,F,h _ _ vu,h _ _ va,h _ _ vb,h _ _ ua,h _ _ ub,h _ _ ab,
      h _ _ vu.symm,h _ _ va.symm,h _ _ vb.symm,h _ _ ua.symm,h _ _ ub.symm,h _ _ ab.symm]
  obtain ⟨A,sub,size,ex⟩ := expand G (univ \ F) (G.cliqueNum + 1)
  rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, cf] at size
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card by omega)
  have c : G.IsClique (↑(nb G A x) : Set (Fin n)) := by
    intro y hy z hz yz
    obtain ⟨my,xy⟩ := (mem G).mp hy
    obtain ⟨mz,xz⟩ := (mem G).mp hz
    by_contra e
    obtain ⟨f,t⟩ := triple G xy xz (show Gᶜ.Adj y z from ⟨yz,e⟩)
    apply split G hg F _ ff f _ (by omega)
    apply disjoint_left.mpr
    intro w hw mw
    have wa : w ∈ A := by
      simp only [mem_insert, mem_singleton] at mw
      rcases mw with rfl|rfl|rfl <;> assumption
    exact (mem_sdiff.mp (sub wa)).2 hw
  exact Nat.not_succ_le_self _ ((single G ex hx).trans c.card_le_cliqueNum)

lemma average (A B : Finset (Fin n)) (p : (Fin n) → (Fin n) → Prop) [∀ a b, Decidable (p a b)] (d : ℕ)
    (hb : B.Nonempty)
    (h : ∀ a ∈ A, d ≤ (B.filter (p a)).card) :
    ∃ b ∈ B, A.card * d ≤ B.card * (A.filter fun a => p a b).card := by
  obtain ⟨b,mb,mx⟩ := exists_max_image B (fun y => (A.filter fun a => p a y).card) hb
  refine ⟨b,mb,?_⟩
  calc
    _ = ∑ _a ∈ A, d := by simp
    _ ≤ ∑ a ∈ A, (B.filter (p a)).card := sum_le_sum h
    _ = ∑ y ∈ B, (A.filter fun a => p a y).card := by
      simp only [card_filter]
      rw [sum_comm]
    _ ≤ ∑ _y ∈ B, (A.filter fun a => p a b).card := sum_le_sum mx
    _ = _ := by simp

lemma bound (hg : EverySevenHasTriangle G) (k s : ℕ) (ek : k = G.cliqueNum)
    (kp : 0 < k) (ks : k < s*s) :
    n ≤ 20 * k^2 * s := by
  subst k
  let k := G.cliqueNum
  have sp : 0 < s := Nat.pos_of_ne_zero fun e => by simp [e] at ks
  have kl : k ≤ k*s := Nat.le_mul_of_pos_right _ sp
  have kk : k ≤ k^2 := by nlinarith
  have kks : k^2 ≤ k^2*s := Nat.le_mul_of_pos_right _ sp
  by_contra! large
  have big : G.cliqueNum * (G.cliqueNum + 1) + G.cliqueNum + 4 < n := by
    change 20 * k^2 * s < n at large
    change k * (k+1) + k + 4 < n
    nlinarith
  obtain ⟨A,_,sz,ex⟩ := expand G univ (12*k*s)
  rw [card_univ,Fintype.card_fin] at sz
  have ap : 0 < A.card := by
    change n ≤ A.card + k * (12*k*s) + k at sz
    change 20 * k^2 * s < n at large
    nlinarith
  choose D sub size exp using fun u : (Fin n) => expand G (nb G A u) (4*s)
  have out (u : (Fin n)) (hu : u ∈ A) : 7*k*s ≤ (A.filter fun v => v ∈ D u).card := by
    have eq : (A.filter fun v => v ∈ D u) = D u := by
      ext v
      exact mem_filter.trans (and_iff_right_of_imp fun h => ((mem G).mp (sub u h)).1)
    rw [eq]
    have z : (nb G A u).card ≤ (D u).card + k * (4*s) + k := size u
    have := single G ex hu
    nlinarith
  obtain ⟨v,_,av⟩ := average A A (fun u v => v ∈ D u) (7*k*s) (card_pos.mp ap) out
  let I := A.filter fun u => v ∈ D u
  have il : 7*k*s ≤ I.card := Nat.le_of_mul_le_mul_left av ap
  obtain ⟨B₀,bc₀,blocks⟩ := cover G hg v
  let B := insert v B₀
  have vb : v ∈ B := mem_insert_self _ _
  have bc : B.card ≤ 4*k := by
    change B₀.card ≤ 3*k at bc₀
    have h : B.card ≤ B₀.card + 1 := card_insert_le _ _
    omega
  let J := I \ B
  have jl : 3*k*s ≤ J.card := by
    have := card_sdiff_add_card_inter I B
    have := card_le_card (inter_subset_right (s₁ := I) (s₂ := B))
    unfold J
    nlinarith
  have edge (u : (Fin n)) (hu : u ∈ J) : Gᶜ.Adj v u := by
    have m := (mem_filter.mp (mem_sdiff.mp hu).1).2
    exact ((mem G).mp (sub u m)).2.symm
  have many (u : (Fin n)) (hu : u ∈ J) :
      2*s ≤ (B.filter fun w => Gᶜ.Adj v w ∧ Gᶜ.Adj u w).card := by
    have vD := (mem_filter.mp (mem_sdiff.mp hu).1).2
    let W := nb G (D u) v
    let T := W \ B
    have ww (w : (Fin n)) (hw : w ∈ W) : Gᶜ.Adj v w ∧ Gᶜ.Adj u w :=
      ⟨((mem G).mp hw).2, ((mem G).mp (sub u ((mem G).mp hw).1)).2⟩
    have tc := common G hg big (edge u hu) (S := T)
      (fun w hw => ww w (mem_sdiff.mp hw).1)
    have small := exp u T (fun w hw => ((mem G).mp (mem_sdiff.mp hw).1).1) tc
    have le : T.card * (4*s) ≤ B.card := by
      apply small.trans
      apply card_le_card
      intro x hx
      obtain ⟨xd,w,wt,wx⟩ := mem_filter.mp hx
      by_contra xb
      have ux := ((mem G).mp (sub u xd)).2
      obtain ⟨vw,uw⟩ := ww w (mem_sdiff.mp wt).1
      obtain ⟨f,c⟩ := triple G uw ux wx
      have vu := edge u hu
      have vx : v ≠ x := fun e => xb (e ▸ vb)
      apply blocks x {u,w,x} ⟨f,c,by simp [vu.ne,vw.ne,vx],by simp,?_⟩
      · apply Disjoint.mono_right (show B₀ ⊆ B from subset_insert _ _)
        simp [disjoint_insert_left,(mem_sdiff.mp hu).2,(mem_sdiff.mp wt).2,xb]
      · intro a ma adj
        simp only [mem_insert,mem_singleton] at ma
        rcases ma with rfl|rfl|rfl
        · exact False.elim (vu.2 adj)
        · exact False.elim (vw.2 adj)
        · rfl
    have ts : T.card < s := by
      by_contra! e
      have := Nat.mul_le_mul_right (4*s) e
      change k < s*s at ks
      nlinarith
    have wl : 4*s ≤ W.card := single G (exp u) vD
    have inc : W ∩ B ⊆ B.filter fun w => Gᶜ.Adj v w ∧ Gᶜ.Adj u w := by
      intro w hw
      exact mem_filter.mpr ⟨(mem_inter.mp hw).2,ww w (mem_inter.mp hw).1⟩
    have := card_sdiff_add_card_inter W B
    have := card_le_card inc
    unfold T at ts
    omega
  obtain ⟨w,_,upper⟩ := average J B (fun u w => Gᶜ.Adj v w ∧ Gᶜ.Adj u w) (2*s) ⟨v,vb⟩ many
  let L := J.filter fun u => Gᶜ.Adj v w ∧ Gᶜ.Adj u w
  change J.card * (2*s) ≤ B.card * L.card at upper
  have low := (Nat.mul_le_mul_right (2*s) jl).trans upper
  have lp : 0 < L.card := Nat.pos_of_ne_zero fun e => by
    rw [e,mul_zero] at low
    exact (by positivity : 0 < 3*k*s*(2*s)).not_ge low
  obtain ⟨a,ma⟩ := card_pos.mp lp
  have c := common G hg big (mem_filter.mp ma).2.1 (S := L) (by
    intro u hu
    exact ⟨edge u (mem_filter.mp hu).1,(mem_filter.mp hu).2.2.symm⟩)
  have z := low.trans (Nat.mul_le_mul bc (show L.card ≤ k from c.card_le_cliqueNum))
  change k < s*s at ks
  nlinarith [Nat.mul_le_mul_left k ks.le]

end SevenBound

theorem OMA.solution : OMA.R_Erdos813_erdos_813_R2_H2_R1.H1 := by
  refine ⟨1600^8, ?_⟩
  intro n hn G hg
  let k := G.cliqueNum
  have np : 0 < n := lt_of_lt_of_le (by decide : 0 < (1600:ℕ)^8) hn
  have kp : 0 < k := by
    let v : Fin n := ⟨0,np⟩
    have c : G.IsClique (↑({v} : Finset (Fin n))) := by simp
    change 1 ≤ G.cliqueNum
    simpa using c.card_le_cliqueNum
  have b := SevenBound.bound G hg k (k.sqrt + 1) rfl kp (Nat.lt_succ_sqrt k)
  have sq : (k.sqrt + 1)^2 ≤ 4*k := by
    nlinarith [Nat.sqrt_le k, Nat.sqrt_le_self k]
  have h : n^2 ≤ 1600*k^5 := by
    calc
      _ ≤ (20*k^2*(k.sqrt+1))^2 := Nat.pow_le_pow_left b _
      _ = (20*k^2)^2 * (k.sqrt+1)^2 := mul_pow _ _ _
      _ ≤ (20*k^2)^2 * (4*k) := Nat.mul_le_mul_left _ sq
      _ = _ := by ring
  have res : n * (n^3)^5 ≤ n * (k^8)^5 := by
    calc
      _ = (n^2)^8 := by ring
      _ ≤ (1600*k^5)^8 := Nat.pow_le_pow_left h _
      _ = 1600^8 * (k^8)^5 := by rw [mul_pow, ← pow_mul, ← pow_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ hn
  exact (Nat.pow_le_pow_iff_left (by decide : 5 ≠ 0)).mp
    (Nat.le_of_mul_le_mul_left res np)
