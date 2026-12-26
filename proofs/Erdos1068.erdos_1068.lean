import FormalConjectures.ErdosProblems.«1068»

noncomputable section
open Set Cardinal Ordinal Function

namespace OMA.E1068

private abbrev dl : Type := (Ordinal.omega 1).ToType
private abbrev dd := Set ℕ
private abbrev dk := List dd
private abbrev db := ℕ → dd
private abbrev dn := Σ a : dl, Set.Iio a → dk
private abbrev df := dn × db

private def cu : dl := Ordinal.ToType.mk ⟨0, (Cardinal.isSuccLimit_omega 1).pos⟩
private def ct (a : dl) : dl := Ordinal.ToType.mk ⟨(a : Ordinal) + 1, (Cardinal.isSuccLimit_omega 1).add_one_lt a.toOrd.2⟩
private lemma bz (a : dl) : a < ct a := Ordinal.ToType.mk.symm.lt_iff_lt.1 (by simp only [ct, OrderIso.symm_apply_apply]; exact lt_add_one (a : Ordinal))

private lemma ch (f : ℕ → dl) : ∃ a : dl, ∀ n, f n < a := by
  let o : Ordinal := ⨆ n, (f n : Ordinal)
  refine ⟨Ordinal.ToType.mk ⟨o + 1, (Cardinal.isSuccLimit_omega 1).add_one_lt (Ordinal.iSup_lt_omega_one fun n => (f n).toOrd.2)⟩, fun n => ?_⟩
  exact Ordinal.ToType.mk.symm.lt_iff_lt.1 (by rw [OrderIso.symm_apply_apply]; exact (le_ciSup Ordinal.bddAbove_of_small n).trans_lt (lt_add_one o))

private def de (t u : dn) : Prop := t.1 ≤ u.1 ∧ ∀ (a : dl) (ht : a < t.1) (hu : a < u.1), t.2 ⟨a, ht⟩ = u.2 ⟨a, hu⟩
private lemma ci (t : dn) : de t t := ⟨le_rfl, fun _ _ _ => rfl⟩
private lemma cd {t u v : dn} (htu : de t u) (huv : de u v) : de t v :=
  ⟨htu.1.trans huv.1, fun a ht hv => (htu.2 a ht (ht.trans_le htu.1)).trans (huv.2 a (ht.trans_le htu.1) hv)⟩
private lemma au {t u : dn} (htu : de t u) (h : t.1 = u.1) : t = u := by
  obtain ⟨a, f⟩ := t; obtain ⟨b, g⟩ := u; dsimp at h; subst b; congr 1; funext i; exact htu.2 i.1 i.2 i.2
private lemma bb {t u v : dn} (htv : de t v) (huv : de u v) : de t u ∨ de u t :=
  (le_total t.1 u.1).elim
    (fun h => Or.inl ⟨h, fun a ht hu => (htv.2 a ht (ht.trans_le htv.1)).trans (huv.2 a hu (hu.trans_le huv.1)).symm⟩)
    (fun h => Or.inr ⟨h, fun a hu ht => (huv.2 a hu (hu.trans_le huv.1)).trans (htv.2 a ht (ht.trans_le htv.1)).symm⟩)

private def di (t : dn) (s : dk) (u : dn) : Prop := de t u ∧ ∃ h : t.1 < u.1, u.2 ⟨t.1, h⟩ = s
private lemma bw {t u : dn} {s : dk} (h : di t s u) : t.1 < u.1 := h.2.choose
private lemma bx {t u : dn} {s r : dk} (hs : di t s u) (hr : di t r u) : s = r := hs.2.choose_spec.symm.trans hr.2.choose_spec
private lemma bt {t u v : dn} {s : dk} (h : di t s u) (huv : de u v) : di t s v :=
  ⟨cd h.1 huv, (bw h).trans_le huv.1, (huv.2 t.1 (bw h) ((bw h).trans_le huv.1)).symm.trans h.2.choose_spec⟩
private lemma bi {t u v : dn} {s : dk} (h : di t s v) (htu : de t u) (huv : de u v) (hlt : t.1 < u.1) : di t s u :=
  ⟨htu, hlt, (huv.2 t.1 hlt (bw h)).trans h.2.choose_spec⟩

private def cp (t : dn) (s : dk) : dn := ⟨ct t.1, fun i => if h : i.1 < t.1 then t.2 ⟨i.1, h⟩ else s⟩
private lemma bh (t : dn) (s : dk) : di t s (cp t s) := ⟨⟨(bz t.1).le, fun _ ht _ => by simp [cp, ht]⟩, bz t.1, by simp [cp]⟩
private def bv (b : db) (n : ℕ) : dk := List.ofFn fun i : Fin n => b i.1

private lemma cb : Cardinal.mk df ≤ Cardinal.mk dd := by
  have hdn : Cardinal.mk dn ≤ Cardinal.continuum := by
    change Cardinal.mk (Σ a : dl, Set.Iio a → dk) ≤ Cardinal.continuum; rw [Cardinal.mk_sigma]
    calc Cardinal.sum (fun a : dl => Cardinal.mk (Set.Iio a → dk))
        ≤ Cardinal.sum (fun _ : dl => Cardinal.continuum) := by
          apply Cardinal.sum_le_sum; intro a
          rw [Cardinal.mk_arrow, Cardinal.mk_list_eq_mk, Cardinal.mk_set_nat]
          have hap : Cardinal.mk (Set.Iio a) ≤ Cardinal.aleph0 := Cardinal.lt_aleph_one_iff.1 (by simpa [dl] using Cardinal.mk_Iio_lt a (by simp [dl]))
          simpa only [Cardinal.lift_id] using (Cardinal.power_le_power_left Cardinal.continuum_ne_zero hap).trans_eq Cardinal.continuum_power_aleph0
      _ = Cardinal.mk dl * Cardinal.continuum := Cardinal.sum_const' _ _
      _ ≤ Cardinal.continuum * Cardinal.continuum := mul_le_mul' (by simpa [dl] using Cardinal.aleph_one_le_continuum) le_rfl
      _ = Cardinal.continuum := Cardinal.continuum_mul_self
  rw [Cardinal.mk_set_nat]
  calc Cardinal.mk df = Cardinal.mk dn * Cardinal.mk db := by simp [df]
    _ ≤ Cardinal.continuum * Cardinal.continuum := mul_le_mul' hdn (by simp [db, dd])
    _ = Cardinal.continuum := Cardinal.continuum_mul_self

private def cs : df ↪ dd := Classical.choice ((Cardinal.le_def df dd).1 cb)

private def cj (t : dn) (s : dk) (a : dd) : {v : df // di t s v.1} := by
  classical
  letI : Nonempty {v : df // di t s v.1} := ⟨⟨(cp t s, fun _ => ∅), bh t s⟩⟩
  exact Function.invFun (fun v : {v : df // di t s v.1} => cs v.1) a

private def dg (t : dn) (s : dk) (a : dd) : df := (cj t s a).1
private lemma ce (t : dn) (s : dk) (a : dd) : di t s (dg t s a).1 := (cj t s a).2
private lemma ck (t : dn) (s : dk) (v : df) (hv : di t s v.1) : ∃ a, dg t s a = v := by
  classical
  let _ : Nonempty {v : df // di t s v.1} := ⟨⟨(cp t s, fun _ => ∅), bh t s⟩⟩
  exact ⟨cs v, congrArg Subtype.val (Function.leftInverse_invFun (cs.injective.comp Subtype.val_injective) ⟨v, hv⟩)⟩

private def da (u v : df) : Prop := ∃ n : ℕ, v = dg u.1 (bv u.2 n) (u.2 n)
private lemma bu {u v : df} (h : da u v) : ∃ n, di u.1 (bv u.2 n) v.1 := let ⟨n, hn⟩ := h; ⟨n, hn ▸ ce _ _ _⟩
private lemma bp {u v : df} (h : da u v) : u.1.1 < v.1.1 := bw (bu h).choose_spec

private def dm : SimpleGraph df where
  Adj u v := da u v ∨ da v u
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun u h => lt_irrefl u.1.1 (bp (h.elim id id))⟩

private def dj (c : df → ℕ) (k : ℕ) (t : dn) : Prop := ∀ v : df, de t v.1 → c v ≠ k
private def cw (c : df → ℕ) (k : ℕ) (t : dn) : dn := by classical exact if h : ∃ u, de t u ∧ dj c k u then h.choose else t
private def cc (c : df → ℕ) : ℕ → dn
  | 0 => ⟨cu, fun _ => []⟩
  | n + 1 => cw c n (cc c n)

private lemma ad (c : df → ℕ) : ∃ u v : df, dm.Adj u v ∧ c u = c v := by
  classical
  have haq : ∀ n m, n ≤ m → de (cc c n) (cc c m) := fun n m h => by
    induction m, h using Nat.le_induction with
    | base => exact ci _
    | succ m _ ih => exact cd ih (by dsimp only [cc]; unfold cw; split; exact Exists.choose_spec ‹∃ u, de (cc c m) u ∧ dj c m u› |>.1; exact ci _)
  let cn (a : dl) : dk := if h : ∃ n, a < (cc c n).1 then (cc c h.choose).2 ⟨a, h.choose_spec⟩ else []
  let t : dn := ⟨(ch fun n => (cc c n).1).choose, fun a => cn a.1⟩
  have ht (n : ℕ) : de (cc c n) t := ⟨((ch fun n => (cc c n).1).choose_spec n).le, fun a ha _ => by
    have hex : ∃ m, a < (cc c m).1 := ⟨n, ha⟩
    dsimp [t, cn]; rw [dif_pos hex]
    exact (le_total hex.choose n).elim (fun h => ((haq _ _ h).2 a hex.choose_spec ha).symm) (fun h => (haq _ _ h).2 a ha hex.choose_spec)⟩
  have hbr : ∀ u : dn, de t u → ∀ k : ℕ, (∃ v : df, de t v.1 ∧ c v = k) → ∃ v : df, de u v.1 ∧ c v = k := fun u htu k ⟨v, htv, hcv⟩ => by
    by_contra hm
    have hex : ∃ w, de (cc c k) w ∧ dj c k w := ⟨u, cd (ht k) htu, fun w hw hcw => hm ⟨w, hw, hcw⟩⟩
    have hd : dj c k (cc c (k + 1)) := by unfold cc cw; rw [dif_pos hex]; exact hex.choose_spec.2
    exact hd v (cd (ht (k + 1)) htv) hcv
  let bm (n : ℕ) : ℕ := if ∃ v : df, de t v.1 ∧ c v = n then n else c (t, fun _ => ∅)
  have poss (s : dk) : ∃ a : dd, c (dg t s a) = bm s.length := by
    have har : ∃ v : df, de t v.1 ∧ c v = bm s.length := by dsimp [bm]; split; exact ‹∃ v, _›; exact ⟨(t, fun _ => ∅), ci t, rfl⟩
    obtain ⟨v, hv, hcv⟩ := hbr (cp t s) (bh t s).1 _ har
    obtain ⟨a, ha⟩ := ck t s v (bt (bh t s) hv); exact ⟨a, ha ▸ hcv⟩
  let sel : dk → dd := fun s => (poss s).choose
  let b : db := WellFounded.fix (wellFounded_lt : WellFounded ((· < ·) : ℕ → ℕ → Prop)) fun n prev => sel (List.ofFn fun i : Fin n => prev i.1 i.2)
  let u : df := (t, b); let k : ℕ := c u; let v : df := dg t (bv b k) (b k)
  have hb : b k = sel (bv b k) := by dsimp [b]; rw [WellFounded.fix_eq]; rfl
  have hk : ∃ w : df, de t w.1 ∧ c w = k := ⟨u, ci t, rfl⟩
  have hv : c v = k := by
    change c (dg t (bv b k) (b k)) = k; rw [hb]
    exact ((poss (bv b k)).choose_spec).trans (by rw [show (bv b k).length = k by simp [bv]]; simp only [bm, if_pos hk])
  exact ⟨u, v, Or.inl ⟨k, rfl⟩, hv.symm⟩

private def dh (b c : db) (k : ℕ) : Prop := ∀ i, i < k → b i = c i
private def dc (t : dn) (b : db) (k : ℕ) (v : df) : Prop :=
  (v.1 = t ∧ dh v.2 b k) ∨ ∃ c : db, ∃ n : ℕ, k ≤ n ∧ dh c b k ∧ di t (bv c n) v.1
private def cx (t : dn) (b : db) (k : ℕ) : Set df := Set.range fun i : Fin k => dg t (bv b i.1) (b i.1)

private lemma bg {α : Type*} {G : SimpleGraph α} {S P : α → Prop} (hstep : ∀ a b, S a → S b → G.Adj a b → P a → P b)
    {a b : α} (p : G.Walk a b) (hs : ∀ x ∈ p.support, S x) (ha : P a) : P b := by
  induction p with
  | nil => exact ha
  | @cons a c b hac p ih =>
    exact ih (fun x hx => hs x (by simp [SimpleGraph.Walk.support_cons, hx]))
      (hstep a c (hs a (by simp [SimpleGraph.Walk.support_cons])) (hs c (by simp [SimpleGraph.Walk.support_cons])) hac ha)

private lemma ak {α : Type*} {G : SimpleGraph α} (hG : G.InfinitelyConnected) {u v : α} (huv : u ≠ v)
    (S : Set α) (hS : S.Finite) (hu : u ∉ S) (hv : v ∉ S) : ∃ p : G.Walk u v, ∀ x ∈ p.support, x ∉ S := by
  classical
  have hay : ∀ {w : α} (q : G.Walk w v) {x : α}, x ∈ q.support → x ≠ v → x ∈ q.support.dropLast := by
    clear * -; intro w q; induction q with
    | nil => intro x hx hxv; rw [SimpleGraph.Walk.support_nil] at hx; exact absurd (List.mem_singleton.1 hx) hxv
    | cons _ r ih =>
      intro x hx hxv; rw [SimpleGraph.Walk.support_cons] at hx ⊢; rw [List.dropLast_cons_of_ne_nil r.support_ne_nil]
      exact (List.mem_cons.1 hx).elim (fun h => List.mem_cons.2 (Or.inl h)) (fun h => List.mem_cons.2 (Or.inr (ih h hxv)))
  obtain ⟨P, hP, _, hdisj⟩ := @hG.2 u v huv
  let badAt (x : α) : Set (G.Walk u v) := {p | p ∈ P ∧ x ∈ p.support.tail.dropLast}
  have hbad : (⋃ x ∈ S, badAt x).Finite := hS.biUnion fun x _ =>
    Set.Subsingleton.finite fun p hp q hq => by by_contra hpq; exact List.disjoint_left.1 (hdisj hp.1 hq.1 hpq) hp.2 hq.2
  obtain ⟨p, hp, hgood⟩ := hP.exists_notMem_finite hbad
  refine ⟨p, fun x hx hxs => hgood (Set.mem_iUnion.2 ⟨x, Set.mem_iUnion.2 ⟨hxs, hp, ?_⟩⟩)⟩
  rw [← SimpleGraph.Walk.cons_tail_support p] at hx
  rcases List.mem_cons.1 hx with h1 | h1
  · exact absurd h1 (fun h => hu (h ▸ hxs))
  · cases p with
    | nil => simp at h1
    | cons _ q => rw [SimpleGraph.Walk.support_cons] at h1 ⊢; simpa using hay q (by simpa using h1) (fun h => hv (h ▸ hxs))

private theorem aa (W : Set df) : ¬ (dm.induce W).InfinitelyConnected := by
  classical
  intro hG; let _ : Nontrivial W := hG.1
  obtain ⟨a, ⟨r, rfl⟩, hminimal⟩ := (wellFounded_lt : WellFounded ((· < ·) : dl → dl → Prop)).has_min
    (Set.range fun v : W => v.1.1.1) (Set.range_nonempty _)
  let t : dn := r.1.1; have hmin (v : W) : t.1 ≤ v.1.1.1 := le_of_not_gt (hminimal _ ⟨v, rfl⟩)
  have hcone (v : W) : de t v.1.1 := by
    have hconn : (dm.induce W).Reachable r v := by
      rcases eq_or_ne r v with rfl | hrv; exact SimpleGraph.Reachable.refl r
      obtain ⟨P, hP, _, _⟩ := @hG.2 r v hrv; obtain ⟨p, _⟩ := hP.nonempty; exact ⟨p⟩
    obtain ⟨p⟩ := hconn
    exact bg (G := dm.induce W) (S := fun _ : W => True) (P := fun w : W => de t w.1.1) (fun _ y _ _ hadj hx =>
      hadj.elim (fun h => cd hx (bu h).choose_spec.1) fun h =>
        (bb hx (bu h).choose_spec.1).elim id fun hvt => by have heq : y.1.1 = t := au hvt (le_antisymm hvt.1 (hmin y)); simpa [heq] using ci t)
      p (fun _ _ => trivial) (ci t)
  have hbag (w : W) (hw : w.1.1 = t) : w = r := by
    by_contra hne
    obtain ⟨n, hn⟩ : ∃ n, w.1.2 n ≠ r.1.2 n := by by_contra h; push Not at h; exact hne (Subtype.ext (Prod.ext hw (funext h)))
    let F : Set df := cx t r.1.2 (n + 1); let S : Set W := {x | x.1 ∈ F}
    have hnot : ∀ v : df, v.1 = t → v ∉ F := fun v hv ⟨i, hi⟩ => by
      have h := bw (ce t (bv r.1.2 i.1) (r.1.2 i.1)); rw [show dg t (bv r.1.2 i.1) (r.1.2 i.1) = v from hi, hv] at h; exact lt_irrefl _ h
    obtain ⟨p, hp⟩ := ak hG (Ne.symm hne) S ((Set.finite_range _).preimage Subtype.val_injective.injOn) (hnot r.1 rfl) (hnot w.1 hw)
    have hstep : ∀ x y : W, x.1 ∉ F → y.1 ∉ F → (dm.induce W).Adj x y → dc t r.1.2 (n + 1) x.1 → dc t r.1.2 (n + 1) y.1 := fun x y _ hy hadj hx => by
      rcases hadj with ⟨m, hm⟩ | ⟨m, hm⟩
      · change y.1 = dg x.1.1 (bv x.1.2 m) (x.1.2 m) at hm
        rcases hx with ⟨hnode, hagree⟩ | ⟨c, l, hkl, hagree, hc⟩
        · by_cases hm' : m < n + 1
          · exfalso; apply hy; refine ⟨⟨m, hm'⟩, ?_⟩
            have hp' : bv x.1.2 m = bv r.1.2 m := congrArg List.ofFn (funext fun i => hagree i.1 (i.2.trans_le hm'.le))
            dsimp only; rw [hm, hnode, hp', hagree m hm']
          · exact Or.inr ⟨x.1.2, m, Nat.le_of_not_gt hm', hagree, by rw [hm]; simpa [hnode] using ce x.1.1 (bv x.1.2 m) (x.1.2 m)⟩
        · exact Or.inr ⟨c, l, hkl, hagree, bt hc (hm ▸ ce x.1.1 (bv x.1.2 m) (x.1.2 m)).1⟩
      · change x.1 = dg y.1.1 (bv y.1.2 m) (y.1.2 m) at hm
        have hvu : di y.1.1 (bv y.1.2 m) x.1.1 := hm ▸ ce _ _ _
        rcases hx with ⟨hnode, _⟩ | ⟨c, l, hkl, hagree, hc⟩
        · exact ((not_lt_of_ge (hcone y).1) (hnode ▸ bw hvu)).elim
        · by_cases hnode : y.1.1 = t
          · have hlab : bv y.1.2 m = bv c l := bx (by simpa [hnode] using hvu) hc
            have hml : m = l := by simpa [bv] using congrArg List.length hlab
            subst l
            exact Or.inl ⟨hnode, fun i hi => (congrFun (List.ofFn_injective hlab) ⟨i, hi.trans_le hkl⟩).trans (hagree i hi)⟩
          · exact Or.inr ⟨c, l, hkl, hagree, bi hc (hcone y) hvu.1 (lt_of_le_of_ne (hcone y).1 fun hl => hnode (au (hcone y) hl).symm)⟩
    rcases bg hstep p hp (Or.inl ⟨rfl, fun _ _ => rfl⟩) with ⟨_, hagree⟩ | ⟨_, _, _, _, hc⟩
    · exact hn (hagree n (Nat.lt_succ_self n))
    · have hlt := bw hc; rw [hw] at hlt; exact lt_irrefl t.1 hlt
  have hinf : Infinite W := by
    rcases finite_or_infinite W with hf | hi; swap; exact hi
    let _ : Fintype W := Fintype.ofFinite W
    obtain ⟨u, v, huv⟩ := exists_pair_ne W; obtain ⟨P, hP, hp, _⟩ := @hG.2 u v huv
    exact (hP ((Set.finite_def.2 ⟨SimpleGraph.Path.instFintype (dm.induce W)⟩).subset hp)).elim
  have hnbr : ((dm.induce W).neighborSet r).Infinite := fun hf => by
    obtain ⟨v, hv⟩ := (hf.insert r).exists_notMem
    have hvp : v ≠ r ∧ v ∉ (dm.induce W).neighborSet r := by simpa only [Set.mem_insert_iff, not_or] using hv
    obtain ⟨p, hp⟩ := ak hG hvp.1.symm ((dm.induce W).neighborSet r) hf (by simp) hvp.2
    cases p with | nil => exact hvp.1 rfl | @cons _ b _ hab _ => exact hp b (by simp [SimpleGraph.Walk.support_cons]) hab
  obtain ⟨u, hu, v, hv, huv⟩ := hnbr.nontrivial
  have hfwd (w : W) (hw : (dm.induce W).Adj r w) : da r.1 w.1 := hw.elim id fun h => ((not_lt_of_ge (hmin w)) (bp h)).elim
  obtain ⟨n, hchild⟩ := bu (hfwd u hu)
  obtain ⟨p, hp⟩ := ak hG huv {r} (Set.finite_singleton r) (fun h => (dm.induce W).ne_of_adj hu (Set.mem_singleton_iff.1 h).symm)
    (fun h => (dm.induce W).ne_of_adj hv (Set.mem_singleton_iff.1 h).symm)
  have hchildv : di t (bv r.1.2 n) v.1.1 := bg (G := dm.induce W) (S := fun x : W => x ≠ r) (P := fun x : W => di t (bv r.1.2 n) x.1.1)
    (fun _ y _ hy hadj hx => hadj.elim (fun h => bt hx (bu h).choose_spec.1) fun h =>
      bi hx (hcone y) (bu h).choose_spec.1 (by by_contra hle; exact hy (hbag y (au (hcone y) (le_antisymm (hcone y).1 (not_lt.1 hle))).symm)))
    p (fun x hx hxr => hp x hx (by simp [hxr])) hchild
  obtain ⟨m1, hm1⟩ := hfwd u hu; obtain ⟨m2, hm2⟩ := hfwd v hv
  have h1 : bv r.1.2 m1 = bv r.1.2 n := bx (hm1 ▸ ce _ _ _) hchild
  have h2 : bv r.1.2 m2 = bv r.1.2 n := bx (hm2 ▸ ce _ _ _) hchildv
  have h12 : m1 = m2 := by simpa [bv] using congrArg List.length (h1.trans h2.symm)
  subst m2; exact huv (Subtype.ext (hm1.trans hm2.symm))

private theorem av : dm.chromaticCardinal = Cardinal.aleph 1 := by
  classical
  have hupper : dm.chromaticCardinal ≤ Cardinal.aleph 1 := by
    rw [← show Cardinal.mk dl = Cardinal.aleph 1 by simp [dl]]
    exact csInf_le (OrderBot.bddBelow _) ⟨dl, rfl, ⟨SimpleGraph.Coloring.mk (fun v : df => v.1.1) fun h => h.elim (fun h => (bp h).ne) (fun h => (bp h).ne')⟩⟩
  have hlower : ¬ dm.chromaticCardinal ≤ Cardinal.aleph0 := fun h => by
    obtain ⟨C, hC, ⟨color⟩⟩ := csInf_mem (⟨Cardinal.mk df, df, rfl, ⟨dm.selfColoring⟩⟩ : {κ : Cardinal | ∃ (C : Type) (_ : Cardinal.mk C = κ), Nonempty (dm.Coloring C)}.Nonempty)
    let _ : Countable C := Cardinal.mk_le_aleph0_iff.1 (hC.trans_le h)
    obtain ⟨f, hf⟩ := Countable.exists_injective_nat C
    let col : dm.Coloring ℕ := dm.recolorOfEmbedding ⟨f, hf⟩ color
    obtain ⟨u, v, huv, heq⟩ := ad col; exact col.valid huv heq
  exact le_antisymm hupper (Cardinal.aleph_one_le_iff.2 (lt_of_not_ge hlower))

end OMA.E1068

theorem OMA.disproof : ¬ (type_of% @Erdos1068.erdos_1068) := fun h =>
  let ⟨s, _, hs⟩ := h OMA.E1068.df OMA.E1068.dm OMA.E1068.av
  OMA.E1068.aa s hs

end
