import OMAReductions.R_Erdos151_erdos_151_R1_H2_R1_H1_R1

/-!
# Brooks's theorem for Δ ≤ 4 and K₄-free graphs closing Erdos151 R1.H2.R1.H1.R1.H1

We prove `OMA.R_Erdos151_erdos_151_R1_H2_R1_H1_R1.H1` by contradiction via Lovasz's
elementary proof of Brooks's theorem for maximum degree at most 4:
1. Any graph `G` with `Δ(G) ≤ 4` that is `K₄`-free on `Kᶜ` is 4-colorable on `Kᶜ`.
2. Assuming otherwise, pick a cardinality-minimal non-4-colorable subset `S ⊆ Kᶜ`.
   Then `S` is 4-regular, has `6 ≤ S.card` (since `K₄`-freeness rules out `K₅`), and is
   2-connected (every `S.erase v` is connected).
3. Fixing `u ∈ S` and `H' = S.erase u`, either `H'` is 2-connected (giving a cherry `(x, u, z)`
   with `S \ {u, z}` connected) or minimal separating pairs `(c₁, B₁)` and `(c₂, B₂)` in `H'`
   yield nonadjacent neighbors `y ∈ B₁, z ∈ B₂` of `u` with `S \ {y, z}` connected.
4. Peeling vertices from `S \ {y, z}` down to `{x}` in reverse BFS distance order greedily
   extends the same-color assignment on `{y, z}` to a proper 4-coloring of `S`, contradiction.
-/

namespace OMA.P_Erdos151_erdos_151_R1_H2_R1_H1_R1_H1

open Finset SimpleGraph
open scoped Classical

section Brooks

variable {V : Type*} [DecidableEq V]

private def Is4Colorable (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∃ c : V → Fin 4, ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → c u ≠ c v

private def StepIn (G : SimpleGraph V) (A : Finset V) (u v : V) : Prop :=
  u ∈ A ∧ v ∈ A ∧ G.Adj u v

private def ConnIn (G : SimpleGraph V) (A : Finset V) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, Relation.ReflTransGen (StepIn G A) a b

omit [DecidableEq V] in
private lemma reach_symm {G : SimpleGraph V} {A : Finset V} {a b : V}
    (h : Relation.ReflTransGen (StepIn G A) a b) :
    Relation.ReflTransGen (StepIn G A) b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    exact Relation.ReflTransGen.head ⟨hstep.2.1, hstep.1, hstep.2.2.symm⟩ ih

omit [DecidableEq V] in
private lemma reach_mono {G : SimpleGraph V} {A B : Finset V} (hAB : A ⊆ B) {a b : V}
    (h : Relation.ReflTransGen (StepIn G A) a b) :
    Relation.ReflTransGen (StepIn G B) a b := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.tail ih ⟨hAB hstep.1, hAB hstep.2.1, hstep.2.2⟩

private lemma exists_cut_of_not_connIn {G : SimpleGraph V} {A : Finset V}
    (hnot : ¬ ConnIn G A) :
    ∃ X : Finset V, X.Nonempty ∧ X ⊂ A ∧ ∀ x ∈ X, ∀ y ∈ A \ X, ¬ G.Adj x y := by
  unfold ConnIn at hnot
  push Not at hnot
  obtain ⟨a, ha, b, hb, hab⟩ := hnot
  let X : Finset V := A.filter fun v => Relation.ReflTransGen (StepIn G A) a v
  have haX : a ∈ X := mem_filter.mpr ⟨ha, Relation.ReflTransGen.refl⟩
  have hbX : b ∉ X := fun h => hab (mem_filter.mp h).2
  refine ⟨X, ⟨a, haX⟩, Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _, fun heq => hbX (heq ▸ hb)⟩, ?_⟩
  intro x hx y hy hxy
  have hxA := (mem_filter.mp hx).1
  have hax := (mem_filter.mp hx).2
  have hyA := (mem_sdiff.mp hy).1
  have hynotX := (mem_sdiff.mp hy).2
  exact hynotX (mem_filter.mpr ⟨hyA, Relation.ReflTransGen.tail hax ⟨hxA, hyA, hxy⟩⟩)

private lemma exists_edge_across {G : SimpleGraph V} {A X : Finset V}
    (hconn : ConnIn G A) (hXne : X.Nonempty) (hXsub : X ⊂ A) :
    ∃ x ∈ X, ∃ y ∈ A \ X, G.Adj x y := by
  by_contra hno
  push Not at hno
  obtain ⟨a, haX⟩ := hXne
  obtain ⟨b, hbA, hbnotX⟩ := exists_of_ssubset hXsub
  have hab : Relation.ReflTransGen (StepIn G A) a b := hconn a (hXsub.subset haX) b hbA
  have hstay : ∀ {v : V}, Relation.ReflTransGen (StepIn G A) a v → v ∈ X := by
    intro v hv
    induction hv with
    | refl => exact haX
    | tail _ hstep ih =>
      by_contra hnot
      exact hno _ ih _ (mem_sdiff.mpr ⟨hstep.2.1, hnot⟩) hstep.2.2
  exact hbnotX (hstay hab)

private lemma connIn_union_of_mem {G : SimpleGraph V} {A B : Finset V} {c : V}
    (hA : ConnIn G A) (hB : ConnIn G B) (hcA : c ∈ A) (hcB : c ∈ B) :
    ConnIn G (A ∪ B) := by
  have toC : ∀ v ∈ A ∪ B, Relation.ReflTransGen (StepIn G (A ∪ B)) v c := by
    intro v hv
    rcases mem_union.mp hv with hvA | hvB
    · exact reach_mono subset_union_left (hA v hvA c hcA)
    · exact reach_mono subset_union_right (hB v hvB c hcB)
  intro a ha b hb
  exact (toC a ha).trans (reach_symm (toC b hb))

private lemma connIn_insert_of_adj {G : SimpleGraph V} {A : Finset V} {u w : V}
    (hA : ConnIn G A) (hw : w ∈ A) (huw : G.Adj u w) :
    ConnIn G (insert u A) := by
  have toW : ∀ v ∈ insert u A, Relation.ReflTransGen (StepIn G (insert u A)) v w := by
    intro v hv
    rcases mem_insert.mp hv with rfl | hvA
    · exact Relation.ReflTransGen.single ⟨mem_insert_self v A, mem_insert_of_mem hw, huw⟩
    · exact reach_mono (subset_insert u A) (hA v hvA w hw)
  intro a ha b hb
  exact (toW a ha).trans (reach_symm (toW b hb))

private def ReachN (G : SimpleGraph V) (A : Finset V) : ℕ → V → V → Prop
  | 0, a, b => a = b
  | k + 1, a, b => ∃ c, ReachN G A k a c ∧ StepIn G A c b

omit [DecidableEq V] in
private lemma reach_iff_exists_reachN {G : SimpleGraph V} {A : Finset V} {a b : V} :
    Relation.ReflTransGen (StepIn G A) a b ↔ ∃ k, ReachN G A k a b := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, rfl⟩
    | tail _ hstep ih =>
      obtain ⟨k, hk⟩ := ih
      exact ⟨k + 1, _, hk, hstep⟩
  · rintro ⟨k, hk⟩
    induction k generalizing b with
    | zero => rw [hk]
    | succ k ih =>
      obtain ⟨c, hc, hstep⟩ := hk
      exact Relation.ReflTransGen.tail (ih hc) hstep

private lemma exists_leaf_erase {G : SimpleGraph V} {A : Finset V} {x : V}
    (hconn : ConnIn G A) (hx : x ∈ A) (hcard : 2 ≤ A.card) :
    ∃ w ∈ A.erase x, ConnIn G (A.erase w) := by
  have hex : ∀ v ∈ A, ∃ k, ReachN G A k x v := fun v hv =>
    reach_iff_exists_reachN.mp (hconn x hx v hv)
  let d : V → ℕ := fun v => if hv : v ∈ A then Nat.find (hex v hv) else 0
  have hd_spec : ∀ v (hv : v ∈ A), ReachN G A (d v) x v := by
    intro v hv
    simp only [d, dif_pos hv]
    exact Nat.find_spec (hex v hv)
  have hd_min : ∀ v (hv : v ∈ A) (k : ℕ), ReachN G A k x v → d v ≤ k := by
    intro v hv k hk
    simp only [d, dif_pos hv]
    exact Nat.find_min' (hex v hv) hk
  obtain ⟨w, hwA, hwmax⟩ := exists_max_image A d ⟨x, hx⟩
  have hdx : d x = 0 := Nat.eq_zero_of_le_zero (hd_min x hx 0 rfl)
  have hwx : w ≠ x := by
    obtain ⟨z, hzA, hzx⟩ := exists_mem_ne (show 1 < A.card by omega) x
    have hdz_ne : d z ≠ 0 := by
      intro h0
      have hz0 := hd_spec z hzA
      rw [h0] at hz0
      exact hzx hz0.symm
    have hle := hwmax z hzA
    intro heq
    rw [heq, hdx] at hle
    omega
  have hreach_erase : ∀ k (v : V), v ∈ A → ReachN G A k x v →
      (k < d w ∨ (k = d w ∧ v ≠ w)) →
      Relation.ReflTransGen (StepIn G (A.erase w)) x v := by
    intro k
    induction k with
    | zero =>
      intro v _ hv _
      rw [hv]
    | succ k ih =>
      intro v hvA hv hcond
      obtain ⟨c, hrc, hstep⟩ := hv
      have hcA : c ∈ A := hstep.1
      have hdc : d c ≤ k := hd_min c hcA k hrc
      have hk_lt : k < d w := by omega
      have hcw : c ≠ w := by
        intro heq
        rw [heq] at hdc
        omega
      have hvw : v ≠ w := by
        rcases hcond with hlt | ⟨_, hne⟩
        · have hdv : d v ≤ k + 1 := hd_min v hvA (k + 1) ⟨c, hrc, hstep⟩
          intro heq
          rw [heq] at hdv
          omega
        · exact hne
      have hxc := ih c hcA hrc (Or.inl hk_lt)
      exact Relation.ReflTransGen.tail hxc
        ⟨mem_erase.mpr ⟨hcw, hcA⟩, mem_erase.mpr ⟨hvw, hvA⟩, hstep.2.2⟩
  refine ⟨w, mem_erase.mpr ⟨hwx, hwA⟩, ?_⟩
  intro a ha b hb
  have haA : a ∈ A := (mem_erase.mp ha).2
  have haw : a ≠ w := (mem_erase.mp ha).1
  have hbA : b ∈ A := (mem_erase.mp hb).2
  have hbw : b ≠ w := (mem_erase.mp hb).1
  have hxa : Relation.ReflTransGen (StepIn G (A.erase w)) x a := by
    have hle := hwmax a haA
    exact hreach_erase (d a) a haA (hd_spec a haA) (by rcases hle.lt_or_eq with h | h; exact Or.inl h; exact Or.inr ⟨h, haw⟩)
  have hxb : Relation.ReflTransGen (StepIn G (A.erase w)) x b := by
    have hle := hwmax b hbA
    exact hreach_erase (d b) b hbA (hd_spec b hbA) (by rcases hle.lt_or_eq with h | h; exact Or.inl h; exact Or.inr ⟨h, hbw⟩)
  exact (reach_symm hxa).trans hxb

private lemma exists_free_color (T : Finset (Fin 4)) (hT : T.card < 4) :
    ∃ col : Fin 4, col ∉ T := by
  have hne : ((univ : Finset (Fin 4)) \ T).Nonempty := by
    rw [← card_pos]
    have hle : T.card ≤ (univ : Finset (Fin 4)).card := card_le_univ T
    have hs : ((univ : Finset (Fin 4)) \ T).card = (univ : Finset (Fin 4)).card - T.card :=
      card_sdiff_of_subset (subset_univ T)
    rw [hs, card_univ, Fintype.card_fin]
    omega
  obtain ⟨col, hcol⟩ := hne
  exact ⟨col, (mem_sdiff.mp hcol).2⟩

private lemma fourColor_of_cherry {G : SimpleGraph V} {S : Finset V}
    (hdeg : ∀ v ∈ S, (S.filter (G.Adj v)).card ≤ 4)
    {x y z : V} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : y ≠ z) (hnyz : ¬ G.Adj y z)
    (hconn : ConnIn G ((S.erase y).erase z)) :
    Is4Colorable G S := by
  have hstep : ∀ k : ℕ, 1 ≤ k → ∀ R : Finset V, R.card = k →
      R ⊆ (S.erase y).erase z → x ∈ R → ConnIn G R →
      ∀ c : V → Fin 4, c y = 0 → c z = 0 →
      (∀ u ∈ S \ R, ∀ v ∈ S \ R, G.Adj u v → c u ≠ c v) →
      Is4Colorable G S := by
    intro k
    induction k with
    | zero => intro h0; omega
    | succ k ih =>
      intro _ R hRcard hRsub hxR hRconn c hcy hcz hcprop
      by_cases hk0 : k = 0
      · subst hk0
        have hReq : R = {x} := (card_eq_one.mp hRcard).elim fun a ha => by
          rw [ha] at hxR
          rw [ha, mem_singleton.mp hxR]
        let N : Finset V := S.filter (G.Adj x)
        have hyN : y ∈ N := mem_filter.mpr ⟨hy, hxy⟩
        have hzN : z ∈ N := mem_filter.mpr ⟨hz, hxz⟩
        have himg_eq : N.image c = (N.erase z).image c := by
          ext col
          simp only [mem_image, mem_erase]
          constructor
          · rintro ⟨v, hvN, rfl⟩
            by_cases hvz : v = z
            · subst hvz
              exact ⟨y, ⟨hyz, hyN⟩, hcy.trans hcz.symm⟩
            · exact ⟨v, ⟨hvz, hvN⟩, rfl⟩
          · rintro ⟨v, ⟨_, hvN⟩, rfl⟩
            exact ⟨v, hvN, rfl⟩
        have himg_lt : (N.image c).card < 4 := by
          rw [himg_eq]
          have h1 : ((N.erase z).image c).card ≤ (N.erase z).card := card_image_le
          have h2 : (N.erase z).card = N.card - 1 := card_erase_of_mem hzN
          have h3 : N.card ≤ 4 := hdeg x hx
          have h4 : 1 ≤ N.card := card_pos.mpr ⟨z, hzN⟩
          omega
        obtain ⟨col, hcol⟩ := exists_free_color (N.image c) himg_lt
        refine ⟨Function.update c x col, fun u hu v hv huv => ?_⟩
        by_cases hux : u = x
        · subst hux
          have hvx : v ≠ u := huv.ne'
          rw [Function.update_self, Function.update_of_ne hvx]
          intro heq
          exact hcol (mem_image.mpr ⟨v, mem_filter.mpr ⟨hv, huv⟩, heq.symm⟩)
        · by_cases hvx : v = x
          · subst hvx
            rw [Function.update_of_ne hux, Function.update_self]
            intro heq
            exact hcol (mem_image.mpr ⟨u, mem_filter.mpr ⟨hu, huv.symm⟩, heq⟩)
          · rw [Function.update_of_ne hux, Function.update_of_ne hvx]
            exact hcprop u (mem_sdiff.mpr ⟨hu, by rw [hReq]; simp [hux]⟩)
              v (mem_sdiff.mpr ⟨hv, by rw [hReq]; simp [hvx]⟩) huv
      · have hR2 : 2 ≤ R.card := by omega
        obtain ⟨w, hwRx, hRw_conn⟩ := exists_leaf_erase hRconn hxR hR2
        have hwx : w ≠ x := (mem_erase.mp hwRx).1
        have hwR : w ∈ R := (mem_erase.mp hwRx).2
        have hwS : w ∈ S := (mem_erase.mp (mem_erase.mp (hRsub hwR)).2).2
        have hwy : w ≠ y := (mem_erase.mp (mem_erase.mp (hRsub hwR)).2).1
        have hwz : w ≠ z := (mem_erase.mp (hRsub hwR)).1
        have hsub_ss : ({w} : Finset V) ⊂ R := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨singleton_subset_iff.mpr hwR, fun heq => ?_⟩
          have hx1 : x ∈ ({w} : Finset V) := heq.symm ▸ hxR
          exact hwx (mem_singleton.mp hx1).symm
        obtain ⟨w', hw', u, huRw, hw'u⟩ := exists_edge_across hRconn (singleton_nonempty w) hsub_ss
        have hww' : w' = w := mem_singleton.mp hw'
        rw [hww'] at hw'u
        have huR : u ∈ R := (mem_sdiff.mp huRw).1
        have huS : u ∈ S := (mem_erase.mp (mem_erase.mp (hRsub huR)).2).2
        let M : Finset V := (S \ R).filter (G.Adj w)
        have hMsub : M ⊆ (S.filter (G.Adj w)).erase u := by
          intro v hv
          obtain ⟨hvSR, hvw⟩ := mem_filter.mp hv
          have hvS := (mem_sdiff.mp hvSR).1
          have hvnotR := (mem_sdiff.mp hvSR).2
          exact mem_erase.mpr ⟨fun hvu => hvnotR (hvu ▸ huR), mem_filter.mpr ⟨hvS, hvw⟩⟩
        have hu_mem : u ∈ S.filter (G.Adj w) := mem_filter.mpr ⟨huS, hw'u⟩
        have hMlt : (M.image c).card < 4 := by
          have h1 : (M.image c).card ≤ M.card := card_image_le
          have h2 : M.card ≤ ((S.filter (G.Adj w)).erase u).card := card_le_card hMsub
          have h3 : ((S.filter (G.Adj w)).erase u).card = (S.filter (G.Adj w)).card - 1 :=
            card_erase_of_mem hu_mem
          have h4 : (S.filter (G.Adj w)).card ≤ 4 := hdeg w hwS
          have h5 : 1 ≤ (S.filter (G.Adj w)).card := card_pos.mpr ⟨u, hu_mem⟩
          omega
        obtain ⟨col, hcol⟩ := exists_free_color (M.image c) hMlt
        let c' : V → Fin 4 := Function.update c w col
        have hR'card : (R.erase w).card = k := by
          rw [card_erase_of_mem hwR, hRcard]; omega
        refine ih (by omega) (R.erase w) hR'card ((erase_subset w R).trans hRsub)
          (mem_erase.mpr ⟨hwx.symm, hxR⟩) hRw_conn c'
          (by simp [c', hwy.symm, hcy]) (by simp [c', hwz.symm, hcz]) ?_
        intro a ha b hb hab
        have haS : a ∈ S := (mem_sdiff.mp ha).1
        have ha_not : a ∉ R.erase w := (mem_sdiff.mp ha).2
        have hbS : b ∈ S := (mem_sdiff.mp hb).1
        have hb_not : b ∉ R.erase w := (mem_sdiff.mp hb).2
        by_cases haw : a = w
        · subst haw
          have hbw : b ≠ a := hab.ne'
          have hb_notR : b ∉ R := fun h => hb_not (mem_erase.mpr ⟨hbw, h⟩)
          simp only [c', Function.update_self, Function.update_of_ne hbw]
          intro heq
          exact hcol (mem_image.mpr ⟨b, mem_filter.mpr ⟨mem_sdiff.mpr ⟨hbS, hb_notR⟩, hab⟩, heq.symm⟩)
        · by_cases hbw : b = w
          · subst hbw
            have ha_notR : a ∉ R := fun h => ha_not (mem_erase.mpr ⟨haw, h⟩)
            simp only [c', Function.update_of_ne haw, Function.update_self]
            intro heq
            exact hcol (mem_image.mpr ⟨a, mem_filter.mpr ⟨mem_sdiff.mpr ⟨haS, ha_notR⟩, hab.symm⟩, heq⟩)
          · have ha_notR : a ∉ R := fun h => ha_not (mem_erase.mpr ⟨haw, h⟩)
            have hb_notR : b ∉ R := fun h => hb_not (mem_erase.mpr ⟨hbw, h⟩)
            simp only [c', Function.update_of_ne haw, Function.update_of_ne hbw]
            exact hcprop a (mem_sdiff.mpr ⟨haS, ha_notR⟩) b (mem_sdiff.mpr ⟨hbS, hb_notR⟩) hab
  have hxR0 : x ∈ (S.erase y).erase z :=
    mem_erase.mpr ⟨hxz.ne, mem_erase.mpr ⟨hxy.ne, hx⟩⟩
  refine hstep ((S.erase y).erase z).card (card_pos.mpr ⟨x, hxR0⟩) ((S.erase y).erase z) rfl
    Subset.rfl hxR0 hconn (fun _ => 0) rfl rfl ?_
  intro u hu v hv huv
  have hu_yz : u = y ∨ u = z := by
    have huS := (mem_sdiff.mp hu).1
    have hu_not := (mem_sdiff.mp hu).2
    by_contra h
    push Not at h
    exact hu_not (mem_erase.mpr ⟨h.2, mem_erase.mpr ⟨h.1, huS⟩⟩)
  have hv_yz : v = y ∨ v = z := by
    have hvS := (mem_sdiff.mp hv).1
    have hv_not := (mem_sdiff.mp hv).2
    by_contra h
    push Not at h
    exact hv_not (mem_erase.mpr ⟨h.2, mem_erase.mpr ⟨h.1, hvS⟩⟩)
  rcases hu_yz with rfl | rfl <;> rcases hv_yz with rfl | rfl
  · exact (huv.ne rfl).elim
  · exact (hnyz huv).elim
  · exact (hnyz huv.symm).elim
  · exact (huv.ne rfl).elim

private lemma brooks_four_on [Fintype V] (G : SimpleGraph V) (K : Finset V)
    (hcf4 : G.CliqueFreeOn (↑K : Set V)ᶜ 4)
    (hdegG : ∀ v : V, (univ.filter (G.Adj v)).card ≤ 4) :
    Is4Colorable G Kᶜ := by
  by_contra hnot4
  let Bad : Finset (Finset V) := Kᶜ.powerset.filter fun S => ¬ Is4Colorable G S
  have hKc_bad : Kᶜ ∈ Bad := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, hnot4⟩
  obtain ⟨S, hSbad, hSmin⟩ := exists_min_image Bad Finset.card ⟨Kᶜ, hKc_bad⟩
  have hSK : S ⊆ Kᶜ := mem_powerset.mp (mem_filter.mp hSbad).1
  have hSnot : ¬ Is4Colorable G S := (mem_filter.mp hSbad).2
  have hsmaller : ∀ T : Finset V, T ⊆ S → T.card < S.card → Is4Colorable G T := by
    intro T hTS hTlt
    by_contra hTnot
    have hTbad : T ∈ Bad := mem_filter.mpr ⟨mem_powerset.mpr (hTS.trans hSK), hTnot⟩
    have := hSmin T hTbad
    omega
  have hdegS : ∀ v ∈ S, (S.filter (G.Adj v)).card = 4 := by
    intro v hv
    have hle4 : (S.filter (G.Adj v)).card ≤ 4 :=
      (card_le_card (fun u hu => mem_filter.mpr ⟨mem_univ u, (mem_filter.mp hu).2⟩)).trans (hdegG v)
    by_contra hne4
    have hlt4 : (S.filter (G.Adj v)).card < 4 := by omega
    have hltS : (S.erase v).card < S.card := card_erase_lt_of_mem hv
    obtain ⟨c, hc⟩ := hsmaller (S.erase v) (erase_subset v S) hltS
    have himg : ((S.filter (G.Adj v)).image c).card < 4 :=
      lt_of_le_of_lt card_image_le hlt4
    obtain ⟨col, hcol⟩ := exists_free_color ((S.filter (G.Adj v)).image c) himg
    apply hSnot
    refine ⟨Function.update c v col, fun a ha b hb hab => ?_⟩
    by_cases hav : a = v
    · subst hav
      have hbv : b ≠ a := hab.ne'
      rw [Function.update_self, Function.update_of_ne hbv]
      intro heq
      exact hcol (mem_image.mpr ⟨b, mem_filter.mpr ⟨hb, hab⟩, heq.symm⟩)
    · by_cases hbv : b = v
      · subst hbv
        rw [Function.update_of_ne hav, Function.update_self]
        intro heq
        exact hcol (mem_image.mpr ⟨a, mem_filter.mpr ⟨ha, hab.symm⟩, heq⟩)
      · rw [Function.update_of_ne hav, Function.update_of_ne hbv]
        exact hc a (mem_erase.mpr ⟨hav, ha⟩) b (mem_erase.mpr ⟨hbv, hb⟩) hab
  have hSne : S.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    exact hSnot ⟨fun _ => 0, fun u hu => by simp [hemp] at hu⟩
  obtain ⟨u, huS⟩ := hSne
  have hSge5 : 5 ≤ S.card := by
    have hsub : S.filter (G.Adj u) ⊆ S.erase u := fun v hv =>
      mem_erase.mpr ⟨(mem_filter.mp hv).2.ne', (mem_filter.mp hv).1⟩
    have h1 := card_le_card hsub
    rw [hdegS u huS, card_erase_of_mem huS] at h1
    omega
  have hSge6 : 6 ≤ S.card := by
    by_contra hlt6
    have hS5 : S.card = 5 := by omega
    have hclq : G.IsClique (↑(S.erase u) : Set V) := by
      intro a ha b hb hab
      have haS : a ∈ S := (mem_erase.mp (mem_coe.mp ha)).2
      have hbS : b ∈ S := (mem_erase.mp (mem_coe.mp hb)).2
      have hsub : S.filter (G.Adj a) ⊆ S.erase a := fun w hw =>
        mem_erase.mpr ⟨(mem_filter.mp hw).2.ne', (mem_filter.mp hw).1⟩
      have heq : S.filter (G.Adj a) = S.erase a := eq_of_subset_of_card_le hsub (by
        rw [card_erase_of_mem haS, hdegS a haS, hS5])
      have hb_in : b ∈ S.filter (G.Adj a) := heq.symm ▸ mem_erase.mpr ⟨hab.symm, hbS⟩
      exact (mem_filter.mp hb_in).2
    have hcard4 : (S.erase u).card = 4 := by rw [card_erase_of_mem huS, hS5]
    have hsubKc : (↑(S.erase u) : Set V) ⊆ (↑K : Set V)ᶜ := by
      intro w hw
      have hwS : w ∈ S := (mem_erase.mp (mem_coe.mp hw)).2
      exact mem_compl.mp (hSK hwS)
    exact hcf4 (t := S.erase u) hsubKc ⟨hclq, hcard4⟩
  have h2conn : ∀ v ∈ S, ConnIn G (S.erase v) := by
    intro v hvS
    by_contra hnotc
    obtain ⟨X, hXne, hXss, hnoedge⟩ := exists_cut_of_not_connIn hnotc
    let Y : Finset V := S.erase v \ X
    have hYne : Y.Nonempty := by
      obtain ⟨b, hb1, hb2⟩ := exists_of_ssubset hXss
      exact ⟨b, mem_sdiff.mpr ⟨hb1, hb2⟩⟩
    have hvnotX : v ∉ X := fun h => (mem_erase.mp (hXss.subset h)).1 rfl
    have hvnotY : v ∉ Y := fun h => (mem_erase.mp (mem_sdiff.mp h).1).1 rfl
    have hXsubS : insert v X ⊆ S := insert_subset hvS (hXss.subset.trans (erase_subset v S))
    have hYsubS : insert v Y ⊆ S := insert_subset hvS (sdiff_subset.trans (erase_subset v S))
    have hXcard : (insert v X).card < S.card := by
      rw [card_insert_of_notMem hvnotX]
      have hdisj : Disjoint X Y := disjoint_sdiff
      have hun : X ∪ Y = S.erase v := union_sdiff_of_subset hXss.subset
      have hsum : X.card + Y.card = (S.erase v).card := by
        rw [← card_union_of_disjoint hdisj, hun]
      have hYpos : 1 ≤ Y.card := card_pos.mpr hYne
      rw [card_erase_of_mem hvS] at hsum
      omega
    have hYcard : (insert v Y).card < S.card := by
      rw [card_insert_of_notMem hvnotY]
      have hdisj : Disjoint X Y := disjoint_sdiff
      have hun : X ∪ Y = S.erase v := union_sdiff_of_subset hXss.subset
      have hsum : X.card + Y.card = (S.erase v).card := by
        rw [← card_union_of_disjoint hdisj, hun]
      have hXpos : 1 ≤ X.card := card_pos.mpr hXne
      rw [card_erase_of_mem hvS] at hsum
      omega
    obtain ⟨c1, hc1⟩ := hsmaller (insert v X) hXsubS hXcard
    obtain ⟨c2, hc2⟩ := hsmaller (insert v Y) hYsubS hYcard
    let σ : Equiv.Perm (Fin 4) := Equiv.swap (c2 v) (c1 v)
    let c : V → Fin 4 := fun w => if w ∈ X then c1 w else σ (c2 w)
    apply hSnot
    refine ⟨c, fun a ha b hb hab => ?_⟩
    by_cases haX : a ∈ X <;> by_cases hbX : b ∈ X
    · simp only [c, if_pos haX, if_pos hbX]
      exact hc1 a (mem_insert_of_mem haX) b (mem_insert_of_mem hbX) hab
    · by_cases hbv : b = v
      · subst hbv
        simp only [c, if_pos haX, if_neg hvnotX]
        have hσ : σ (c2 b) = c1 b := by simp [σ]
        rw [hσ]
        exact hc1 a (mem_insert_of_mem haX) b (mem_insert_self b X) hab
      · exact (hnoedge a haX b (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hbv, hb⟩, hbX⟩) hab).elim
    · by_cases hav : a = v
      · subst hav
        simp only [c, if_neg hvnotX, if_pos hbX]
        have hσ : σ (c2 a) = c1 a := by simp [σ]
        rw [hσ]
        exact hc1 a (mem_insert_self a X) b (mem_insert_of_mem hbX) hab
      · exact (hnoedge b hbX a (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hav, ha⟩, haX⟩) hab.symm).elim
    · simp only [c, if_neg haX, if_neg hbX]
      have haY : a ∈ insert v Y := by
        by_cases hav : a = v
        · exact hav ▸ mem_insert_self v Y
        · exact mem_insert_of_mem (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hav, ha⟩, haX⟩)
      have hbY : b ∈ insert v Y := by
        by_cases hbv : b = v
        · exact hbv ▸ mem_insert_self v Y
        · exact mem_insert_of_mem (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hbv, hb⟩, hbX⟩)
      exact fun heq => hc2 a haY b hbY hab (σ.injective heq)
  let H' : Finset V := S.erase u
  have hH'conn : ConnIn G H' := h2conn u huS
  have hdegS_le : ∀ v ∈ S, (S.filter (G.Adj v)).card ≤ 4 := fun v hv => (hdegS v hv).le
  by_cases hH'2 : ∀ w ∈ H', ConnIn G (H'.erase w)
  · let Nu : Finset V := H'.filter (G.Adj u)
    have hNu_eq : Nu = S.filter (G.Adj u) := by
      ext w
      simp only [Nu, H', mem_filter, mem_erase]
      constructor
      · rintro ⟨⟨_, hwS⟩, huw⟩; exact ⟨hwS, huw⟩
      · rintro ⟨hwS, huw⟩; exact ⟨⟨huw.ne', hwS⟩, huw⟩
    have hNu_card : Nu.card = 4 := by rw [hNu_eq, hdegS u huS]
    have hH'_card : 5 ≤ H'.card := by rw [card_erase_of_mem huS]; omega
    have hNu_ss : Nu ⊂ H' := Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _, fun heq => by
      rw [heq] at hNu_card; omega⟩
    obtain ⟨x, hxNu, z, hzRest, hxz⟩ := exists_edge_across hH'conn (card_pos.mp (by omega)) hNu_ss
    have hxH' : x ∈ H' := (mem_filter.mp hxNu).1
    have hux : G.Adj u x := (mem_filter.mp hxNu).2
    have hzH' : z ∈ H' := (mem_sdiff.mp hzRest).1
    have hznotNu : z ∉ Nu := (mem_sdiff.mp hzRest).2
    have hnuz : ¬ G.Adj u z := fun h => hznotNu (mem_filter.mpr ⟨hzH', h⟩)
    have hxS : x ∈ S := (mem_erase.mp hxH').2
    have hzS : z ∈ S := (mem_erase.mp hzH').2
    have huz : u ≠ z := (mem_erase.mp hzH').1.symm
    exact hSnot (fourColor_of_cherry hdegS_le hxS huS hzS hux.symm hxz huz hnuz (hH'2 z hzH'))
  · push Not at hH'2
    obtain ⟨c0, hc0H', hc0not⟩ := hH'2
    let IsSep (p : V × Finset V) : Prop :=
      p.1 ∈ H' ∧ p.2.Nonempty ∧ p.2 ⊂ H'.erase p.1 ∧
        ∀ a ∈ p.2, ∀ b ∈ H'.erase p.1 \ p.2, ¬ G.Adj a b
    let SepPairs : Finset (V × Finset V) := (H' ×ˢ H'.powerset).filter IsSep
    have hSep_ne : SepPairs.Nonempty := by
      obtain ⟨X0, hX0ne, hX0ss, hX0no⟩ := exists_cut_of_not_connIn hc0not
      refine ⟨(c0, X0), mem_filter.mpr ⟨mem_product.mpr ⟨hc0H',
        mem_powerset.mpr (hX0ss.subset.trans (erase_subset c0 H'))⟩,
        hc0H', hX0ne, hX0ss, hX0no⟩⟩
    obtain ⟨⟨c1, B1⟩, h1mem, h1min⟩ := exists_min_image SepPairs (fun p => p.2.card) hSep_ne
    have h1sep : IsSep (c1, B1) := (mem_filter.mp h1mem).2
    let Rest : Finset V := H'.erase c1 \ B1
    have hRest_sep : IsSep (c1, Rest) := by
      refine ⟨h1sep.1, ?_, ?_, ?_⟩
      · obtain ⟨b, hb1, hb2⟩ := exists_of_ssubset h1sep.2.2.1
        exact ⟨b, mem_sdiff.mpr ⟨hb1, hb2⟩⟩
      · refine Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset, fun heq => ?_⟩
        obtain ⟨a, ha⟩ := h1sep.2.1
        dsimp only at heq
        have ha1 : a ∈ Rest := heq.symm ▸ h1sep.2.2.1.subset ha
        exact (mem_sdiff.mp ha1).2 ha
      · intro a ha b hb hab
        have haR := mem_sdiff.mp ha
        have hbE := (mem_sdiff.mp hb).1
        have hbnotR := (mem_sdiff.mp hb).2
        have hbB1 : b ∈ B1 := by
          by_contra h
          exact hbnotR (mem_sdiff.mpr ⟨hbE, h⟩)
        exact h1sep.2.2.2 b hbB1 a ha hab.symm
    let SepPairs2 : Finset (V × Finset V) := SepPairs.filter fun p => p.2 ⊆ Rest
    have hSep2_ne : SepPairs2.Nonempty := by
      refine ⟨(c1, Rest), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨h1sep.1,
        mem_powerset.mpr (sdiff_subset.trans (erase_subset c1 H'))⟩, hRest_sep⟩, Subset.rfl⟩⟩
    obtain ⟨⟨c2, B2⟩, h2mem, h2min⟩ := exists_min_image SepPairs2 (fun p => p.2.card) hSep2_ne
    have h2sep : IsSep (c2, B2) := (mem_filter.mp (mem_filter.mp h2mem).1).2
    have h2subRest : B2 ⊆ Rest := (mem_filter.mp h2mem).2
    have hc1notB1 : c1 ∉ B1 := fun h => (mem_erase.mp (h1sep.2.2.1.subset h)).1 rfl
    have hc2notB2 : c2 ∉ B2 := fun h => (mem_erase.mp (h2sep.2.2.1.subset h)).1 rfl
    have hB1subH' : B1 ⊆ H' := h1sep.2.2.1.subset.trans (erase_subset c1 H')
    have hB2subH' : B2 ⊆ H' := h2sep.2.2.1.subset.trans (erase_subset c2 H')
    have hdisjB : Disjoint B1 B2 := disjoint_left.mpr fun w hw1 hw2 =>
      (mem_sdiff.mp (h2subRest hw2)).2 hw1
    have hc1notB2 : c1 ∉ B2 := fun h => (mem_erase.mp (mem_sdiff.mp (h2subRest h)).1).1 rfl
    have hnoB1B2 : ∀ a ∈ B1, ∀ b ∈ B2, ¬ G.Adj a b := fun a ha b hb =>
      h1sep.2.2.2 a ha b (h2subRest hb)
    have hc2notB1 : c2 ∉ B1 := by
      have hB2_ss : B2 ⊂ H' := Finset.ssubset_iff_subset_ne.mpr ⟨hB2subH', fun heq =>
        hc2notB2 (heq.symm ▸ h2sep.1)⟩
      obtain ⟨a, haB2, b, hbH'B2, hab⟩ := exists_edge_across hH'conn h2sep.2.1 hB2_ss
      have hbc2 : b = c2 := by
        by_contra hne
        exact h2sep.2.2.2 a haB2 b
          (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hne, (mem_sdiff.mp hbH'B2).1⟩, (mem_sdiff.mp hbH'B2).2⟩) hab
      subst hbc2
      intro hc2B1
      exact hnoB1B2 b hc2B1 a haB2 hab.symm
    have hleaf_conn : ∀ (c : V) (B : Finset V) (hsep : IsSep (c, B))
        (hmin : ∀ q : V × Finset V, IsSep q → q.2 ⊆ B → B.card ≤ q.2.card),
        ∀ y ∈ B, ConnIn G ((insert c B).erase y) := by
      intro c B hsep hmin y hyB
      have hcnotB : c ∉ B := fun h => (mem_erase.mp (hsep.2.2.1.subset h)).1 rfl
      have hBsub : B ⊆ H' := hsep.2.2.1.subset.trans (erase_subset c H')
      by_contra hnot
      obtain ⟨X, hXne, hXss, hXno⟩ := exists_cut_of_not_connIn hnot
      let A := (insert c B).erase y
      have hcA : c ∈ A := mem_erase.mpr ⟨fun h => hcnotB (h ▸ hyB), mem_insert_self c B⟩
      let W : Finset V := if c ∈ X then A \ X else X
      have hWne : W.Nonempty := by
        dsimp only [W]
        split_ifs with hcX
        · obtain ⟨b, hb1, hb2⟩ := exists_of_ssubset hXss
          exact ⟨b, mem_sdiff.mpr ⟨hb1, hb2⟩⟩
        · exact hXne
      have hWsubA : W ⊆ A := by
        dsimp only [W]
        split_ifs
        · exact sdiff_subset
        · exact hXss.subset
      have hcnotW : c ∉ W := by
        dsimp only [W]
        split_ifs with hcX
        · exact fun h => (mem_sdiff.mp h).2 hcX
        · exact hcX
      have hWsubBy : W ⊆ B.erase y := by
        intro w hw
        have hwA := hWsubA hw
        have hwy := (mem_erase.mp hwA).1
        have hw_ins := (mem_erase.mp hwA).2
        rcases mem_insert.mp hw_ins with rfl | hwB
        · exact (hcnotW hw).elim
        · exact mem_erase.mpr ⟨hwy, hwB⟩
      have hWnoA : ∀ a ∈ W, ∀ b ∈ A \ W, ¬ G.Adj a b := by
        intro a ha b hb hab
        dsimp only [W] at ha hb
        split_ifs at ha hb with hcX
        · have haA := (mem_sdiff.mp ha).1
          have hanotX := (mem_sdiff.mp ha).2
          have hbA := (mem_sdiff.mp hb).1
          have hbX : b ∈ X := by
            by_contra h
            exact (mem_sdiff.mp hb).2 (mem_sdiff.mpr ⟨hbA, h⟩)
          exact hXno b hbX a (mem_sdiff.mpr ⟨haA, hanotX⟩) hab.symm
        · exact hXno a ha b hb hab
      have hWsep : IsSep (y, W) := by
        have hyH' : y ∈ H' := hBsub hyB
        have hWsubEy : W ⊆ H'.erase y := hWsubBy.trans (erase_subset_erase y hBsub)
        refine ⟨hyH', hWne, Finset.ssubset_iff_subset_ne.mpr ⟨hWsubEy, fun heq => by
          dsimp only at heq
          exact hcnotW (heq.symm ▸ mem_erase.mpr ⟨fun h => hcnotB (h ▸ hyB), hsep.1⟩)⟩, ?_⟩
        intro a ha b hb hab
        have hbEy := (mem_sdiff.mp hb).1
        have hbnotW := (mem_sdiff.mp hb).2
        have hby := (mem_erase.mp hbEy).1
        have hbH' := (mem_erase.mp hbEy).2
        by_cases hbA : b ∈ A
        · exact hWnoA a ha b (mem_sdiff.mpr ⟨hbA, hbnotW⟩) hab
        · have hb_notB : b ∉ B := fun h => hbA (mem_erase.mpr ⟨hby, mem_insert_of_mem h⟩)
          have hbc : b ≠ c := fun h => hbA (h ▸ hcA)
          exact hsep.2.2.2 a (mem_erase.mp (hWsubBy ha)).2 b
            (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hbc, hbH'⟩, hb_notB⟩) hab
      have hWlt : W.card < B.card :=
        lt_of_le_of_lt (card_le_card hWsubBy) (card_erase_lt_of_mem hyB)
      have hle := hmin (y, W) hWsep (hWsubBy.trans (erase_subset y B))
      dsimp only at hle
      omega
    have hB1_conn : ∀ y ∈ B1, ConnIn G ((insert c1 B1).erase y) :=
      hleaf_conn c1 B1 h1sep (fun q hq hqsub => h1min q (mem_filter.mpr ⟨mem_product.mpr ⟨hq.1,
        mem_powerset.mpr (hqsub.trans hB1subH')⟩, hq⟩))
    have hB2_conn : ∀ z ∈ B2, ConnIn G ((insert c2 B2).erase z) :=
      hleaf_conn c2 B2 h2sep (fun q hq hqsub => h2min q (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hq.1,
        mem_powerset.mpr (hqsub.trans hB2subH')⟩, hq⟩, hqsub.trans h2subRest⟩))
    have hex_u_nbr : ∀ (c : V) (B : Finset V), IsSep (c, B) → ∃ w ∈ B, G.Adj u w := by
      intro c B hsep
      have hcS : c ∈ S := (mem_erase.mp hsep.1).2
      have hBsubSc : B ⊆ S.erase c := fun w hw =>
        let h1 := mem_erase.mp (hsep.2.2.1.subset hw)
        mem_erase.mpr ⟨h1.1, (mem_erase.mp h1.2).2⟩
      have huSc : u ∈ S.erase c := mem_erase.mpr ⟨(mem_erase.mp hsep.1).1.symm, huS⟩
      have hunotB : u ∉ B := fun h => (mem_erase.mp (mem_erase.mp (hsep.2.2.1.subset h)).2).1 rfl
      have hBss : B ⊂ S.erase c := Finset.ssubset_iff_subset_ne.mpr ⟨hBsubSc, fun heq =>
        hunotB (heq.symm ▸ huSc)⟩
      obtain ⟨w, hwB, v, hvScB, hwv⟩ := exists_edge_across (h2conn c hcS) hsep.2.1 hBss
      have hvu : v = u := by
        by_contra hne
        have hvSc := (mem_sdiff.mp hvScB).1
        have hvnotB := (mem_sdiff.mp hvScB).2
        have hvc := (mem_erase.mp hvSc).1
        have hvS := (mem_erase.mp hvSc).2
        exact hsep.2.2.2 w hwB v
          (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvc, mem_erase.mpr ⟨hne, hvS⟩⟩, hvnotB⟩) hwv
      subst hvu
      exact ⟨w, hwB, hwv.symm⟩
    obtain ⟨y, hyB1, huy⟩ := hex_u_nbr c1 B1 h1sep
    obtain ⟨z, hzB2, huz⟩ := hex_u_nbr c2 B2 h2sep
    let Core : Finset V := H' \ (B1 ∪ B2)
    have hc1Core : c1 ∈ Core := mem_sdiff.mpr ⟨h1sep.1, fun h =>
      (mem_union.mp h).elim hc1notB1 hc1notB2⟩
    have hc2Core : c2 ∈ Core := mem_sdiff.mpr ⟨h2sep.1, fun h =>
      (mem_union.mp h).elim hc2notB1 hc2notB2⟩
    have hCore_conn : ConnIn G Core := by
      by_contra hnot
      obtain ⟨X, hXne, hXss, hXno⟩ := exists_cut_of_not_connIn hnot
      let Xt : Finset V :=
        X ∪ (if c1 ∈ X then B1 else ∅) ∪ (if c2 ∈ X then B2 else ∅)
      have hXt_ne : Xt.Nonempty := hXne.mono (subset_union_left.trans subset_union_left)
      have hXt_sub : Xt ⊆ H' := by
        refine union_subset (union_subset (hXss.subset.trans sdiff_subset) ?_) ?_
        · split_ifs; exact hB1subH'; exact empty_subset _
        · split_ifs; exact hB2subH'; exact empty_subset _
      obtain ⟨b0, hb0Core, hb0notX⟩ := exists_of_ssubset hXss
      have hb0notB1 : b0 ∉ B1 := fun h => (mem_sdiff.mp hb0Core).2 (mem_union_left _ h)
      have hb0notB2 : b0 ∉ B2 := fun h => (mem_sdiff.mp hb0Core).2 (mem_union_right _ h)
      have hb0notXt : b0 ∉ Xt := by
        intro h
        rcases mem_union.mp h with h1 | h2
        · rcases mem_union.mp h1 with hX | hB
          · exact hb0notX hX
          · split_ifs at hB; exact hb0notB1 hB; exact notMem_empty _ hB
        · split_ifs at h2; exact hb0notB2 h2; exact notMem_empty _ h2
      have hXt_ss : Xt ⊂ H' := Finset.ssubset_iff_subset_ne.mpr ⟨hXt_sub, fun heq =>
        hb0notXt (heq.symm ▸ (mem_sdiff.mp hb0Core).1)⟩
      obtain ⟨a, haXt, b, hbH'Xt, hab⟩ := exists_edge_across hH'conn hXt_ne hXt_ss
      have hbH' := (mem_sdiff.mp hbH'Xt).1
      have hbnotXt := (mem_sdiff.mp hbH'Xt).2
      have hbnotX : b ∉ X := fun h => hbnotXt (mem_union_left _ (mem_union_left _ h))
      have ha_cases : a ∈ X ∨ (c1 ∈ X ∧ a ∈ B1) ∨ (c2 ∈ X ∧ a ∈ B2) := by
        rcases mem_union.mp haXt with h1 | h2
        · rcases mem_union.mp h1 with hX | hB
          · exact Or.inl hX
          · split_ifs at hB with hc1X
            · exact Or.inr (Or.inl ⟨hc1X, hB⟩)
            · exact (notMem_empty _ hB).elim
        · split_ifs at h2 with hc2X
          · exact Or.inr (Or.inr ⟨hc2X, h2⟩)
          · exact (notMem_empty _ h2).elim
      rcases ha_cases with haX | ⟨hc1X, haB1⟩ | ⟨hc2X, haB2⟩
      · by_cases hbB1 : b ∈ B1
        · have hac1 : a = c1 := by
            by_contra hne
            have hanotB1 : a ∉ B1 := fun h => (mem_sdiff.mp (hXss.subset haX)).2 (mem_union_left _ h)
            exact h1sep.2.2.2 b hbB1 a
              (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hne, (mem_sdiff.mp (hXss.subset haX)).1⟩, hanotB1⟩) hab.symm
          subst hac1
          exact hbnotXt (mem_union_left _ (mem_union_right _ (by rw [if_pos haX]; exact hbB1)))
        · by_cases hbB2 : b ∈ B2
          · have hac2 : a = c2 := by
              by_contra hne
              have hanotB2 : a ∉ B2 := fun h => (mem_sdiff.mp (hXss.subset haX)).2 (mem_union_right _ h)
              exact h2sep.2.2.2 b hbB2 a
                (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hne, (mem_sdiff.mp (hXss.subset haX)).1⟩, hanotB2⟩) hab.symm
            subst hac2
            exact hbnotXt (mem_union_right _ (by rw [if_pos haX]; exact hbB2))
          · have hbCore : b ∈ Core := mem_sdiff.mpr ⟨hbH', fun h => (mem_union.mp h).elim hbB1 hbB2⟩
            exact hXno a haX b (mem_sdiff.mpr ⟨hbCore, hbnotX⟩) hab
      · by_cases hbB1 : b ∈ B1
        · exact hbnotXt (mem_union_left _ (mem_union_right _ (by rw [if_pos hc1X]; exact hbB1)))
        · have hbc1 : b = c1 := by
            by_contra hne
            exact h1sep.2.2.2 a haB1 b (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hne, hbH'⟩, hbB1⟩) hab
          subst hbc1
          exact hbnotX hc1X
      · by_cases hbB2 : b ∈ B2
        · exact hbnotXt (mem_union_right _ (by rw [if_pos hc2X]; exact hbB2))
        · have hbc2 : b = c2 := by
            by_contra hne
            exact h2sep.2.2.2 a haB2 b (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hne, hbH'⟩, hbB2⟩) hab
          subst hbc2
          exact hbnotX hc2X
    have hH'yz_eq : Core ∪ (insert c1 B1).erase y ∪ (insert c2 B2).erase z = (H'.erase y).erase z := by
      ext w
      simp only [Core, mem_union, mem_sdiff, mem_erase, mem_insert]
      constructor
      · rintro ((⟨hwH', hwnot⟩ | ⟨hwy, rfl | hwB1⟩) | ⟨hwz, rfl | hwB2⟩)
        · refine ⟨fun h => hwnot (Or.inr (h ▸ hzB2)), fun h => hwnot (Or.inl (h ▸ hyB1)), hwH'⟩
        · exact ⟨fun h => hc1notB2 (h ▸ hzB2), hwy, h1sep.1⟩
        · exact ⟨fun h => disjoint_left.mp hdisjB hwB1 (h ▸ hzB2), hwy, hB1subH' hwB1⟩
        · exact ⟨hwz, fun h => hc2notB1 (h ▸ hyB1), h2sep.1⟩
        · exact ⟨hwz, fun h => disjoint_left.mp hdisjB (h ▸ hyB1) hwB2, hB2subH' hwB2⟩
      · rintro ⟨hwz, hwy, hwH'⟩
        by_cases hwB1 : w ∈ B1
        · exact Or.inl (Or.inr ⟨hwy, Or.inr hwB1⟩)
        · by_cases hwB2 : w ∈ B2
          · exact Or.inr ⟨hwz, Or.inr hwB2⟩
          · exact Or.inl (Or.inl ⟨hwH', fun h => h.elim hwB1 hwB2⟩)
    have hH'yz_conn : ConnIn G ((H'.erase y).erase z) := by
      rw [← hH'yz_eq]
      have h12 : ConnIn G (Core ∪ (insert c1 B1).erase y) :=
        connIn_union_of_mem hCore_conn (hB1_conn y hyB1) hc1Core
          (mem_erase.mpr ⟨fun h => hc1notB1 (h ▸ hyB1), mem_insert_self c1 B1⟩)
      exact connIn_union_of_mem h12 (hB2_conn z hzB2) (mem_union_left _ hc2Core)
        (mem_erase.mpr ⟨fun h => hc2notB2 (h ▸ hzB2), mem_insert_self c2 B2⟩)
    have hSyz_eq : insert u ((H'.erase y).erase z) = (S.erase y).erase z := by
      ext w
      simp only [H', mem_insert, mem_erase]
      constructor
      · rintro (rfl | ⟨hwz, hwy, _, hwS⟩)
        · exact ⟨huz.ne, huy.ne, huS⟩
        · exact ⟨hwz, hwy, hwS⟩
      · rintro ⟨hwz, hwy, hwS⟩
        by_cases hwu : w = u
        · exact Or.inl hwu
        · exact Or.inr ⟨hwz, hwy, hwu, hwS⟩
    have hu_nbr_rem : ∃ w ∈ (H'.erase y).erase z, G.Adj u w := by
      let Nu := S.filter (G.Adj u)
      have hcard : (((Nu.erase y).erase z)).card ≥ 2 := by
        have h1 : (Nu.erase y).card ≥ Nu.card - 1 := by
          by_cases h : y ∈ Nu
          · rw [card_erase_of_mem h]
          · rw [erase_eq_of_notMem h]; omega
        have h2 : ((Nu.erase y).erase z).card ≥ (Nu.erase y).card - 1 := by
          by_cases h : z ∈ Nu.erase y
          · rw [card_erase_of_mem h]
          · rw [erase_eq_of_notMem h]; omega
        have h3 : Nu.card = 4 := hdegS u huS
        omega
      obtain ⟨w, hw⟩ := card_pos.mp (by omega : 0 < ((Nu.erase y).erase z).card)
      have hwz : w ≠ z := (mem_erase.mp hw).1
      have hwy : w ≠ y := (mem_erase.mp (mem_erase.mp hw).2).1
      have hwNu := (mem_erase.mp (mem_erase.mp hw).2).2
      have hwS : w ∈ S := (mem_filter.mp hwNu).1
      have huw : G.Adj u w := (mem_filter.mp hwNu).2
      exact ⟨w, mem_erase.mpr ⟨hwz, mem_erase.mpr ⟨hwy, mem_erase.mpr ⟨huw.ne', hwS⟩⟩⟩, huw⟩
    obtain ⟨w, hwrem, huw⟩ := hu_nbr_rem
    have hSyz_conn : ConnIn G ((S.erase y).erase z) := by
      rw [← hSyz_eq]
      exact connIn_insert_of_adj hH'yz_conn hwrem huw
    have hyS : y ∈ S := (mem_erase.mp (hB1subH' hyB1)).2
    have hzS : z ∈ S := (mem_erase.mp (hB2subH' hzB2)).2
    have hyz : y ≠ z := fun h => disjoint_left.mp hdisjB hyB1 (h ▸ hzB2)
    exact hSnot (fourColor_of_cherry hdegS_le huS hyS hzS huy huz hyz (hnoB1B2 y hyB1 z hzB2) hSyz_conn)

end Brooks

end OMA.P_Erdos151_erdos_151_R1_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Erdos151_erdos_151_R1_H2_R1_H1_R1.H1 := by
  intro n G K _ _ _ _ hcf4 _ hdeg _ hnot4 _ _ _
  exfalso
  obtain ⟨c, hc⟩ := OMA.P_Erdos151_erdos_151_R1_H2_R1_H1_R1_H1.brooks_four_on G K hcf4 hdeg
  exact hnot4 ⟨c, fun x hx y hy hxy =>
    hc x (Finset.mem_compl.mpr hx) y (Finset.mem_compl.mpr hy) hxy⟩
