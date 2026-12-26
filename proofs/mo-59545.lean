import OMAStatements.S_mo_59545
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_59545

variable {A : Type}

def Dec (X : Ops A) : Ops A where
  cell k x := X.cell (k+1) x
  thin x := X.thin x ∧ X.thin (X.d 0 x)
  d i x := X.d (i+1) x
  s i x := X.s (i+1) x

theorem decLaws {X : Ops A} (L : Laws X) : Laws (Dec X) where
  face := by
    rintro (_|k) x hx i hi
    · omega
    exact L.face hx (i+1) (by omega)
  degen hx i hi := and_assoc.1 ⟨L.degen hx (i+1) (by omega),
    L.dsL hx 0 (i+1) (by omega) (by omega) ▸ (L.degen (L.face hx 0 (by omega)) i (by omega)).2⟩
  dd := by
    rintro k x hx i (_|j) hij hj
    · omega
    exact L.dd hx (i+1) (j+2) (by omega) (by omega)
  dsL := by
    rintro k x hx i (_|j) hij hj
    · omega
    exact L.dsL hx (i+1) (j+2) (by omega) (by omega)
  ds := fun hx j hj => L.ds hx (j+1) (by omega)
  dsR := fun hx i j hij hi => L.dsR hx (i+1) (j+1) (by omega) (by omega)
  ss := fun hx i j hij hj => L.ss hx (i+1) (j+1) (by omega) (by omega)
  horn := by
    rintro (_|_|k) hk r hr f hf hc
    · omega
    · omega
    obtain ⟨g, ⟨g1, g2, g3⟩, gu⟩ := L.horn _ hk r hr (X.d 0 ∘ f)
      (fun i hi hir => L.face (hf i hi hir) 0 (by omega)) (by
        rintro i (_|j) hij hj hi hjr
        · omega
        exact (L.dd (hf _ hj hjr) 0 (i+1) (by omega) (by omega)).symm.trans
          ((congrArg (X.d 0) (hc i _ hij hj hi hjr)).trans
            (L.dd (hf i (by omega) hi) 0 (j+1) (by omega) (by omega))))
    obtain ⟨y, ⟨y1, y2, y3⟩, yu⟩ := L.horn (k+3) (by omega) (r+1) (by omega)
      (fun i => i.casesOn g f)
      (by rintro (_|i) hi hir; exact g1; exact hf i (by omega) (by omega))
      (by
        rintro (_|i) (_|_|j) hij hj hi hjr
        · omega
        · exact (g3 0 (by omega) (by omega)).symm
        · exact (g3 (j+1) (by omega) (by omega)).symm
        · omega
        · omega
        · exact hc i (j+1) (by omega) (by omega) (by omega) (by omega))
    refine ⟨y, ⟨y1, ⟨y2, y3 0 (by omega) (by omega) ▸ g2⟩,
      fun i hi hir => y3 (i+1) (by omega) (by omega)⟩, ?_⟩
    rintro z ⟨z1, ⟨z2, z3⟩, z4⟩
    refine yu z ⟨z1, z2, ?_⟩
    rintro (_|i) hi hir
    · exact gu _ ⟨L.face z1 0 (by omega), z3, fun i hi hir =>
        (L.dd z1 0 (i+1) (by omega) (by omega)).symm.trans (congrArg (X.d 0) (z4 i hi hir))⟩
    · exact z4 i (by omega) (by omega)
  close := by
    intro k x hx hk ht r hr h
    refine ⟨L.close hx (by omega) ht.1 (r+1) (by omega) ?_, L.dd hx 0 (r+1) (by omega) (by omega) ▸
      L.close (L.face hx 0 (by omega)) hk ht.2 r hr fun i hi hir =>
        L.dd hx 0 (i+1) (by omega) (by omega) ▸ (h i hi hir).2⟩
    rintro (_|i) hi hir
    · exact ht.2
    · exact (h i (by omega) (by omega)).1

structure TMap (X : Ops A) (l : List ℕ) (F : List ℕ → A) : Prop where
  cell : ∀ w, w ⊆ l → X.cell w.length (F w)
  face : ∀ w, w ⊆ l → ∀ i, i < w.length → F (w.eraseIdx i) = X.d i (F w)
  deg : ∀ p q a, (p ++ a :: q) ⊆ l →
    F (p ++ a :: a :: q) = X.s p.length (F (p ++ a :: q))
  thin : ∀ w, w ⊆ l → ¬ w.Nodup → X.thin (F w)

theorem decT {X : Ops A} {a l F} (T : TMap X (a :: l) F) :
    TMap (Dec X) l (fun w => F (a :: w)) where
  cell w hw := T.cell (a :: w) (by simp [hw])
  face w hw i hi := T.face (a :: w) (by simp [hw]) (i+1) (by simpa)
  deg p q b h := T.deg (a :: p) q b (List.cons_subset_cons a h)
  thin w hw hn := ⟨T.thin (a :: w) (by simp [hw]) fun h => hn h.of_cons,
    T.face (a :: w) (by simp [hw]) 0 (by simp) ▸ T.thin w (List.subset_cons_of_subset a hw) hn⟩

theorem sub_of {a : ℕ} {w l : List ℕ} (h : w ⊆ a :: l) (ha : a ∉ w) : w ⊆ l :=
  fun _ hb => (List.mem_cons.1 (h hb)).resolve_left fun e => ha (e ▸ hb)

theorem er_sub {w l : List ℕ} (h : w ⊆ l) (i : ℕ) : w.eraseIdx i ⊆ l :=
  fun _ hb => h (List.eraseIdx_subset hb)

theorem er_len {w : List ℕ} {i : ℕ} (h : i < w.length) :
    (w.eraseIdx i).length + 1 = w.length := by
  rw [List.length_eraseIdx_of_lt h]; omega

theorem er_comm : ∀ (w : List ℕ) (i j : ℕ), i < j →
    (w.eraseIdx j).eraseIdx i = (w.eraseIdx i).eraseIdx (j-1)
  | [], _, _, _ => by simp
  | b :: w, 0, j+1, _ => by simp
  | b :: w, i+1, j+1, h => by
    rcases j with _ | j
    · omega
    simpa using er_comm w i (j+1) (by omega)

theorem uniq (l : List ℕ) : ∀ {X : Ops A}, Laws X → ∀ F F', TMap X l F → TMap X l F' →
    F l = F' l → ∀ w, w ⊆ l → F w = F' w := by
  induction l with
  | nil =>
    intro X L F F' T T' h w hw
    rwa [List.subset_nil.1 hw]
  | cons a l ih =>
    intro X L F F' T T' h
    have h1 := ih (decLaws L) _ _ (decT T) (decT T') h
    have h2 : ∀ n w, w.length < n → w ⊆ a :: l → F (a :: w) = F' (a :: w) := by
      intro n
      induction n with
      | zero => omega
      | succ n ihn =>
        intro w hn hw
        by_cases ha : a ∈ w
        · have hs : a :: w ⊆ a :: l := by simp [hw]
          exact (L.horn (w.length+1) (by have := List.length_pos_of_mem ha; omega) 0 (by omega) _
            (fun i hi _ => L.face (T.cell _ hs) i hi) fun i j hij hj _ _ =>
              L.dd (T.cell _ hs) i j hij hj).unique
            ⟨T.cell _ hs, T.thin _ hs (by simp [ha]), fun _ _ _ => rfl⟩
            ⟨T'.cell _ hs, T'.thin _ hs (by simp [ha]), by
              rintro (_|i) hi h0
              · omega
              rw [← T.face _ hs _ hi, ← T'.face _ hs _ hi]
              exact (ihn _ (by have := er_len (by omega : i < w.length); omega) (er_sub hw i)).symm⟩
        · exact h1 w (sub_of hw ha)
    exact fun w hw => (T.face (a :: w) (by simp [hw]) 0 (by simp)).trans
      ((congrArg (X.d 0) (h2 _ w Nat.le.refl hw)).trans (T'.face (a :: w) (by simp [hw]) 0 (by simp)).symm)

def IsFill (X : Ops A) (w : List ℕ) (H : List ℕ → A) (y : A) : Prop :=
  X.cell (w.length+1) y ∧ X.thin y ∧ ∀ i, i < w.length → X.d (i+1) y = H (w.eraseIdx i)

open Classical in
noncomputable def HH (X : Ops A) (a : ℕ) (G : List ℕ → A) (w : List ℕ) : A :=
  if h : a ∈ w ∧ ∃ y, X.cell (w.length+1) y ∧ X.thin y ∧
    ∀ i, i < w.length → X.d (i+1) y = HH X a G (w.eraseIdx i) then h.2.choose else G w
termination_by w.length
decreasing_by exact (er_len ‹_›).le

theorem exH (X : Ops A) (a : ℕ) (G : List ℕ → A) : ∃ H : List ℕ → A,
    (∀ w, a ∉ w → H w = G w) ∧
    (∀ w, a ∈ w → (∃ y, IsFill X w H y) → IsFill X w H (H w)) :=
  ⟨HH X a G, fun w hw => by rw [HH]; simp [hw],
    fun w hw h => by rw [HH, dif_pos ⟨hw, h⟩]; exact h.choose_spec⟩

theorem ext (l : List ℕ) : ∀ {X : Ops A}, Laws X → ∀ x, ∃ F, l.Nodup → X.cell l.length x →
    TMap X l F ∧ F l = x := by
  induction l with
  | nil =>
    intro X L x
    refine ⟨fun _ => x, fun _ hx => ⟨⟨?_, ?_, ?_, ?_⟩, rfl⟩⟩ <;> simp_all
  | cons a l ih =>
    intro X L x
    obtain ⟨G, hG⟩ := ih (decLaws L) x
    obtain ⟨H, HG, HF⟩ := exH X a G
    refine ⟨fun w => X.d 0 (H w), fun hnd hx => ?_⟩
    obtain ⟨TG, Gx⟩ := hG hnd.of_cons hx
    have main : ∀ n w, w.length < n → w ⊆ a :: l → X.cell (w.length+1) (H w) ∧
        (∀ i, i < w.length → X.d (i+1) (H w) = H (w.eraseIdx i)) ∧
        (a ∈ w → X.thin (H w) ∧ ∀ y, IsFill X w H y → y = H w) := by
      intro n
      induction n with
      | zero => omega
      | succ n ihn =>
        intro w hn hw
        by_cases ha : a ∈ w
        · have h1 := fun i (hi : i < w.length) =>
            ihn (w.eraseIdx i) (by have := er_len hi; omega) (er_sub hw i)
          obtain ⟨y, ⟨y1, y2, y3⟩, yu⟩ := L.horn (w.length+1)
            (by have := List.length_pos_of_mem ha; omega) 0 (by omega)
            (fun i => H (w.eraseIdx (i-1)))
            (by rintro (_|i) hi h0; omega; have := (h1 i (by omega)).1; rwa [er_len (by omega)] at this)
            (by
              rintro (_|i) (_|_|j) hij hj h0 - <;> try omega
              have := er_len (w := w) (i := j+1) (by omega)
              have := er_len (w := w) (i := i) (by omega)
              exact ((h1 (j+1) (by omega)).2.1 i (by omega)).trans
                ((congrArg H (er_comm w i (j+1) (by omega))).trans ((h1 i (by omega)).2.1 j (by omega)).symm))
          have un : ∀ z, IsFill X w H z → z = y := fun z hz =>
            yu z ⟨hz.1, hz.2.1, by rintro (_|i) hi h0; omega; exact hz.2.2 i (by omega)⟩
          have hH := HF w ha ⟨y, y1, y2, fun i hi => y3 (i+1) (by omega) (by omega)⟩
          exact ⟨hH.1, hH.2.2, fun _ => ⟨hH.2.1, fun z hz => (un z hz).trans (un _ hH).symm⟩⟩
        · exact ⟨HG w ha ▸ TG.cell w (sub_of hw ha), fun i hi => by
            rw [HG w ha, HG (w.eraseIdx i) fun h => ha (List.mem_of_mem_eraseIdx h)]
            exact (TG.face w (sub_of hw ha) i hi).symm, ha.elim⟩
    have Hc := fun w hw => (main _ w Nat.le.refl hw).1
    have Hd := fun w hw => (main _ w Nat.le.refl hw).2.1
    have Ht := fun w hw ha => ((main _ w Nat.le.refl hw).2.2 ha).1
    have Hu := fun w hw ha => ((main _ w Nat.le.refl hw).2.2 ha).2
    have Ha : ∀ n w, w.length < n → w ⊆ a :: l → H (a :: w) = X.s 0 (H w) := by
      intro n
      induction n with
      | zero => omega
      | succ n ihn =>
        intro w hn hw
        have dg := L.degen (Hc w hw) 0 (by omega)
        refine (Hu (a :: w) (by simp [hw]) (by simp) _ ⟨dg.1, dg.2, ?_⟩).symm
        rintro (_|i) hi
        · exact (L.ds (Hc w hw) 0 (by omega)).2
        simp at hi
        rw [L.dsR (Hc w hw) (i+1) 0 (by omega) (by omega), Hd w hw i hi]
        exact (ihn _ (by have := er_len hi; omega) (er_sub hw i)).symm
    have Hs : ∀ n p q b, (p ++ b :: q).length = n → p ++ b :: q ⊆ a :: l →
        H (p ++ b :: b :: q) = X.s (p.length+1) (H (p ++ b :: q)) := by
      intro n
      induction n with
      | zero => simp
      | succ n ihn =>
        intro p q b hn hw
        by_cases ha : a ∈ p ++ b :: q
        · have hC := Hc _ hw
          have hlen : (p ++ b :: q).length = p.length + q.length + 1 := by simp; omega
          have e : (p ++ b :: b :: q).length = (p ++ b :: q).length + 1 := by simp; omega
          have dg := L.degen hC (p.length+1) (by omega)
          refine (Hu _ (by simpa using hw) (by simpa using ha) _ ?_).symm
          refine ⟨e ▸ dg.1, dg.2, fun i hi => ?_⟩
          rw [e] at hi
          rcases lt_trichotomy i p.length with h | rfl | h
          · have e1 := List.eraseIdx_append_of_lt_length h (b :: q)
            have := er_len h
            rw [L.dsL hC (i+1) (p.length+1) (by omega) (by omega), Hd _ hw i (by omega), e1,
              List.eraseIdx_append_of_lt_length h, ihn (p.eraseIdx i) q b (by simp at hn ⊢; omega)
              (e1 ▸ er_sub hw i), this]
            rfl
          · rw [(L.ds hC _ (by omega)).1, List.eraseIdx_append_of_length_le le_rfl]
            simp
          · obtain ⟨c, rfl⟩ : ∃ c, i = p.length + 1 + c := ⟨i - p.length - 1, by omega⟩
            have e2 : (p ++ b :: b :: q).eraseIdx (p.length+1+c) = p ++ b :: (b :: q).eraseIdx c := by
              rw [List.eraseIdx_append_of_length_le (by omega),
                show p.length + 1 + c - p.length = c + 1 by omega]
              rfl
            rw [e2]
            rcases c with _ | c
            · exact (L.ds hC _ (by omega)).2
            have e1 : (p ++ b :: q).eraseIdx (p.length+1+c) = p ++ b :: q.eraseIdx c := by
              rw [List.eraseIdx_append_of_length_le (by omega),
                show p.length + 1 + c - p.length = c + 1 by omega]
              rfl
            have := er_len (w := q) (i := c) (by omega)
            change X.d (p.length+1+c+1+1) _ = _
            rw [L.dsR hC _ (p.length+1) (by omega) (by omega), Hd _ hw _ (by omega), e1]
            exact (ihn p (q.eraseIdx c) b (by simp at hn ⊢; omega) (e1 ▸ er_sub hw _)).symm
        · rw [HG _ ha, HG _ (by simpa using ha)]
          exact TG.deg p q b (sub_of hw ha)
    have hs := List.subset_cons_self a l
    refine ⟨⟨fun w hw => L.face (Hc w hw) 0 (by omega), ?_, ?_, ?_⟩, ?_⟩ <;> beta_reduce
    · exact fun w hw i hi => Hd w hw i hi ▸ L.dd (Hc w hw) 0 (i+1) (by omega) (by omega)
    · exact fun p q b hw => Hs _ p q b rfl hw ▸ L.dsL (Hc _ hw) 0 (p.length+1) (by omega) (by simp)
    · intro w hw hn
      by_cases ha : a ∈ w
      · refine L.close (Hc w hw) (by have := List.length_pos_of_mem ha; omega) (Ht w hw ha) 0
          (by omega) ?_
        rintro (_|i) hi h0
        · omega
        have hi' : i < w.length := by omega
        rw [Hd w hw i hi']
        by_cases hb : a ∈ w.eraseIdx i
        · exact Ht _ (er_sub hw i) hb
        have hp := List.getElem_cons_eraseIdx_perm hi'
        exact HG _ hb ▸ (TG.thin _ (sub_of (er_sub hw i) hb) fun h => hn (hp.nodup_iff.1
          (List.nodup_cons.2 ⟨(List.mem_cons.1 (hp.mem_iff.2 ha)).resolve_right hb ▸ hb, h⟩))).1
      · exact HG w ha ▸ (TG.thin w (sub_of hw ha) hn).2
    · rw [Ha _ l Nat.le.refl hs, (L.ds (Hc l hs) 0 (by omega)).1, HG l hnd.notMem, Gx]

end OMA_Helpers

open OMA_Helpers OMA.S_mo_59545 in
theorem OMA.solution : type_of% @OMA.S_mo_59545.main := by
  intro n A X S
  choose R hR using fun l => ext l S.1
  refine ⟨R, fun l hl x hx => ?_⟩
  obtain ⟨T, Tx⟩ := hR l x hl hx
  refine ⟨Tx, fun w hw => ⟨T.cell w hw, T.face w hw, by rintro p q a rfl; exact T.deg p q a hw, ?_⟩⟩
  rintro m hm f rfl v hv
  have hc := T.cell _ hw
  rw [List.length_map] at hc
  obtain ⟨T', Tx'⟩ := hR m _ hm hc
  have hsub : ∀ u, u ⊆ m → u.map f ⊆ l := fun u hu b hb => hw (List.map_subset f hu hb)
  exact uniq m S.1 _ (fun v => R l x (v.map f)) T' ⟨fun u hu => by simpa using T.cell _ (hsub u hu),
    fun u hu i hi => by simpa [List.eraseIdx_map] using T.face _ (hsub u hu) i (by simpa using hi),
    fun p q a h => by simpa using T.deg (p.map f) (q.map f) (f a) (by simpa using hsub _ h),
    fun u hu hn => T.thin _ (hsub u hu) (hn ∘ List.Nodup.of_map f)⟩ Tx' v hv
