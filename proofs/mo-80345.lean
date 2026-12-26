import OMAStatements.S_mo_80345

/-!
# Seed-local external aggregation

Source: https://mathoverflow.net/questions/80345
Credit: @asieke. See the statement for the Witten–Sander reference
and the finite-flight convention. The proof counts all outcomes of
the flight law including unused suffixes. It then uses separated
local minima of a bounded integer rank for the infinite packing.
-/

open OMA.S_mo_80345
namespace LocalGrowth
variable {σ τ : Seed} {A : Finset Site} {c p q x y z : Site} {k r R L m n : ℕ}

lemma line_mem {u v : ℤ} : v ∈ line u r ↔ |u-v| ≤ (r:ℤ) := by
  simp only [line, List.mem_map, List.mem_range, abs_le]
  constructor
  · rintro ⟨i,hi,rfl⟩
    omega
  intro h
  exact ⟨(v-u+r).toNat,by omega,by omega⟩

lemma square_mem : y ∈ square x r ↔ near r x y := by
  rcases y with ⟨u,v⟩
  simp only [square, List.mem_product, line_mem, near]

lemma box_mem : y ∈ (square x r).toFinset ↔ near r x y := by
  rw [List.mem_toFinset, square_mem]

lemma line_nodup (u : ℤ) (r : ℕ) : (line u r).Nodup := by
  apply List.nodup_range.map
  intro i j h
  dsimp at h
  omega

lemma square_nodup (x : Site) (r : ℕ) : (square x r).Nodup :=
  (line_nodup _ _).product (line_nodup _ _)

lemma near_self (x : Site) (r : ℕ) : near r x x := by simp [near]

lemma near_symm (h : near r x y) : near r y x := by
  simp only [near, abs_le] at *
  omega

lemma near_mono (h : near r x y) (hl : r ≤ R) : near R x y := by
  simp only [near, abs_le] at *
  omega

lemma near_triangle (h : near m x y) (h' : near n y z) : near (m+n) x z := by
  simp only [near, abs_le] at *
  omega

lemma near_step (h : adjacent x y) : near 1 x y := by
  have ha := abs_nonneg (x.1-y.1)
  have hb := abs_nonneg (x.2-y.2)
  unfold adjacent at h
  constructor <;> omega

lemma tickets_cons (w : Site → ℕ) (p : Site) (l : List Site) :
    tickets w (p::l) = w p + tickets w l := by simp [tickets]

lemma pick_pos (w : Site → ℕ) (l : List Site) (hk : k < tickets w l) :
    0 < w (pick w l k) := by
  induction l generalizing k with
  | nil => simp [tickets] at hk
  | cons p l ih =>
    rw [tickets_cons] at hk
    rw [pick]
    split
    · omega
    exact ih (by omega)

lemma tickets_pos (w : Site → ℕ) (l : List Site) (hp : p ∈ l) (h : 0 < w p) :
    0 < tickets w l := by
  induction l with
  | nil => simp at hp
  | cons q l ih =>
    rw [tickets_cons]
    rcases List.mem_cons.mp hp with rfl | hp
    · omega
    exact Nat.add_pos_right _ (ih hp)

lemma exact_pick (w : Site → ℕ) (l : List Site) (hn : l.Nodup) (q : Site) :
    (∑ k ∈ Finset.range (tickets w l), if pick w l k = q then 1 else 0) =
      if q ∈ l then w q else 0 := by
  induction l with
  | nil => simp [tickets]
  | cons p l ih =>
    rw [List.nodup_cons] at hn
    rw [tickets_cons, Finset.sum_range_add]
    have h₁ : (∑ i ∈ Finset.range (w p), if pick w (p::l) i = q then 1 else 0) =
        if p = q then w p else 0 := by
      calc
        _ = ∑ _i ∈ Finset.range (w p), if p = q then 1 else 0 := by
          exact Finset.sum_congr rfl fun i hi => by rw [pick, if_pos (Finset.mem_range.mp hi)]
        _ = _ := by split <;> simp_all
    have h₂ (i : ℕ) : pick w (p::l) (w p + i) = pick w l i := by
      rw [pick, if_neg (by omega), Nat.add_sub_cancel_left]
    simp only [h₁, h₂, ih hn.2, List.mem_cons]
    by_cases he : p = q
    · subst q
      simp [hn.1]
    simp [he, Ne.symm he]

lemma ways_exact (A : Finset Site) (q : Site) (m : ℕ) (p : Site) :
    ways A q m p = ∑ w : Fin m → Dir, if flight A m p w = some q then 1 else 0 := by
  induction m generalizing p with
  | zero =>
    by_cases h : touches A p <;> simp [ways, flight, h]
  | succ m ih =>
    by_cases h : touches A p
    · by_cases he : p = q
      · subst p
        simp [ways, flight, h, Dir]
      simp only [ways, flight, if_pos h]
      simp [he]
    rw [ways, if_neg h, ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m+1) => Dir)),
      Fintype.sum_prod_type (α₁ := Dir) (α₂ := Fin m → Dir)]
    simp only [flight, if_neg h, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ, ih]

lemma ways_touch (h : 0 < ways A q m p) : touches A q := by
  induction m generalizing p with
  | zero =>
    rw [ways] at h
    split at h
    · obtain ⟨ht,rfl⟩ := ‹touches A p ∧ p = q›
      exact ht
    omega
  | succ m ih =>
    rw [ways] at h
    split at h
    · rename_i hp
      split at h
      · subst q
        exact hp
      omega
    obtain ⟨d,_,hd⟩ := (Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp h
    exact ih hd

lemma weight_touch (h : 0 < weight c R L A q) : touches A q := by
  obtain ⟨_,_,hp⟩ := (Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp h
  exact ways_touch hp

lemma weight_mem (hA : ∀ z ∈ A, ∀ y, adjacent z y → near R c y)
    (h : 0 < weight c R L A q) : q ∈ square c R := by
  obtain ⟨_,z,hz,he⟩ := weight_touch h
  exact square_mem.mpr (hA z hz q he)

lemma touch_positive (h : touches A p) (m : ℕ) : 0 < ways A p m p := by
  cases m with
  | zero => rw [ways, if_pos ⟨h,rfl⟩]; exact Nat.one_pos
  | succ m => rw [ways, if_pos h, if_pos rfl]; positivity

def east (c : Site) (k : ℕ) : Site := (c.1+k,c.2)

lemma east_adj (c : Site) (k : ℕ) : adjacent (east c k) (east c (k+1)) := by
  simp [adjacent,east]

lemma west_step (c : Site) (k : ℕ) :
    step (east c (k+1)) (true,false) = east c k := by
  simp [step,east]
  omega

lemma east_path (hc : c ∈ A) (k : ℕ) (hk : k ≤ L) (he : east c k ∉ A) :
    ∃ q, 0 < ways A q L (east c k) := by
  induction k generalizing L with
  | zero => exact False.elim (he (by simpa [east] using hc))
  | succ k ih =>
    by_cases ht : touches A (east c (k+1))
    · exact ⟨_,touch_positive ht _⟩
    have hn : east c k ∉ A := fun h => ht ⟨he,_,h,east_adj c k⟩
    obtain _ | L := L
    · omega
    obtain ⟨q,hq⟩ := ih (by omega : k ≤ L) hn
    refine ⟨q,?_⟩
    rw [ways, if_neg ht]
    exact Finset.sum_pos' (fun _ _ => Nat.zero_le _)
      ⟨(true,false),Finset.mem_univ _, by rwa [west_step]⟩

lemma east_launch (c : Site) (R : ℕ) : east c (R+1) ∈ launch c R := by
  rw [launch, Finset.mem_filter, box_mem]
  simp only [near, east, abs_le]
  omega

lemma total_pos (hL : R+1 ≤ L) (hc : c ∈ A)
    (hA : ∀ z ∈ A, ∀ y, adjacent z y → near R c y) :
    0 < tickets (weight c R L A) (square c R) := by
  have he : east c (R+1) ∉ A := by
    intro h
    have hh := hA _ h _ (east_adj c (R+1))
    simp only [near, east, abs_le] at hh
    omega
  obtain ⟨q,hq⟩ := east_path hc (R+1) hL he
  have hp : 0 < weight c R L A q := Finset.sum_pos' (fun _ _ => Nat.zero_le _)
    ⟨_, east_launch c R, hq⟩
  exact tickets_pos _ _ (weight_mem hA hp) hp

lemma deposit_law (hA : ∀ z ∈ A, ∀ y, adjacent z y → near R c y)
    (L : ℕ) (q : Site) :
    let N := tickets (weight c R L A) (square c R)
    (∑ k ∈ Finset.range N, if deposit c R L A k = q then 1 else 0) =
      ∑ p ∈ launch c R, ∑ w : Fin L → Dir, if flight A L p w = some q then 1 else 0 := by
  let f := weight c R L A
  intro N
  calc
    _ = ∑ k ∈ Finset.range N, if pick f (square c R) k = q then 1 else 0 := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have he : deposit c R L A k = pick f (square c R) (k%N) := rfl
      rw [he, Nat.mod_eq_of_lt (Finset.mem_range.mp hk)]
    _ = f q := by
      rw [show N = tickets f (square c R) by rfl, exact_pick f _ (square_nodup c R)]
      split
      · rfl
      rename_i hn
      exact (Nat.eq_zero_of_not_pos (fun h => hn (weight_mem hA h))).symm
    _ = _ := Finset.sum_congr rfl fun p _ => ways_exact A q L p

lemma deposit_touch (hL : R+1 ≤ L) (hc : c ∈ A)
    (hA : ∀ z ∈ A, ∀ y, adjacent z y → near R c y) (k : ℕ) :
    touches A (deposit c R L A k) := by
  apply weight_touch (c := c) (R := R) (L := L)
  exact pick_pos _ _ (Nat.mod_lt k (total_pos hL hc hA))

lemma connected_insert (hc : connected c A) (h : touches A q) :
    connected c (insert q A) := by
  obtain ⟨_,p,hp,ha⟩ := h
  have hr (y : Site) (hy : y ∈ A) :
      Relation.ReflTransGen (fun x z => z ∈ insert q A ∧ adjacent x z) c y :=
    Relation.ReflTransGen.mono (r := fun x z => z ∈ A ∧ adjacent x z)
      (fun _ _ he => ⟨Finset.mem_insert_of_mem he.1,he.2⟩) c y (hc.2 y hy)
  refine ⟨Finset.mem_insert_of_mem hc.1, fun x hx => ?_⟩
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact (hr p hp).tail ⟨Finset.mem_insert_self _ _, ha⟩
  exact hr x hx

lemma frontier_inside (hA : ∀ z ∈ A, near n c z) (hn : n+1 ≤ R) :
    ∀ z ∈ A, ∀ y, adjacent z y → near R c y :=
  fun z hz _ hy => near_mono (near_triangle (hA z hz) (near_step hy)) hn

lemma cluster_ok (hL : R+1 ≤ L) (σ : Seed) (c : Site) (n : ℕ) (hn : n ≤ R) :
    (cluster σ R L c n).card = n+1 ∧ connected c (cluster σ R L c n) ∧
      ∀ z ∈ cluster σ R L c n, near n c z := by
  induction n with
  | zero =>
    rw [cluster]
    refine ⟨by simp, ⟨Finset.mem_singleton_self _, ?_⟩, ?_⟩
    · intro z hz
      rw [Finset.mem_singleton.mp hz]
    intro z hz
    rw [Finset.mem_singleton.mp hz]
    exact near_self _ _
  | succ n ih =>
    obtain ⟨hcard,hc,ha⟩ := ih (by omega)
    have hd := deposit_touch hL hc.1 (frontier_inside ha hn) (σ c (n+1))
    rw [cluster]
    refine ⟨(Finset.card_insert_of_notMem hd.1).trans (congrArg (·+1) hcard),
      connected_insert hc hd, ?_⟩
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · obtain ⟨y,hy,hstep⟩ := hd.2
      exact near_triangle (ha y hy) (near_step hstep)
    exact near_mono (ha z hz) (Nat.le_succ _)

lemma residue (R : ℕ) (u : ℤ) : (color R u : ℤ) = u % (2*(R:ℤ)+2) :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))

lemma color_le (R : ℕ) (u : ℤ) : color R u < 2*R+2 := by
  have hl := Int.emod_lt_of_pos u (by omega : (0:ℤ) < 2*(R:ℤ)+2)
  rw [← residue] at hl
  omega

lemma same_color {u v : ℤ} (h : |u-v| ≤ ((2*R+1:ℕ):ℤ))
    (he : color R u = color R v) : u = v := by
  have hd : u ≡ v [ZMOD 2*(R:ℤ)+2] := by
    change u % (2*(R:ℤ)+2) = v % (2*(R:ℤ)+2)
    rw [← residue, ← residue, he]
  rw [abs_le] at h
  rcases lt_trichotomy u v with hu | hu | hu
  · have := Int.le_of_dvd (sub_pos.mpr hu) (Int.modEq_iff_dvd.mp hd)
    omega
  · exact hu
  have := Int.le_of_dvd (sub_pos.mpr hu) (Int.modEq_iff_dvd.mp hd.symm)
  omega

lemma local_key (h : near (2*R+1) x y) (he : rank σ R x = rank σ R y) : x = y := by
  obtain ⟨h₁,h₂⟩ := Nat.pair_eq_pair.mp (Nat.pair_eq_pair.mp he).2
  exact Prod.ext (same_color h.1 h₁) (same_color h.2 h₂)

lemma rank_lt (σ : Seed) (R : ℕ) (x : Site) :
    rank σ R x < Nat.pair 65536 (Nat.pair (2*R+2) (2*R+2)) := by
  have hc := (Nat.pair_lt_pair_left (color R x.2) (color_le R x.1)).trans
    (Nat.pair_lt_pair_right (2*R+2) (color_le R x.2))
  exact (Nat.pair_lt_pair_right _ hc).trans
    (Nat.pair_lt_pair_left _ (Nat.mod_lt (σ x 0) (by norm_num : 0 < 65536)))

lemma lower_neighbor (h : ¬selected σ R x) :
    ∃ y, near (2*R+1) x y ∧ rank σ R y < rank σ R x := by
  unfold selected at h
  push Not at h
  obtain ⟨y,hy,hne,hlo⟩ := h
  have hd := box_mem.mp hy
  exact ⟨y,hd,lt_of_le_of_ne hlo (fun he => hne (local_key hd he.symm).symm)⟩

lemma descend (σ : Seed) (R m : ℕ) (x : Site) (h : rank σ R x ≤ m) :
    ∃ c, selected σ R c ∧ near (m * (2*R+1)) x c := by
  induction m generalizing x with
  | zero =>
    refine ⟨x,?_,near_self _ _⟩
    by_contra he
    obtain ⟨y,_,hy⟩ := lower_neighbor he
    omega
  | succ m ih =>
    by_cases hs : selected σ R x
    · exact ⟨x,hs,near_self _ _⟩
    obtain ⟨y,hy,hlt⟩ := lower_neighbor hs
    obtain ⟨c,hc,hd⟩ := ih y (by omega)
    exact ⟨c,hc,by rw [Nat.succ_mul, add_comm]; exact near_triangle hy hd⟩

lemma unbounded_centers (σ : Seed) (R : ℕ) (M : ℤ) :
    ∃ c : Site, M < c.1 ∧ selected σ R c := by
  let B := Nat.pair 65536 (Nat.pair (2*R+2) (2*R+2))
  let d := B * (2*R+1)
  let x : Site := (M + d + 1, 0)
  obtain ⟨c,hc,hd⟩ := descend σ R B x (rank_lt σ R x).le
  have h : |M + (d:ℤ) + 1 - c.1| ≤ d := hd.1
  rw [abs_le] at h
  exact ⟨c, by omega, hc⟩

lemma centers_far (hc : selected σ R c) (hd : selected σ R p) (h : c ≠ p) :
    ¬near (2*R+1) c p := by
  intro he
  have h₁ := (hc p (box_mem.mpr he)).resolve_left (Ne.symm h)
  have h₂ := (hd c (box_mem.mpr (near_symm he))).resolve_left h
  exact h₁.not_ge h₂.le

lemma separate (hL : R+1 ≤ L) (hc : selected σ R c) (hd : selected σ R p) (h : c ≠ p)
    (hx : x ∈ cluster σ R L c R) (hy : y ∈ cluster σ R L p R) :
    x ≠ y ∧ ¬adjacent x y := by
  have hn : ¬ near 1 x y := by
    intro hxy
    apply centers_far hc hd h
    have ha := (cluster_ok hL σ c R le_rfl).2.2 x hx
    have hb := (cluster_ok hL σ p R le_rfl).2.2 y hy
    exact near_mono (near_triangle (near_triangle ha hxy) (near_symm hb)) (by omega)
  exact ⟨fun he => hn (he ▸ near_self x 1), fun he => hn (near_step he)⟩

lemma query_union (hL : R+1 ≤ L) (σ : Seed) (x : Site) :
    query σ R L x = true ↔ ∃ c, selected σ R c ∧ x ∈ cluster σ R L c R := by
  rw [query, decide_eq_true_eq]
  constructor
  · rintro ⟨c,_,hc⟩
    exact ⟨c,hc⟩
  rintro ⟨c,hc,hx⟩
  have hh := (cluster_ok hL σ c R le_rfl).2.2 x hx
  exact ⟨c,box_mem.mpr (near_symm hh),hc,hx⟩

lemma cluster_congr (h : ∀ i ≤ n, σ c i = τ c i) :
    cluster σ R L c n = cluster τ R L c n := by
  induction n with
  | zero => simp [cluster]
  | succ n ih =>
    simp only [cluster, ih (fun i hi => h i (by omega)), h (n+1) le_rfl]

lemma query_one (h : ∀ y, near (3*R+1) x y → ∀ i ≤ R, σ y i = τ y i)
    (h₀ : query σ R L x = true) : query τ R L x = true := by
  rw [query, decide_eq_true_eq] at h₀ ⊢
  obtain ⟨c,hc,hs,hm⟩ := h₀
  have hn := box_mem.mp hc
  have he := h c (near_mono hn (by omega))
  have ht (y : Site) (hy : near (2*R+1) c y) : rank σ R y = rank τ R y := by
    have hh := near_mono (near_triangle hn hy) (show R+(2*R+1) ≤ 3*R+1 by omega)
    rw [rank, rank, h y hh 0 (Nat.zero_le _)]
  rw [cluster_congr he] at hm
  refine ⟨c,hc,?_,hm⟩
  intro y hy
  rw [← ht c (near_self _ _), ← ht y (box_mem.mp hy)]
  exact hs y hy

lemma query_local (σ τ : Seed) (R L : ℕ) (x : Site)
    (h : ∀ y, near (3*R+1) x y → ∀ i ≤ R, σ y i = τ y i) :
    query σ R L x = query τ R L x :=
  Bool.eq_iff_iff.mpr ⟨query_one h, query_one (fun y hy i hi => (h y hy i hi).symm)⟩


end LocalGrowth

open LocalGrowth

theorem OMA.solution : type_of% @OMA.S_mo_80345.main := by
  intro R L hL
  refine ⟨fun c A hc ha => ⟨total_pos hL hc ha, deposit_law ha L⟩, ?_⟩
  intro σ
  exact ⟨unbounded_centers σ R, cluster_ok hL σ,
    fun _ _ hc hd h _ hx _ hy => separate hL hc hd h hx hy, query_union hL σ,
    fun τ x => query_local σ τ R L x⟩
