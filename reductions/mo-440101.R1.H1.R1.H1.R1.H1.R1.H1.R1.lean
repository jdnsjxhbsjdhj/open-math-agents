import OMAReductions.R_mo_440101_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_440101_R1_H1_R1_H1_R1_H1_R1_H1_R1

private abbrev Labels (m : ℕ) := Fin m ⊕ Empty

private def castLabel {m n : ℕ} (h : m ≤ n) : Labels m → Labels n :=
  Sum.map (Fin.castLE h) id

private def Valid (p : ℕ) (b : ℕ → ℕ) (hb : Monotone b)
    (d : ℕ → ℕ) (c : ℕ → ℕ → ℕ)
    (N : ℕ) (gr : (i : Fin (N + 1)) → Group (Labels (b i))) : Prop :=
  letI := gr
  let A := Labels (b (Fin.last N))
  (∀ (i j : Fin (N + 1)) (h : i ≤ j),
    let f := castLabel (hb h)
    f 1 = 1 ∧ ∀ x y, f (x * y) = f x * f y) ∧
  IsPGroup p A ∧ Subgroup.closure {a : A | a ^ p = 1} = ⊤ ∧
  (∃ x : A, x ^ (N + 1) ≠ 1) ∧
  ∀ (i j : Fin (N + 1)) (a : Labels (b i)), a ^ p = 1 →
    ∀ x : Labels (b j), x ^ d i ≠ 1 →
    ∀ y : A, y ^ c i j ≠ 1 →
      castLabel (hb (Fin.le_last i)) a ∈
        Subgroup.closure {castLabel (hb (Fin.le_last j)) x, y}

private theorem exact_order_power {G : Type} [Group G] {p : ℕ} (hp : p.Prime)
    (hpG : IsPGroup p G) (x : G) (r : ℕ) (hx : x ^ p ^ r ≠ 1) :
    ∃ m : ℕ, orderOf (x ^ m) = p ^ (r + 1) := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ := hpG.exists_orderOf_eq_pow x
  have hr : r < k := by
    by_contra! h
    apply hx
    exact orderOf_dvd_iff_pow_eq_one.mp (hk.symm ▸ pow_dvd_pow p h)
  have hd : p ^ (r + 1) ∣ orderOf x := hk.symm ▸ pow_dvd_pow p hr
  exact ⟨orderOf x / p ^ (r + 1),
    orderOf_pow_orderOf_div (hk.symm ▸ pow_ne_zero k hp.ne_zero) hd⟩

private theorem pull_pair {G H : Type} [Group G] [Group H] (f : G →* H)
    (hf : Function.Injective f) {a x y : G} {u v : ℕ}
    (ha : f a ∈ Subgroup.closure {(f x) ^ u, (f y) ^ v}) :
    a ∈ Subgroup.closure {x, y} := by
  let C := Subgroup.closure ({x, y} : Set G)
  have hx : x ∈ C := Subgroup.subset_closure (by simp)
  have hy : y ∈ C := Subgroup.subset_closure (by simp)
  have hle : Subgroup.closure ({(f x) ^ u, (f y) ^ v} : Set H) ≤ C.map f := by
    rw [Subgroup.closure_le]
    intro z hz
    rcases hz with hz | hz
    · exact ⟨x ^ u, C.pow_mem hx u, (map_pow f x u).trans hz.symm⟩
    · exact ⟨y ^ v, C.pow_mem hy v, (map_pow f y v).trans hz.symm⟩
  obtain ⟨w, hw, heq⟩ := hle ha
  exact hf heq ▸ hw

private theorem model_prefix {p : ℕ} {b r s : ℕ → ℕ} (hp : p.Prime) (hb : Monotone b)
    {N : ℕ} {G : Type} [Group G] {K : Fin (N + 1) → Subgroup G}
    (hmono : Monotone K) (hpG : IsPGroup p G)
    (hgen : ∀ i, Subgroup.closure {x : K i | x ^ p = 1} = ⊤)
    (hgrowth : ∀ i, ∃ x : K i, x ^ (i.val + 1) ≠ 1)
    (hpair : ∀ (i j : Fin (N + 1)), i ≤ j →
        ∀ x ∈ K j, orderOf x = p ^ (r i + 1) →
        ∀ y : G, orderOf y = p ^ (s j + 1) →
          K i ≤ Subgroup.closure {x, y})
    (e : (i : Fin (N + 1)) → Labels (b i) ≃ K i)
    (he : ∀ (i j : Fin (N + 1)) (h : i ≤ j) (x : Labels (b i)),
      (e j (castLabel (hb h) x)).val = (e i x).val)
    (n : ℕ) (hn : n ≤ N) :
    Valid p b hb (fun i => p ^ r i) (fun i j => p ^ s (max i j)) n
      (fun i => (e (Fin.castLE (Nat.succ_le_succ hn) i)).group) := by
  let lift (i : Fin (n + 1)) := Fin.castLE (Nat.succ_le_succ hn) i
  let groups (i : Fin (n + 1)) : Group (Labels (b i)) := (e (lift i)).group
  let eqv (i : Fin (n + 1)) : Labels (b i) ≃* K (lift i) :=
    ⟨e (lift i), fun x y => (e (lift i)).apply_symm_apply _⟩
  let f (i : Fin (n + 1)) : Labels (b i) →* G :=
    (K (lift i)).subtype.comp (eqv i).toMonoidHom
  have hfi (i : Fin (n + 1)) : Function.Injective (f i) :=
    Subtype.val_injective.comp (eqv i).injective
  have compat (i j : Fin (n + 1)) (h : i ≤ j) (x : Labels (b i)) :
      f j (castLabel (hb h) x) = f i x :=
    he (lift i) (lift j) (show lift i ≤ lift j from h) x
  let l := Fin.last n
  change
    (∀ (i j : Fin (n + 1)) (h : i ≤ j),
      castLabel (hb h) (1 : Labels (b i)) = 1 ∧
        ∀ x y, castLabel (hb h) (x * y) = castLabel (hb h) x * castLabel (hb h) y) ∧
    IsPGroup p (Labels (b l)) ∧
    Subgroup.closure {a : Labels (b l) | a ^ p = 1} = ⊤ ∧
    (∃ x : Labels (b l), x ^ (n + 1) ≠ 1) ∧
    _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j h
    constructor
    · apply hfi j
      rw [compat i j h, map_one, map_one]
    · intro x y
      apply hfi j
      rw [compat i j h, map_mul, map_mul, compat i j h, compat i j h]
  · rw [isPGroup_iff_pow_pow_eq_one]
    intro x
    obtain ⟨k, hk⟩ := hpG.exists_pow_pow_eq_one (f l x)
    exact ⟨k, hfi l (by simpa only [map_pow, map_one] using hk)⟩
  · let q := eqv l
    apply top_unique
    intro x _
    have hm : q x ∈ Subgroup.closure {z : K (lift l) | z ^ p = 1} := by
      rw [hgen]
      exact Subgroup.mem_top _
    have hmem := Subgroup.mem_map_of_mem q.symm.toMonoidHom hm
    rw [MonoidHom.map_closure] at hmem
    have hsub : (q.symm.toMonoidHom '' {z : K (lift l) | z ^ p = 1}) ⊆
        {z : Labels (b l) | z ^ p = 1} := by
      rintro _ ⟨z, hz, rfl⟩
      change z ^ p = 1 at hz
      change (q.symm z) ^ p = 1
      rw [← map_pow, hz, map_one]
    simpa only [MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] using
      Subgroup.closure_mono hsub hmem
  · obtain ⟨x, hx⟩ := hgrowth (lift l)
    refine ⟨(eqv l).symm x, ?_⟩
    intro h
    change x ^ (n + 1) ≠ 1 at hx
    exact hx ((eqv l).symm.injective (by simpa only [map_pow, map_one] using h))
  · intro i j a _ x hx y hy
    let m := max i j
    have him : i ≤ m := le_max_left _ _
    have hjm : j ≤ m := le_max_right _ _
    have hv : (m.val : ℕ) = max i.val j.val := by
      rcases le_total i j with h | h
      · rw [show m = j from max_eq_right h, max_eq_right (show i.val ≤ j.val from h)]
      · rw [show m = i from max_eq_left h, max_eq_left (show j.val ≤ i.val from h)]
    have hx' : (f j x) ^ p ^ r i ≠ 1 := by
      intro h
      exact hx (hfi j (by simpa only [map_pow, map_one] using h))
    have hy' : (f l y) ^ p ^ s m ≠ 1 := by
      intro h
      apply hy
      change y ^ p ^ s (max i.val j.val) = 1
      rw [← hv]
      exact hfi l (by simpa only [map_pow, map_one] using h)
    obtain ⟨u, hu⟩ := exact_order_power hp hpG (f j x) (r i) hx'
    obtain ⟨v, hv'⟩ := exact_order_power hp hpG (f l y) (s m) hy'
    have hxmem : (f j x) ^ u ∈ K (lift m) :=
      (K (lift m)).pow_mem (hmono (show lift j ≤ lift m from hjm) ((eqv j) x).property) u
    have hamem : f i a ∈ K (lift i) := ((eqv i) a).property
    apply pull_pair (f l) (hfi l) (u := u) (v := v)
    rw [compat i l (Fin.le_last i), compat j l (Fin.le_last j)]
    exact hpair (lift i) (lift m) (show lift i ≤ lift m from him) _ hxmem hu _ hv' hamem

def H1 : Prop :=
  ∃ (p : ℕ) (B r s : ℕ → ℕ), p.Prime ∧
    ∀ N : ℕ, ∃ (G : Type) (_ : Group G) (_ : Finite G)
      (K : Fin (N + 1) → Subgroup G),
      Monotone K ∧ IsPGroup p G ∧
      (∀ i, Nat.card (K i) ≤ B i) ∧
      (∀ i, Subgroup.closure {x : K i | x ^ p = 1} = ⊤) ∧
      (∀ i, ∃ x : K i, x ^ (i.val + 1) ≠ 1) ∧
      ∀ (i j : Fin (N + 1)), i ≤ j →
        ∀ x ∈ K j, orderOf x = p ^ (r i + 1) →
        ∀ y : G, orderOf y = p ^ (s j + 1) →
          K i ≤ Subgroup.closure {x, y}

def H2 : Prop :=
  ∀ (B : ℕ → ℕ) (size : (N : ℕ) → Fin (N + 1) → ℕ),
    (∀ N i, size N i ≤ B i) →
    ∃ b : ℕ → ℕ, ∀ n, ∃ N, ∃ h : n ≤ N,
      ∀ i : Fin (n + 1), size N (Fin.castLE (Nat.succ_le_succ h) i) = b i

def H3 : Prop :=
  ∀ (N : ℕ) (b : ℕ → ℕ) (hb : Monotone b) (G : Type) [Group G] [Finite G]
    (K : Fin (N + 1) → Subgroup G), Monotone K →
    (∀ i, Nat.card (K i) = b i) →
    ∃ e : (i : Fin (N + 1)) → Labels (b i) ≃ K i,
      ∀ (i j : Fin (N + 1)) (h : i ≤ j) (x : Labels (b i)),
        (e j (castLabel (hb h) x)).val = (e i x).val

theorem main : H1 → H2 → H3 → OMA.R_mo_440101_R1_H1_R1_H1_R1_H1_R1.H1 := by
  classical
  rintro ⟨p, B, r, s, hp, hmodel⟩ hprofile hlabel
  choose G groups finite K hmono hpG hbound hgen hgrowth hpair using hmodel
  let _ : ∀ N, Group (G N) := groups
  let _ : ∀ N, Finite (G N) := finite
  obtain ⟨b, hbprofile⟩ := hprofile B (fun N i => Nat.card (K N i)) hbound
  have hb : Monotone b := by
    intro i j hij
    obtain ⟨N, hN, hsize⟩ := hbprofile j
    let l (k : Fin (j + 1)) := Fin.castLE (Nat.succ_le_succ hN) k
    let a : Fin (j + 1) := ⟨i, Nat.lt_succ_of_le hij⟩
    let z := Fin.last j
    have hle := hmono N (show l a ≤ l z from hij)
    have hd := Nat.card_le_card_of_injective (Subgroup.inclusion hle)
      (Subgroup.inclusion_injective hle)
    exact (hsize a) ▸ (hsize z) ▸ hd
  let d (i : ℕ) := p ^ r i
  let c (i j : ℕ) := p ^ s (max i j)
  refine ⟨p, b, hb, d, c, Valid p b hb d c, hp, ?_, ?_, ?_, ?_⟩
  · intro i
    exact pow_pos hp.pos _
  · intro i j
    exact pow_pos hp.pos _
  · intro N
    obtain ⟨T, hT, hsize⟩ := hbprofile N
    let L (i : Fin (N + 1)) := Fin.castLE (Nat.succ_le_succ hT) i
    let K' (i : Fin (N + 1)) := K T (L i)
    have hm : Monotone K' := fun i j h => hmono T (show L i ≤ L j from h)
    obtain ⟨e, he⟩ := hlabel N b hb (G T) K' hm hsize
    have hpairs (i j : Fin (N + 1)) (h : i ≤ j) (x : G T) (hx : x ∈ K' j)
        (ho : orderOf x = p ^ (r i + 1)) (y : G T) (hy : orderOf y = p ^ (s j + 1)) :
        K' i ≤ Subgroup.closure {x, y} :=
      hpair T (L i) (L j) (show L i ≤ L j from h) x hx ho y hy
    exact ⟨fun i => (e i).group, model_prefix hp hb hm (hpG T)
      (fun i => hgen T (L i)) (fun i => hgrowth T (L i)) hpairs e he⟩
  · intro N gr h
    exact h

end OMA.R_mo_440101_R1_H1_R1_H1_R1_H1_R1_H1_R1
