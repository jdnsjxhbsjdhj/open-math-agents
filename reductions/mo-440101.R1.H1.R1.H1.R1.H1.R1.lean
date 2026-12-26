import OMAReductions.R_mo_440101_R1_H1_R1_H1_R1
import Mathlib

/-! Finite multiplication tables suffice when two elements above prescribed bounds generate each marked element. -/

-- Credit: @bigdegenenergy

namespace OMA.R_mo_440101_R1_H1_R1_H1_R1_H1_R1

-- At each finite horizon, require compatible tables of prescribed sizes.
-- The empty summand lets the tables specify their own group operations.
-- A pair exceeding both bounds must generate each marked element.
def H1 : Prop :=
  ∃ (p : ℕ) (b : ℕ → ℕ) (hb : Monotone b)
    (d : ℕ → ℕ) (c : ℕ → ℕ → ℕ)
    (P : (N : ℕ) → ((i : Fin (N + 1)) → Group (Fin (b i) ⊕ Empty)) → Prop),
    p.Prime ∧ (∀ i, 0 < d i) ∧ (∀ i j, 0 < c i j) ∧
    (∀ N, ∃ gr : (i : Fin (N + 1)) → Group (Fin (b i) ⊕ Empty),
      ∀ (n : ℕ) (hn : n ≤ N), P n (fun i => gr (Fin.castLE (Nat.succ_le_succ hn) i))) ∧
    ∀ N gr, P N gr →
      letI := gr
      let A := Fin (b (Fin.last N)) ⊕ Empty
      (∀ (i j : Fin (N + 1)) (h : i ≤ j),
        let f : (Fin (b i) ⊕ Empty) → (Fin (b j) ⊕ Empty) :=
          Sum.map (Fin.castLE (hb h)) id
        f 1 = 1 ∧ ∀ x y, f (x * y) = f x * f y) ∧
      IsPGroup p A ∧ Subgroup.closure {a : A | a ^ p = 1} = ⊤ ∧
      (∃ x : A, x ^ (N + 1) ≠ 1) ∧
      ∀ (i j : Fin (N + 1)) (a : Fin (b i) ⊕ Empty), a ^ p = 1 →
        ∀ x : Fin (b j) ⊕ Empty, x ^ d i ≠ 1 →
        ∀ y : A, y ^ c i j ≠ 1 →
          Sum.map (Fin.castLE (hb (Nat.le_of_lt_succ i.isLt))) id a ∈
            Subgroup.closure {Sum.map (Fin.castLE (hb (Nat.le_of_lt_succ j.isLt))) id x, y}

-- Compatible finite prefixes in a product of finite sets give an infinite path.
def H2 : Prop :=
  ∀ (F : ℕ → Type) [∀ n, Finite (F n)]
    (P : (n : ℕ) → (∀ i : Fin (n + 1), F i) → Prop),
    (∀ N, ∃ x : (i : Fin (N + 1)) → F i,
      ∀ (n : ℕ) (hn : n ≤ N), P n (fun i => x (Fin.castLE (Nat.succ_le_succ hn) i))) →
    ∃ x : ∀ i, F i, ∀ n, P n (fun i => x i)

private theorem finite_group_structures (m : ℕ) : Finite (Group (Fin m ⊕ Empty)) :=
  Finite.of_injective (fun g : Group (Fin m ⊕ Empty) => g.mul) (fun _ _ h => Group.ext h)

private theorem locally_finite_of_cover {F : ℕ → Type} [∀ n, Group (F n)]
    [∀ n, Finite (F n)]
    {G : Type} [Group G] (f : ∀ n, F n →* G)
    (hmono : Monotone fun n => (f n).range) (hcover : ∀ g, ∃ n x, f n x = g)
    (H : Subgroup G) (hH : H.FG) : Finite H := by
  classical
  obtain ⟨s, rfl⟩ := hH
  have coverFinset (s : Finset G) : ∃ n, ∀ x ∈ s, x ∈ (f n).range := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert a s _ ih =>
      obtain ⟨m, y, hy⟩ := hcover a
      obtain ⟨n, hn⟩ := ih
      refine ⟨max m n, ?_⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hmono (le_max_left m n) ⟨y, hy⟩
      · exact hmono (le_max_right m n) (hn x hx)
  obtain ⟨n, hn⟩ := coverFinset s
  have hle := (Subgroup.closure_le (K := (f n).range)).mpr hn
  have : Finite (f n).range :=
    Finite.of_surjective (f n).rangeRestrict (MonoidHom.rangeRestrict_surjective _)
  exact Finite.of_injective (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle)

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → OMA.R_mo_440101_R1_H1_R1_H1_R1.H1 := by
  rintro ⟨p, b, hb, d, c, P, hp, hd, hc, hmodels, hvalid⟩ hcompact
  let F (i : ℕ) := Fin (b i) ⊕ Empty
  let : ∀ i, Finite (Group (F i)) := fun i => finite_group_structures (b i)
  obtain ⟨gr, hP⟩ := hcompact (fun i => Group (F i)) P hmodels
  have hgr := fun n => hvalid n _ (hP n)
  let _ : ∀ i, Group (F i) := gr
  let e (i j : ℕ) (h : i ≤ j) : F i →* F j := by
    let a : Fin (j + 1) := ⟨i, Nat.lt_succ_of_le h⟩
    let z : Fin (j + 1) := Fin.last j
    have he := (hgr j).1 a z (show a ≤ z from h)
    exact ⟨⟨Sum.map (Fin.castLE (hb h)) id, he.1⟩, he.2⟩
  let : DirectedSystem F (fun i j h => e i j h) :=
    ⟨fun _ x => by cases x <;> rfl, fun _ _ _ _ _ x => by cases x <;> rfl⟩
  let G := DirectLimit F e
  let f (i : ℕ) : F i →* G :=
    { toFun := fun x => ⟦⟨i, x⟩⟧
      map_one' := (DirectLimit.one_def i).symm
      map_mul' := fun x y => (DirectLimit.mul_def i x y).symm }
  have hcompat (i j : ℕ) (h : i ≤ j) (x : F i) : f j (e i j h x) = f i x :=
    DirectLimit.mk_apply i j x h
  have hcover (g : G) : ∃ n x, f n x = g := by
    obtain ⟨n, x, hx⟩ := DirectLimit.exists_eq_mk e g
    exact ⟨n, x, hx.symm⟩
  have hinjStage (i j : ℕ) (h : i ≤ j) : Function.Injective (e i j h) :=
    Sum.map_injective.mpr ⟨Fin.castLE_injective (hb h), fun _ _ h => h⟩
  have hinj (i : ℕ) : Function.Injective (f i) :=
    DirectLimit.mk_injective e hinjStage i
  have hmono : Monotone fun n => (f n).range := by
    intro i j hij g hg
    obtain ⟨x, rfl⟩ := hg
    exact ⟨e i j hij x, hcompat i j hij x⟩
  have hpG : IsPGroup p G := by
    rw [isPGroup_iff_pow_pow_eq_one]
    intro g
    obtain ⟨n, x, rfl⟩ := hcover g
    obtain ⟨k, hk⟩ := (isPGroup_iff_pow_pow_eq_one.mp (hgr n).2.1) x
    exact ⟨k, by rw [← map_pow, hk, map_one]⟩
  have hgen : Subgroup.closure {a : G | a ^ p = 1} = ⊤ := by
    apply top_unique
    intro g _
    obtain ⟨n, x, rfl⟩ := hcover g
    have hgenStage : Subgroup.closure {a : F n | a ^ p = 1} = ⊤ := (hgr n).2.2.1
    have hx : x ∈ Subgroup.closure {a : F n | a ^ p = 1} := by
      rw [hgenStage]
      trivial
    have hh := Subgroup.mem_map_of_mem (f n) hx
    rw [MonoidHom.map_closure] at hh
    refine Subgroup.closure_mono ?_ hh
    rintro _ ⟨a, ha, rfl⟩
    change a ^ p = 1 at ha
    simp [← map_pow, ha]
  have hexp : Monoid.exponent G = 0 := by
    rw [Monoid.exponent_eq_zero_iff_forall]
    intro k hk
    have hw : ∃ x : F (k - 1), x ^ (k - 1 + 1) ≠ 1 := (hgr (k - 1)).2.2.2.1
    obtain ⟨x, hx⟩ := hw
    have heq : k - 1 + 1 = k := by omega
    refine ⟨f (k - 1) x, ?_⟩
    intro he
    apply hx
    rw [heq]
    apply hinj (k - 1)
    simpa only [map_pow, map_one] using he
  have havoid (a : G) (ha : a ^ p = 1) (M : Subgroup G) (ham : a ∉ M) :
      Monoid.exponent M ≠ 0 := by
    intro hm
    obtain ⟨i, ai, rfl⟩ := hcover a
    have hai : ai ^ p = 1 := hinj i (by simpa only [map_pow, map_one] using ha)
    obtain ⟨x, hx⟩ := Monoid.exponent_eq_zero_iff_forall.mp hm (d i) (hd i)
    obtain ⟨j, xj, hxj⟩ := hcover x.val
    have hxj' : xj ^ d i ≠ 1 := by
      intro h
      apply hx
      apply Subtype.ext
      change x.val ^ d i = 1
      rw [← hxj, ← map_pow, h, map_one]
    obtain ⟨y, hy⟩ := Monoid.exponent_eq_zero_iff_forall.mp hm (c i j) (hc i j)
    obtain ⟨l, yl, hyl⟩ := hcover y.val
    let n := max (max i j) l
    have hi : i ≤ n := (le_max_left i j).trans (le_max_left _ _)
    have hj : j ≤ n := (le_max_right i j).trans (le_max_left _ _)
    have hl : l ≤ n := le_max_right _ _
    let yn := e l n hl yl
    have hyn : yn ^ c i j ≠ 1 := by
      intro h
      apply hy
      apply Subtype.ext
      change y.val ^ c i j = 1
      rw [← hyl, ← hcompat l n hl yl, ← map_pow, h, map_one]
    have hf := (hgr n).2.2.2.2 ⟨i, Nat.lt_succ_of_le hi⟩
      ⟨j, Nat.lt_succ_of_le hj⟩ ai hai xj hxj' yn hyn
    have hmem : f n (e i n hi ai) ∈
        (Subgroup.closure {e j n hj xj, yn}).map (f n) :=
      Subgroup.mem_map_of_mem (f n) hf
    rw [hcompat i n hi ai, MonoidHom.map_closure] at hmem
    apply ham
    refine ((Subgroup.closure_le (K := M)).mpr ?_) hmem
    rintro _ ⟨z, hz, rfl⟩
    rcases hz with hz | hz
    · change z = e j n hj xj at hz
      rw [hz, hcompat j n hj xj, hxj]
      exact x.property
    · change z = yn at hz
      rw [hz, hcompat l n hl yl, hyl]
      exact y.property
  let K : Subgroup G := ⊤
  let eTop : G ≃* K := Subgroup.topEquiv.symm
  have hK : Monoid.exponent K = 0 := by
    apply Nat.zero_dvd.mp
    rw [← hexp]
    exact Monoid.exponent_dvd_of_monoidHom
      eTop.toMonoidHom (show Function.Injective eTop.toMonoidHom from eTop.injective)
  let S : Set K := {a | a ^ p = 1}
  refine ⟨p, G, inferInstance, K, S, hp, hpG, locally_finite_of_cover f hmono hcover,
    fun _ ha => ha, ?_, hK, ?_⟩
  · apply top_unique
    intro z _
    have hz : z.val ∈ Subgroup.closure {a : G | a ^ p = 1} := by
      rw [hgen]
      trivial
    have hz' := Subgroup.mem_map_of_mem eTop.toMonoidHom hz
    rw [MonoidHom.map_closure] at hz'
    have hsubset : eTop '' {a : G | a ^ p = 1} ⊆ S := by
      rintro _ ⟨a, ha, rfl⟩
      change eTop a ^ p = 1
      change a ^ p = 1 at ha
      rw [← map_pow, ha, map_one]
    exact Subgroup.closure_mono hsubset hz'
  · intro z hz M hM
    exact havoid z.val (congrArg Subtype.val hz) M hM.1

end OMA.R_mo_440101_R1_H1_R1_H1_R1_H1_R1
