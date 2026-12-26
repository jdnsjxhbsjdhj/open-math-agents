import OMAStatements.S_giansiracusa_tropical_linear_space_dual
import Mathlib

namespace BendProof

open OMA.S_giansiracusa_tropical_linear_space_dual

noncomputable section

open Finset

variable {E : Type*}

lemma factor {x : 𝕋} (hx : x ≠ 0) (y : 𝕋) : ∃ t : 𝕋, t * x = y :=
  ⟨y * x⁻¹, Tropical.untrop_injective
    (LinearOrderedAddCommGroupWithTop.neg_add_cancel_right_of_ne_top (Tropical.untrop_injective.ne hx) _)⟩

lemma cancel {x a b : 𝕋} (hx : x ≠ 0) (h : a * x ≤ b * x) : a ≤ b :=
  WithTop.le_of_add_le_add_right (Tropical.untrop_injective.ne hx) h

lemma upper {s : Finset E} (f : E → 𝕋) {i : E} (hi : i ∈ s) :
    ∑ j ∈ s, f j ≤ f i := inf_le hi

variable [Fintype E]

/-- Linear functionals on tropical submodules extend to the ambient free module. -/
lemma extend (V : Submodule 𝕋 (E → 𝕋)) (f : Module.Dual 𝕋 V) :
    ∃ a : E → 𝕋, ∀ x : V, ∑ i, a i * x.val i = f x := by
  classical
  let P (i : E) : Set 𝕋 := {t | ∀ y : V, f y ≤ t * y.val i}
  have best (i : E) : ∃ t ∈ P i, ∀ u, IsLeast (P i) u → t = u :=
    if h : ∃ u, IsLeast (P i) u then ⟨_, h.choose_spec.1, fun _ => h.choose_spec.unique⟩
    else ⟨0, fun y => by simp, fun u hu => (h ⟨u, hu⟩).elim⟩
  choose a ha hb using best
  refine ⟨a, fun x => le_antisymm ?_ (Finset.le_inf fun i _ => ha i x)⟩
  by_cases hx : f x = 0
  · simp [hx]
  obtain ⟨i, hw⟩ : ∃ i, ∀ y : V, y.val i ≤ x.val i → f y ≤ f x := by
    by_contra! h
    choose y hy hf using h
    have he : (∑ i, y i) + x = ∑ i, y i := by
      ext j
      simpa using Tropical.add_eq_left ((upper (fun i => (y i).val j) (mem_univ j)).trans (hy j))
    have hl := congrArg f he
    rw [map_add, map_sum] at hl
    obtain ⟨i, -, hi⟩ := (Finset.inf_le_iff (Ne.lt_top hx)).1 (Tropical.add_eq_left_iff.1 hl)
    exact (hf i).not_ge hi
  have hi : x.val i ≠ 0 := fun e => hx (le_top.antisymm ((map_zero f).symm.trans_le (hw 0 e.symm.le)))
  obtain ⟨t, ht⟩ := factor hi (f x)
  refine (upper (fun j => a j * x.val j) (mem_univ i)).trans ?_
  rw [hb i t ⟨fun y => ?_, fun u hu => cancel hi (ht.le.trans (hu x))⟩, ht]
  by_cases ey : y.val i = 0
  · simp [ey]
  obtain ⟨r, hr⟩ := factor ey (x.val i)
  apply cancel (left_ne_zero_of_mul (hr.trans_ne hi))
  simpa [mul_comm, mul_assoc, mul_left_comm, ← ht, ← hr] using hw (r • y) hr.le

variable [DecidableEq E] (M : ValuatedMatroid E)

def testVec (H : Finset E) (i : E) : 𝕋 :=
  if i ∈ H then 0 else M.p (insert i H)

/-- Valuated basis exchange gives the circuit bend equations for each test vector. -/
lemma test_mem (H : Finset E) : testVec M H ∈ tropicalLinearSpace M := by
  simp only [tropicalLinearSpace, Submodule.mem_iInf]
  intro S _ i hi
  let c := circuitVector M S
  let d := testVec M H
  let o := omitTerm c i
  change ∑ j, c j * d j = ∑ j, o j * d j
  refine le_antisymm (sum_le_sum fun j _ => ?_) (Finset.le_inf fun j _ => ?_)
  · by_cases hj : j = i <;> simp [hj, o, omitTerm]
  by_cases hj : j = i
  · subst j
    by_cases hz : c i * d i = 0
    · simp [hz]
    have hih : i ∉ H := fun he => hz (by simp [d, testVec, he])
    simp only [c, d, circuitVector, testVec, if_pos hi, if_neg hih] at hz ⊢
    obtain ⟨hb, ha⟩ := mul_ne_zero_iff.1 hz
    obtain ⟨k, hk, h⟩ := M.exchange _ _ ha hb i (by simp)
    simp only [mem_sdiff, mem_erase, mem_insert, not_or] at hk
    rw [erase_insert hih, erase_right_comm, insert_erase (mem_erase.2 ⟨Ne.symm hk.1.1, hi⟩)] at h
    exact (upper (fun k => o k * d k) (mem_univ k)).trans
      (by simpa [o, omitTerm, c, d, circuitVector, testVec, hk, mul_comm] using h)
  exact (upper (fun k => o k * d k) (mem_univ j)).trans (by simp [o, omitTerm, hj])

/-- Among bases containing `j`, first minimize the number of infinite
coefficients, then minimize the weighted basis valuation. -/
lemma optimal (a : E → 𝕋) (j : E) (hj : ∃ B, j ∈ B ∧ M.p B ≠ 0) :
    ∃ B, j ∈ B ∧ M.p B ≠ 0 ∧
      ∀ k ∉ B, a k ≠ 0 → ∀ i ∈ B, i ≠ j →
        a i * M.p B ≤ a k * M.p (insert k (B.erase i)) := by
  classical
  let z (i : E) : ℕ := if a i = 0 then 1 else 0
  let w (i : E) : 𝕋 := if a i = 0 then 1 else a i
  let n (B : Finset E) := ∑ i ∈ B, z i
  let F := univ.filter (fun B : Finset E => j ∈ B ∧ M.p B ≠ 0)
  obtain ⟨A, hA, hn⟩ := exists_min_image F n (hj.imp fun B hB => by simp [F, hB])
  obtain ⟨B, hB, hc⟩ := exists_min_image (F.filter fun B => n B = n A)
    (fun B => (∏ i ∈ B, w i) * M.p B) ⟨A, mem_filter.2 ⟨hA, rfl⟩⟩
  simp only [F, mem_filter, mem_univ, true_and] at hB hc hn
  obtain ⟨⟨hjb, hb⟩, hN⟩ := hB
  refine ⟨B, hjb, hb, fun k hk hak i hi hij => ?_⟩
  by_cases hd : M.p (insert k (B.erase i)) = 0
  · simp [hd]
  have hke : k ∉ B.erase i := fun e => hk (mem_of_mem_erase e)
  have hD : j ∈ insert k (B.erase i) := mem_insert_of_mem (mem_erase.2 ⟨Ne.symm hij, hjb⟩)
  have hnb : n B = z i + ∑ l ∈ B.erase i, z l := (add_sum_erase _ _ hi).symm
  have hnd : n (insert k (B.erase i)) = ∑ l ∈ B.erase i, z l :=
    (sum_insert hke).trans (by simp [z, hak])
  have hzi : z i = 0 := by have := hn _ ⟨hD, hd⟩; omega
  have hai : a i ≠ 0 := fun he => by simp [z, he] at hzi
  have hh := hc _ ⟨⟨hD, hd⟩, by omega⟩
  rw [prod_insert hke, ← mul_prod_erase _ _ hi] at hh
  simp only [w, if_neg hai, if_neg hak] at hh
  rw [mul_right_comm, mul_right_comm (a k)] at hh
  exact cancel (prod_ne_zero_iff.2 fun l _ => by by_cases h : a l = 0 <;> simp [h]) hh

def proj : (E → 𝕋) →ₗ[𝕋] bendQuotient M where
  toFun := classOf M
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype E] in
lemma absorb_bend (a : E → 𝕋) (j : E) (b : 𝕋) (S : Finset E)
    (hs : S.card = M.rank + 1) (hj : j ∈ S) (hc : circuitVector M S j ≠ 0)
    (h : ∀ i, i ≠ j → a i * circuitVector M S j ≤ b * circuitVector M S i) :
    proj M (a + Pi.single j b) = proj M a := by
  obtain ⟨t, ht⟩ := factor hc b
  have ha (i : E) (hi : i ≠ j) : a i + t * circuitVector M S i = a i :=
    Tropical.add_eq_left (cancel hc (by rw [mul_right_comm t, ht]; exact h i hi))
  have h1 : a + t • circuitVector M S = a + Pi.single j b ∧
      a + t • omitTerm (circuitVector M S) j = a := by
    constructor <;> ext i <;> by_cases hi : i = j <;> simp [hi, ha, ht, omitTerm]
  apply Quotient.sound
  intro C hC
  have := C.add' (C.iseqv.refl a) (C.smul t (hC S hs j hj))
  rwa [h1.1, h1.2] at this

lemma cross {u v w x y z : 𝕋} (hz : z ≠ 0) (h : u * z ≤ v * w)
    (h' : v * x ≤ y * z) : u * x ≤ y * w := by
  apply cancel hz
  calc
    u * x * z = x * (u * z) := by ac_rfl
    _ ≤ x * (v * w) := mul_le_mul_right h _
    _ = w * (v * x) := by ac_rfl
    _ ≤ w * (y * z) := mul_le_mul_right h' _
    _ = y * w * z := by ac_rfl

/-- A term dominated by a form on the tropical linear space can be
absorbed using a circuit bend. -/
lemma absorb (a : E → 𝕋) (j : E) (b : 𝕋)
    (h : ∀ x : tropicalLinearSpace M, ∑ i, a i * x.val i ≤ b * x.val j) :
    proj M (a + Pi.single j b) = proj M a := by
  by_cases hb : b = 0
  · simp [hb]
  by_cases hj : ∃ B, j ∈ B ∧ M.p B ≠ 0
  · obtain ⟨B, hjb, hB, ho⟩ := optimal M a j hj
    let d := testVec M (B.erase j)
    have hd : d j = M.p B := by simp [d, testVec, insert_erase hjb]
    have hl : ∑ i, a i * d i ≤ b * M.p B := hd ▸ h ⟨d, test_mem M _⟩
    obtain ⟨k, -, hk⟩ := (Finset.inf_le_iff (mul_ne_zero hb hB).lt_top).1 hl
    obtain ⟨hak, hdk⟩ := mul_ne_zero_iff.1 (ne_top_of_le_ne_top (mul_ne_zero hb hB) hk)
    by_cases hkj : k = j
    · subst k
      rw [hd] at hk
      congr 1
      ext i
      by_cases hi : i = j <;> simp [hi, cancel hB hk]
    have hkb : k ∉ B := fun he => hdk (if_pos (mem_erase.2 ⟨hkj, he⟩))
    let S := insert k B
    have hs : S.card = M.rank + 1 := by
      unfold S
      rw [card_insert_of_notMem hkb, M.basisCard B hB]
    have hc : circuitVector M S j = d k := by
      simp [S, circuitVector, d, testVec, hjb, hkb, erase_insert_of_ne hkj]
    refine absorb_bend M a j b S hs (mem_insert_of_mem hjb) (hc.symm ▸ hdk) fun i hij => ?_
    rw [hc]
    apply cross hB _ hk
    by_cases hik : i = k
    · subst i; simp [circuitVector, S, hkb]
    by_cases hi : i ∈ B
    · simpa [S, circuitVector, hi, erase_insert_of_ne (Ne.symm hik)] using
        ho k hkb hak i hi hij
    simp [S, circuitVector, hik, hi]
  push Not at hj
  obtain ⟨B, hB⟩ := M.hasBasis
  have hn : j ∉ B := fun he => hB (hj B he)
  refine absorb_bend M a j b (insert j B) (by rw [card_insert_of_notMem hn, M.basisCard B hB])
    (mem_insert_self ..) (by simpa [circuitVector, hn] using hB) fun i hi => ?_
  simp [circuitVector, hj _ (mem_erase.2 ⟨Ne.symm hi, mem_insert_self ..⟩)]

def evalL : (E → 𝕋) →ₗ[𝕋] Module.Dual 𝕋 (tropicalLinearSpace M) :=
  (tropicalLinearSpace M).dualRestrict ∘ₗ dotProductEquiv 𝕋 E

lemma absorb_all (a b : E → 𝕋) (h : evalL M a = evalL M b) :
    proj M (a + b) = proj M a := by
  have aux (s : Finset E) : proj M (a + ∑ j ∈ s, Pi.single j (b j)) = proj M a := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [sum_insert hj, ← add_assoc, map_add, absorb M a j (b j) fun x =>
        (LinearMap.congr_fun h x).le.trans (upper (fun i => b i * x.val i) (mem_univ j)),
        ← map_add, ih]
  simpa only [univ_sum_single] using aux univ

lemma wellDefined (a b : E → 𝕋) (h : (bendCongruence M).r a b) : evalL M a = evalL M b :=
  h (.ker (evalL M).toDistribMulActionHom) fun S hs i hi => LinearMap.ext fun ⟨x, hx⟩ => by
    simp only [tropicalLinearSpace, Submodule.mem_iInf] at hx
    exact hx S hs i hi

def evaluate : bendQuotient M →ₗ[𝕋] Module.Dual 𝕋 (tropicalLinearSpace M) where
  toFun := Quotient.lift (evalL M) (wellDefined M)
  map_add' := by rintro ⟨a⟩ ⟨b⟩; exact map_add (evalL M) a b
  map_smul' := by rintro r ⟨a⟩; exact map_smul (evalL M) r a

lemma bijective : Function.Bijective (evaluate M) := by
  constructor
  · rintro ⟨a⟩ ⟨b⟩ hab
    change proj M a = proj M b
    rw [← absorb_all M a b hab, add_comm, absorb_all M b a hab.symm]
  · intro f
    obtain ⟨a, ha⟩ := extend _ f
    exact ⟨classOf M a, LinearMap.ext ha⟩

end

end BendProof

theorem OMA.solution : type_of% @OMA.S_giansiracusa_tropical_linear_space_dual.main := by
  intro E _ _ M
  exact ⟨.ofBijective _ (BendProof.bijective M), fun _ _ => rfl⟩
