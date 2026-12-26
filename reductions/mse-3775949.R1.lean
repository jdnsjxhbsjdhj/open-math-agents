import OMAStatements.S_mse_3775949
import Mathlib

-- Credit: @bigdegenenergy
namespace OMA.R_mse_3775949_R1

open Equiv Equiv.Perm Finset
open OMA.S_mse_3775949 (System3 Triangles Joined Word turn)

/-- A connected subsystem can be grown from a triangle by adjoining a meeting triangle. -/
def H1 : Prop :=
  ∀ {n : ℕ} {T : System3 n} {U : Finset (Fin n)}, Triangles T → Joined T U →
    3 < U.card → ∃ V : Finset (Fin n), V ⊂ U ∧ Joined T V ∧ 3 ≤ V.card ∧
      ∃ a b c, T a b c ∧ U = V ∪ {a, b, c} ∧ (a ∈ V ∨ b ∈ V ∨ c ∈ V)

/-- Local cost of moving the new vertices into place. -/
def H2 : Prop :=
  ∀ {n : ℕ} {T : System3 n} {U V : Finset (Fin n)}, Triangles T → Joined T V →
    3 ≤ V.card → V ⊂ U →
    (∃ a b c, T a b c ∧ U = V ∪ {a, b, c} ∧ (a ∈ V ∨ b ∈ V ∨ c ∈ V)) →
    ∀ p : Perm (Fin n), (∀ x ∉ U, p x = x) →
      ∃ q : Perm (Fin n), ∃ k, Word T q k ∧
        3*k + (V.card^2 + 4*V.card) ≤ U.card^2 + 4*U.card ∧
        ∀ x ∉ V, (q * p) x = x

/-- An even permutation far from the identity in inversion count. -/
def H3 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ p : Perm (Fin n), sign p = 1 ∧
    n*(n-1) ≤ 2*((univ : Finset (Fin n × Fin n)).filter
      (fun z => z.1 < z.2 ∧ p z.2 < p z.1)).card + 2

/-- The inversion count of a word in the consecutive triples is at most twice its budget. -/
def H4 : Prop :=
  ∀ {n : ℕ} {p : Perm (Fin n)} {k : ℕ},
    Word (fun a b c : Fin n => a ≠ b ∧ b ≠ c ∧ c ≠ a ∧ ∃ i : ℕ,
      ({a.val, b.val, c.val} : Finset ℕ) = {i, i+1, i+2}) p k →
    ((univ : Finset (Fin n × Fin n)).filter
      (fun z => z.1 < z.2 ∧ p z.2 < p z.1)).card ≤ 2*k

theorem word_sign {n} {T : System3 n} (ht : Triangles T) {p k}
    (h : Word T p k) : sign p = 1 := by
  induction h with
  | one => simp
  | step habc =>
      obtain ⟨hab, hbc, _, _, _⟩ := ht _ _ _ habc
      simp [turn, sign_swap hab, sign_swap hbc]
  | mul _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | more _ _ ih => exact ih

private theorem word_inv {n} {T : System3 n} (ht : Triangles T) {p k}
    (h : Word T p k) : Word T p⁻¹ k := by
  induction h with
  | one => simpa using (Word.one : Word T 1 0)
  | @step a b c habc =>
      have hr := (ht a b c habc).2.2.2.2
      simpa [turn, mul_inv_rev, Equiv.swap_comm] using Word.step hr
  | mul _ _ ih₁ ih₂ => simpa [mul_inv_rev, Nat.add_comm] using Word.mul ih₂ ih₁
  | more _ hij ih => exact Word.more ih hij

private theorem triangle_at {n} {T : System3 n} {U : Finset (Fin n)}
    (hj : Joined T U) {a b : Fin n} (ha : a ∈ U) (hb : b ∈ U) (hne : a ≠ b) :
    ∃ y z, T a y z ∧ y ∈ U ∧ z ∈ U := by
  by_contra! h
  have hba := hj (· = a) (by
    intro x y z ht hx hy hz hxa
    subst x
    exact (h y z ht hy hz).elim) a b ha hb rfl
  exact hne hba.symm

private theorem maps_mem {n} {U : Finset (Fin n)} {p : Perm (Fin n)}
    (hf : ∀ x ∉ U, p x = x) {x : Fin n} (hx : x ∈ U) : p x ∈ U := by
  by_contra hm
  have he : p x = x := p.injective (hf (p x) hm)
  exact hm (he.symm ▸ hx)

private theorem fix_pair {n} {b c : Fin n} (hbc : b ≠ c) {p : Perm (Fin n)}
    (hp : sign p = 1) (hf : ∀ x, x ≠ b → x ≠ c → p x = x) : p = 1 := by
  have hmaps : ∀ x ∈ ({b,c} : Finset (Fin n)), p x = b ∨ p x = c := by
    intro x hx
    have hm := maps_mem (p := p) (U := {b,c})
      (by intro z hz; simp only [mem_insert, mem_singleton, not_or] at hz; exact hf z hz.1 hz.2) hx
    simpa using hm
  have hb := hmaps b (by simp)
  have hc := hmaps c (by simp)
  rcases hb with hb | hb <;> rcases hc with hc | hc
  · exact (hbc (p.injective (hb.trans hc.symm))).elim
  · apply Equiv.ext
    intro x
    change p x = x
    by_cases hxb : x = b
    · simpa [hxb] using hb
    by_cases hxc : x = c
    · simpa [hxc] using hc
    exact hf x hxb hxc
  · have he : p = swap b c := by
      apply Equiv.ext
      intro x
      by_cases hxb : x = b
      · simpa [hxb] using hb
      by_cases hxc : x = c
      · simpa [hxc] using hc
      rw [hf x hxb hxc, swap_apply_of_ne_of_ne hxb hxc]
    rw [he, sign_swap hbc] at hp
    exact (by decide : (-1 : ℤˣ) ≠ 1) hp |>.elim
  · exact (hbc (p.injective (hb.trans hc.symm))).elim

private theorem base_word {n} {T : System3 n} {U : Finset (Fin n)}
    (ht : Triangles T) (hj : Joined T U) (hu : U.card = 3)
    {p : Perm (Fin n)} (hp : sign p = 1) (hf : ∀ x ∉ U, p x = x) : Word T p 1 := by
  obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < U.card)
  have hcard : ({a} : Finset (Fin n)).card < U.card := by simp [hu]
  obtain ⟨d, hd, hda⟩ := exists_mem_notMem_of_card_lt_card hcard
  have had : a ≠ d := by simpa [ne_comm] using hda
  obtain ⟨b, c, habc, hb, hc⟩ := triangle_at hj ha hd had
  obtain ⟨hab, hbc, hca, _, hcba⟩ := ht _ _ _ habc
  have hU : ({a,b,c} : Finset (Fin n)) = U := by
    apply eq_of_subset_of_card_le
    · intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · rw [hu, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · simp [hbc]
      · simp [hab, hca.symm]
  have hpa := maps_mem hf ha
  rw [← hU] at hpa
  simp only [mem_insert, mem_singleton] at hpa
  have hq : ∃ q : Perm (Fin n), Word T q 1 ∧ q a = p a ∧ (∀ x ∉ U, q x = x) := by
    rcases hpa with h | h | h
    · exact ⟨1, Word.more Word.one (by decide), h.symm, fun _ _ => rfl⟩
    · refine ⟨turn a b c, Word.step habc, ?_, ?_⟩
      · rw [h]
        simp [turn, mul_apply, swap_apply_of_ne_of_ne hab hca.symm]
      · intro x hx
        rw [← hU] at hx
        simp only [mem_insert, mem_singleton, not_or] at hx
        simp [turn, mul_apply, swap_apply_of_ne_of_ne hx.2.1 hx.2.2,
          swap_apply_of_ne_of_ne hx.1 hx.2.1]
    · refine ⟨turn c b a, Word.step hcba, ?_, ?_⟩
      · rw [h]
        simp [turn, mul_apply]
      · intro x hx
        rw [← hU] at hx
        simp only [mem_insert, mem_singleton, not_or] at hx
        simp [turn, mul_apply, swap_apply_of_ne_of_ne hx.2.1 hx.1,
          swap_apply_of_ne_of_ne hx.2.2 hx.2.1]
  obtain ⟨q, hqw, hqa, hqf⟩ := hq
  have he : q⁻¹ * p = 1 := by
    apply fix_pair hbc
    · simp [word_sign ht hqw, hp]
    · intro x hxb hxc
      by_cases hxa : x = a
      · subst x
        rw [mul_apply, ← hqa]
        simp
      · have hx : x ∉ U := by rw [← hU]; simp [hxa, hxb, hxc]
        rw [mul_apply, hf x hx]
        calc
          q⁻¹ x = q⁻¹ (q x) := congrArg (fun z => q⁻¹ z) (hqf x hx).symm
          _ = x := q.symm_apply_apply x
  have hpq : p = q := by calc
    p = q * (q⁻¹ * p) := by simp
    _ = q := by rw [he, mul_one]
  simpa [hpq] using hqw

private theorem upper_word (hg : H1) (hs : H2) {n} {T : System3 n}
    (ht : Triangles T) (U : Finset (Fin n)) (hj : Joined T U) (hu : 3 ≤ U.card)
    (p : Perm (Fin n)) (hp : sign p = 1) (hf : ∀ x ∉ U, p x = x) :
    ∃ k, Word T p k ∧ 3*k ≤ U.card^2 + 4*U.card := by
  induction e : U.card using Nat.strong_induction_on generalizing U p with
  | h m ih =>
    by_cases hm : U.card = 3
    · exact ⟨1, base_word ht hj hm hp hf, by rw [← e, hm]; decide⟩
    · obtain ⟨V, hvu, hvj, hvc, he⟩ := hg ht hj (by omega)
      obtain ⟨q, k, hq, hk, hfix⟩ := hs ht hvj hvc hvu he p hf
      have hlt : V.card < m := e ▸ card_lt_card hvu
      obtain ⟨l, hl, hlb⟩ := ih V.card hlt V hvj hvc (q * p)
        (by simp [word_sign ht hq, hp]) hfix rfl
      have hw := Word.mul (word_inv ht hq) hl
      refine ⟨k + l, ?_, by rw [← e]; omega⟩
      simpa using hw

private theorem path_triangles {n : ℕ} : Triangles (fun a b c : Fin n =>
    a ≠ b ∧ b ≠ c ∧ c ≠ a ∧ ∃ i : ℕ,
      ({a.val, b.val, c.val} : Finset ℕ) = {i, i+1, i+2}) := by
  intro a b c h
  rcases h with ⟨hab, hbc, hca, i, hi⟩
  refine ⟨hab, hbc, hca, ⟨hbc, hca, hab, i, ?_⟩, ⟨hbc.symm, hab.symm, hca.symm, i, ?_⟩⟩
  · rw [← hi]; ext x; simp only [mem_insert, mem_singleton]; tauto
  · rw [← hi]; ext x; simp only [mem_insert, mem_singleton]; tauto

private theorem path_joined {n : ℕ} (hn : 3 ≤ n) : Joined (fun a b c : Fin n =>
    a ≠ b ∧ b ≠ c ∧ c ≠ a ∧ ∃ i : ℕ,
      ({a.val, b.val, c.val} : Finset ℕ) = {i, i+1, i+2}) univ := by
  intro P hP x y hx hy hPx
  have hAdj (j : ℕ) (hj : j+1 < n) : P ⟨j, by omega⟩ ↔ P ⟨j+1, hj⟩ := by
    let a : Fin n := ⟨j, by omega⟩
    let b : Fin n := ⟨j+1, hj⟩
    let k := if j+2 < n then j+2 else j-1
    have hk : k < n := by dsimp [k]; split <;> omega
    let c : Fin n := ⟨k, hk⟩
    have hd₁ : a ≠ b := by intro he; have := congrArg Fin.val he; dsimp [a,b] at this; omega
    have hd₂ : b ≠ c := by
      intro he; have := congrArg Fin.val he; dsimp [b,c,k] at this; split at this <;> omega
    have hd₃ : c ≠ a := by
      intro he; have := congrArg Fin.val he; dsimp [c,a,k] at this; split at this <;> omega
    have hs : ∃ i : ℕ, ({a.val,b.val,c.val} : Finset ℕ) = {i,i+1,i+2} := by
      dsimp [a,b,c,k]
      split
      · exact ⟨j, rfl⟩
      · refine ⟨j-1, ?_⟩
        have e₁ : j-1+1 = j := by omega
        have e₂ : j-1+2 = j+1 := by omega
        rw [e₁,e₂]; ext t; simp only [mem_insert, mem_singleton]; tauto
    obtain ⟨i, hi⟩ := hs
    have hi' : ({b.val,a.val,c.val} : Finset ℕ) = {i,i+1,i+2} := by
      rw [← hi]; ext t; simp only [mem_insert, mem_singleton]; tauto
    exact ⟨hP a b c ⟨hd₁,hd₂,hd₃,i,hi⟩ (mem_univ _) (mem_univ _) (mem_univ _),
      hP b a c ⟨hd₁.symm,hd₃.symm,hd₂.symm,i,hi'⟩ (mem_univ _) (mem_univ _) (mem_univ _)⟩
  have hAll (j : ℕ) (hj : j < n) : P ⟨j, hj⟩ ↔ P ⟨0, by omega⟩ := by
    induction j with
    | zero => rfl
    | succ j ih => exact (hAdj j hj).symm.trans (ih (by omega))
  exact (hAll y.val y.isLt).mpr ((hAll x.val x.isLt).mp hPx)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mse_3775949.main := by
  intro h₁ h₂ h₃ h₄ n hn
  constructor
  · intro T hT hJ p hp
    obtain ⟨k, hk, hcost⟩ := upper_word h₁ h₂ hT univ hJ (by simpa using hn)
      p hp (by simp)
    exact ⟨k, hk, by simpa using hcost⟩
  · obtain ⟨p, hp, hcost⟩ := h₃ n hn
    refine ⟨_, path_triangles, path_joined hn, p, hp, ?_⟩
    intro k hk
    have hle := h₄ hk
    omega

end OMA.R_mse_3775949_R1
