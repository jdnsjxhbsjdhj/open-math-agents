import OMAReductions.R_mo_424953_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2
import Mathlib

-- Credit: @bigdegenenergy

open Set Topology
open scoped BigOperators Classical

namespace OMA.P_mo_424953_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H3

private abbrev IsInteriorVertex {m : ℕ} (S : Finset (Finset (Fin m))) (v : Fin m) : Prop :=
  ∃ (d : ℕ) (_ : 3 ≤ d) (cyc : Fin d → Fin m),
    Function.Injective cyc ∧ (∀ k, cyc k ≠ v) ∧
    (∀ t : Finset (Fin m), (t ∈ S ∧ v ∈ t) ↔
      ∃ k : Fin d, t = {v, cyc k, cyc ⟨(k.val + 1) % d, Nat.mod_lt _ (by omega)⟩})

private abbrev oneSkeleton {m : ℕ} (S : Finset (Finset (Fin m))) : SimpleGraph (Fin m) where
  Adj u v := u ≠ v ∧ ∃ t ∈ S, u ∈ t ∧ v ∈ t
  symm := ⟨fun _ _ ⟨hne, t, ht, hu, hv⟩ => ⟨hne.symm, t, ht, hv, hu⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

private abbrev IsSphereTriangulation (m : ℕ) (S : Finset (Finset (Fin m))) : Prop :=
  (∀ t ∈ S, t.card = 3) ∧
  (∀ v : Fin m, IsInteriorVertex S v) ∧
  (oneSkeleton S).Connected ∧
  S.card + 4 = 2 * m

private abbrev vA (M : ℕ) : Fin (M + 3) := ⟨M, by omega⟩
private abbrev vB (M : ℕ) : Fin (M + 3) := ⟨M + 1, by omega⟩
private abbrev vC (M : ℕ) : Fin (M + 3) := ⟨M + 2, by omega⟩
private abbrev outerTri (M : ℕ) : Finset (Fin (M + 3)) := {vA M, vB M, vC M}

private abbrev topBdry {m k' extra : ℕ} (u v : Fin m) (i : Fin (k' + 2)) :
    Fin (m + 2 * k' + extra + k') :=
  if h0 : i.val = 0 then ⟨u.val, by omega⟩
  else if hk : i.val = k' + 1 then ⟨v.val, by omega⟩
  else ⟨m + (i.val - 1), by omega⟩

private abbrev botBdry {m k' extra : ℕ} (u v : Fin m) (i : Fin (k' + 2)) :
    Fin (m + 2 * k' + extra + k') :=
  if h0 : i.val = 0 then ⟨u.val, by omega⟩
  else if hk : i.val = k' + 1 then ⟨v.val, by omega⟩
  else ⟨m + k' + (i.val - 1), by omega⟩

private abbrev polyVert {m k' extra : ℕ} (u v : Fin m) (i : Fin (k' + 2)) :
    Fin (m + 2 * k' + extra + k') :=
  if h0 : i.val = 0 then ⟨u.val, by omega⟩
  else if hk : i.val = k' + 1 then ⟨v.val, by omega⟩
  else ⟨m + 2 * k' + extra + (i.val - 1), by omega⟩

private lemma fin_cycle_adj_of_edge {α : Type*} [DecidableEq α] {d : ℕ} (hd : 3 ≤ d) {cyc : Fin d → α}
    (hinj : Function.Injective cyc) {i j : Fin d}
    (h : ({cyc i, cyc j} : Finset α) =
      {cyc i, cyc ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩} ∨
      ∃ k : Fin d, ({cyc i, cyc j} : Finset α) =
        {cyc k, cyc ⟨(k.val + 1) % d, Nat.mod_lt _ (by omega)⟩}) :
    j.val = (i.val + 1) % d ∨ i.val = (j.val + 1) % d := by
  rcases h with heq | ⟨k, heq⟩
  · have hj : cyc j ∈ ({cyc i, cyc ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩} : Finset α) := by
      rw [← heq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with hji | hjnext
    · exfalso
      have hi1 : cyc ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩ ∈ ({cyc i, cyc j} : Finset α) := by
        rw [heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi1
      have h1 : (i.val + 1) % d = i.val := by
        rcases hi1 with h1 | h1
        · exact congrArg Fin.val (hinj h1)
        · exact congrArg Fin.val (hinj (h1.trans hji))
      have hi := i.isLt
      by_cases hlast : i.val + 1 < d
      · rw [Nat.mod_eq_of_lt hlast] at h1; omega
      · have : i.val + 1 = d := by omega
        rw [this, Nat.mod_self] at h1; omega
    · exact Or.inl (congrArg Fin.val (hinj hjnext))
  · have hi : cyc i ∈ ({cyc k, cyc ⟨(k.val + 1) % d, Nat.mod_lt _ (by omega)⟩} : Finset α) := by
      rw [← heq]; simp
    have hj : cyc j ∈ ({cyc k, cyc ⟨(k.val + 1) % d, Nat.mod_lt _ (by omega)⟩} : Finset α) := by
      rw [← heq]; simp
    have hk : cyc k ∈ ({cyc i, cyc j} : Finset α) := by rw [heq]; simp
    have hk1 : cyc ⟨(k.val + 1) % d, Nat.mod_lt _ (by omega)⟩ ∈ ({cyc i, cyc j} : Finset α) := by
      rw [heq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj hk hk1
    rcases hi with h1 | h1 <;> rcases hj with h2 | h2
    · exfalso
      have hkk1 : (k.val + 1) % d = k.val := by
        rcases hk1 with h3 | h3
        · exact congrArg Fin.val (hinj (h3.trans h1))
        · exact congrArg Fin.val (hinj (h3.trans h2))
      have hklt := k.isLt
      by_cases hlast : k.val + 1 < d
      · rw [Nat.mod_eq_of_lt hlast] at hkk1; omega
      · have : k.val + 1 = d := by omega
        rw [this, Nat.mod_self] at hkk1; omega
    · have hik : i = k := hinj h1
      have hjk1 : j.val = (k.val + 1) % d := congrArg Fin.val (hinj h2)
      exact Or.inl (by rw [hik, hjk1])
    · have hjk : j = k := hinj h2
      have hik1 : i.val = (k.val + 1) % d := congrArg Fin.val (hinj h1)
      exact Or.inr (by rw [hjk, hik1])
    · exfalso
      have hkk1 : k.val = (k.val + 1) % d := by
        rcases hk with h3 | h3
        · exact congrArg Fin.val (hinj (h3.trans h1))
        · exact congrArg Fin.val (hinj (h3.trans h2))
      have hklt := k.isLt
      by_cases hlast : k.val + 1 < d
      · rw [Nat.mod_eq_of_lt hlast] at hkk1; omega
      · have : k.val + 1 = d := by omega
        rw [this, Nat.mod_self] at hkk1; omega

private lemma subcycle_eq_cycle {α : Type*} [DecidableEq α] {d₁ d₂ : ℕ} (hd₁ : 3 ≤ d₁) (hd₂ : 3 ≤ d₂)
    {cyc₁ : Fin d₁ → α} {cyc₂ : Fin d₂ → α}
    (hinj₁ : Function.Injective cyc₁) (hinj₂ : Function.Injective cyc₂)
    (hsub : ∀ k : Fin d₁, ∃ j : Fin d₂,
      ({cyc₁ k, cyc₁ ⟨(k.val + 1) % d₁, Nat.mod_lt _ (by omega)⟩} : Finset α) =
      {cyc₂ j, cyc₂ ⟨(j.val + 1) % d₂, Nat.mod_lt _ (by omega)⟩}) :
    ∀ j : Fin d₂, ∃ k : Fin d₁,
      ({cyc₂ j, cyc₂ ⟨(j.val + 1) % d₂, Nat.mod_lt _ (by omega)⟩} : Finset α) =
      {cyc₁ k, cyc₁ ⟨(k.val + 1) % d₁, Nat.mod_lt _ (by omega)⟩} := by
  have hmem : ∀ k : Fin d₁, ∃ i : Fin d₂, cyc₁ k = cyc₂ i := by
    intro k
    obtain ⟨j, hj⟩ := hsub k
    have h1 : cyc₁ k ∈ ({cyc₂ j, cyc₂ ⟨(j.val + 1) % d₂, Nat.mod_lt _ (by omega)⟩} : Finset α) := by
      rw [← hj]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1
    rcases h1 with h | h
    · exact ⟨j, h⟩
    · exact ⟨⟨(j.val + 1) % d₂, Nat.mod_lt _ (by omega)⟩, h⟩
  choose f hf using hmem
  have hf_inj : Function.Injective f := fun a b hab =>
    hinj₁ (by rw [hf a, hf b, hab])
  have hf_step : ∀ k : Fin d₁,
      (f ⟨(k.val + 1) % d₁, Nat.mod_lt _ (by omega)⟩).val = ((f k).val + 1) % d₂ ∨
      (f k).val = ((f ⟨(k.val + 1) % d₁, Nat.mod_lt _ (by omega)⟩).val + 1) % d₂ := by
    intro k
    obtain ⟨j, hj⟩ := hsub k
    rw [hf k, hf ⟨(k.val + 1) % d₁, _⟩] at hj
    exact fin_cycle_adj_of_edge hd₂ hinj₂ (Or.inr ⟨j, hj⟩)
  let z₀ : ℕ := (f ⟨0, by omega⟩).val
  rcases hf_step ⟨0, by omega⟩ with hfwd | hbwd
  · have hwalk : ∀ t : ℕ, (ht : t < d₁) → (f ⟨t, ht⟩).val = (z₀ + t) % d₂ := by
      intro t
      induction t using Nat.strong_induction_on with
      | h t ih =>
        cases t with
        | zero => intro _; simp [z₀, Nat.mod_eq_of_lt (f ⟨0, by omega⟩).isLt]
        | succ n =>
          intro hn
          have hprev := ih n (by omega) (by omega)
          have hstep := hf_step ⟨n, by omega⟩
          have hmod : (n + 1) % d₁ = n + 1 := Nat.mod_eq_of_lt hn
          simp only [hmod] at hstep
          rcases hstep with h1 | h2
          · rw [h1, hprev]
            have : (z₀ + n) % d₂ + 1 ≡ z₀ + n + 1 [MOD d₂] :=
              Nat.ModEq.add_right 1 (Nat.mod_modEq (z₀ + n) d₂)
            simp only [Nat.ModEq, Nat.add_assoc] at this
            exact this
          · exfalso
            by_cases hn0 : n = 0
            · subst hn0
              have hf1 : (f ⟨1, hn⟩).val = (z₀ + 1) % d₂ := by
                have := hfwd
                simp only [Fin.val_mk, zero_add, Nat.mod_eq_of_lt hn] at this
                exact this
              have h2' : z₀ = ((f ⟨1, hn⟩).val + 1) % d₂ := h2
              rw [hf1] at h2'
              have hzlt : z₀ < d₂ := (f ⟨0, by omega⟩).isLt
              have hmod2 : ((z₀ + 1) % d₂ + 1) % d₂ = (z₀ + 2) % d₂ := by
                have := Nat.ModEq.add_right 1 (Nat.mod_modEq (z₀ + 1) d₂)
                simp only [Nat.ModEq, Nat.add_assoc] at this
                exact this
              rw [hmod2] at h2'
              by_cases hlt : z₀ + 2 < d₂
              · rw [Nat.mod_eq_of_lt hlt] at h2'; omega
              · have : z₀ + 2 - d₂ < d₂ := by omega
                rw [show z₀ + 2 = (z₀ + 2 - d₂) + d₂ by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt this] at h2'; omega
            · have hnm1 := ih (n - 1) (by omega) (by omega)
              have hprev' : (f ⟨n, by omega⟩).val = ((f ⟨n - 1, by omega⟩).val + 1) % d₂ := by
                rw [hprev, hnm1]
                have := Nat.ModEq.add_right 1 (Nat.mod_modEq (z₀ + (n - 1)) d₂)
                rw [show z₀ + (n - 1) + 1 = z₀ + n by omega] at this
                exact this.symm
              have hcong : (f ⟨n + 1, hn⟩).val + 1 ≡ (f ⟨n - 1, by omega⟩).val + 1 [MOD d₂] :=
                h2.symm.trans hprev'
              have hdiff := Nat.ModEq.add_right_cancel' 1 hcong
              rw [Nat.ModEq, Nat.mod_eq_of_lt (f ⟨n + 1, hn⟩).isLt,
                Nat.mod_eq_of_lt (f ⟨n - 1, by omega⟩).isLt] at hdiff
              have hfin : (⟨n + 1, hn⟩ : Fin d₁) = ⟨n - 1, by omega⟩ := hf_inj (Fin.ext hdiff)
              have hval : n + 1 = n - 1 := congrArg Fin.val hfin
              omega
    have hd_le : d₁ ≤ d₂ := by
      have := Fintype.card_le_of_injective f hf_inj
      simpa using this
    have hwrap := hf_step ⟨d₁ - 1, by omega⟩
    have hmod_wrap : ((d₁ - 1) + 1) % d₁ = 0 := by rw [show d₁ - 1 + 1 = d₁ by omega, Nat.mod_self]
    simp only [hmod_wrap] at hwrap
    have hlast := hwalk (d₁ - 1) (by omega)
    have hd_eq : d₁ = d₂ := by
      rcases hwrap with h1 | h2
      · have h1' : z₀ = ((z₀ + (d₁ - 1)) % d₂ + 1) % d₂ := by
          simpa [z₀, hlast] using h1
        have hmod2 : ((z₀ + (d₁ - 1)) % d₂ + 1) % d₂ = (z₀ + d₁) % d₂ := by
          have := Nat.ModEq.add_right 1 (Nat.mod_modEq (z₀ + (d₁ - 1)) d₂)
          rw [show z₀ + (d₁ - 1) + 1 = z₀ + d₁ by omega] at this
          exact this
        rw [hmod2] at h1'
        have hzlt : z₀ < d₂ := (f ⟨0, by omega⟩).isLt
        by_cases hlt : z₀ + d₁ < d₂
        · rw [Nat.mod_eq_of_lt hlt] at h1'; omega
        · have hsub2 : z₀ + d₁ - d₂ < d₂ := by omega
          rw [show z₀ + d₁ = (z₀ + d₁ - d₂) + d₂ by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt hsub2] at h1'; omega
      · exfalso
        have h1' : (f ⟨d₁ - 1, by omega⟩).val = (z₀ + 1) % d₂ := h2
        have hf1 : (f ⟨1, by omega⟩).val = (z₀ + 1) % d₂ := hwalk 1 (by omega)
        have heq := hf_inj (Fin.ext (h1'.trans hf1.symm))
        have hval : d₁ - 1 = 1 := congrArg Fin.val heq
        omega
    intro j
    let k : Fin d₁ := ⟨(j.val + d₂ - z₀) % d₁, Nat.mod_lt _ (by omega)⟩
    have hfk : f k = j := by
      apply Fin.ext
      rw [hwalk k.val k.isLt]
      have hzlt : z₀ < d₂ := (f ⟨0, by omega⟩).isLt
      have hjlt := j.isLt
      have hk_val : k.val = (j.val + d₂ - z₀) % d₂ := by dsimp only [k]; rw [hd_eq]
      rw [hk_val]
      have h1 : (z₀ + (j.val + d₂ - z₀) % d₂) % d₂ = (z₀ + (j.val + d₂ - z₀)) % d₂ :=
        Nat.ModEq.add_left z₀ (Nat.mod_modEq (j.val + d₂ - z₀) d₂)
      rw [h1, show z₀ + (j.val + d₂ - z₀) = j.val + d₂ by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hjlt]
    have hfk1 : f ⟨(k.val + 1) % d₁, Nat.mod_lt _ (by omega)⟩ =
        ⟨(j.val + 1) % d₂, Nat.mod_lt _ (by omega)⟩ := by
      apply Fin.ext
      rw [hwalk ((k.val + 1) % d₁) (Nat.mod_lt _ (by omega))]
      change (z₀ + (k.val + 1) % d₁) % d₂ = (j.val + 1) % d₂
      have hk1mod : (k.val + 1) % d₁ = (k.val + 1) % d₂ :=
        congrArg (fun n => (k.val + 1) % n) hd_eq
      rw [hk1mod]
      have h1 : (z₀ + (k.val + 1) % d₂) % d₂ = (z₀ + k.val + 1) % d₂ := by
        have := Nat.ModEq.add_left z₀ (Nat.mod_modEq (k.val + 1) d₂)
        change (z₀ + (k.val + 1) % d₂) % d₂ = (z₀ + (k.val + 1)) % d₂ at this
        rwa [← Nat.add_assoc] at this
      have h2 : (z₀ + k.val) % d₂ = j.val := by
        have := congrArg Fin.val hfk
        rw [hwalk k.val k.isLt] at this
        exact this
      rw [h1]
      exact Nat.ModEq.add_right 1 (show (z₀ + k.val) ≡ j.val [MOD d₂] from by
        change (z₀ + k.val) % d₂ = j.val % d₂
        rw [h2, Nat.mod_eq_of_lt j.isLt])
    exact ⟨k, by rw [hf k, hf ⟨(k.val + 1) % d₁, _⟩, hfk, hfk1]⟩
  · have hwalk : ∀ t : ℕ, (ht : t < d₁) → ((f ⟨t, ht⟩).val + t) % d₂ = z₀ := by
      intro t
      induction t using Nat.strong_induction_on with
      | h t ih =>
        cases t with
        | zero => intro _; simp [z₀, Nat.mod_eq_of_lt (f ⟨0, by omega⟩).isLt]
        | succ n =>
          intro hn
          have hprev := ih n (by omega) (by omega)
          have hprev_mod : (f ⟨n, by omega⟩).val + n ≡ z₀ [MOD d₂] := by
            change ((f ⟨n, by omega⟩).val + n) % d₂ = z₀ % d₂
            rw [hprev, Nat.mod_eq_of_lt (f ⟨0, by omega⟩).isLt]
          have hstep := hf_step ⟨n, by omega⟩
          have hmod : (n + 1) % d₁ = n + 1 := Nat.mod_eq_of_lt hn
          simp only [hmod] at hstep
          rcases hstep with h1 | h2
          · exfalso
            by_cases hn0 : n = 0
            · subst hn0
              have hf1 : z₀ = ((f ⟨1, hn⟩).val + 1) % d₂ := by
                have := hbwd
                simp only [Fin.val_mk, zero_add, Nat.mod_eq_of_lt hn] at this
                exact this
              have h1' : (f ⟨1, hn⟩).val = (z₀ + 1) % d₂ := h1
              rw [h1'] at hf1
              have hzlt : z₀ < d₂ := (f ⟨0, by omega⟩).isLt
              have hmod2 : ((z₀ + 1) % d₂ + 1) % d₂ = (z₀ + 2) % d₂ := by
                have := Nat.ModEq.add_right 1 (Nat.mod_modEq (z₀ + 1) d₂)
                simp only [Nat.ModEq, Nat.add_assoc] at this
                exact this
              rw [hmod2] at hf1
              by_cases hlt : z₀ + 2 < d₂
              · rw [Nat.mod_eq_of_lt hlt] at hf1; omega
              · have : z₀ + 2 - d₂ < d₂ := by omega
                rw [show z₀ + 2 = (z₀ + 2 - d₂) + d₂ by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt this] at hf1; omega
            · have hnm1 := ih (n - 1) (by omega) (by omega)
              have hnm1_mod : (f ⟨n - 1, by omega⟩).val + (n - 1) ≡ z₀ [MOD d₂] := by
                change ((f ⟨n - 1, by omega⟩).val + (n - 1)) % d₂ = z₀ % d₂
                rw [hnm1, Nat.mod_eq_of_lt (f ⟨0, by omega⟩).isLt]
              have h1' : (f ⟨n + 1, hn⟩).val + (n - 1) ≡ z₀ [MOD d₂] := by
                have ha := Nat.ModEq.add_right (n - 1) (show (f ⟨n + 1, hn⟩).val ≡ (f ⟨n, by omega⟩).val + 1 [MOD d₂] from by
                  change (f ⟨n + 1, hn⟩).val % d₂ = ((f ⟨n, by omega⟩).val + 1) % d₂
                  rw [Nat.mod_eq_of_lt (f ⟨n + 1, hn⟩).isLt, h1])
                rw [show (f ⟨n, by omega⟩).val + 1 + (n - 1) = (f ⟨n, by omega⟩).val + n by omega] at ha
                exact ha.trans hprev_mod
              have hcong : (f ⟨n + 1, hn⟩).val + (n - 1) ≡ (f ⟨n - 1, by omega⟩).val + (n - 1) [MOD d₂] :=
                h1'.trans hnm1_mod.symm
              have hdiff := Nat.ModEq.add_right_cancel' (n - 1) hcong
              rw [Nat.ModEq, Nat.mod_eq_of_lt (f ⟨n + 1, hn⟩).isLt,
                Nat.mod_eq_of_lt (f ⟨n - 1, by omega⟩).isLt] at hdiff
              have hfin : (⟨n + 1, hn⟩ : Fin d₁) = ⟨n - 1, by omega⟩ := hf_inj (Fin.ext hdiff)
              have hval : n + 1 = n - 1 := congrArg Fin.val hfin
              omega
          · have ha := Nat.ModEq.add_right n (show (f ⟨n, by omega⟩).val ≡ (f ⟨n + 1, hn⟩).val + 1 [MOD d₂] from by
              change (f ⟨n, by omega⟩).val % d₂ = ((f ⟨n + 1, hn⟩).val + 1) % d₂
              rw [Nat.mod_eq_of_lt (f ⟨n, by omega⟩).isLt, h2])
            rw [show (f ⟨n + 1, hn⟩).val + 1 + n = (f ⟨n + 1, hn⟩).val + (n + 1) by omega] at ha
            have hres := ha.symm.trans hprev_mod
            change ((f ⟨n + 1, hn⟩).val + (n + 1)) % d₂ = z₀ % d₂ at hres
            rwa [Nat.mod_eq_of_lt (f ⟨0, by omega⟩).isLt] at hres
    have hd_le : d₁ ≤ d₂ := by
      have := Fintype.card_le_of_injective f hf_inj
      simpa using this
    have hwrap := hf_step ⟨d₁ - 1, by omega⟩
    have hmod_wrap : ((d₁ - 1) + 1) % d₁ = 0 := by rw [show d₁ - 1 + 1 = d₁ by omega, Nat.mod_self]
    simp only [hmod_wrap] at hwrap
    have hlast := hwalk (d₁ - 1) (by omega)
    have hd_eq : d₁ = d₂ := by
      rcases hwrap with h1 | h2
      · exfalso
        have h1' : z₀ = ((f ⟨d₁ - 1, by omega⟩).val + 1) % d₂ := h1
        have hf1 : ((f ⟨1, by omega⟩).val + 1) % d₂ = z₀ := hwalk 1 (by omega)
        have hcong : (f ⟨d₁ - 1, by omega⟩).val + 1 ≡ (f ⟨1, by omega⟩).val + 1 [MOD d₂] :=
          h1'.symm.trans hf1.symm
        have hdiff := Nat.ModEq.add_right_cancel' 1 hcong
        rw [Nat.ModEq, Nat.mod_eq_of_lt (f ⟨d₁ - 1, by omega⟩).isLt,
          Nat.mod_eq_of_lt (f ⟨1, by omega⟩).isLt] at hdiff
        have heq := hf_inj (Fin.ext hdiff)
        have hval : d₁ - 1 = 1 := congrArg Fin.val heq
        omega
      · have h2' : (f ⟨d₁ - 1, by omega⟩).val = (z₀ + 1) % d₂ := h2
        have hcong : (z₀ + 1) + (d₁ - 1) ≡ z₀ [MOD d₂] := by
          have ha := Nat.ModEq.add_right (d₁ - 1) (show (f ⟨d₁ - 1, by omega⟩).val ≡ z₀ + 1 [MOD d₂] from by
            change (f ⟨d₁ - 1, by omega⟩).val % d₂ = (z₀ + 1) % d₂
            rw [Nat.mod_eq_of_lt (f ⟨d₁ - 1, by omega⟩).isLt, h2'])
          exact ha.symm.trans (by
            change ((f ⟨d₁ - 1, by omega⟩).val + (d₁ - 1)) % d₂ = z₀ % d₂
            rw [hlast, Nat.mod_eq_of_lt (f ⟨0, by omega⟩).isLt])
        rw [show z₀ + 1 + (d₁ - 1) = z₀ + d₁ by omega] at hcong
        have hcong0 : d₁ ≡ 0 [MOD d₂] := Nat.ModEq.add_left_cancel' z₀ (by simpa using hcong)
        rw [Nat.ModEq, Nat.zero_mod] at hcong0
        have hd1_pos : 0 < d₁ := by omega
        exact le_antisymm hd_le (Nat.le_of_dvd hd1_pos (Nat.dvd_of_mod_eq_zero hcong0))
    intro j
    let k : Fin d₁ := ⟨(z₀ + d₂ - (j.val + 1) % d₂) % d₁, Nat.mod_lt _ (by omega)⟩
    have hfk : f k = ⟨(j.val + 1) % d₂, Nat.mod_lt _ (by omega)⟩ := by
      apply Fin.ext
      have hw := hwalk k.val k.isLt
      have hj1_lt : (j.val + 1) % d₂ < d₂ := Nat.mod_lt _ (by omega)
      have hzlt : z₀ < d₂ := (f ⟨0, by omega⟩).isLt
      have hk_eq : k.val = (z₀ + d₂ - (j.val + 1) % d₂) % d₂ := by dsimp [k]; rw [hd_eq]
      have hcong : (f k).val + k.val ≡ (j.val + 1) % d₂ + k.val [MOD d₂] := by
        change ((f k).val + k.val) % d₂ = ((j.val + 1) % d₂ + k.val) % d₂
        rw [hw, hk_eq]
        have h1 := Nat.ModEq.add_left ((j.val + 1) % d₂) (Nat.mod_modEq (z₀ + d₂ - (j.val + 1) % d₂) d₂)
        change z₀ = ((j.val + 1) % d₂ + (z₀ + d₂ - (j.val + 1) % d₂) % d₂) % d₂
        rw [h1, show (j.val + 1) % d₂ + (z₀ + d₂ - (j.val + 1) % d₂) = z₀ + d₂ by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hzlt]
      have hdiff := Nat.ModEq.add_right_cancel' k.val hcong
      rw [Nat.ModEq, Nat.mod_eq_of_lt (f k).isLt, Nat.mod_eq_of_lt hj1_lt] at hdiff
      exact hdiff
    have hfk1 : f ⟨(k.val + 1) % d₁, Nat.mod_lt _ (by omega)⟩ = j := by
      apply Fin.ext
      have hw := hwalk ((k.val + 1) % d₁) (Nat.mod_lt _ (by omega))
      have hw0 := hwalk k.val k.isLt
      have hcong : (f ⟨(k.val + 1) % d₁, Nat.mod_lt _ (by omega)⟩).val + (k.val + 1) ≡ (f k).val + k.val [MOD d₂] := by
        change ((f ⟨(k.val + 1) % d₁, Nat.mod_lt _ (by omega)⟩).val + (k.val + 1)) % d₂ = ((f k).val + k.val) % d₂
        have hk1mod : (k.val + 1) % d₁ = (k.val + 1) % d₂ :=
          congrArg (fun n => (k.val + 1) % n) hd_eq
        have hw' : ((f ⟨(k.val + 1) % d₁, Nat.mod_lt _ (by omega)⟩).val + (k.val + 1) % d₂) % d₂ = z₀ := by
          rw [← hk1mod]; exact hw
        rw [hw0, ← hw']
        exact (Nat.ModEq.add_left (f ⟨(k.val + 1) % d₁, Nat.mod_lt _ (by omega)⟩).val (Nat.mod_modEq (k.val + 1) d₂)).symm
      have hfk_val : (f k).val = (j.val + 1) % d₂ := congrArg Fin.val hfk
      have hcong2 : (f ⟨(k.val + 1) % d₁, Nat.mod_lt _ (by omega)⟩).val + (k.val + 1) ≡ j.val + (k.val + 1) [MOD d₂] := by
        refine hcong.trans ?_
        rw [hfk_val]
        have := Nat.ModEq.add_right k.val (Nat.mod_modEq (j.val + 1) d₂)
        simpa [Nat.ModEq, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
      have hdiff := Nat.ModEq.add_right_cancel' (k.val + 1) hcong2
      rw [Nat.ModEq, Nat.mod_eq_of_lt (f ⟨(k.val + 1) % d₁, Nat.mod_lt _ (by omega)⟩).isLt, Nat.mod_eq_of_lt j.isLt] at hdiff
      exact hdiff
    exact ⟨k, by rw [hf k, hf ⟨(k.val + 1) % d₁, Nat.mod_lt _ (by omega)⟩, hfk, hfk1, Finset.pair_comm]⟩

private lemma cycle_splice {α : Type*} [DecidableEq α]
    {S S' : Finset (Finset α)} {w : α}
    {d : ℕ} (hd : 3 ≤ d) (cyc : Fin d → α) (hcyc_inj : Function.Injective cyc)
    (hcyc_ne : ∀ k, cyc k ≠ w)
    (hlink : ∀ t : Finset α, (t ∈ S ∧ w ∈ t) ↔
      ∃ k : Fin d, t = {w, cyc k, cyc ⟨(k.val + 1) % d, Nat.mod_lt _ (by omega)⟩})
    {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (Pold : Fin (r + 2) → α) (hPold_inj : Function.Injective Pold)
    (hPold_edges : ∀ i : Fin (r + 1),
      ({w, Pold ⟨i.val, by omega⟩, Pold ⟨i.val + 1, by omega⟩} : Finset α) ∈ S)
    (Pnew : Fin (s + 2) → α) (hPnew_inj : Function.Injective Pnew)
    (hPnew_ne_w : ∀ i : Fin (s + 2), Pnew i ≠ w)
    (hPnew_start : Pnew ⟨0, by omega⟩ = Pold ⟨0, by omega⟩)
    (hPnew_end : Pnew ⟨s + 1, by omega⟩ = Pold ⟨r + 1, by omega⟩)
    (hPnew_fresh : ∀ i : Fin (s + 2), 0 < i.val → i.val < s + 1 → ∀ k : Fin d, Pnew i ≠ cyc k)
    (hS'_iff : ∀ t : Finset α, (t ∈ S' ∧ w ∈ t) ↔
      ((t ∈ S ∧ w ∈ t ∧ ∀ i : Fin (r + 1),
          t ≠ {w, Pold ⟨i.val, by omega⟩, Pold ⟨i.val + 1, by omega⟩}) ∨
        ∃ i : Fin (s + 1), t = {w, Pnew ⟨i.val, by omega⟩, Pnew ⟨i.val + 1, by omega⟩})) :
    ∃ (d' : ℕ) (_ : 3 ≤ d') (cyc' : Fin d' → α),
      Function.Injective cyc' ∧ (∀ k, cyc' k ≠ w) ∧
      (∀ t : Finset α, (t ∈ S' ∧ w ∈ t) ↔
        ∃ k : Fin d', t = {w, cyc' k, cyc' ⟨(k.val + 1) % d', Nat.mod_lt _ (by omega)⟩}) := by
  have hPold_in : ∀ i : Fin (r + 2), ∃ k : Fin d, Pold i = cyc k := by
    intro i
    by_cases hi : i.val < r + 1
    · have hmem := (hlink _).mp ⟨hPold_edges ⟨i.val, hi⟩, by simp⟩
      obtain ⟨k, hk⟩ := hmem
      have h1 : Pold i ∈ ({w, cyc k, cyc ⟨(k.val + 1) % d, Nat.mod_lt _ (by omega)⟩} : Finset α) := by
        rw [← hk]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with hpw | h1 | h1
      · exfalso
        have h3 : ({w, cyc k, cyc ⟨(k.val + 1) % d, Nat.mod_lt _ (by omega)⟩} : Finset α).card = 3 := by
          refine Finset.card_eq_three.mpr ⟨w, cyc k, cyc ⟨(k.val + 1) % d, _⟩,
            (hcyc_ne k).symm, (hcyc_ne _).symm, fun heq => ?_, rfl⟩
          have hkv : k.val = (k.val + 1) % d := congrArg Fin.val (hcyc_inj heq)
          have hklt := k.isLt
          by_cases hl : k.val + 1 < d
          · rw [Nat.mod_eq_of_lt hl] at hkv; omega
          · rw [show k.val + 1 = d by omega, Nat.mod_self] at hkv; omega
        simp only [Fin.val_mk] at hk
        rw [← hk, show (⟨i.val, by omega⟩ : Fin (r + 2)) = i from Fin.ext rfl, hpw] at h3
        have hle : ({w, w, Pold ⟨i.val + 1, by omega⟩} : Finset α).card ≤ 2 := by
          rw [Finset.insert_idem]; exact Finset.card_le_two
        omega
      · exact ⟨k, h1⟩
      · exact ⟨⟨(k.val + 1) % d, Nat.mod_lt _ (by omega)⟩, h1⟩
    · have hi_eq : i = ⟨r + 1, by omega⟩ := Fin.ext (by simp only [Fin.val_mk]; have := i.isLt; omega)
      have hmem := (hlink _).mp ⟨hPold_edges ⟨r, by omega⟩, by simp⟩
      obtain ⟨k, hk⟩ := hmem
      have h1 : Pold i ∈ ({w, cyc k, cyc ⟨(k.val + 1) % d, Nat.mod_lt _ (by omega)⟩} : Finset α) := by
        rw [← hk, hi_eq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with hpw | h1 | h1
      · exact absurd (hi_eq ▸ hpw) (hPnew_end ▸ hPnew_ne_w ⟨s + 1, by omega⟩)
      · exact ⟨k, h1⟩
      · exact ⟨⟨(k.val + 1) % d, Nat.mod_lt _ (by omega)⟩, h1⟩
  choose idx hidx using hPold_in
  have hidx_inj : Function.Injective idx := fun a b hab =>
    hPold_inj (by rw [hidx a, hidx b, hab])
  have hidx_adj : ∀ i : Fin (r + 1),
      (idx ⟨i.val + 1, by omega⟩).val = ((idx ⟨i.val, by omega⟩).val + 1) % d ∨
      (idx ⟨i.val, by omega⟩).val = ((idx ⟨i.val + 1, by omega⟩).val + 1) % d := by
    intro i
    obtain ⟨k, hk⟩ := (hlink _).mp ⟨hPold_edges i, by simp⟩
    have hpair : ({cyc (idx ⟨i.val, by omega⟩), cyc (idx ⟨i.val + 1, by omega⟩)} : Finset α) =
        {cyc k, cyc ⟨(k.val + 1) % d, Nat.mod_lt _ (by omega)⟩} := by
      have hw1 : w ∉ ({cyc (idx ⟨i.val, by omega⟩), cyc (idx ⟨i.val + 1, by omega⟩)} : Finset α) := by
        simp [Ne.symm (hcyc_ne _)]
      have hw2 : w ∉ ({cyc k, cyc ⟨(k.val + 1) % d, Nat.mod_lt _ (by omega)⟩} : Finset α) := by
        simp [Ne.symm (hcyc_ne _)]
      have h1 : insert w ({cyc (idx ⟨i.val, by omega⟩), cyc (idx ⟨i.val + 1, by omega⟩)} : Finset α) =
          insert w {cyc k, cyc ⟨(k.val + 1) % d, Nat.mod_lt _ (by omega)⟩} := by
        simpa [hidx] using hk
      ext x
      have hx := Finset.ext_iff.mp h1 x
      by_cases hxw : x = w
      · subst hxw; simp [hw1, hw2]
      · simpa [Finset.mem_insert, hxw] using hx
    exact fin_cycle_adj_of_edge hd hcyc_inj (Or.inr ⟨k, hpair⟩)
  have hreorient : ∃ c : Fin d → α,
      Function.Injective c ∧ (∀ k, c k ≠ w) ∧
      (∀ t : Finset α, (t ∈ S ∧ w ∈ t) ↔
        ∃ k : Fin d, t = {w, c k, c ⟨(k.val + 1) % d, Nat.mod_lt _ (by omega)⟩}) ∧
      (∀ i : Fin (r + 2), ∃ hi : i.val < d, c ⟨i.val, hi⟩ = Pold i) ∧
      r + 2 ≤ d := by
    have hrd : r + 2 ≤ d := by
      have := Fintype.card_le_of_injective idx hidx_inj
      simpa using this
    let z₀ : ℕ := (idx ⟨0, by omega⟩).val
    rcases hidx_adj ⟨0, by omega⟩ with hfwd | hbwd
    · have hwalk : ∀ t : ℕ, (ht : t < r + 2) → (idx ⟨t, ht⟩).val = (z₀ + t) % d := by
        intro t
        induction t using Nat.strong_induction_on with
        | h t ih =>
          cases t with
          | zero => intro _; dsimp only [z₀]; rw [add_zero, Nat.mod_eq_of_lt (idx ⟨0, by omega⟩).isLt]
          | succ n =>
            intro hn
            have hprev := ih n (by omega) (by omega)
            rcases hidx_adj ⟨n, by omega⟩ with h1 | h2
            · rw [h1, hprev]
              have := Nat.ModEq.add_right 1 (Nat.mod_modEq (z₀ + n) d)
              simp only [Nat.ModEq, Nat.add_assoc] at this
              exact this
            · exfalso
              by_cases hn0 : n = 0
              · subst hn0
                have hf1 : (idx ⟨1, hn⟩).val = (z₀ + 1) % d := hfwd
                have h2' : z₀ = ((idx ⟨1, hn⟩).val + 1) % d := h2
                rw [hf1] at h2'
                have hzlt : z₀ < d := (idx ⟨0, by omega⟩).isLt
                have hmod2 : ((z₀ + 1) % d + 1) % d = (z₀ + 2) % d := by
                  have := Nat.ModEq.add_right 1 (Nat.mod_modEq (z₀ + 1) d)
                  simp only [Nat.ModEq, Nat.add_assoc] at this
                  exact this
                rw [hmod2] at h2'
                by_cases hlt : z₀ + 2 < d
                · rw [Nat.mod_eq_of_lt hlt] at h2'; omega
                · have : z₀ + 2 - d < d := by omega
                  rw [show z₀ + 2 = (z₀ + 2 - d) + d by omega, Nat.add_mod_right,
                    Nat.mod_eq_of_lt this] at h2'; omega
              · have hnm1 := ih (n - 1) (by omega) (by omega)
                have hprev' : (idx ⟨n, by omega⟩).val = ((idx ⟨n - 1, by omega⟩).val + 1) % d := by
                  rw [hprev, hnm1]
                  have := Nat.ModEq.add_right 1 (Nat.mod_modEq (z₀ + (n - 1)) d)
                  rw [show z₀ + (n - 1) + 1 = z₀ + n by omega] at this
                  exact this.symm
                have hcong : (idx ⟨n + 1, hn⟩).val + 1 ≡ (idx ⟨n - 1, by omega⟩).val + 1 [MOD d] :=
                  h2.symm.trans hprev'
                have hdiff := Nat.ModEq.add_right_cancel' 1 hcong
                rw [Nat.ModEq, Nat.mod_eq_of_lt (idx ⟨n + 1, hn⟩).isLt,
                  Nat.mod_eq_of_lt (idx ⟨n - 1, by omega⟩).isLt] at hdiff
                have hval : n + 1 = n - 1 := congrArg Fin.val (hidx_inj (Fin.ext hdiff))
                omega
      let c : Fin d → α := fun k => cyc ⟨(z₀ + k.val) % d, Nat.mod_lt _ (by omega)⟩
      refine ⟨c, ?_, fun k => hcyc_ne _, ?_, ?_, hrd⟩
      · intro a b hab
        have hcong : z₀ + a.val ≡ z₀ + b.val [MOD d] := congrArg Fin.val (hcyc_inj hab)
        have hdiff := Nat.ModEq.add_left_cancel' z₀ hcong
        rw [Nat.ModEq, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at hdiff
        exact Fin.ext hdiff
      · intro t; rw [hlink t]; constructor
        · rintro ⟨k, rfl⟩
          let j : Fin d := ⟨(k.val + d - z₀) % d, Nat.mod_lt _ (by omega)⟩
          have hzlt : z₀ < d := (idx ⟨0, by omega⟩).isLt
          have h1 : (z₀ + j.val) % d = k.val := by
            have := Nat.ModEq.add_left z₀ (Nat.mod_modEq (k.val + d - z₀) d)
            change (z₀ + (k.val + d - z₀) % d) % d = k.val
            rw [this, show z₀ + (k.val + d - z₀) = k.val + d by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt k.isLt]
          have h2 : (z₀ + (j.val + 1) % d) % d = (k.val + 1) % d := by
            have ha := Nat.ModEq.add_left z₀ (Nat.mod_modEq (j.val + 1) d)
            have hb := Nat.ModEq.add_right 1 (show z₀ + j.val ≡ k.val [MOD d] from by
              change (z₀ + j.val) % d = k.val % d; rw [h1, Nat.mod_eq_of_lt k.isLt])
            exact ha.trans (by simpa [Nat.add_assoc] using hb)
          exact ⟨j, by dsimp [c]; simp only [h1, h2]⟩
        · rintro ⟨j, rfl⟩
          let k : Fin d := ⟨(z₀ + j.val) % d, Nat.mod_lt _ (by omega)⟩
          have h2 : (z₀ + (j.val + 1) % d) % d = (k.val + 1) % d := by
            have ha := Nat.ModEq.add_left z₀ (Nat.mod_modEq (j.val + 1) d)
            have hb := Nat.ModEq.add_right 1 (Nat.mod_modEq (z₀ + j.val) d)
            exact ha.trans (by simpa [Nat.add_assoc, k] using hb.symm)
          exact ⟨k, by dsimp [c]; simp only [h2]; rfl⟩
      · intro i
        refine ⟨by omega, ?_⟩
        dsimp only [c]
        rw [hidx i]
        congr 1; apply Fin.ext
        exact (hwalk i.val i.isLt).symm
    · have hwalk : ∀ t : ℕ, (ht : t < r + 2) → ((idx ⟨t, ht⟩).val + t) % d = z₀ := by
        intro t
        induction t using Nat.strong_induction_on with
        | h t ih =>
          cases t with
          | zero => intro _; dsimp only [z₀]; rw [add_zero, Nat.mod_eq_of_lt (idx ⟨0, by omega⟩).isLt]
          | succ n =>
            intro hn
            have hprev := ih n (by omega) (by omega)
            have hprev_mod : (idx ⟨n, by omega⟩).val + n ≡ z₀ [MOD d] := by
              change ((idx ⟨n, by omega⟩).val + n) % d = z₀ % d
              rw [hprev, Nat.mod_eq_of_lt (idx ⟨0, by omega⟩).isLt]
            rcases hidx_adj ⟨n, by omega⟩ with h1 | h2
            · exfalso
              by_cases hn0 : n = 0
              · subst hn0
                have hf1 : z₀ = ((idx ⟨1, hn⟩).val + 1) % d := hbwd
                have h1' : (idx ⟨1, hn⟩).val = (z₀ + 1) % d := h1
                rw [h1'] at hf1
                have hzlt : z₀ < d := (idx ⟨0, by omega⟩).isLt
                have hmod2 : ((z₀ + 1) % d + 1) % d = (z₀ + 2) % d := by
                  have := Nat.ModEq.add_right 1 (Nat.mod_modEq (z₀ + 1) d)
                  simp only [Nat.ModEq, Nat.add_assoc] at this
                  exact this
                rw [hmod2] at hf1
                by_cases hlt : z₀ + 2 < d
                · rw [Nat.mod_eq_of_lt hlt] at hf1; omega
                · have : z₀ + 2 - d < d := by omega
                  rw [show z₀ + 2 = (z₀ + 2 - d) + d by omega, Nat.add_mod_right,
                    Nat.mod_eq_of_lt this] at hf1; omega
              · have hnm1 := ih (n - 1) (by omega) (by omega)
                have hnm1_mod : (idx ⟨n - 1, by omega⟩).val + (n - 1) ≡ z₀ [MOD d] := by
                  change ((idx ⟨n - 1, by omega⟩).val + (n - 1)) % d = z₀ % d
                  rw [hnm1, Nat.mod_eq_of_lt (idx ⟨0, by omega⟩).isLt]
                have h1' : (idx ⟨n + 1, hn⟩).val + (n - 1) ≡ z₀ [MOD d] := by
                  have ha := Nat.ModEq.add_right (n - 1) (show (idx ⟨n + 1, hn⟩).val ≡ (idx ⟨n, by omega⟩).val + 1 [MOD d] from by
                    change (idx ⟨n + 1, hn⟩).val % d = ((idx ⟨n, by omega⟩).val + 1) % d
                    rw [Nat.mod_eq_of_lt (idx ⟨n + 1, hn⟩).isLt, h1])
                  rw [show (idx ⟨n, by omega⟩).val + 1 + (n - 1) = (idx ⟨n, by omega⟩).val + n by omega] at ha
                  exact ha.trans hprev_mod
                have hcong : (idx ⟨n + 1, hn⟩).val + (n - 1) ≡ (idx ⟨n - 1, by omega⟩).val + (n - 1) [MOD d] :=
                  h1'.trans hnm1_mod.symm
                have hdiff := Nat.ModEq.add_right_cancel' (n - 1) hcong
                rw [Nat.ModEq, Nat.mod_eq_of_lt (idx ⟨n + 1, hn⟩).isLt,
                  Nat.mod_eq_of_lt (idx ⟨n - 1, by omega⟩).isLt] at hdiff
                have hval : n + 1 = n - 1 := congrArg Fin.val (hidx_inj (Fin.ext hdiff))
                omega
            · have ha := Nat.ModEq.add_right n (show (idx ⟨n, by omega⟩).val ≡ (idx ⟨n + 1, hn⟩).val + 1 [MOD d] from by
                change (idx ⟨n, by omega⟩).val % d = ((idx ⟨n + 1, hn⟩).val + 1) % d
                rw [Nat.mod_eq_of_lt (idx ⟨n, by omega⟩).isLt, h2])
              rw [show (idx ⟨n + 1, hn⟩).val + 1 + n = (idx ⟨n + 1, hn⟩).val + (n + 1) by omega] at ha
              have hres := ha.symm.trans hprev_mod
              change ((idx ⟨n + 1, hn⟩).val + (n + 1)) % d = z₀ % d at hres
              rwa [Nat.mod_eq_of_lt (idx ⟨0, by omega⟩).isLt] at hres
      let c : Fin d → α := fun k => cyc ⟨(z₀ + d - k.val) % d, Nat.mod_lt _ (by omega)⟩
      refine ⟨c, ?_, fun k => hcyc_ne _, ?_, ?_, hrd⟩
      · intro a b hab
        have hcong : z₀ + d - a.val ≡ z₀ + d - b.val [MOD d] := congrArg Fin.val (hcyc_inj hab)
        have ha : (z₀ + d - a.val) + (a.val + b.val) = z₀ + d + b.val := by omega
        have hb : (z₀ + d - b.val) + (a.val + b.val) = z₀ + d + a.val := by omega
        have h2 := Nat.ModEq.add_right (a.val + b.val) hcong
        rw [ha, hb] at h2
        have hdiff := Nat.ModEq.add_left_cancel' (z₀ + d) h2
        rw [Nat.ModEq, Nat.mod_eq_of_lt b.isLt, Nat.mod_eq_of_lt a.isLt] at hdiff
        exact Fin.ext hdiff.symm
      · intro t; rw [hlink t]; constructor
        · rintro ⟨k, rfl⟩
          let j : Fin d := ⟨(z₀ + d - (k.val + 1) % d) % d, Nat.mod_lt _ (by omega)⟩
          have hzlt : z₀ < d := (idx ⟨0, by omega⟩).isLt
          have hk1lt : (k.val + 1) % d < d := Nat.mod_lt _ (by omega)
          have h1 : (z₀ + d - j.val) % d = (k.val + 1) % d := by
            have hjlt := j.isLt
            have hsum : j.val + (k.val + 1) % d ≡ z₀ [MOD d] := by
              have := Nat.ModEq.add_right ((k.val + 1) % d) (Nat.mod_modEq (z₀ + d - (k.val + 1) % d) d)
              change ((z₀ + d - (k.val + 1) % d) % d + (k.val + 1) % d) % d = z₀ % d
              rw [this, show z₀ + d - (k.val + 1) % d + (k.val + 1) % d = z₀ + d by omega,
                Nat.add_mod_right]
            have hsum2 : (z₀ + d - j.val) + j.val ≡ (k.val + 1) % d + j.val [MOD d] := by
              rw [show z₀ + d - j.val + j.val = z₀ + d by omega]
              change (z₀ + d) % d = ((k.val + 1) % d + j.val) % d
              rw [Nat.add_mod_right, Nat.add_comm]
              exact hsum.symm
            have hd' := Nat.ModEq.add_right_cancel' j.val hsum2
            rw [Nat.ModEq, Nat.mod_eq_of_lt hk1lt] at hd'
            exact hd'
          have h2 : (z₀ + d - (j.val + 1) % d) % d = k.val := by
            have hj1lt : (j.val + 1) % d < d := Nat.mod_lt _ (by omega)
            have hsum1 : (z₀ + d - (j.val + 1) % d) + (j.val + 1) ≡ z₀ [MOD d] := by
              have hmod := Nat.ModEq.add_left (z₀ + d - (j.val + 1) % d) (Nat.mod_modEq (j.val + 1) d).symm
              change ((z₀ + d - (j.val + 1) % d) + (j.val + 1)) % d = z₀ % d
              rw [hmod, show z₀ + d - (j.val + 1) % d + (j.val + 1) % d = z₀ + d by omega,
                Nat.add_mod_right]
            have hsum2 : k.val + (j.val + 1) ≡ z₀ [MOD d] := by
              have hjlt := j.isLt
              have h1' : (k.val + 1) + j.val ≡ z₀ [MOD d] := by
                have ha := Nat.ModEq.add_right j.val (Nat.mod_modEq (k.val + 1) d).symm
                have hb : (k.val + 1) % d + j.val ≡ z₀ [MOD d] := by
                  rw [← h1]
                  have hc := Nat.ModEq.add_right j.val (Nat.mod_modEq (z₀ + d - j.val) d)
                  change ((z₀ + d - j.val) % d + j.val) % d = z₀ % d
                  rw [hc, show z₀ + d - j.val + j.val = z₀ + d by omega, Nat.add_mod_right]
                exact ha.trans hb
              simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h1'
            have hd' := Nat.ModEq.add_right_cancel' (j.val + 1) (hsum1.trans hsum2.symm)
            rw [Nat.ModEq, Nat.mod_eq_of_lt k.isLt] at hd'
            exact hd'
          refine ⟨j, ?_⟩
          dsimp only [c]
          simp only [h1, h2]
          exact congrArg (insert w) (Finset.pair_comm _ _)
        · rintro ⟨j, rfl⟩
          let k : Fin d := ⟨(z₀ + d - (j.val + 1) % d) % d, Nat.mod_lt _ (by omega)⟩
          have h1 : (k.val + 1) % d = (z₀ + d - j.val) % d := by
            have hjlt := j.isLt
            have hj1lt : (j.val + 1) % d < d := Nat.mod_lt _ (by omega)
            have hcong : k.val + 1 + j.val ≡ (z₀ + d - j.val) + j.val [MOD d] := by
              rw [show z₀ + d - j.val + j.val = z₀ + d by omega]
              have ha := Nat.ModEq.add_right (j.val + 1) (Nat.mod_modEq (z₀ + d - (j.val + 1) % d) d)
              have hb := Nat.ModEq.add_left (z₀ + d - (j.val + 1) % d) (Nat.mod_modEq (j.val + 1) d).symm
              change (k.val + 1 + j.val) % d = (z₀ + d) % d
              rw [Nat.add_mod_right, show k.val + 1 + j.val = k.val + (j.val + 1) by omega]
              dsimp only [k]
              rw [ha, hb, show z₀ + d - (j.val + 1) % d + (j.val + 1) % d = z₀ + d by omega,
                Nat.add_mod_right]
            exact Nat.ModEq.add_right_cancel' j.val hcong
          refine ⟨k, ?_⟩
          dsimp only [c]
          simp only [h1]
          exact congrArg (insert w) (Finset.pair_comm _ _)
      · intro i
        refine ⟨by omega, ?_⟩
        dsimp only [c]
        rw [hidx i]
        congr 1; apply Fin.ext
        have hw := hwalk i.val i.isLt
        have hlt : i.val < d := by omega
        have hcong : (z₀ + d - i.val) + i.val ≡ (idx i).val + i.val [MOD d] := by
          rw [show z₀ + d - i.val + i.val = z₀ + d by omega]
          change (z₀ + d) % d = ((idx i).val + i.val) % d
          rw [hw, Nat.add_mod_right, Nat.mod_eq_of_lt (idx ⟨0, by omega⟩).isLt]
        have hd' := Nat.ModEq.add_right_cancel' i.val hcong
        rw [Nat.ModEq, Nat.mod_eq_of_lt (idx i).isLt] at hd'
        exact hd'
  obtain ⟨c, hc_inj, hc_ne, hc_link, hc_Pold, hrd⟩ := hreorient
  let d' : ℕ := d - r + s
  have hd' : 3 ≤ d' := by omega
  let cyc' : Fin d' → α := fun k =>
    if hk : k.val < s + 1 then Pnew ⟨k.val, by omega⟩
    else c ⟨k.val - s + r, by omega⟩
  have hcyc'_range_c : ∀ k : Fin d, ∃ j : Fin d, c k = cyc j := by
    intro k
    have hmem := (hlink {w, c k, c ⟨(k.val + 1) % d, Nat.mod_lt _ (by omega)⟩}).mp
      ((hc_link _).mpr ⟨k, rfl⟩)
    obtain ⟨j, hj⟩ := hmem
    have h1 : c k ∈ ({w, cyc j, cyc ⟨(j.val + 1) % d, Nat.mod_lt _ (by omega)⟩} : Finset α) := by
      rw [← hj]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1
    rcases h1 with hcw | h1 | h1
    · exact absurd hcw (hc_ne k)
    · exact ⟨j, h1⟩
    · exact ⟨⟨(j.val + 1) % d, Nat.mod_lt _ (by omega)⟩, h1⟩
  have hcyc'_inj : Function.Injective cyc' := by
    intro a b hab
    dsimp only [cyc'] at hab
    by_cases ha : a.val < s + 1 <;> by_cases hb : b.val < s + 1
    · rw [dif_pos ha, dif_pos hb] at hab
      have hval : a.val = b.val := by simpa using congrArg Fin.val (hPnew_inj hab)
      exact Fin.ext hval
    · exfalso
      rw [dif_pos ha, dif_neg hb] at hab
      by_cases ha0 : a.val = 0
      · have h0 : Pnew ⟨a.val, by omega⟩ = c ⟨0, by omega⟩ := by
          obtain ⟨hi, hce⟩ := hc_Pold ⟨0, by omega⟩
          rw [show (⟨a.val, by omega⟩ : Fin (s + 2)) = ⟨0, by omega⟩ from Fin.ext ha0,
            hPnew_start, ← hce]
        rw [h0] at hab
        have hval : 0 = b.val - s + r := by simpa using congrArg Fin.val (hc_inj hab)
        omega
      · obtain ⟨j, hj⟩ := hcyc'_range_c ⟨b.val - s + r, by omega⟩
        exact hPnew_fresh ⟨a.val, by omega⟩ (by dsimp; omega) (by dsimp; omega) j (hab.trans hj)
    · exfalso
      rw [dif_neg ha, dif_pos hb] at hab
      by_cases hb0 : b.val = 0
      · have h0 : Pnew ⟨b.val, by omega⟩ = c ⟨0, by omega⟩ := by
          obtain ⟨hi, hce⟩ := hc_Pold ⟨0, by omega⟩
          rw [show (⟨b.val, by omega⟩ : Fin (s + 2)) = ⟨0, by omega⟩ from Fin.ext hb0,
            hPnew_start, ← hce]
        rw [h0] at hab
        have hval : a.val - s + r = 0 := by simpa using congrArg Fin.val (hc_inj hab)
        omega
      · obtain ⟨j, hj⟩ := hcyc'_range_c ⟨a.val - s + r, by omega⟩
        exact hPnew_fresh ⟨b.val, by omega⟩ (by dsimp; omega) (by dsimp; omega) j (hab.symm.trans hj)
    · rw [dif_neg ha, dif_neg hb] at hab
      have hval : a.val - s + r = b.val - s + r := by simpa using congrArg Fin.val (hc_inj hab)
      exact Fin.ext (by omega)
  have hcyc'_ne : ∀ k : Fin d', cyc' k ≠ w := by
    intro k; dsimp only [cyc']; split_ifs
    · exact hPnew_ne_w _
    · exact hc_ne _
  refine ⟨d', hd', cyc', hcyc'_inj, hcyc'_ne, fun t => ?_⟩
  rw [hS'_iff]
  simp only [← and_assoc, hc_link]
  constructor
  · rintro (⟨⟨k, rfl⟩, hnot⟩ | ⟨i, rfl⟩)
    · have hk_ge : r + 1 ≤ k.val := by
        by_contra hlt; push Not at hlt
        apply hnot ⟨k.val, hlt⟩
        obtain ⟨hi0, h0⟩ := hc_Pold ⟨k.val, by omega⟩
        obtain ⟨hi1, h1⟩ := hc_Pold ⟨k.val + 1, by omega⟩
        have hmod : (k.val + 1) % d = k.val + 1 := Nat.mod_eq_of_lt (by omega)
        simp only [hmod]
        rw [← h0, ← h1]
      refine ⟨⟨k.val - r + s, by omega⟩, ?_⟩
      dsimp only [cyc']
      rw [dif_neg (by omega)]
      have hfst : c ⟨k.val - r + s - s + r, by omega⟩ = c k :=
        congrArg c (Fin.ext (by dsimp; omega))
      rw [hfst]
      by_cases hlast : k.val + 1 = d
      · have hm1 : (k.val - r + s + 1) % d' = 0 := by
          rw [show k.val - r + s + 1 = d' by dsimp [d']; omega, Nat.mod_self]
        have hm2 : (k.val + 1) % d = 0 := by rw [hlast, Nat.mod_self]
        simp only [hm1, hm2, dif_pos (show 0 < s + 1 by omega)]
        obtain ⟨hi0, h0⟩ := hc_Pold ⟨0, by omega⟩
        rw [hPnew_start, ← h0]
      · have hm1 : (k.val - r + s + 1) % d' = k.val - r + s + 1 :=
          Nat.mod_eq_of_lt (by dsimp [d']; omega)
        have hm2 : (k.val + 1) % d = k.val + 1 := Nat.mod_eq_of_lt (by omega)
        simp only [hm1, hm2, dif_neg (show ¬ (k.val - r + s + 1 < s + 1) by omega)]
        have hsnd : c ⟨k.val - r + s + 1 - s + r, by omega⟩ = c ⟨k.val + 1, by omega⟩ :=
          congrArg c (Fin.ext (by dsimp; omega))
        rw [hsnd]
    · refine ⟨⟨i.val, by dsimp [d']; omega⟩, ?_⟩
      dsimp only [cyc']
      rw [dif_pos i.isLt]
      have hmod : (i.val + 1) % d' = i.val + 1 := Nat.mod_eq_of_lt (by dsimp [d']; omega)
      simp only [hmod]
      by_cases hilast : i.val + 1 < s + 1
      · rw [dif_pos hilast]
      · rw [dif_neg hilast]
        have hsnd : c ⟨i.val + 1 - s + r, by omega⟩ = Pnew ⟨i.val + 1, by omega⟩ := by
          obtain ⟨hi1, h1⟩ := hc_Pold ⟨r + 1, by omega⟩
          rw [show (⟨i.val + 1 - s + r, by omega⟩ : Fin d) = ⟨r + 1, hi1⟩ from
            Fin.ext (by dsimp; omega), h1, ← hPnew_end]
          exact congrArg Pnew (Fin.ext (by dsimp; omega))
        rw [hsnd]
  · rintro ⟨k, rfl⟩
    by_cases hk : k.val < s + 1
    · right
      refine ⟨⟨k.val, hk⟩, ?_⟩
      dsimp only [cyc']
      rw [dif_pos hk]
      have hmod : (k.val + 1) % d' = k.val + 1 := Nat.mod_eq_of_lt (by dsimp [d']; omega)
      simp only [hmod]
      by_cases hk1 : k.val + 1 < s + 1
      · rw [dif_pos hk1]
      · rw [dif_neg hk1]
        have hsnd : c ⟨k.val + 1 - s + r, by omega⟩ = Pnew ⟨k.val + 1, by omega⟩ := by
          obtain ⟨hi1, h1⟩ := hc_Pold ⟨r + 1, by omega⟩
          rw [show (⟨k.val + 1 - s + r, by omega⟩ : Fin d) = ⟨r + 1, hi1⟩ from
            Fin.ext (by dsimp; omega), h1, ← hPnew_end]
          exact congrArg Pnew (Fin.ext (by dsimp; omega))
        rw [hsnd]
    · left
      let j : Fin d := ⟨k.val - s + r, by dsimp [d'] at k; omega⟩
      have htri : ({w, cyc' k, cyc' ⟨(k.val + 1) % d', Nat.mod_lt _ (by omega)⟩} : Finset α) =
          {w, c j, c ⟨(j.val + 1) % d, Nat.mod_lt _ (by omega)⟩} := by
        dsimp only [cyc']
        rw [dif_neg hk]
        by_cases hlast : k.val + 1 = d'
        · have hm1 : (k.val + 1) % d' = 0 := by rw [hlast, Nat.mod_self]
          have hm2 : (j.val + 1) % d = 0 := by
            rw [show j.val + 1 = d by dsimp [j, d'] at hlast ⊢; omega, Nat.mod_self]
          simp only [hm1, hm2, dif_pos (show 0 < s + 1 by omega)]
          obtain ⟨hi0, h0⟩ := hc_Pold ⟨0, by omega⟩
          rw [hPnew_start, ← h0]
        · have hm1 : (k.val + 1) % d' = k.val + 1 := Nat.mod_eq_of_lt (by omega)
          have hm2 : (j.val + 1) % d = j.val + 1 := Nat.mod_eq_of_lt (by dsimp [j, d'] at hlast ⊢; omega)
          simp only [hm1, hm2, dif_neg (show ¬ (k.val + 1 < s + 1) by omega)]
          have hsnd : c ⟨k.val + 1 - s + r, by dsimp [d'] at hlast ⊢; omega⟩ =
              c ⟨j.val + 1, by dsimp [j, d'] at hlast ⊢; omega⟩ :=
            congrArg c (Fin.ext (by dsimp [j]; omega))
          rw [hsnd]
      rw [htri]
      refine ⟨⟨j, rfl⟩, fun i heq => ?_⟩
      obtain ⟨hi0, h0⟩ := hc_Pold ⟨i.val, by omega⟩
      obtain ⟨hi1, h1⟩ := hc_Pold ⟨i.val + 1, by omega⟩
      rw [← h0, ← h1] at heq
      have hpair : ({c j, c ⟨(j.val + 1) % d, Nat.mod_lt _ (by omega)⟩} : Finset α) =
          {c ⟨i.val, hi0⟩, c ⟨i.val + 1, hi1⟩} := by
        ext x
        have hx := Finset.ext_iff.mp heq x
        by_cases hxw : x = w
        · subst hxw; simp [Ne.symm (hc_ne _)]
        · simpa [Finset.mem_insert, hxw] using hx
      have hjm : c j ∈ ({c ⟨i.val, hi0⟩, c ⟨i.val + 1, hi1⟩} : Finset α) := by
        rw [← hpair]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hjm
      rcases hjm with hji | hji1
      · have hval : j.val = i.val := by simpa using congrArg Fin.val (hc_inj hji)
        dsimp [j] at hval; omega
      · have hj_eq : j.val = i.val + 1 := by simpa using congrArg Fin.val (hc_inj hji1)
        have hj1m : c ⟨(j.val + 1) % d, Nat.mod_lt _ (by omega)⟩ ∈
            ({c ⟨i.val, hi0⟩, c ⟨i.val + 1, hi1⟩} : Finset α) := by
          rw [← hpair]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj1m
        rcases hj1m with h2 | h2
        · have h2v : (j.val + 1) % d = i.val := by simpa using congrArg Fin.val (hc_inj h2)
          have hji_eq : j.val = r + 1 ∧ i.val = r := by dsimp [j] at hj_eq ⊢; omega
          rw [hji_eq.1, hji_eq.2] at h2v
          by_cases hlt : r + 2 < d
          · rw [Nat.mod_eq_of_lt hlt] at h2v; omega
          · rw [show r + 2 = d by omega, Nat.mod_self] at h2v; omega
        · have h2v : (j.val + 1) % d = i.val + 1 := by simpa using congrArg Fin.val (hc_inj h2)
          rw [← hj_eq] at h2v
          by_cases hlt : j.val + 1 < d
          · rw [Nat.mod_eq_of_lt hlt] at h2v; omega
          · rw [show j.val + 1 = d by omega, Nat.mod_self] at h2v; omega

private lemma isInteriorVertex_of_image_emb {N M' : ℕ} (ι : Fin N ↪ Fin M')
    {S : Finset (Finset (Fin N))} {z : Fin N}
    (h : IsInteriorVertex (S.image (Finset.image ι)) (ι z)) :
    IsInteriorVertex S z := by
  obtain ⟨d, hd, cyc', hcyc'_inj, hcyc'_ne, hlink'⟩ := h
  have hcyc'_range : ∀ k : Fin d, ∃ w : Fin N, ι w = cyc' k := by
    intro k
    have hmem := (hlink' {ι z, cyc' k, cyc' ⟨(k.val + 1) % d, Nat.mod_lt _ (by omega)⟩}).mpr ⟨k, rfl⟩
    obtain ⟨t, _, hteq⟩ := Finset.mem_image.mp hmem.1
    have hck : cyc' k ∈ t.image ι := hteq ▸ by simp
    obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hck
    exact ⟨w, hw⟩
  choose cyc hcyc using hcyc'_range
  refine ⟨d, hd, cyc, fun a b hab => hcyc'_inj (by rw [← hcyc a, ← hcyc b, hab]),
    fun k hkz => hcyc'_ne k (by rw [← hcyc k, hkz]), fun t => ?_⟩
  constructor
  · rintro ⟨ht, hzt⟩
    have hmem : t.image ι ∈ S.image (Finset.image ι) ∧ ι z ∈ t.image ι :=
      ⟨Finset.mem_image_of_mem _ ht, Finset.mem_image_of_mem _ hzt⟩
    obtain ⟨k, hk⟩ := (hlink' (t.image ι)).mp hmem
    refine ⟨k, ?_⟩
    have himg : t.image ι = ({z, cyc k, cyc ⟨(k.val + 1) % d, Nat.mod_lt _ (by omega)⟩} : Finset (Fin N)).image ι := by
      rw [hk, Finset.image_insert, Finset.image_insert, Finset.image_singleton, hcyc k, hcyc _]
    exact Finset.image_injective ι.injective himg
  · rintro ⟨k, rfl⟩
    have himg : ({z, cyc k, cyc ⟨(k.val + 1) % d, Nat.mod_lt _ (by omega)⟩} : Finset (Fin N)).image ι =
        {ι z, cyc' k, cyc' ⟨(k.val + 1) % d, Nat.mod_lt _ (by omega)⟩} := by
      rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton, hcyc k, hcyc _]
    have hmem := (hlink' _).mpr ⟨k, rfl⟩
    rw [← himg] at hmem
    obtain ⟨t', ht', hteq⟩ := Finset.mem_image.mp hmem.1
    have heq := Finset.image_injective ι.injective hteq
    exact ⟨heq ▸ ht', by simp⟩

private lemma isInteriorVertex_to_image_emb {N M' : ℕ} (ι : Fin N ↪ Fin M')
    {S : Finset (Finset (Fin N))} {z : Fin N}
    (h : IsInteriorVertex S z) :
    IsInteriorVertex (S.image (Finset.image ι)) (ι z) := by
  obtain ⟨d, hd, cyc, hcyc_inj, hcyc_ne, hlink⟩ := h
  refine ⟨d, hd, fun k => ι (cyc k), fun a b hab => hcyc_inj (ι.injective hab),
    fun k hkz => hcyc_ne k (ι.injective hkz), fun t' => ?_⟩
  constructor
  · rintro ⟨ht', hzt'⟩
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp ht'
    have hzt : z ∈ t := by
      obtain ⟨w, hwt, hwz⟩ := Finset.mem_image.mp hzt'
      exact (ι.injective hwz) ▸ hwt
    obtain ⟨k, rfl⟩ := (hlink t).mp ⟨ht, hzt⟩
    exact ⟨k, by simp [Finset.image_insert]⟩
  · rintro ⟨k, rfl⟩
    have hmem := (hlink {z, cyc k, cyc ⟨(k.val + 1) % d, Nat.mod_lt _ (by omega)⟩}).mpr ⟨k, rfl⟩
    refine ⟨Finset.mem_image.mpr ⟨_, hmem.1, by simp [Finset.image_insert]⟩, by simp⟩


private abbrev incM (m k' extra : ℕ) : Fin ((m + 2 * k' + extra + k')) ↪ Fin ((m + 2 * k' + extra + k') + 3) :=
  Fin.castLEEmb (Nat.le_add_right _ 3)

private abbrev cu₀ {m k' extra : ℕ} (u : Fin m) : Fin ((m + 2 * k' + extra + k') + 3) := ⟨u.val, by omega⟩
private abbrev cv₀ {m k' extra : ℕ} (v : Fin m) : Fin ((m + 2 * k' + extra + k') + 3) := ⟨v.val, by omega⟩
private abbrev cL₀ {m k' extra : ℕ} (u v : Fin m) (i : Fin (k' + 2)) : Fin ((m + 2 * k' + extra + k') + 3) :=
  incM m k' extra (topBdry (extra := extra) u v i)
private abbrev cR₀ {m k' extra : ℕ} (u v : Fin m) (i : Fin (k' + 2)) : Fin ((m + 2 * k' + extra + k') + 3) :=
  incM m k' extra (botBdry (extra := extra) u v i)
private abbrev cQ₀ {m k' extra : ℕ} (u v : Fin m) (i : Fin (k' + 2)) : Fin ((m + 2 * k' + extra + k') + 3) :=
  incM m k' extra (polyVert (extra := extra) u v i)

private abbrev cTopA₀ {m k' extra : ℕ} (u v : Fin m) (i : Fin k') : Finset (Fin ((m + 2 * k' + extra + k') + 3)) :=
  {cQ₀ (extra := extra) u v ⟨i.val, by omega⟩, cQ₀ (extra := extra) u v ⟨i.val + 1, by omega⟩,
   cL₀ (extra := extra) u v ⟨i.val + 1, by omega⟩}
private abbrev cTopB₀ {m k' extra : ℕ} (u v : Fin m) (i : Fin k') : Finset (Fin ((m + 2 * k' + extra + k') + 3)) :=
  {cQ₀ (extra := extra) u v ⟨i.val + 1, by omega⟩, cL₀ (extra := extra) u v ⟨i.val + 2, by omega⟩,
   cL₀ (extra := extra) u v ⟨i.val + 1, by omega⟩}
private abbrev cBotC₀ {m k' extra : ℕ} (u v : Fin m) (i : Fin k') : Finset (Fin ((m + 2 * k' + extra + k') + 3)) :=
  {cQ₀ (extra := extra) u v ⟨i.val + 1, by omega⟩, cQ₀ (extra := extra) u v ⟨i.val, by omega⟩,
   cR₀ (extra := extra) u v ⟨i.val + 1, by omega⟩}
private abbrev cBotD₀ {m k' extra : ℕ} (u v : Fin m) (i : Fin k') : Finset (Fin ((m + 2 * k' + extra + k') + 3)) :=
  {cQ₀ (extra := extra) u v ⟨i.val + 1, by omega⟩, cR₀ (extra := extra) u v ⟨i.val + 1, by omega⟩,
   cR₀ (extra := extra) u v ⟨i.val + 2, by omega⟩}

private def cTinTop {m k' extra : ℕ} (u v : Fin m) : Finset (Finset (Fin ((m + 2 * k' + extra + k') + 3))) :=
  (Finset.univ.image (cTopA₀ (extra := extra) u v)) ∪ (Finset.univ.image (cTopB₀ (extra := extra) u v))
private def cTinBot {m k' extra : ℕ} (u v : Fin m) : Finset (Finset (Fin ((m + 2 * k' + extra + k') + 3))) :=
  (Finset.univ.image (cBotC₀ (extra := extra) u v)) ∪ (Finset.univ.image (cBotD₀ (extra := extra) u v))
private def cTin {m k' extra : ℕ} (u v : Fin m) : Finset (Finset (Fin ((m + 2 * k' + extra + k') + 3))) :=
  cTinTop (extra := extra) u v ∪ cTinBot (extra := extra) u v

private abbrev cTopC (m k' extra : ℕ) : Fin ((m + 2 * k' + extra + 5)) := ⟨(m + 2 * k' + extra) + 3, by omega⟩
private abbrev cBotC (m k' extra : ℕ) : Fin ((m + 2 * k' + extra + 5)) := ⟨(m + 2 * k' + extra) + 4, by omega⟩
private abbrev cu_n {m k' extra : ℕ} (u : Fin m) : Fin ((m + 2 * k' + extra + 5)) := ⟨u.val, by omega⟩
private abbrev cv_n {m k' extra : ℕ} (v : Fin m) : Fin ((m + 2 * k' + extra + 5)) := ⟨v.val, by omega⟩
private abbrev cL_n {m k' extra : ℕ} (u v : Fin m) (i : Fin (k' + 2)) : Fin ((m + 2 * k' + extra + 5)) :=
  if i.val = 0 then cu_n (k' := k') (extra := extra) u else if i.val = k' + 1 then cv_n (k' := k') (extra := extra) v else ⟨m + (i.val - 1), by omega⟩
private abbrev cR_n {m k' extra : ℕ} (u v : Fin m) (i : Fin (k' + 2)) : Fin ((m + 2 * k' + extra + 5)) :=
  if i.val = 0 then cu_n (k' := k') (extra := extra) u else if i.val = k' + 1 then cv_n (k' := k') (extra := extra) v else ⟨m + k' + (i.val - 1), by omega⟩
private abbrev cOuter_n (m k' extra : ℕ) : Finset (Fin ((m + 2 * k' + extra + 5))) :=
  {⟨(m + 2 * k' + extra), by omega⟩, ⟨(m + 2 * k' + extra) + 1, by omega⟩, ⟨(m + 2 * k' + extra) + 2, by omega⟩}

private def cRemap {m k' extra : ℕ} (u : Fin m) (w : Fin ((m + 2 * k' + extra + k') + 3)) : Fin ((m + 2 * k' + extra + 5)) :=
  if h1 : w.val < (m + 2 * k' + extra) then ⟨w.val, by omega⟩
  else if h2 : (m + 2 * k' + extra + k') ≤ w.val then ⟨(m + 2 * k' + extra) + (w.val - (m + 2 * k' + extra + k')), by have := w.isLt; omega⟩
  else cu_n (k' := k') (extra := extra) u

private def cUnmap {m k' extra : ℕ} (u : Fin m) (z : Fin ((m + 2 * k' + extra + 5))) : Fin ((m + 2 * k' + extra + k') + 3) :=
  if h1 : z.val < (m + 2 * k' + extra) then ⟨z.val, by omega⟩
  else if h2 : z.val < (m + 2 * k' + extra) + 3 then ⟨(m + 2 * k' + extra + k') + (z.val - (m + 2 * k' + extra)), by omega⟩
  else cu₀ (k' := k') (extra := extra) u

private def cTtop_n {m k' extra : ℕ} (u v : Fin m) : Finset (Finset (Fin ((m + 2 * k' + extra + 5)))) :=
  insert ({cTopC m k' extra, cu_n (k' := k') (extra := extra) u, cv_n (k' := k') (extra := extra) v} : Finset _)
    (Finset.univ.image fun i : Fin (k' + 1) =>
      ({cTopC m k' extra, cL_n (extra := extra) u v ⟨i.val, by omega⟩, cL_n (extra := extra) u v ⟨i.val + 1, by omega⟩} : Finset _))

private def cTbot_n {m k' extra : ℕ} (u v : Fin m) : Finset (Finset (Fin ((m + 2 * k' + extra + 5)))) :=
  insert ({cBotC m k' extra, cu_n (k' := k') (extra := extra) u, cv_n (k' := k') (extra := extra) v} : Finset _)
    (Finset.univ.image fun i : Fin (k' + 1) =>
      ({cBotC m k' extra, cR_n (extra := extra) u v ⟨i.val, by omega⟩, cR_n (extra := extra) u v ⟨i.val + 1, by omega⟩} : Finset _))

private lemma cL₀_val {m k' extra : ℕ} (u v : Fin m) (i : Fin (k' + 2)) :
    (cL₀ (extra := extra) u v i).val =
      if i.val = 0 then u.val else if i.val = k' + 1 then v.val else m + (i.val - 1) := by
  simp only [cL₀, incM, topBdry, Fin.castLEEmb_apply, Fin.val_castLE]
  split_ifs <;> rfl

private lemma cR₀_val {m k' extra : ℕ} (u v : Fin m) (i : Fin (k' + 2)) :
    (cR₀ (extra := extra) u v i).val =
      if i.val = 0 then u.val else if i.val = k' + 1 then v.val else m + k' + (i.val - 1) := by
  simp only [cR₀, incM, botBdry, Fin.castLEEmb_apply, Fin.val_castLE]
  split_ifs <;> rfl

private lemma cQ₀_val {m k' extra : ℕ} (u v : Fin m) (i : Fin (k' + 2)) :
    (cQ₀ (extra := extra) u v i).val =
      if i.val = 0 then u.val else if i.val = k' + 1 then v.val else (m + 2 * k' + extra) + (i.val - 1) := by
  simp only [cQ₀, incM, polyVert, Fin.castLEEmb_apply, Fin.val_castLE]
  split_ifs <;> rfl

private lemma cL_n_val {m k' extra : ℕ} (u v : Fin m) (i : Fin (k' + 2)) :
    (cL_n (extra := extra) u v i).val =
      if i.val = 0 then u.val else if i.val = k' + 1 then v.val else m + (i.val - 1) := by
  dsimp only [cL_n]; split_ifs <;> rfl

private lemma cR_n_val {m k' extra : ℕ} (u v : Fin m) (i : Fin (k' + 2)) :
    (cR_n (extra := extra) u v i).val =
      if i.val = 0 then u.val else if i.val = k' + 1 then v.val else m + k' + (i.val - 1) := by
  dsimp only [cR_n]; split_ifs <;> rfl

private lemma cL_n_inj {m k' extra : ℕ} {u v : Fin m} (huv : u ≠ v) :
    Function.Injective (cL_n (k' := k') (extra := extra) u v) := fun a b h => by
  have hv := congrArg Fin.val h; rw [cL_n_val, cL_n_val] at hv
  have huv_val : u.val ≠ v.val := fun he => huv (Fin.ext he)
  have := u.isLt; have := v.isLt; split_ifs at hv <;> apply Fin.ext <;> omega

private lemma cR_n_inj {m k' extra : ℕ} {u v : Fin m} (huv : u ≠ v) :
    Function.Injective (cR_n (k' := k') (extra := extra) u v) := fun a b h => by
  have hv := congrArg Fin.val h; rw [cR_n_val, cR_n_val] at hv
  have huv_val : u.val ≠ v.val := fun he => huv (Fin.ext he)
  have := u.isLt; have := v.isLt; split_ifs at hv <;> apply Fin.ext <;> omega

private lemma cUnmap_cRemap {m k' extra : ℕ} (u : Fin m) (w : Fin ((m + 2 * k' + extra + k') + 3))
    (hw : w.val < (m + 2 * k' + extra) ∨ (m + 2 * k' + extra + k') ≤ w.val) :
    cUnmap (k' := k') (extra := extra) u (cRemap (k' := k') (extra := extra) u w) = w := by
  rcases hw with h1 | h2
  · have hr : cRemap (k' := k') (extra := extra) u w = ⟨w.val, by omega⟩ := by
      dsimp only [cRemap]; rw [dif_pos h1]
    rw [hr]; apply Fin.ext; dsimp only [cUnmap]; rw [dif_pos h1]
  · have h1 : ¬ w.val < (m + 2 * k' + extra) := by omega
    have hr : cRemap (k' := k') (extra := extra) u w =
        ⟨(m + 2 * k' + extra) + (w.val - (m + 2 * k' + extra + k')), by have := w.isLt; omega⟩ := by
      dsimp only [cRemap]; rw [dif_neg h1, dif_pos h2]
    rw [hr]; apply Fin.ext; dsimp only [cUnmap]
    rw [dif_neg (by omega), dif_pos (by have := w.isLt; omega)]; dsimp; omega

private lemma cRemap_cUnmap {m k' extra : ℕ} (u : Fin m) (z : Fin ((m + 2 * k' + extra + 5)))
    (hz : z.val < (m + 2 * k' + extra) + 3) :
    cRemap (k' := k') (extra := extra) u (cUnmap (k' := k') (extra := extra) u z) = z := by
  by_cases h1 : z.val < (m + 2 * k' + extra)
  · have hu : cUnmap (k' := k') (extra := extra) u z = ⟨z.val, by omega⟩ := by
      dsimp only [cUnmap]; rw [dif_pos h1]
    rw [hu]; apply Fin.ext; dsimp only [cRemap]; rw [dif_pos h1]
  · have hu : cUnmap (k' := k') (extra := extra) u z =
        ⟨(m + 2 * k' + extra + k') + (z.val - (m + 2 * k' + extra)), by omega⟩ := by
      dsimp only [cUnmap]; rw [dif_neg h1, dif_pos hz]
    rw [hu]; apply Fin.ext; dsimp only [cRemap]
    rw [dif_neg (by omega), dif_pos (by omega)]; dsimp; omega

private lemma cRemap_lt {m k' extra : ℕ} (u : Fin m) (w : Fin ((m + 2 * k' + extra + k') + 3))
    (hw : w.val < (m + 2 * k' + extra) ∨ (m + 2 * k' + extra + k') ≤ w.val) :
    (cRemap (k' := k') (extra := extra) u w).val < (m + 2 * k' + extra) + 3 := by
  dsimp only [cRemap]
  rcases hw with h1 | h2
  · rw [dif_pos h1]; dsimp; omega
  · rw [dif_neg (by omega), dif_pos h2]; dsimp; have := w.isLt; omega

private lemma cRemap_L₀ {m k' extra : ℕ} (u v : Fin m) (i : Fin (k' + 2)) :
    cRemap (k' := k') (extra := extra) u (cL₀ (extra := extra) u v i) = cL_n (extra := extra) u v i := by
  apply Fin.ext
  have hlt : (cL₀ (extra := extra) u v i).val < (m + 2 * k' + extra) := by
    rw [cL₀_val]; have := u.isLt; have := v.isLt; split_ifs <;> omega
  dsimp only [cRemap]; rw [dif_pos hlt, cL₀_val, cL_n_val]

private lemma cRemap_R₀ {m k' extra : ℕ} (u v : Fin m) (i : Fin (k' + 2)) :
    cRemap (k' := k') (extra := extra) u (cR₀ (extra := extra) u v i) = cR_n (extra := extra) u v i := by
  apply Fin.ext
  have hlt : (cR₀ (extra := extra) u v i).val < (m + 2 * k' + extra) := by
    rw [cR₀_val]; have := u.isLt; have := v.isLt; split_ifs <;> omega
  dsimp only [cRemap]; rw [dif_pos hlt, cR₀_val, cR_n_val]

private lemma cOuter_remap {m k' extra : ℕ} (u : Fin m) :
    (outerTri ((m + 2 * k' + extra + k'))).image (cRemap (k' := k') (extra := extra) u) = cOuter_n m k' extra := by
  ext z
  simp only [outerTri, cOuter_n, Finset.image_insert, Finset.image_singleton,
    Finset.mem_insert, Finset.mem_singleton]
  have hA : cRemap (k' := k') (extra := extra) u (vA ((m + 2 * k' + extra + k'))) = ⟨(m + 2 * k' + extra), by omega⟩ := by
    apply Fin.ext; dsimp [cRemap, vA]; rw [dif_neg (by omega), dif_pos le_rfl]; dsimp; omega
  have hB : cRemap (k' := k') (extra := extra) u (vB ((m + 2 * k' + extra + k'))) = ⟨(m + 2 * k' + extra) + 1, by omega⟩ := by
    apply Fin.ext; dsimp [cRemap, vB]; rw [dif_neg (by omega), dif_pos (by omega)]; dsimp; omega
  have hC : cRemap (k' := k') (extra := extra) u (vC ((m + 2 * k' + extra + k'))) = ⟨(m + 2 * k' + extra) + 2, by omega⟩ := by
    apply Fin.ext; dsimp [cRemap, vC]; rw [dif_neg (by omega), dif_pos (by omega)]; dsimp; omega
  rw [hA, hB, hC]

private lemma fin_inj_of_lt_ne {d : ℕ} {α : Type*} {f : Fin d → α}
    (h : ∀ a b : Fin d, a.val < b.val → f a ≠ f b) : Function.Injective f := by
  intro a b hab
  rcases lt_trichotomy a.val b.val with hlt | heq | hgt
  · exact absurd hab (h a b hlt)
  · exact Fin.ext heq
  · exact absurd hab.symm (h b a hgt)

private lemma corridor_Tin_iff {m k' extra : ℕ} (hk' : 1 ≤ k') {u v : Fin m} (huv : u ≠ v)
    {T₀ : Finset (Finset (Fin ((m + 2 * k' + extra + k') + 3)))}
    (hTin_sub : cTin (extra := extra) u v ⊆ T₀)
    (hsphere₀ : IsSphereTriangulation ((m + 2 * k' + extra + k') + 3) (insert (outerTri ((m + 2 * k' + extra + k'))) T₀)) :
    ∀ t : Finset (Fin ((m + 2 * k' + extra + k') + 3)),
      t ∈ cTin (extra := extra) u v ↔
        (t ∈ insert (outerTri ((m + 2 * k' + extra + k'))) T₀ ∧
          ∃ r : Fin k', cQ₀ (extra := extra) u v ⟨r.val + 1, by omega⟩ ∈ t) := by
  intro t; constructor
  · intro ht
    refine ⟨Finset.mem_insert_of_mem (hTin_sub ht), ?_⟩
    rcases Finset.mem_union.mp ht with ht_top | ht_bot
    · rcases Finset.mem_union.mp ht_top with hA | hB
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA; exact ⟨i, by simp [cTopA₀]⟩
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hB; exact ⟨i, by simp [cTopB₀]⟩
    · rcases Finset.mem_union.mp ht_bot with hC | hD
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hC; exact ⟨i, by simp [cBotC₀]⟩
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hD; exact ⟨i, by simp [cBotD₀]⟩
  · rintro ⟨htS₀, r, hqr⟩
    let qr := cQ₀ (k' := k') (extra := extra) u v ⟨r.val + 1, by omega⟩
    obtain ⟨d₂, hd₂, cyc₂, hcyc₂_inj, hcyc₂_ne, hlink₂⟩ := hsphere₀.2.1 qr
    have hu_lt := u.isLt; have hv_lt := v.isLt
    have huv_val : u.val ≠ v.val := fun he => huv (Fin.ext he)
    by_cases hrlast : r.val + 1 < k'
    · let cyc₁ : Fin 6 → Fin ((m + 2 * k' + extra + k') + 3) := fun a =>
        if a.val = 0 then cQ₀ (extra := extra) u v ⟨r.val, by omega⟩
        else if a.val = 1 then cR₀ (extra := extra) u v ⟨r.val + 1, by omega⟩
        else if a.val = 2 then cR₀ (extra := extra) u v ⟨r.val + 2, by omega⟩
        else if a.val = 3 then cQ₀ (extra := extra) u v ⟨r.val + 2, by omega⟩
        else if a.val = 4 then cL₀ (extra := extra) u v ⟨r.val + 2, by omega⟩
        else cL₀ (extra := extra) u v ⟨r.val + 1, by omega⟩
      have hval_cyc : ∀ a : Fin 6, (cyc₁ a).val =
          if a.val = 0 then (if r.val = 0 then u.val else (m + 2 * k' + extra) + (r.val - 1))
          else if a.val = 1 then m + k' + r.val
          else if a.val = 2 then m + k' + (r.val + 1)
          else if a.val = 3 then (m + 2 * k' + extra) + (r.val + 1)
          else if a.val = 4 then m + (r.val + 1)
          else m + r.val := by
        intro a; fin_cases a <;> simp only [cyc₁, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk,
          Nat.reduceEqDiff, ↓reduceIte]
        · rw [cQ₀_val]; dsimp; split_ifs <;> omega
        · rw [cR₀_val]; dsimp; split_ifs <;> omega
        · rw [cR₀_val]; dsimp; split_ifs <;> omega
        · rw [cQ₀_val]; dsimp; split_ifs <;> omega
        · rw [cL₀_val]; dsimp; split_ifs <;> omega
        · rw [cL₀_val]; dsimp; split_ifs <;> omega
      have hcyc₁_inj : Function.Injective cyc₁ := fin_inj_of_lt_ne fun a b hab heq => by
        have hv := congrArg Fin.val heq; rw [hval_cyc a, hval_cyc b] at hv
        fin_cases a <;> fin_cases b <;> simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte] at hab hv <;> (try split_ifs at hv) <;> omega
      have hcyc₁_ne : ∀ a : Fin 6, cyc₁ a ≠ qr := fun a h => by
        have hv := congrArg Fin.val h; rw [hval_cyc a, cQ₀_val] at hv
        dsimp at hv; split_ifs at hv <;> omega
      have hcyc₁_tris : ∀ a : Fin 6,
          ({qr, cyc₁ a, cyc₁ ⟨(a.val + 1) % 6, Nat.mod_lt _ (by omega)⟩} : Finset _) ∈ cTin (extra := extra) u v := by
        intro a; fin_cases a
        · exact Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, by simp [cBotC₀, qr, cyc₁]⟩))
        · exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, by simp [cBotD₀, qr, cyc₁]⟩))
        · refine Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨⟨r.val + 1, hrlast⟩, Finset.mem_univ _, ?_⟩))
          simp only [cBotC₀, qr, cyc₁, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk, Nat.reduceAdd, Nat.reduceEqDiff, Nat.reduceMod, ↓reduceIte]; try (ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
        · refine Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨⟨r.val + 1, hrlast⟩, Finset.mem_univ _, ?_⟩))
          simp only [cTopA₀, qr, cyc₁, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk, Nat.reduceAdd, Nat.reduceEqDiff, Nat.reduceMod, ↓reduceIte]; try (ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
        · refine Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, ?_⟩))
          simp only [cTopB₀, qr, cyc₁, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk, Nat.reduceAdd, Nat.reduceEqDiff, Nat.reduceMod, ↓reduceIte]; try (ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
        · refine Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, ?_⟩))
          simp only [cTopA₀, qr, cyc₁, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk, Nat.reduceAdd, Nat.reduceEqDiff, Nat.reduceMod, ↓reduceIte]; try (ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
      have hsub : ∀ a : Fin 6, ∃ j : Fin d₂,
          ({cyc₁ a, cyc₁ ⟨(a.val + 1) % 6, Nat.mod_lt _ (by omega)⟩} : Finset _) =
          {cyc₂ j, cyc₂ ⟨(j.val + 1) % d₂, Nat.mod_lt _ (by omega)⟩} := by
        intro a
        obtain ⟨j, hj⟩ := (hlink₂ _).mp ⟨Finset.mem_insert_of_mem (hTin_sub (hcyc₁_tris a)), by simp⟩
        refine ⟨j, ?_⟩; ext x; have hx := Finset.ext_iff.mp hj x
        by_cases hxq : x = qr
        · subst hxq; simp [Ne.symm (hcyc₁_ne _), Ne.symm (hcyc₂_ne _)]
        · simp only [Finset.mem_insert, Finset.mem_singleton, hxq, false_or] at hx ⊢; exact hx
      have heq_cyc := subcycle_eq_cycle (by omega) hd₂ hcyc₁_inj hcyc₂_inj hsub
      obtain ⟨j, rfl⟩ := (hlink₂ t).mp ⟨htS₀, hqr⟩
      obtain ⟨a, ha⟩ := heq_cyc j
      have ht_eq : ({qr, cyc₂ j, cyc₂ ⟨(j.val + 1) % d₂, Nat.mod_lt _ (by omega)⟩} : Finset _) =
          {qr, cyc₁ a, cyc₁ ⟨(a.val + 1) % 6, Nat.mod_lt _ (by omega)⟩} := by
        exact congrArg (insert qr) ha
      rw [ht_eq]; exact hcyc₁_tris a
    · have hreq : r.val + 1 = k' := by omega
      let cyc₁ : Fin 4 → Fin ((m + 2 * k' + extra + k') + 3) := fun a =>
        if a.val = 0 then cQ₀ (extra := extra) u v ⟨r.val, by omega⟩
        else if a.val = 1 then cR₀ (extra := extra) u v ⟨r.val + 1, by omega⟩
        else if a.val = 2 then cv₀ (k' := k') (extra := extra) v
        else cL₀ (extra := extra) u v ⟨r.val + 1, by omega⟩
      have hval_cyc : ∀ a : Fin 4, (cyc₁ a).val =
          if a.val = 0 then (if r.val = 0 then u.val else (m + 2 * k' + extra) + (r.val - 1))
          else if a.val = 1 then m + k' + r.val
          else if a.val = 2 then v.val
          else m + r.val := by
        intro a; fin_cases a <;> simp only [cyc₁, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk,
          Nat.reduceEqDiff, ↓reduceIte]
        · rw [cQ₀_val]; dsimp; split_ifs <;> omega
        · rw [cR₀_val]; dsimp; split_ifs <;> omega
        · rw [cL₀_val]; dsimp; split_ifs <;> omega
      have hcyc₁_inj : Function.Injective cyc₁ := fin_inj_of_lt_ne fun a b hab heq => by
        have hv := congrArg Fin.val heq; rw [hval_cyc a, hval_cyc b] at hv
        fin_cases a <;> fin_cases b <;> simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte] at hab hv <;> (try split_ifs at hv) <;> omega
      have hcyc₁_ne : ∀ a : Fin 4, cyc₁ a ≠ qr := fun a h => by
        have hv := congrArg Fin.val h; rw [hval_cyc a, cQ₀_val] at hv
        dsimp at hv; split_ifs at hv <;> omega
      have hRv : cR₀ (extra := extra) u v ⟨r.val + 2, by omega⟩ = cv₀ (k' := k') (extra := extra) v := by
        apply Fin.ext; rw [cR₀_val]; dsimp; split_ifs <;> omega
      have hLv : cL₀ (extra := extra) u v ⟨r.val + 2, by omega⟩ = cv₀ (k' := k') (extra := extra) v := by
        apply Fin.ext; rw [cL₀_val]; dsimp; split_ifs <;> omega
      have hcyc₁_tris : ∀ a : Fin 4,
          ({qr, cyc₁ a, cyc₁ ⟨(a.val + 1) % 4, Nat.mod_lt _ (by omega)⟩} : Finset _) ∈ cTin (extra := extra) u v := by
        intro a; fin_cases a
        · exact Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, by simp [cBotC₀, qr, cyc₁]⟩))
        · exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, by simp [cBotD₀, qr, cyc₁, hRv]⟩))
        · refine Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, ?_⟩))
          simp only [cTopB₀, qr, cyc₁, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk, Nat.reduceAdd, Nat.reduceEqDiff, Nat.reduceMod, ↓reduceIte]; rw [hLv]; try (ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
        · refine Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, ?_⟩))
          simp only [cTopA₀, qr, cyc₁, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk, Nat.reduceAdd, Nat.reduceEqDiff, Nat.reduceMod, ↓reduceIte]; try (ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
      have hsub : ∀ a : Fin 4, ∃ j : Fin d₂,
          ({cyc₁ a, cyc₁ ⟨(a.val + 1) % 4, Nat.mod_lt _ (by omega)⟩} : Finset _) =
          {cyc₂ j, cyc₂ ⟨(j.val + 1) % d₂, Nat.mod_lt _ (by omega)⟩} := by
        intro a
        obtain ⟨j, hj⟩ := (hlink₂ _).mp ⟨Finset.mem_insert_of_mem (hTin_sub (hcyc₁_tris a)), by simp⟩
        refine ⟨j, ?_⟩; ext x; have hx := Finset.ext_iff.mp hj x
        by_cases hxq : x = qr
        · subst hxq; simp [Ne.symm (hcyc₁_ne _), Ne.symm (hcyc₂_ne _)]
        · simp only [Finset.mem_insert, Finset.mem_singleton, hxq, false_or] at hx ⊢; exact hx
      have heq_cyc := subcycle_eq_cycle (by omega) hd₂ hcyc₁_inj hcyc₂_inj hsub
      obtain ⟨j, rfl⟩ := (hlink₂ t).mp ⟨htS₀, hqr⟩
      obtain ⟨a, ha⟩ := heq_cyc j
      have ht_eq : ({qr, cyc₂ j, cyc₂ ⟨(j.val + 1) % d₂, Nat.mod_lt _ (by omega)⟩} : Finset _) =
          {qr, cyc₁ a, cyc₁ ⟨(a.val + 1) % 4, Nat.mod_lt _ (by omega)⟩} := by
        exact congrArg (insert qr) ha
      rw [ht_eq]; exact hcyc₁_tris a

private lemma corridor_Tin_card {m k' extra : ℕ} {u v : Fin m} (huv : u ≠ v) :
    (cTin (k' := k') (extra := extra) u v).card = 4 * k' := by
  have hu_lt := u.isLt; have hv_lt := v.isLt
  have huv_val : u.val ≠ v.val := fun he => huv (Fin.ext he)
  have hA_inj : Function.Injective (cTopA₀ (k' := k') (extra := extra) u v) := fun i j hij => by
    have hmem : cL₀ (extra := extra) u v ⟨i.val + 1, by omega⟩ ∈ cTopA₀ (extra := extra) u v j := hij ▸ by simp [cTopA₀]
    simp only [cTopA₀, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h
    · have hv := congrArg Fin.val h; rw [cL₀_val, cQ₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
    · have hv := congrArg Fin.val h; rw [cL₀_val, cQ₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
    · have hv := congrArg Fin.val h; rw [cL₀_val, cL₀_val] at hv; dsimp at hv; split_ifs at hv <;> apply Fin.ext <;> omega
  have hB_inj : Function.Injective (cTopB₀ (k' := k') (extra := extra) u v) := fun i j hij => by
    have hmem : cQ₀ (extra := extra) u v ⟨i.val + 1, by omega⟩ ∈ cTopB₀ (extra := extra) u v j := hij ▸ by simp [cTopB₀]
    simp only [cTopB₀, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h
    · have hv := congrArg Fin.val h; rw [cQ₀_val, cQ₀_val] at hv; dsimp at hv; split_ifs at hv <;> apply Fin.ext <;> omega
    · have hv := congrArg Fin.val h; rw [cQ₀_val, cL₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
    · have hv := congrArg Fin.val h; rw [cQ₀_val, cL₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
  have hC_inj : Function.Injective (cBotC₀ (k' := k') (extra := extra) u v) := fun i j hij => by
    have hmem : cR₀ (extra := extra) u v ⟨i.val + 1, by omega⟩ ∈ cBotC₀ (extra := extra) u v j := hij ▸ by simp [cBotC₀]
    simp only [cBotC₀, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h
    · have hv := congrArg Fin.val h; rw [cR₀_val, cQ₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
    · have hv := congrArg Fin.val h; rw [cR₀_val, cQ₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
    · have hv := congrArg Fin.val h; rw [cR₀_val, cR₀_val] at hv; dsimp at hv; split_ifs at hv <;> apply Fin.ext <;> omega
  have hD_inj : Function.Injective (cBotD₀ (k' := k') (extra := extra) u v) := fun i j hij => by
    have hmem : cQ₀ (extra := extra) u v ⟨i.val + 1, by omega⟩ ∈ cBotD₀ (extra := extra) u v j := hij ▸ by simp [cBotD₀]
    simp only [cBotD₀, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h
    · have hv := congrArg Fin.val h; rw [cQ₀_val, cQ₀_val] at hv; dsimp at hv; split_ifs at hv <;> apply Fin.ext <;> omega
    · have hv := congrArg Fin.val h; rw [cQ₀_val, cR₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
    · have hv := congrArg Fin.val h; rw [cQ₀_val, cR₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
  have hAB_disj : Disjoint (Finset.univ.image (cTopA₀ (k' := k') (extra := extra) u v))
      (Finset.univ.image (cTopB₀ (k' := k') (extra := extra) u v)) := by
    rw [Finset.disjoint_left]; intro t htA htB
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp htA
    obtain ⟨j, _, heq⟩ := Finset.mem_image.mp htB
    have hmem : cQ₀ (extra := extra) u v ⟨i.val, by omega⟩ ∈ cTopB₀ (extra := extra) u v j := heq ▸ by simp [cTopA₀]
    simp only [cTopB₀, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h
    · have hv := congrArg Fin.val h; rw [cQ₀_val, cQ₀_val] at hv; dsimp at hv; split_ifs at hv
      all_goals try omega
      have hmem2 : cQ₀ (extra := extra) u v ⟨i.val + 1, by omega⟩ ∈ cTopB₀ (extra := extra) u v j := heq ▸ by simp [cTopA₀]
      simp only [cTopB₀, Finset.mem_insert, Finset.mem_singleton] at hmem2
      rcases hmem2 with h2 | h2 | h2
      · have hv2 := congrArg Fin.val h2; rw [cQ₀_val, cQ₀_val] at hv2; dsimp at hv2; split_ifs at hv2 <;> omega
      · have hv2 := congrArg Fin.val h2; rw [cQ₀_val, cL₀_val] at hv2; dsimp at hv2; split_ifs at hv2 <;> omega
      · have hv2 := congrArg Fin.val h2; rw [cQ₀_val, cL₀_val] at hv2; dsimp at hv2; split_ifs at hv2 <;> omega
    · have hv := congrArg Fin.val h; rw [cQ₀_val, cL₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
    · have hv := congrArg Fin.val h; rw [cQ₀_val, cL₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
  have hCD_disj : Disjoint (Finset.univ.image (cBotC₀ (k' := k') (extra := extra) u v))
      (Finset.univ.image (cBotD₀ (k' := k') (extra := extra) u v)) := by
    rw [Finset.disjoint_left]; intro t htC htD
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp htC
    obtain ⟨j, _, heq⟩ := Finset.mem_image.mp htD
    have hmem : cQ₀ (extra := extra) u v ⟨i.val, by omega⟩ ∈ cBotD₀ (extra := extra) u v j := heq ▸ by simp [cBotC₀]
    simp only [cBotD₀, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h
    · have hv := congrArg Fin.val h; rw [cQ₀_val, cQ₀_val] at hv; dsimp at hv; split_ifs at hv
      all_goals try omega
      have hmem2 : cQ₀ (extra := extra) u v ⟨i.val + 1, by omega⟩ ∈ cBotD₀ (extra := extra) u v j := heq ▸ by simp [cBotC₀]
      simp only [cBotD₀, Finset.mem_insert, Finset.mem_singleton] at hmem2
      rcases hmem2 with h2 | h2 | h2
      · have hv2 := congrArg Fin.val h2; rw [cQ₀_val, cQ₀_val] at hv2; dsimp at hv2; split_ifs at hv2 <;> omega
      · have hv2 := congrArg Fin.val h2; rw [cQ₀_val, cR₀_val] at hv2; dsimp at hv2; split_ifs at hv2 <;> omega
      · have hv2 := congrArg Fin.val h2; rw [cQ₀_val, cR₀_val] at hv2; dsimp at hv2; split_ifs at hv2 <;> omega
    · have hv := congrArg Fin.val h; rw [cQ₀_val, cR₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
    · have hv := congrArg Fin.val h; rw [cQ₀_val, cR₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
  have hTB_disj : Disjoint (cTinTop (k' := k') (extra := extra) u v) (cTinBot (k' := k') (extra := extra) u v) := by
    rw [Finset.disjoint_left]; intro t htT htB
    have hasL : ∃ i : Fin k', cL₀ (extra := extra) u v ⟨i.val + 1, by omega⟩ ∈ t := by
      rcases Finset.mem_union.mp htT with hA | hB
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA; exact ⟨i, by simp [cTopA₀]⟩
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hB; exact ⟨i, by simp [cTopB₀]⟩
    obtain ⟨i, hiL⟩ := hasL
    rcases Finset.mem_union.mp htB with hC | hD
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hC
      simp only [cBotC₀, Finset.mem_insert, Finset.mem_singleton] at hiL
      rcases hiL with h | h | h
      · have hv := congrArg Fin.val h; rw [cL₀_val, cQ₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
      · have hv := congrArg Fin.val h; rw [cL₀_val, cQ₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
      · have hv := congrArg Fin.val h; rw [cL₀_val, cR₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hD
      simp only [cBotD₀, Finset.mem_insert, Finset.mem_singleton] at hiL
      rcases hiL with h | h | h
      · have hv := congrArg Fin.val h; rw [cL₀_val, cQ₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
      · have hv := congrArg Fin.val h; rw [cL₀_val, cR₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
      · have hv := congrArg Fin.val h; rw [cL₀_val, cR₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
  rw [cTin, Finset.card_union_of_disjoint hTB_disj, cTinTop, Finset.card_union_of_disjoint hAB_disj,
    cTinBot, Finset.card_union_of_disjoint hCD_disj,
    Finset.card_image_of_injective _ hA_inj, Finset.card_image_of_injective _ hB_inj,
    Finset.card_image_of_injective _ hC_inj, Finset.card_image_of_injective _ hD_inj,
    Finset.card_univ, Fintype.card_fin]
  omega

private abbrev cι₀ (m k' extra : ℕ) : Fin ((m + 2 * k' + extra + k') + 3) ↪ Fin ((m + 2 * k' + extra + k') + 5) :=
  Fin.castLEEmb (by omega)

private def cι_n {m k' extra : ℕ} (u : Fin m) : Fin ((m + 2 * k' + extra + 5)) ↪ Fin ((m + 2 * k' + extra + k') + 5) :=
  ⟨fun z =>
    if h1 : z.val < (m + 2 * k' + extra) + 3 then cι₀ m k' extra (cUnmap (k' := k') (extra := extra) u z)
    else if z.val = (m + 2 * k' + extra) + 3 then ⟨(m + 2 * k' + extra + k') + 3, by omega⟩
    else ⟨(m + 2 * k' + extra + k') + 4, by omega⟩,
   fun a b hab => by
    have hv := congrArg Fin.val hab
    dsimp only at hv
    by_cases ha : a.val < (m + 2 * k' + extra) + 3 <;> by_cases hb : b.val < (m + 2 * k' + extra) + 3
    · rw [dif_pos ha, dif_pos hb] at hv; simp only [cι₀, Fin.castLEEmb_apply, Fin.val_castLE] at hv
      rw [← cRemap_cUnmap (k' := k') (extra := extra) u a ha, ← cRemap_cUnmap (k' := k') (extra := extra) u b hb, show cUnmap (k' := k') (extra := extra) u a = cUnmap (k' := k') (extra := extra) u b from Fin.ext hv]
    · exfalso; rw [dif_pos ha, dif_neg hb] at hv; simp only [cι₀, Fin.castLEEmb_apply, Fin.val_castLE] at hv
      have := (cUnmap (k' := k') (extra := extra) u a).isLt; split_ifs at hv <;> dsimp at hv <;> omega
    · exfalso; rw [dif_neg ha, dif_pos hb] at hv; simp only [cι₀, Fin.castLEEmb_apply, Fin.val_castLE] at hv
      have := (cUnmap (k' := k') (extra := extra) u b).isLt; split_ifs at hv <;> dsimp at hv <;> omega
    · rw [dif_neg ha, dif_neg hb] at hv
      have haN := a.isLt; have hbN := b.isLt
      split_ifs at hv <;> dsimp at hv <;> apply Fin.ext <;> omega⟩

private lemma cι₀_val {m k' extra : ℕ} (w : Fin ((m + 2 * k' + extra + k') + 3)) :
    (cι₀ m k' extra w).val = w.val := rfl

private lemma cι_n_apply {m k' extra : ℕ} (u : Fin m) (z : Fin ((m + 2 * k' + extra + 5))) :
    cι_n (k' := k') (extra := extra) u z =
      if h1 : z.val < (m + 2 * k' + extra) + 3 then cι₀ m k' extra (cUnmap (k' := k') (extra := extra) u z)
      else if z.val = (m + 2 * k' + extra) + 3 then ⟨(m + 2 * k' + extra + k') + 3, by omega⟩
      else ⟨(m + 2 * k' + extra + k') + 4, by omega⟩ := rfl

private lemma cι_n_remap {m k' extra : ℕ} (u : Fin m) (w : Fin ((m + 2 * k' + extra + k') + 3))
    (hw : w.val < (m + 2 * k' + extra) ∨ (m + 2 * k' + extra + k') ≤ w.val) :
    cι_n u (cRemap (k' := k') (extra := extra) u w) = cι₀ m k' extra w := by
  rw [cι_n_apply, dif_pos (cRemap_lt u w hw), cUnmap_cRemap (k' := k') (extra := extra) u w hw]

private lemma cι_n_ctop {m k' extra : ℕ} (u : Fin m) :
    cι_n (k' := k') (extra := extra) u (cTopC m k' extra) = ⟨(m + 2 * k' + extra + k') + 3, by omega⟩ := by
  rw [cι_n_apply, dif_neg (by dsimp [cTopC]; omega), if_pos (by dsimp [cTopC])]

private lemma cι_n_cbot {m k' extra : ℕ} (u : Fin m) :
    cι_n (k' := k') (extra := extra) u (cBotC m k' extra) = ⟨(m + 2 * k' + extra + k') + 4, by omega⟩ := by
  rw [cι_n_apply, dif_neg (by dsimp [cBotC]; omega), if_neg (by dsimp [cBotC]; omega)]

private lemma cι_n_L {m k' extra : ℕ} (u v : Fin m) (i : Fin (k' + 2)) :
    cι_n (extra := extra) u (cL_n (extra := extra) u v i) = cι₀ m k' extra (cL₀ (extra := extra) u v i) := by
  rw [← cRemap_L₀ u v i, cι_n_remap u (cL₀ (extra := extra) u v i)]
  left; rw [cL₀_val]; have := u.isLt; have := v.isLt; split_ifs <;> omega

private lemma cι_n_R {m k' extra : ℕ} (u v : Fin m) (i : Fin (k' + 2)) :
    cι_n (extra := extra) u (cR_n (extra := extra) u v i) = cι₀ m k' extra (cR₀ (extra := extra) u v i) := by
  rw [← cRemap_R₀ u v i, cι_n_remap u (cR₀ (extra := extra) u v i)]
  left; rw [cR₀_val]; have := u.isLt; have := v.isLt; split_ifs <;> omega

private lemma cι_n_u {m k' extra : ℕ} (u v : Fin m) :
    cι_n (k' := k') (extra := extra) u (cu_n (k' := k') (extra := extra) u) = cι₀ m k' extra (cu₀ (k' := k') (extra := extra) u) := by
  have := cι_n_L (k' := k') (extra := extra) u v ⟨0, by omega⟩
  simpa [cL_n, cL₀, incM, topBdry, cu₀] using this

private lemma cι_n_v {m k' extra : ℕ} (u v : Fin m) :
    cι_n (k' := k') (extra := extra) u (cv_n (k' := k') (extra := extra) v) = cι₀ m k' extra (cv₀ (k' := k') (extra := extra) v) := by
  have := cι_n_L (k' := k') (extra := extra) u v ⟨k' + 1, by omega⟩
  simpa [cL_n, cL₀, incM, topBdry, cv₀] using this

set_option maxHeartbeats 800000 in
private lemma corridor_int_u {m k' extra : ℕ} (hk' : 1 ≤ k') {u v : Fin m} (huv : u ≠ v)
    {T₀ : Finset (Finset (Fin ((m + 2 * k' + extra + k') + 3)))}
    {S_n' : Finset (Finset (Fin ((m + 2 * k' + extra + k') + 5)))}
    (hTin_sub : cTin (extra := extra) u v ⊆ T₀)
    (huv_notT₀ : ∀ t ∈ T₀, ¬ (cu₀ (k' := k') (extra := extra) u ∈ t ∧ cv₀ (k' := k') (extra := extra) v ∈ t))
    (hsphere₀ : IsSphereTriangulation ((m + 2 * k' + extra + k') + 3) (insert (outerTri ((m + 2 * k' + extra + k'))) T₀))
    (hS_match : ∀ t' : Finset (Fin ((m + 2 * k' + extra + k') + 5)),
      t' ∈ S_n' ↔
        ((t' ∈ (insert (outerTri ((m + 2 * k' + extra + k'))) T₀).image (Finset.image (cι₀ m k' extra)) ∧
            ∀ t_in ∈ cTin (extra := extra) u v, t' ≠ t_in.image (cι₀ m k' extra)) ∨
         t' ∈ (cTtop_n (k' := k') (extra := extra) u v).image (Finset.image (cι_n u)) ∨
         t' ∈ (cTbot_n (k' := k') (extra := extra) u v).image (Finset.image (cι_n u)))) :
    IsInteriorVertex S_n' (cι₀ m k' extra (cu₀ (k' := k') (extra := extra) u)) := by
  have hu_lt := u.isLt; have hv_lt := v.isLt
  have huv_val : u.val ≠ v.val := fun he => huv (Fin.ext he)
  obtain ⟨d, hd, cyc, hcyc_inj, hcyc_ne, hlink⟩ :=
    isInteriorVertex_to_image_emb (cι₀ m k' extra) (hsphere₀.2.1 (cu₀ (k' := k') (extra := extra) u))
  have hctop_fresh : ∀ a : Fin d, cι_n (k' := k') (extra := extra) u (cTopC m k' extra) ≠ cyc a := by
    intro a h
    have hmem := (hlink _).mpr ⟨a, rfl⟩
    obtain ⟨t₀, _, hteq⟩ := Finset.mem_image.mp hmem.1
    have : cι_n u (cTopC m k' extra) ∈ t₀.image (cι₀ m k' extra) := hteq ▸ h ▸ by simp
    obtain ⟨y, _, hy⟩ := Finset.mem_image.mp this
    have hv := congrArg Fin.val hy; rw [cι_n_ctop] at hv; dsimp [cι₀] at hv; have := y.isLt; omega
  have hcbot_fresh : ∀ a : Fin d, cι_n (k' := k') (extra := extra) u (cBotC m k' extra) ≠ cyc a := by
    intro a h
    have hmem := (hlink _).mpr ⟨a, rfl⟩
    obtain ⟨t₀, _, hteq⟩ := Finset.mem_image.mp hmem.1
    have : cι_n u (cBotC m k' extra) ∈ t₀.image (cι₀ m k' extra) := hteq ▸ h ▸ by simp
    obtain ⟨y, _, hy⟩ := Finset.mem_image.mp this
    have hv := congrArg Fin.val hy; rw [cι_n_cbot] at hv; dsimp [cι₀] at hv; have := y.isLt; omega
  have hv₀_fresh : ∀ a : Fin d, cι₀ m k' extra (cv₀ (k' := k') (extra := extra) v) ≠ cyc a := by
    intro a h
    have hmem := (hlink _).mpr ⟨a, rfl⟩
    obtain ⟨t₀, ht₀S, hteq⟩ := Finset.mem_image.mp hmem.1
    have hu_in : cu₀ (k' := k') (extra := extra) u ∈ t₀ := by
      have : cι₀ m k' extra (cu₀ (k' := k') (extra := extra) u) ∈ t₀.image (cι₀ m k' extra) := hteq ▸ by simp
      obtain ⟨y, hyt, hy⟩ := Finset.mem_image.mp this
      exact ((cι₀ m k' extra).injective hy) ▸ hyt
    have hv_in : cv₀ (k' := k') (extra := extra) v ∈ t₀ := by
      have : cι₀ m k' extra (cv₀ (k' := k') (extra := extra) v) ∈ t₀.image (cι₀ m k' extra) := hteq ▸ h ▸ by simp
      obtain ⟨y, hyt, hy⟩ := Finset.mem_image.mp this
      exact ((cι₀ m k' extra).injective hy) ▸ hyt
    rcases Finset.mem_insert.mp ht₀S with rfl | ht₀T
    · simp only [outerTri, Finset.mem_insert, Finset.mem_singleton] at hu_in
      rcases hu_in with h1 | h1 | h1 <;> (have := congrArg Fin.val h1; dsimp [cu₀, vA, vB, vC] at this; omega)
    · exact huv_notT₀ t₀ ht₀T ⟨hu_in, hv_in⟩
  let Pold : Fin 3 → Fin ((m + 2 * k' + extra + k') + 5) := fun a =>
    if a.val = 0 then cι₀ m k' extra (cL₀ (extra := extra) u v ⟨1, by omega⟩)
    else if a.val = 1 then cι₀ m k' extra (cQ₀ (extra := extra) u v ⟨1, by omega⟩)
    else cι₀ m k' extra (cR₀ (extra := extra) u v ⟨1, by omega⟩)
  let Pnew : Fin 5 → Fin ((m + 2 * k' + extra + k') + 5) := fun a =>
    if a.val = 0 then cι₀ m k' extra (cL₀ (extra := extra) u v ⟨1, by omega⟩)
    else if a.val = 1 then cι_n u (cTopC m k' extra)
    else if a.val = 2 then cι₀ m k' extra (cv₀ (k' := k') (extra := extra) v)
    else if a.val = 3 then cι_n u (cBotC m k' extra)
    else cι₀ m k' extra (cR₀ (extra := extra) u v ⟨1, by omega⟩)
  have hPold_val : ∀ a : Fin 3, (Pold a).val =
      if a.val = 0 then m else if a.val = 1 then (m + 2 * k' + extra) else m + k' := by
    have h1mod : 1 % (k' + 2) = 1 := Nat.mod_eq_of_lt (by omega)
    intro a; fin_cases a <;> (simp only [Pold, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk,
      Nat.reduceEqDiff, ↓reduceIte]; rw [cι₀_val])
    · rw [cL₀_val]; dsimp; simp only [h1mod]; split_ifs <;> omega
    · rw [cQ₀_val]; dsimp; simp only [h1mod]; split_ifs <;> omega
    · rw [cR₀_val]; dsimp; simp only [h1mod]; split_ifs <;> omega
  have hPnew_val : ∀ a : Fin 5, (Pnew a).val =
      if a.val = 0 then m else if a.val = 1 then (m + 2 * k' + extra + k') + 3 else if a.val = 2 then v.val else if a.val = 3 then (m + 2 * k' + extra + k') + 4 else m + k' := by
    have h1mod : 1 % (k' + 2) = 1 := Nat.mod_eq_of_lt (by omega)
    intro a; fin_cases a <;> simp only [Pnew, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk,
      Nat.reduceEqDiff, ↓reduceIte]
    · rw [cι₀_val, cL₀_val]; dsimp; simp only [h1mod]; split_ifs <;> omega
    · rw [cι_n_ctop]
    · rfl
    · rw [cι_n_cbot]
    · rw [cι₀_val, cR₀_val]; dsimp; simp only [h1mod]; split_ifs <;> omega
  have hPold_inj : Function.Injective Pold := fin_inj_of_lt_ne fun a b hab heq => by
    have hv := congrArg Fin.val heq; rw [hPold_val a, hPold_val b] at hv
    fin_cases a <;> fin_cases b <;> simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte] at hab hv <;> omega
  have hPnew_inj : Function.Injective Pnew := fin_inj_of_lt_ne fun a b hab heq => by
    have hv := congrArg Fin.val heq; rw [hPnew_val a, hPnew_val b] at hv
    fin_cases a <;> fin_cases b <;> simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte] at hab hv <;> omega
  have hPnew_ne : ∀ a : Fin 5, Pnew a ≠ cι₀ m k' extra (cu₀ (k' := k') (extra := extra) u) := fun a h => by
    have hv := congrArg Fin.val h; rw [hPnew_val a] at hv; dsimp [cι₀, cu₀] at hv
    fin_cases a <;> simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte] at hv <;> omega
  have hQ0_eq : cQ₀ (extra := extra) u v ⟨0, by omega⟩ = cu₀ (k' := k') (extra := extra) u := by apply Fin.ext; rw [cQ₀_val]; rfl
  have hL0_eq : cL_n (extra := extra) u v ⟨0, by omega⟩ = cu_n (k' := k') (extra := extra) u := by simp [cL_n]
  have hR0_eq : cR_n (extra := extra) u v ⟨0, by omega⟩ = cu_n (k' := k') (extra := extra) u := by simp [cR_n]
  refine cycle_splice hd cyc hcyc_inj hcyc_ne hlink (r := 1) (s := 3) (by omega) (by omega)
    Pold hPold_inj ?_ Pnew hPnew_inj hPnew_ne (by simp only [Pnew, Pold, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte]) (by simp only [Pnew, Pold, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte]) ?_ ?_
  · intro a; fin_cases a
    · refine Finset.mem_image.mpr ⟨cTopA₀ (extra := extra) u v ⟨0, by omega⟩,
        Finset.mem_insert_of_mem (hTin_sub (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_univ _))))), ?_⟩
      simp only [cTopA₀, Pold, Finset.image_insert, Finset.image_singleton, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte]; rw [hQ0_eq]; try (ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
    · refine Finset.mem_image.mpr ⟨cBotC₀ (extra := extra) u v ⟨0, by omega⟩,
        Finset.mem_insert_of_mem (hTin_sub (Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_univ _))))), ?_⟩
      simp only [cBotC₀, Pold, Finset.image_insert, Finset.image_singleton, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte]; rw [hQ0_eq]; try (ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
  · intro a ha0 halast k_idx
    fin_cases a <;> dsimp at ha0 halast
    · omega
    · exact hctop_fresh k_idx
    · exact hv₀_fresh k_idx
    · exact hcbot_fresh k_idx
    · omega
  · intro t'; rw [hS_match t']; constructor
    · rintro ⟨hmem | htop | hbot, hu_in⟩
      · left; refine ⟨hmem.1, hu_in, fun a heq => ?_⟩
        fin_cases a
        · apply hmem.2 (cTopA₀ (extra := extra) u v ⟨0, by omega⟩) (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
          rw [heq]; simp only [cTopA₀, Pold, Finset.image_insert, Finset.image_singleton, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte]; rw [hQ0_eq]; try (ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
        · apply hmem.2 (cBotC₀ (extra := extra) u v ⟨0, by omega⟩) (Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
          rw [heq]; simp only [cBotC₀, Pold, Finset.image_insert, Finset.image_singleton, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte]; rw [hQ0_eq]; try (ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
      · right
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp htop
        have hu_t : cu_n (k' := k') (extra := extra) u ∈ t := by
          obtain ⟨y, hyt, hy⟩ := Finset.mem_image.mp hu_in
          exact ((cι_n u).injective (hy.trans (cι_n_u u v).symm)) ▸ hyt
        rcases Finset.mem_insert.mp ht with rfl | htop'
        · refine ⟨⟨1, by omega⟩, ?_⟩
          have hp1 : Pnew ⟨1, by omega⟩ = cι_n u (cTopC m k' extra) := by simp only [Pnew, Fin.val_mk, Nat.reduceEqDiff, ↓reduceIte]
          have hp2 : Pnew ⟨1 + 1, by omega⟩ = cι₀ m k' extra (cv₀ (k' := k') (extra := extra) v) := by simp only [Pnew, Fin.val_mk, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte]
          rw [hp1, hp2, Finset.image_insert, Finset.image_insert, Finset.image_singleton, cι_n_u u v, cι_n_v u v]
          ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp htop'
          have ha0 : a.val = 0 := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu_t
            rcases hu_t with h | h | h
            · have := congrArg Fin.val h; dsimp [cu_n, cTopC] at this; omega
            · have hv := congrArg Fin.val h; rw [cL_n_val] at hv; dsimp [cu_n] at hv; split_ifs at hv <;> omega
            · have hv := congrArg Fin.val h; rw [cL_n_val] at hv; dsimp [cu_n] at hv; split_ifs at hv <;> omega
          refine ⟨⟨0, by omega⟩, ?_⟩
          have h1 : cL_n (k' := k') (extra := extra) u v ⟨a.val, by omega⟩ = cu_n (k' := k') (extra := extra) u := by apply Fin.ext; rw [cL_n_val]; dsimp; rw [if_pos ha0]
          have h2 : cL_n (k' := k') (extra := extra) u v ⟨a.val + 1, by omega⟩ = cL_n (k' := k') (extra := extra) u v ⟨1, by omega⟩ :=
            congrArg (cL_n (extra := extra) u v) (Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega))
          rw [h1, h2]; simp only [Pnew, Finset.image_insert, Finset.image_singleton, cι_n_u u v, cι_n_L, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte]
          ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; try tauto
      · right
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hbot
        have hu_t : cu_n (k' := k') (extra := extra) u ∈ t := by
          obtain ⟨y, hyt, hy⟩ := Finset.mem_image.mp hu_in
          exact ((cι_n u).injective (hy.trans (cι_n_u u v).symm)) ▸ hyt
        rcases Finset.mem_insert.mp ht with rfl | hbot'
        · refine ⟨⟨2, by omega⟩, ?_⟩
          have hp2 : Pnew ⟨2, by omega⟩ = cι₀ m k' extra (cv₀ (k' := k') (extra := extra) v) := by simp only [Pnew, Fin.val_mk, Nat.reduceEqDiff, ↓reduceIte]
          have hp3 : Pnew ⟨2 + 1, by omega⟩ = cι_n u (cBotC m k' extra) := by simp only [Pnew, Fin.val_mk, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte]
          rw [hp2, hp3, Finset.image_insert, Finset.image_insert, Finset.image_singleton, cι_n_u u v, cι_n_v u v]
          ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hbot'
          have ha0 : a.val = 0 := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu_t
            rcases hu_t with h | h | h
            · have := congrArg Fin.val h; dsimp [cu_n, cBotC] at this; omega
            · have hv := congrArg Fin.val h; rw [cR_n_val] at hv; dsimp [cu_n] at hv; split_ifs at hv <;> omega
            · have hv := congrArg Fin.val h; rw [cR_n_val] at hv; dsimp [cu_n] at hv; split_ifs at hv <;> omega
          refine ⟨⟨3, by omega⟩, ?_⟩
          have h1 : cR_n (k' := k') (extra := extra) u v ⟨a.val, by omega⟩ = cu_n (k' := k') (extra := extra) u := by apply Fin.ext; rw [cR_n_val]; dsimp; rw [if_pos ha0]
          have h2 : cR_n (k' := k') (extra := extra) u v ⟨a.val + 1, by omega⟩ = cR_n (k' := k') (extra := extra) u v ⟨1, by omega⟩ :=
            congrArg (cR_n (extra := extra) u v) (Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega))
          rw [h1, h2]; simp only [Pnew, Finset.image_insert, Finset.image_singleton, cι_n_u u v, cι_n_R, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte]
          ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; try tauto
    · rintro (⟨htS', hu_in, hnot_old⟩ | ⟨a, rfl⟩)
      · refine ⟨Or.inl ⟨htS', fun t_in htin heq => ?_⟩, hu_in⟩
        have hu_tin : cu₀ (k' := k') (extra := extra) u ∈ t_in := by
          have : cι₀ m k' extra (cu₀ (k' := k') (extra := extra) u) ∈ t_in.image (cι₀ m k' extra) := heq ▸ hu_in
          obtain ⟨y, hyt, hy⟩ := Finset.mem_image.mp this
          exact ((cι₀ m k' extra).injective hy) ▸ hyt
        rcases Finset.mem_union.mp htin with ht_top | ht_bot
        · rcases Finset.mem_union.mp ht_top with hA | hB
          · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA
            have hi0 : i.val = 0 := by
              simp only [cTopA₀, Finset.mem_insert, Finset.mem_singleton] at hu_tin
              rcases hu_tin with h | h | h
              · have hv := congrArg Fin.val h; rw [cQ₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
              · have hv := congrArg Fin.val h; rw [cQ₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
              · have hv := congrArg Fin.val h; rw [cL₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
            apply hnot_old ⟨0, by omega⟩; rw [heq, show i = ⟨0, by omega⟩ from Fin.ext hi0]
            simp only [cTopA₀, Pold, Finset.image_insert, Finset.image_singleton, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte]; rw [hQ0_eq]; try (ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
          · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hB
            simp only [cTopB₀, Finset.mem_insert, Finset.mem_singleton] at hu_tin
            rcases hu_tin with h | h | h
            · have hv := congrArg Fin.val h; rw [cQ₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
            · have hv := congrArg Fin.val h; rw [cL₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
            · have hv := congrArg Fin.val h; rw [cL₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
        · rcases Finset.mem_union.mp ht_bot with hC | hD
          · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hC
            have hi0 : i.val = 0 := by
              simp only [cBotC₀, Finset.mem_insert, Finset.mem_singleton] at hu_tin
              rcases hu_tin with h | h | h
              · have hv := congrArg Fin.val h; rw [cQ₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
              · have hv := congrArg Fin.val h; rw [cQ₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
              · have hv := congrArg Fin.val h; rw [cR₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
            apply hnot_old ⟨1, by omega⟩; rw [heq, show i = ⟨0, by omega⟩ from Fin.ext hi0]
            simp only [cBotC₀, Pold, Finset.image_insert, Finset.image_singleton, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte]; rw [hQ0_eq]; try (ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
          · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hD
            simp only [cBotD₀, Finset.mem_insert, Finset.mem_singleton] at hu_tin
            rcases hu_tin with h | h | h
            · have hv := congrArg Fin.val h; rw [cQ₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
            · have hv := congrArg Fin.val h; rw [cR₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
            · have hv := congrArg Fin.val h; rw [cR₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
      · refine ⟨?_, by simp⟩; fin_cases a
        · right; left
          refine Finset.mem_image.mpr ⟨{cTopC m k' extra, cL_n (extra := extra) u v ⟨0, by omega⟩, cL_n (extra := extra) u v ⟨1, by omega⟩},
            Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩), ?_⟩
          rw [hL0_eq]; dsimp [Pnew]; simp only [Finset.image_insert, Finset.image_singleton, cι_n_u u v, cι_n_L]
          ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; try tauto
        · right; left
          refine Finset.mem_image.mpr ⟨{cTopC m k' extra, cu_n (k' := k') (extra := extra) u, cv_n (k' := k') (extra := extra) v}, Finset.mem_insert_self _ _, ?_⟩
          dsimp [Pnew]; simp only [Finset.image_insert, Finset.image_singleton, cι_n_u u v, cι_n_v u v]
          ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; try tauto
        · right; right
          refine Finset.mem_image.mpr ⟨{cBotC m k' extra, cu_n (k' := k') (extra := extra) u, cv_n (k' := k') (extra := extra) v}, Finset.mem_insert_self _ _, ?_⟩
          dsimp [Pnew]; simp only [Finset.image_insert, Finset.image_singleton, cι_n_u u v, cι_n_v u v]
          ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; try tauto
        · right; right
          refine Finset.mem_image.mpr ⟨{cBotC m k' extra, cR_n (extra := extra) u v ⟨0, by omega⟩, cR_n (extra := extra) u v ⟨1, by omega⟩},
            Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩), ?_⟩
          rw [hR0_eq]; dsimp [Pnew]; simp only [Finset.image_insert, Finset.image_singleton, cι_n_u u v, cι_n_R]
          ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; try tauto

set_option maxHeartbeats 800000 in
private lemma corridor_int_v {m k' extra : ℕ} (hk' : 1 ≤ k') {u v : Fin m} (huv : u ≠ v)
    {T₀ : Finset (Finset (Fin ((m + 2 * k' + extra + k') + 3)))}
    {S_n' : Finset (Finset (Fin ((m + 2 * k' + extra + k') + 5)))}
    (hTin_sub : cTin (extra := extra) u v ⊆ T₀)
    (huv_notT₀ : ∀ t ∈ T₀, ¬ (cu₀ (k' := k') (extra := extra) u ∈ t ∧ cv₀ (k' := k') (extra := extra) v ∈ t))
    (hsphere₀ : IsSphereTriangulation ((m + 2 * k' + extra + k') + 3) (insert (outerTri ((m + 2 * k' + extra + k'))) T₀))
    (hS_match : ∀ t' : Finset (Fin ((m + 2 * k' + extra + k') + 5)),
      t' ∈ S_n' ↔
        ((t' ∈ (insert (outerTri ((m + 2 * k' + extra + k'))) T₀).image (Finset.image (cι₀ m k' extra)) ∧
            ∀ t_in ∈ cTin (extra := extra) u v, t' ≠ t_in.image (cι₀ m k' extra)) ∨
         t' ∈ (cTtop_n (k' := k') (extra := extra) u v).image (Finset.image (cι_n u)) ∨
         t' ∈ (cTbot_n (k' := k') (extra := extra) u v).image (Finset.image (cι_n u)))) :
    IsInteriorVertex S_n' (cι₀ m k' extra (cv₀ (k' := k') (extra := extra) v)) := by
  have hu_lt := u.isLt; have hv_lt := v.isLt
  have huv_val : u.val ≠ v.val := fun he => huv (Fin.ext he)
  obtain ⟨d, hd, cyc, hcyc_inj, hcyc_ne, hlink⟩ :=
    isInteriorVertex_to_image_emb (cι₀ m k' extra) (hsphere₀.2.1 (cv₀ (k' := k') (extra := extra) v))
  have hctop_fresh : ∀ a : Fin d, cι_n (k' := k') (extra := extra) u (cTopC m k' extra) ≠ cyc a := by
    intro a h
    have hmem := (hlink _).mpr ⟨a, rfl⟩
    obtain ⟨t₀, _, hteq⟩ := Finset.mem_image.mp hmem.1
    have : cι_n u (cTopC m k' extra) ∈ t₀.image (cι₀ m k' extra) := hteq ▸ h ▸ by simp
    obtain ⟨y, _, hy⟩ := Finset.mem_image.mp this
    have hv := congrArg Fin.val hy; rw [cι_n_ctop] at hv; dsimp [cι₀] at hv; have := y.isLt; omega
  have hcbot_fresh : ∀ a : Fin d, cι_n (k' := k') (extra := extra) u (cBotC m k' extra) ≠ cyc a := by
    intro a h
    have hmem := (hlink _).mpr ⟨a, rfl⟩
    obtain ⟨t₀, _, hteq⟩ := Finset.mem_image.mp hmem.1
    have : cι_n u (cBotC m k' extra) ∈ t₀.image (cι₀ m k' extra) := hteq ▸ h ▸ by simp
    obtain ⟨y, _, hy⟩ := Finset.mem_image.mp this
    have hv := congrArg Fin.val hy; rw [cι_n_cbot] at hv; dsimp [cι₀] at hv; have := y.isLt; omega
  have hu₀_fresh : ∀ a : Fin d, cι₀ m k' extra (cu₀ (k' := k') (extra := extra) u) ≠ cyc a := by
    intro a h
    have hmem := (hlink _).mpr ⟨a, rfl⟩
    obtain ⟨t₀, ht₀S, hteq⟩ := Finset.mem_image.mp hmem.1
    have hu_in : cu₀ (k' := k') (extra := extra) u ∈ t₀ := by
      have : cι₀ m k' extra (cu₀ (k' := k') (extra := extra) u) ∈ t₀.image (cι₀ m k' extra) := hteq ▸ h ▸ by simp
      obtain ⟨y, hyt, hy⟩ := Finset.mem_image.mp this
      exact ((cι₀ m k' extra).injective hy) ▸ hyt
    have hv_in : cv₀ (k' := k') (extra := extra) v ∈ t₀ := by
      have : cι₀ m k' extra (cv₀ (k' := k') (extra := extra) v) ∈ t₀.image (cι₀ m k' extra) := hteq ▸ by simp
      obtain ⟨y, hyt, hy⟩ := Finset.mem_image.mp this
      exact ((cι₀ m k' extra).injective hy) ▸ hyt
    rcases Finset.mem_insert.mp ht₀S with rfl | ht₀T
    · simp only [outerTri, Finset.mem_insert, Finset.mem_singleton] at hv_in
      rcases hv_in with h1 | h1 | h1 <;> (have := congrArg Fin.val h1; dsimp [cv₀, vA, vB, vC] at this; omega)
    · exact huv_notT₀ t₀ ht₀T ⟨hu_in, hv_in⟩
  let Pold : Fin 3 → Fin ((m + 2 * k' + extra + k') + 5) := fun a =>
    if a.val = 0 then cι₀ m k' extra (cL₀ (extra := extra) u v ⟨k', by omega⟩)
    else if a.val = 1 then cι₀ m k' extra (cQ₀ (extra := extra) u v ⟨k', by omega⟩)
    else cι₀ m k' extra (cR₀ (extra := extra) u v ⟨k', by omega⟩)
  let Pnew : Fin 5 → Fin ((m + 2 * k' + extra + k') + 5) := fun a =>
    if a.val = 0 then cι₀ m k' extra (cL₀ (extra := extra) u v ⟨k', by omega⟩)
    else if a.val = 1 then cι_n u (cTopC m k' extra)
    else if a.val = 2 then cι₀ m k' extra (cu₀ (k' := k') (extra := extra) u)
    else if a.val = 3 then cι_n u (cBotC m k' extra)
    else cι₀ m k' extra (cR₀ (extra := extra) u v ⟨k', by omega⟩)
  have hPold_val : ∀ a : Fin 3, (Pold a).val =
      if a.val = 0 then m + (k' - 1) else if a.val = 1 then (m + 2 * k' + extra) + (k' - 1) else m + k' + (k' - 1) := by
    intro a; fin_cases a <;> (simp only [Pold, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk,
      Nat.reduceEqDiff, ↓reduceIte]; rw [cι₀_val])
    · rw [cL₀_val]; dsimp; split_ifs <;> omega
    · rw [cQ₀_val]; dsimp; split_ifs <;> omega
    · rw [cR₀_val]; dsimp; split_ifs <;> omega
  have hPnew_val : ∀ a : Fin 5, (Pnew a).val =
      if a.val = 0 then m + (k' - 1) else if a.val = 1 then (m + 2 * k' + extra + k') + 3 else if a.val = 2 then u.val else if a.val = 3 then (m + 2 * k' + extra + k') + 4 else m + k' + (k' - 1) := by
    intro a; fin_cases a <;> simp only [Pnew, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk,
      Nat.reduceEqDiff, ↓reduceIte]
    · rw [cι₀_val, cL₀_val]; dsimp; split_ifs <;> omega
    · rw [cι_n_ctop]
    · rfl
    · rw [cι_n_cbot]
    · rw [cι₀_val, cR₀_val]; dsimp; split_ifs <;> omega
  have hPold_inj : Function.Injective Pold := fin_inj_of_lt_ne fun a b hab heq => by
    have hv := congrArg Fin.val heq; rw [hPold_val a, hPold_val b] at hv
    fin_cases a <;> fin_cases b <;> simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte] at hab hv <;> omega
  have hPnew_inj : Function.Injective Pnew := fin_inj_of_lt_ne fun a b hab heq => by
    have hv := congrArg Fin.val heq; rw [hPnew_val a, hPnew_val b] at hv
    fin_cases a <;> fin_cases b <;> simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte] at hab hv <;> omega
  have hPnew_ne : ∀ a : Fin 5, Pnew a ≠ cι₀ m k' extra (cv₀ (k' := k') (extra := extra) v) := fun a h => by
    have hv := congrArg Fin.val h; rw [hPnew_val a] at hv; dsimp [cι₀, cv₀] at hv
    fin_cases a <;> simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte] at hv <;> omega
  have hLlast₀ : cL₀ (extra := extra) u v ⟨(k' - 1) + 2, by omega⟩ = cv₀ (k' := k') (extra := extra) v := by
    apply Fin.ext; rw [cL₀_val]; dsimp; split_ifs <;> omega
  have hRlast₀ : cR₀ (extra := extra) u v ⟨(k' - 1) + 2, by omega⟩ = cv₀ (k' := k') (extra := extra) v := by
    apply Fin.ext; rw [cR₀_val]; dsimp; split_ifs <;> omega
  have hLlast_n : cL_n (extra := extra) u v ⟨k' + 1, by omega⟩ = cv_n (k' := k') (extra := extra) v := by
    simp [cL_n]
  have hRlast_n : cR_n (extra := extra) u v ⟨k' + 1, by omega⟩ = cv_n (k' := k') (extra := extra) v := by
    simp [cR_n]
  have hk_eq : (⟨(k' - 1) + 1, by omega⟩ : Fin (k' + 2)) = ⟨k', by omega⟩ := Fin.ext (by dsimp; omega)
  refine cycle_splice hd cyc hcyc_inj hcyc_ne hlink (r := 1) (s := 3) (by omega) (by omega)
    Pold hPold_inj ?_ Pnew hPnew_inj hPnew_ne (by simp only [Pnew, Pold, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte]) (by simp only [Pnew, Pold, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte]) ?_ ?_
  · intro a; fin_cases a
    · refine Finset.mem_image.mpr ⟨cTopB₀ (extra := extra) u v ⟨k' - 1, by omega⟩,
        Finset.mem_insert_of_mem (hTin_sub (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_univ _))))), ?_⟩
      simp only [cTopB₀, Pold, Finset.image_insert, Finset.image_singleton, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte]; rw [hLlast₀, hk_eq]; try (ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
    · refine Finset.mem_image.mpr ⟨cBotD₀ (extra := extra) u v ⟨k' - 1, by omega⟩,
        Finset.mem_insert_of_mem (hTin_sub (Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_univ _))))), ?_⟩
      simp only [cBotD₀, Pold, Finset.image_insert, Finset.image_singleton, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte]; rw [hRlast₀, hk_eq]; try (ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
  · intro a ha0 halast k_idx
    fin_cases a <;> dsimp at ha0 halast
    · omega
    · exact hctop_fresh k_idx
    · exact hu₀_fresh k_idx
    · exact hcbot_fresh k_idx
    · omega
  · intro t'; rw [hS_match t']; constructor
    · rintro ⟨hmem | htop | hbot, hv_in⟩
      · left; refine ⟨hmem.1, hv_in, fun a heq => ?_⟩
        fin_cases a
        · apply hmem.2 (cTopB₀ (extra := extra) u v ⟨k' - 1, by omega⟩) (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
          rw [heq]; simp only [cTopB₀, Pold, Finset.image_insert, Finset.image_singleton, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte]; rw [hLlast₀, hk_eq]; try (ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
        · apply hmem.2 (cBotD₀ (extra := extra) u v ⟨k' - 1, by omega⟩) (Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
          rw [heq]; simp only [cBotD₀, Pold, Finset.image_insert, Finset.image_singleton, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte]; rw [hRlast₀, hk_eq]; try (ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
      · right
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp htop
        have hv_t : cv_n (k' := k') (extra := extra) v ∈ t := by
          obtain ⟨y, hyt, hy⟩ := Finset.mem_image.mp hv_in
          exact ((cι_n u).injective (hy.trans (cι_n_v u v).symm)) ▸ hyt
        rcases Finset.mem_insert.mp ht with rfl | htop'
        · refine ⟨⟨1, by omega⟩, ?_⟩
          have hp1 : Pnew ⟨1, by omega⟩ = cι_n u (cTopC m k' extra) := by simp only [Pnew, Fin.val_mk, Nat.reduceEqDiff, ↓reduceIte]
          have hp2 : Pnew ⟨1 + 1, by omega⟩ = cι₀ m k' extra (cu₀ (k' := k') (extra := extra) u) := by simp only [Pnew, Fin.val_mk, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte]
          rw [hp1, hp2, Finset.image_insert, Finset.image_insert, Finset.image_singleton, cι_n_u u v, cι_n_v u v]
          ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp htop'
          have hak : a.val = k' := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv_t
            rcases hv_t with h | h | h
            · have := congrArg Fin.val h; dsimp [cv_n, cTopC] at this; omega
            · have hv := congrArg Fin.val h; rw [cL_n_val] at hv; dsimp [cv_n] at hv; split_ifs at hv <;> omega
            · have hv := congrArg Fin.val h; rw [cL_n_val] at hv; dsimp [cv_n] at hv; split_ifs at hv <;> omega
          refine ⟨⟨0, by omega⟩, ?_⟩
          have h1 : cL_n (k' := k') (extra := extra) u v ⟨a.val, by omega⟩ = cL_n (k' := k') (extra := extra) u v ⟨k', by omega⟩ :=
            congrArg (cL_n (extra := extra) u v) (Fin.ext hak)
          have h2 : cL_n (k' := k') (extra := extra) u v ⟨a.val + 1, by omega⟩ = cv_n (k' := k') (extra := extra) v := by
            apply Fin.ext; rw [cL_n_val]; dsimp; split_ifs <;> omega
          rw [h1, h2]; simp only [Pnew, Finset.image_insert, Finset.image_singleton, cι_n_v u v, cι_n_L, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte]
          ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; try tauto
      · right
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hbot
        have hv_t : cv_n (k' := k') (extra := extra) v ∈ t := by
          obtain ⟨y, hyt, hy⟩ := Finset.mem_image.mp hv_in
          exact ((cι_n u).injective (hy.trans (cι_n_v u v).symm)) ▸ hyt
        rcases Finset.mem_insert.mp ht with rfl | hbot'
        · refine ⟨⟨2, by omega⟩, ?_⟩
          have hp2 : Pnew ⟨2, by omega⟩ = cι₀ m k' extra (cu₀ (k' := k') (extra := extra) u) := by simp only [Pnew, Fin.val_mk, Nat.reduceEqDiff, ↓reduceIte]
          have hp3 : Pnew ⟨2 + 1, by omega⟩ = cι_n u (cBotC m k' extra) := by simp only [Pnew, Fin.val_mk, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte]
          rw [hp2, hp3, Finset.image_insert, Finset.image_insert, Finset.image_singleton, cι_n_u u v, cι_n_v u v]
          ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hbot'
          have hak : a.val = k' := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv_t
            rcases hv_t with h | h | h
            · have := congrArg Fin.val h; dsimp [cv_n, cBotC] at this; omega
            · have hv := congrArg Fin.val h; rw [cR_n_val] at hv; dsimp [cv_n] at hv; split_ifs at hv <;> omega
            · have hv := congrArg Fin.val h; rw [cR_n_val] at hv; dsimp [cv_n] at hv; split_ifs at hv <;> omega
          refine ⟨⟨3, by omega⟩, ?_⟩
          have h1 : cR_n (k' := k') (extra := extra) u v ⟨a.val, by omega⟩ = cR_n (k' := k') (extra := extra) u v ⟨k', by omega⟩ :=
            congrArg (cR_n (extra := extra) u v) (Fin.ext hak)
          have h2 : cR_n (k' := k') (extra := extra) u v ⟨a.val + 1, by omega⟩ = cv_n (k' := k') (extra := extra) v := by
            apply Fin.ext; rw [cR_n_val]; dsimp; split_ifs <;> omega
          rw [h1, h2]; simp only [Pnew, Finset.image_insert, Finset.image_singleton, cι_n_v u v, cι_n_R, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte]
          ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; try tauto
    · rintro (⟨htS', hv_in, hnot_old⟩ | ⟨a, rfl⟩)
      · refine ⟨Or.inl ⟨htS', fun t_in htin heq => ?_⟩, hv_in⟩
        have hv_tin : cv₀ (k' := k') (extra := extra) v ∈ t_in := by
          have : cι₀ m k' extra (cv₀ (k' := k') (extra := extra) v) ∈ t_in.image (cι₀ m k' extra) := heq ▸ hv_in
          obtain ⟨y, hyt, hy⟩ := Finset.mem_image.mp this
          exact ((cι₀ m k' extra).injective hy) ▸ hyt
        rcases Finset.mem_union.mp htin with ht_top | ht_bot
        · rcases Finset.mem_union.mp ht_top with hA | hB
          · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA
            simp only [cTopA₀, Finset.mem_insert, Finset.mem_singleton] at hv_tin
            rcases hv_tin with h | h | h
            · have hv := congrArg Fin.val h; rw [cQ₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
            · have hv := congrArg Fin.val h; rw [cQ₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
            · have hv := congrArg Fin.val h; rw [cL₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
          · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hB
            have hik : i.val = k' - 1 := by
              simp only [cTopB₀, Finset.mem_insert, Finset.mem_singleton] at hv_tin
              rcases hv_tin with h | h | h
              · have hv := congrArg Fin.val h; rw [cQ₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
              · have hv := congrArg Fin.val h; rw [cL₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
              · have hv := congrArg Fin.val h; rw [cL₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
            apply hnot_old ⟨0, by omega⟩; rw [heq, show i = ⟨k' - 1, by omega⟩ from Fin.ext hik]
            simp only [cTopB₀, Pold, Finset.image_insert, Finset.image_singleton, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte]; rw [hLlast₀, hk_eq]; try (ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
        · rcases Finset.mem_union.mp ht_bot with hC | hD
          · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hC
            simp only [cBotC₀, Finset.mem_insert, Finset.mem_singleton] at hv_tin
            rcases hv_tin with h | h | h
            · have hv := congrArg Fin.val h; rw [cQ₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
            · have hv := congrArg Fin.val h; rw [cQ₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
            · have hv := congrArg Fin.val h; rw [cR₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
          · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hD
            have hik : i.val = k' - 1 := by
              simp only [cBotD₀, Finset.mem_insert, Finset.mem_singleton] at hv_tin
              rcases hv_tin with h | h | h
              · have hv := congrArg Fin.val h; rw [cQ₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
              · have hv := congrArg Fin.val h; rw [cR₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
              · have hv := congrArg Fin.val h; rw [cR₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
            apply hnot_old ⟨1, by omega⟩; rw [heq, show i = ⟨k' - 1, by omega⟩ from Fin.ext hik]
            simp only [cBotD₀, Pold, Finset.image_insert, Finset.image_singleton, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte]; rw [hRlast₀, hk_eq]; try (ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
      · refine ⟨?_, by simp⟩; fin_cases a
        · right; left
          refine Finset.mem_image.mpr ⟨{cTopC m k' extra, cL_n (extra := extra) u v ⟨k', by omega⟩, cL_n (extra := extra) u v ⟨k' + 1, by omega⟩},
            Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨k', by omega⟩, Finset.mem_univ _, rfl⟩), ?_⟩
          dsimp [Pnew]; rw [hLlast_n]; simp only [Finset.image_insert, Finset.image_singleton, cι_n_v u v, cι_n_L]
          ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; try tauto
        · right; left
          refine Finset.mem_image.mpr ⟨{cTopC m k' extra, cu_n (k' := k') (extra := extra) u, cv_n (k' := k') (extra := extra) v}, Finset.mem_insert_self _ _, ?_⟩
          dsimp [Pnew]; simp only [Finset.image_insert, Finset.image_singleton, cι_n_u u v, cι_n_v u v]
          ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; try tauto
        · right; right
          refine Finset.mem_image.mpr ⟨{cBotC m k' extra, cu_n (k' := k') (extra := extra) u, cv_n (k' := k') (extra := extra) v}, Finset.mem_insert_self _ _, ?_⟩
          dsimp [Pnew]; simp only [Finset.image_insert, Finset.image_singleton, cι_n_u u v, cι_n_v u v]
          ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; try tauto
        · right; right
          refine Finset.mem_image.mpr ⟨{cBotC m k' extra, cR_n (extra := extra) u v ⟨k', by omega⟩, cR_n (extra := extra) u v ⟨k' + 1, by omega⟩},
            Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨k', by omega⟩, Finset.mem_univ _, rfl⟩), ?_⟩
          dsimp [Pnew]; rw [hRlast_n]; simp only [Finset.image_insert, Finset.image_singleton, cι_n_v u v, cι_n_R]
          ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; try tauto

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4096 in
private lemma corridor_int_L {m k' extra : ℕ} (hk' : 1 ≤ k') {u v : Fin m} (huv : u ≠ v)
    {T₀ : Finset (Finset (Fin ((m + 2 * k' + extra + k') + 3)))}
    {S_n' : Finset (Finset (Fin ((m + 2 * k' + extra + k') + 5)))}
    (hTin_sub : cTin (extra := extra) u v ⊆ T₀)
    (hsphere₀ : IsSphereTriangulation ((m + 2 * k' + extra + k') + 3) (insert (outerTri ((m + 2 * k' + extra + k'))) T₀))
    (hS_match : ∀ t' : Finset (Fin ((m + 2 * k' + extra + k') + 5)),
      t' ∈ S_n' ↔
        ((t' ∈ (insert (outerTri ((m + 2 * k' + extra + k'))) T₀).image (Finset.image (cι₀ m k' extra)) ∧
            ∀ t_in ∈ cTin (extra := extra) u v, t' ≠ t_in.image (cι₀ m k' extra)) ∨
         t' ∈ (cTtop_n (k' := k') (extra := extra) u v).image (Finset.image (cι_n u)) ∨
         t' ∈ (cTbot_n (k' := k') (extra := extra) u v).image (Finset.image (cι_n u))))
    (idx : ℕ) (hidx1 : 1 ≤ idx) (hidxk : idx ≤ k') :
    IsInteriorVertex S_n' (cι₀ m k' extra (cL₀ (extra := extra) u v ⟨idx, by omega⟩)) := by
  have hu_lt := u.isLt; have hv_lt := v.isLt
  have huv_val : u.val ≠ v.val := fun he => huv (Fin.ext he)
  obtain ⟨d, hd, cyc, hcyc_inj, hcyc_ne, hlink⟩ :=
    isInteriorVertex_to_image_emb (cι₀ m k' extra) (hsphere₀.2.1 (cL₀ (extra := extra) u v ⟨idx, by omega⟩))
  have hctop_fresh : ∀ a : Fin d, cι_n (k' := k') (extra := extra) u (cTopC m k' extra) ≠ cyc a := by
    intro a h
    have hmem := (hlink _).mpr ⟨a, rfl⟩
    obtain ⟨t₀, _, hteq⟩ := Finset.mem_image.mp hmem.1
    have : cι_n u (cTopC m k' extra) ∈ t₀.image (cι₀ m k' extra) := hteq ▸ h ▸ by simp
    obtain ⟨y, _, hy⟩ := Finset.mem_image.mp this
    have hv := congrArg Fin.val hy; rw [cι_n_ctop] at hv; dsimp [cι₀] at hv; have := y.isLt; omega
  let Pnew : Fin 3 → Fin ((m + 2 * k' + extra + k') + 5) := fun a =>
    if a.val = 0 then cι₀ m k' extra (cL₀ (extra := extra) u v ⟨idx - 1, by omega⟩)
    else if a.val = 1 then cι_n u (cTopC m k' extra)
    else cι₀ m k' extra (cL₀ (extra := extra) u v ⟨idx + 1, by omega⟩)
  have hPnew_inj : Function.Injective Pnew := fin_inj_of_lt_ne fun a b hab heq => by
    have hv := congrArg Fin.val heq
    fin_cases a <;> fin_cases b <;> simp only [Pnew, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk,
      Nat.reduceEqDiff, ↓reduceIte] at hab hv
    all_goals first | omega | (rw [cι_n_ctop] at hv; dsimp [cι₀] at hv; rw [cL₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega) | (dsimp [cι₀] at hv; rw [cL₀_val, cL₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega)
  have hPnew_ne : ∀ a : Fin 3, Pnew a ≠ cι₀ m k' extra (cL₀ (extra := extra) u v ⟨idx, by omega⟩) := fun a h => by
    have hv := congrArg Fin.val h
    fin_cases a <;> simp only [Pnew, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk,
      Nat.reduceEqDiff, ↓reduceIte] at hv
    · dsimp [cι₀] at hv; rw [cL₀_val, cL₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
    · rw [cι_n_ctop] at hv; dsimp [cι₀] at hv; rw [cL₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
    · dsimp [cι₀] at hv; rw [cL₀_val, cL₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
  have hbot_noL : ∀ t' ∈ (cTbot_n (k' := k') (extra := extra) u v).image (Finset.image (cι_n u)),
      cι₀ m k' extra (cL₀ (extra := extra) u v ⟨idx, by omega⟩) ∉ t' := by
    intro t' ht' hmem
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp ht'
    obtain ⟨y, hyt, hy⟩ := Finset.mem_image.mp hmem
    have hyL : y = cL_n (extra := extra) u v ⟨idx, by omega⟩ := (cι_n u).injective (hy.trans (cι_n_L u v _).symm)
    rw [hyL] at hyt
    have hyval : (cL_n (k' := k') (extra := extra) u v ⟨idx, by omega⟩).val = m + (idx - 1) := by
      rw [cL_n_val]; dsimp; split_ifs <;> omega
    rcases Finset.mem_insert.mp ht with rfl | hbot'
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hyt
      rcases hyt with h | h | h <;> (have hv := congrArg Fin.val h; rw [hyval] at hv; dsimp [cBotC, cu_n, cv_n] at hv; omega)
    · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hbot'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hyt
      rcases hyt with h | h | h
      · have hv := congrArg Fin.val h; rw [hyval] at hv; dsimp [cBotC] at hv; omega
      · have hv := congrArg Fin.val h; rw [hyval, cR_n_val] at hv; dsimp at hv; split_ifs at hv <;> omega
      · have hv := congrArg Fin.val h; rw [hyval, cR_n_val] at hv; dsimp at hv; split_ifs at hv <;> omega
  have htop_iff : ∀ t',
      (t' ∈ (cTtop_n (k' := k') (extra := extra) u v).image (Finset.image (cι_n u)) ∧
        cι₀ m k' extra (cL₀ (extra := extra) u v ⟨idx, by omega⟩) ∈ t') ↔
        ∃ a : Fin 2, t' = {cι₀ m k' extra (cL₀ (extra := extra) u v ⟨idx, by omega⟩), Pnew ⟨a.val, by omega⟩, Pnew ⟨a.val + 1, by omega⟩} := by
    intro t'; constructor
    · rintro ⟨htop, hL_in⟩
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp htop
      obtain ⟨y, hyt, hy⟩ := Finset.mem_image.mp hL_in
      have hyL : y = cL_n (extra := extra) u v ⟨idx, by omega⟩ := (cι_n u).injective (hy.trans (cι_n_L u v _).symm)
      rw [hyL] at hyt
      have hyval : (cL_n (k' := k') (extra := extra) u v ⟨idx, by omega⟩).val = m + (idx - 1) := by
        rw [cL_n_val]; dsimp; split_ifs <;> omega
      rcases Finset.mem_insert.mp ht with rfl | htop'
      · exfalso; simp only [Finset.mem_insert, Finset.mem_singleton] at hyt
        rcases hyt with h | h | h <;> (have hv := congrArg Fin.val h; rw [hyval] at hv; dsimp [cTopC, cu_n, cv_n] at hv; omega)
      · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp htop'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hyt
        rcases hyt with h | h | h
        · exfalso; have hv := congrArg Fin.val h; rw [hyval] at hv; dsimp [cTopC] at hv; omega
        · have ha_eq : a.val = idx := by
            have hv := congrArg Fin.val h; rw [hyval, cL_n_val] at hv; dsimp at hv; split_ifs at hv <;> omega
          refine ⟨⟨1, by omega⟩, ?_⟩
          have h1 : cL_n (k' := k') (extra := extra) u v ⟨a.val, by omega⟩ = cL_n (extra := extra) u v ⟨idx, by omega⟩ :=
            congrArg (cL_n (extra := extra) u v) (Fin.ext ha_eq)
          have h2 : cL_n (k' := k') (extra := extra) u v ⟨a.val + 1, by omega⟩ = cL_n (extra := extra) u v ⟨idx + 1, by omega⟩ :=
            congrArg (cL_n (extra := extra) u v) (Fin.ext (by dsimp; omega))
          rw [h1, h2]; simp only [Pnew, Finset.image_insert, Finset.image_singleton, cι_n_L, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte]
          ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; try (clear * -; tauto)
        · have ha_eq : a.val = idx - 1 := by
            have hv := congrArg Fin.val h; rw [hyval, cL_n_val] at hv; dsimp at hv; split_ifs at hv <;> omega
          refine ⟨⟨0, by omega⟩, ?_⟩
          have h1 : cL_n (k' := k') (extra := extra) u v ⟨a.val, by omega⟩ = cL_n (extra := extra) u v ⟨idx - 1, by omega⟩ :=
            congrArg (cL_n (extra := extra) u v) (Fin.ext ha_eq)
          have h2 : cL_n (k' := k') (extra := extra) u v ⟨a.val + 1, by omega⟩ = cL_n (extra := extra) u v ⟨idx, by omega⟩ :=
            congrArg (cL_n (extra := extra) u v) (Fin.ext (by dsimp; omega))
          rw [h1, h2]; simp only [Pnew, Finset.image_insert, Finset.image_singleton, cι_n_L, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte]
          ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; try (clear * -; tauto)
    · rintro ⟨a, rfl⟩
      refine ⟨?_, by simp⟩; fin_cases a
      · refine Finset.mem_image.mpr ⟨{cTopC m k' extra, cL_n (extra := extra) u v ⟨idx - 1, by omega⟩, cL_n (extra := extra) u v ⟨idx, by omega⟩},
          Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨idx - 1, by omega⟩, Finset.mem_univ _, by
            have hidx1 : (⟨idx - 1 + 1, by omega⟩ : Fin (k' + 2)) = ⟨idx, by omega⟩ := Fin.ext (by dsimp; omega); rw [hidx1]⟩), ?_⟩
        have hp0 : Pnew ⟨0, by omega⟩ = cι₀ m k' extra (cL₀ (extra := extra) u v ⟨idx - 1, by omega⟩) := by simp only [Pnew, Fin.val_mk, ↓reduceIte]
        have hp1 : Pnew ⟨1, by omega⟩ = cι_n u (cTopC m k' extra) := by simp only [Pnew, Fin.val_mk, Nat.reduceEqDiff, ↓reduceIte]
        simp only [Fin.val_zero, zero_add]; rw [hp0, hp1, Finset.image_insert, Finset.image_insert, Finset.image_singleton, cι_n_L, cι_n_L]
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; (clear * -; tauto)
      · refine Finset.mem_image.mpr ⟨{cTopC m k' extra, cL_n (extra := extra) u v ⟨idx, by omega⟩, cL_n (extra := extra) u v ⟨idx + 1, by omega⟩},
          Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨idx, by omega⟩, Finset.mem_univ _, rfl⟩), ?_⟩
        have hp1 : Pnew ⟨1, by omega⟩ = cι_n u (cTopC m k' extra) := by simp only [Pnew, Fin.val_mk, Nat.reduceEqDiff, ↓reduceIte]
        have hp2 : Pnew ⟨2, by omega⟩ = cι₀ m k' extra (cL₀ (extra := extra) u v ⟨idx + 1, by omega⟩) := by simp only [Pnew, Fin.val_mk, Nat.reduceEqDiff, ↓reduceIte]
        simp only [Fin.val_one, Nat.reduceAdd]; rw [hp1, hp2, Finset.image_insert, Finset.image_insert, Finset.image_singleton, cι_n_L, cι_n_L]
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; (clear * -; tauto)
  by_cases hidx_eq1 : idx = 1
  · let Pold : Fin 3 → Fin ((m + 2 * k' + extra + k') + 5) := fun a =>
      if a.val = 0 then cι₀ m k' extra (cL₀ (extra := extra) u v ⟨idx - 1, by omega⟩)
      else if a.val = 1 then cι₀ m k' extra (cQ₀ (extra := extra) u v ⟨idx, by omega⟩)
      else cι₀ m k' extra (cL₀ (extra := extra) u v ⟨idx + 1, by omega⟩)
    have hPold_inj : Function.Injective Pold := fin_inj_of_lt_ne fun a b hab heq => by
      have hv := congrArg Fin.val heq
      fin_cases a <;> fin_cases b <;> simp only [Pold, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk,
        Nat.reduceEqDiff, ↓reduceIte] at hab hv
      all_goals first | omega | (rw [cι₀_val, cι₀_val] at hv; first | (rw [cL₀_val, cQ₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega) | (rw [cQ₀_val, cL₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega) | (rw [cL₀_val, cL₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega))
    have hLQ0 : cL₀ (k' := k') (extra := extra) u v ⟨idx - 1, by omega⟩ = cQ₀ (k' := k') (extra := extra) u v ⟨0, by omega⟩ := by
      apply Fin.ext; rw [cL₀_val, cQ₀_val]; simp [hidx_eq1]
    have h1 : (⟨idx, by omega⟩ : Fin (k' + 2)) = ⟨1, by omega⟩ := Fin.ext hidx_eq1
    have h2 : (⟨idx + 1, by omega⟩ : Fin (k' + 2)) = ⟨2, by omega⟩ := Fin.ext (by dsimp; omega)
    refine cycle_splice hd cyc hcyc_inj hcyc_ne hlink (r := 1) (s := 1) (by omega) (by omega)
      Pold hPold_inj ?_ Pnew hPnew_inj hPnew_ne (by simp only [Pnew, Pold, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte]) (by simp only [Pnew, Pold, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte])
      (fun a ha0 halast k_idx => by fin_cases a <;> dsimp at ha0 halast; omega; exact hctop_fresh k_idx; omega) ?_
    · intro a; fin_cases a
      · refine Finset.mem_image.mpr ⟨cTopA₀ (extra := extra) u v ⟨0, by omega⟩,
          Finset.mem_insert_of_mem (hTin_sub (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_image_of_mem _ (Finset.mem_univ _))))), ?_⟩
        simp only [cTopA₀, Pold, Finset.image_insert, Finset.image_singleton, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte]; rw [hLQ0, h1]; try (ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; (clear * -; tauto))
      · refine Finset.mem_image.mpr ⟨cTopB₀ (extra := extra) u v ⟨0, by omega⟩,
          Finset.mem_insert_of_mem (hTin_sub (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image_of_mem _ (Finset.mem_univ _))))), ?_⟩
        simp only [cTopB₀, Pold, Finset.image_insert, Finset.image_singleton, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte]; rw [h1, h2]; try (ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; (clear * -; tauto))
    · intro t'; rw [hS_match t']; constructor
      · rintro ⟨hmem | htop | hbot, hL_in⟩
        · left; refine ⟨hmem.1, hL_in, fun a heq => ?_⟩
          fin_cases a
          · apply hmem.2 (cTopA₀ (extra := extra) u v ⟨0, by omega⟩) (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
            rw [heq]; simp only [cTopA₀, Pold, Finset.image_insert, Finset.image_singleton, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte]; rw [hLQ0, h1]; try (ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; (clear * -; tauto))
          · apply hmem.2 (cTopB₀ (extra := extra) u v ⟨0, by omega⟩) (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
            rw [heq]; simp only [cTopB₀, Pold, Finset.image_insert, Finset.image_singleton, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte]; rw [h1, h2]; try (ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; (clear * -; tauto))
        · right; exact (htop_iff t').mp ⟨htop, hL_in⟩
        · exact absurd hL_in (hbot_noL t' hbot)
      · rintro (⟨htS', hL_in, hnot_old⟩ | ⟨a, rfl⟩)
        · refine ⟨Or.inl ⟨htS', fun t_in htin heq => ?_⟩, hL_in⟩
          have hL_tin : cL₀ (extra := extra) u v ⟨idx, by omega⟩ ∈ t_in := by
            have : cι₀ m k' extra (cL₀ (extra := extra) u v ⟨idx, by omega⟩) ∈ t_in.image (cι₀ m k' extra) := heq ▸ hL_in
            obtain ⟨y, hyt, hy⟩ := Finset.mem_image.mp this
            exact ((cι₀ m k' extra).injective hy) ▸ hyt
          rcases Finset.mem_union.mp htin with ht_top | ht_bot
          · rcases Finset.mem_union.mp ht_top with hA | hB
            · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA
              have hi0 : i.val = 0 := by
                simp only [cTopA₀, Finset.mem_insert, Finset.mem_singleton] at hL_tin
                rcases hL_tin with h | h | h
                · have hv := congrArg Fin.val h; rw [cL₀_val, cQ₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
                · have hv := congrArg Fin.val h; rw [cL₀_val, cQ₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
                · have hv := congrArg Fin.val h; rw [cL₀_val, cL₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
              apply hnot_old ⟨0, by omega⟩; rw [heq, show i = ⟨0, by omega⟩ from Fin.ext hi0]
              simp only [cTopA₀, Pold, Finset.image_insert, Finset.image_singleton, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte]; rw [hLQ0, h1]; try (ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; (clear * -; tauto))
            · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hB
              have hi0 : i.val = 0 := by
                simp only [cTopB₀, Finset.mem_insert, Finset.mem_singleton] at hL_tin
                rcases hL_tin with h | h | h
                · have hv := congrArg Fin.val h; rw [cL₀_val, cQ₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
                · have hv := congrArg Fin.val h; rw [cL₀_val, cL₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
                · have hv := congrArg Fin.val h; rw [cL₀_val, cL₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
              apply hnot_old ⟨1, by omega⟩; rw [heq, show i = ⟨0, by omega⟩ from Fin.ext hi0]
              simp only [cTopB₀, Pold, Finset.image_insert, Finset.image_singleton, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte]; rw [h1, h2]; try (ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; (clear * -; tauto))
          · rcases Finset.mem_union.mp ht_bot with hC | hD
            · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hC
              simp only [cBotC₀, Finset.mem_insert, Finset.mem_singleton] at hL_tin
              rcases hL_tin with h | h | h
              · have hv := congrArg Fin.val h; rw [cL₀_val, cQ₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
              · have hv := congrArg Fin.val h; rw [cL₀_val, cQ₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
              · have hv := congrArg Fin.val h; rw [cL₀_val, cR₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
            · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hD
              simp only [cBotD₀, Finset.mem_insert, Finset.mem_singleton] at hL_tin
              rcases hL_tin with h | h | h
              · have hv := congrArg Fin.val h; rw [cL₀_val, cQ₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
              · have hv := congrArg Fin.val h; rw [cL₀_val, cR₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
              · have hv := congrArg Fin.val h; rw [cL₀_val, cR₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
        · obtain ⟨htop, hL_in⟩ := (htop_iff _).mpr ⟨a, rfl⟩; exact ⟨Or.inr (Or.inl htop), hL_in⟩
  · have hidx2 : 2 ≤ idx := by omega
    let Pold : Fin 4 → Fin ((m + 2 * k' + extra + k') + 5) := fun a =>
      if a.val = 0 then cι₀ m k' extra (cL₀ (extra := extra) u v ⟨idx - 1, by omega⟩)
      else if a.val = 1 then cι₀ m k' extra (cQ₀ (extra := extra) u v ⟨idx - 1, by omega⟩)
      else if a.val = 2 then cι₀ m k' extra (cQ₀ (extra := extra) u v ⟨idx, by omega⟩)
      else cι₀ m k' extra (cL₀ (extra := extra) u v ⟨idx + 1, by omega⟩)
    have hPold_inj : Function.Injective Pold := fin_inj_of_lt_ne fun a b hab heq => by
      have hv := congrArg Fin.val heq
      fin_cases a <;> fin_cases b <;> simp only [Pold, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk,
        Nat.reduceEqDiff, ↓reduceIte] at hab hv
      all_goals first
        | omega
        | (rw [cι₀_val, cι₀_val] at hv; first
            | (rw [cL₀_val, cQ₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega)
            | (rw [cQ₀_val, cL₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega)
            | (rw [cL₀_val, cL₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega)
            | (rw [cQ₀_val, cQ₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega))
    have ha1 : (⟨idx - 2 + 1, by omega⟩ : Fin (k' + 2)) = ⟨idx - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    have ha2 : (⟨idx - 2 + 2, by omega⟩ : Fin (k' + 2)) = ⟨idx, by omega⟩ := Fin.ext (by dsimp; omega)
    have hb1 : (⟨idx - 1 + 1, by omega⟩ : Fin (k' + 2)) = ⟨idx, by omega⟩ := Fin.ext (by dsimp; omega)
    have hb2 : (⟨idx - 1 + 2, by omega⟩ : Fin (k' + 2)) = ⟨idx + 1, by omega⟩ := Fin.ext (by dsimp; omega)
    refine cycle_splice hd cyc hcyc_inj hcyc_ne hlink (r := 2) (s := 1) (by omega) (by omega)
      Pold hPold_inj ?_ Pnew hPnew_inj hPnew_ne (by simp only [Pnew, Pold, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte]) (by simp only [Pnew, Pold, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte])
      (fun a ha0 halast k_idx => by fin_cases a <;> dsimp at ha0 halast; omega; exact hctop_fresh k_idx; omega) ?_
    · intro a; fin_cases a
      · refine Finset.mem_image.mpr ⟨cTopB₀ (extra := extra) u v ⟨idx - 2, by omega⟩,
          Finset.mem_insert_of_mem (hTin_sub (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image_of_mem _ (Finset.mem_univ _))))), ?_⟩
        have hp0 : Pold ⟨0, by omega⟩ = cι₀ m k' extra (cL₀ (extra := extra) u v ⟨idx - 1, by omega⟩) := by simp only [Pold, Fin.val_mk, ↓reduceIte]
        have hp1 : Pold ⟨1, by omega⟩ = cι₀ m k' extra (cQ₀ (extra := extra) u v ⟨idx - 1, by omega⟩) := by simp only [Pold, Fin.val_mk, Nat.reduceEqDiff, ↓reduceIte]
        simp only [Fin.val_zero, zero_add]; rw [hp0, hp1]; dsimp only [cTopB₀]; rw [ha1, ha2, Finset.image_insert, Finset.image_insert, Finset.image_singleton]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; (clear * -; tauto)
      · refine Finset.mem_image.mpr ⟨cTopA₀ (extra := extra) u v ⟨idx - 1, by omega⟩,
          Finset.mem_insert_of_mem (hTin_sub (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_image_of_mem _ (Finset.mem_univ _))))), ?_⟩
        have hp1 : Pold ⟨1, by omega⟩ = cι₀ m k' extra (cQ₀ (extra := extra) u v ⟨idx - 1, by omega⟩) := by simp only [Pold, Fin.val_mk, Nat.reduceEqDiff, ↓reduceIte]
        have hp2 : Pold ⟨2, by omega⟩ = cι₀ m k' extra (cQ₀ (extra := extra) u v ⟨idx, by omega⟩) := by simp only [Pold, Fin.val_mk, Nat.reduceEqDiff, ↓reduceIte]
        simp only [Fin.val_one, Nat.reduceAdd]; rw [hp1, hp2]; dsimp only [cTopA₀]; rw [hb1, Finset.image_insert, Finset.image_insert, Finset.image_singleton]
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; (clear * -; tauto)
      · refine Finset.mem_image.mpr ⟨cTopB₀ (extra := extra) u v ⟨idx - 1, by omega⟩,
          Finset.mem_insert_of_mem (hTin_sub (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image_of_mem _ (Finset.mem_univ _))))), ?_⟩
        have hp2 : Pold ⟨2, by omega⟩ = cι₀ m k' extra (cQ₀ (extra := extra) u v ⟨idx, by omega⟩) := by simp only [Pold, Fin.val_mk, Nat.reduceEqDiff, ↓reduceIte]
        have hp3 : Pold ⟨3, by omega⟩ = cι₀ m k' extra (cL₀ (extra := extra) u v ⟨idx + 1, by omega⟩) := by simp only [Pold, Fin.val_mk, Nat.reduceEqDiff, ↓reduceIte]
        simp only [Fin.val_two, Nat.reduceAdd]; rw [hp2, hp3]; dsimp only [cTopB₀]; rw [hb1, hb2, Finset.image_insert, Finset.image_insert, Finset.image_singleton]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; (clear * -; tauto)
    · intro t'; rw [hS_match t']; constructor
      · rintro ⟨hmem | htop | hbot, hL_in⟩
        · left; refine ⟨hmem.1, hL_in, fun a heq => ?_⟩
          fin_cases a
          · apply hmem.2 (cTopB₀ (extra := extra) u v ⟨idx - 2, by omega⟩) (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
            rw [heq]
            have hp0 : Pold ⟨0, by omega⟩ = cι₀ m k' extra (cL₀ (extra := extra) u v ⟨idx - 1, by omega⟩) := by simp only [Pold, Fin.val_mk, ↓reduceIte]
            have hp1 : Pold ⟨1, by omega⟩ = cι₀ m k' extra (cQ₀ (extra := extra) u v ⟨idx - 1, by omega⟩) := by simp only [Pold, Fin.val_mk, Nat.reduceEqDiff, ↓reduceIte]
            simp only [Fin.val_zero, zero_add]; rw [hp0, hp1]; dsimp only [cTopB₀]; rw [ha1, ha2, Finset.image_insert, Finset.image_insert, Finset.image_singleton]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; (clear * -; tauto)
          · apply hmem.2 (cTopA₀ (extra := extra) u v ⟨idx - 1, by omega⟩) (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
            rw [heq]
            have hp1 : Pold ⟨1, by omega⟩ = cι₀ m k' extra (cQ₀ (extra := extra) u v ⟨idx - 1, by omega⟩) := by simp only [Pold, Fin.val_mk, Nat.reduceEqDiff, ↓reduceIte]
            have hp2 : Pold ⟨2, by omega⟩ = cι₀ m k' extra (cQ₀ (extra := extra) u v ⟨idx, by omega⟩) := by simp only [Pold, Fin.val_mk, Nat.reduceEqDiff, ↓reduceIte]
            simp only [Fin.val_one, Nat.reduceAdd]; rw [hp1, hp2]; dsimp only [cTopA₀]; rw [hb1, Finset.image_insert, Finset.image_insert, Finset.image_singleton]
            ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; (clear * -; tauto)
          · apply hmem.2 (cTopB₀ (extra := extra) u v ⟨idx - 1, by omega⟩) (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
            rw [heq]
            have hp2 : Pold ⟨2, by omega⟩ = cι₀ m k' extra (cQ₀ (extra := extra) u v ⟨idx, by omega⟩) := by simp only [Pold, Fin.val_mk, Nat.reduceEqDiff, ↓reduceIte]
            have hp3 : Pold ⟨3, by omega⟩ = cι₀ m k' extra (cL₀ (extra := extra) u v ⟨idx + 1, by omega⟩) := by simp only [Pold, Fin.val_mk, Nat.reduceEqDiff, ↓reduceIte]
            simp only [Fin.val_two, Nat.reduceAdd]; rw [hp2, hp3]; dsimp only [cTopB₀]; rw [hb1, hb2, Finset.image_insert, Finset.image_insert, Finset.image_singleton]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; (clear * -; tauto)
        · right; exact (htop_iff t').mp ⟨htop, hL_in⟩
        · exact absurd hL_in (hbot_noL t' hbot)
      · rintro (⟨htS', hL_in, hnot_old⟩ | ⟨a, rfl⟩)
        · refine ⟨Or.inl ⟨htS', fun t_in htin heq => ?_⟩, hL_in⟩
          have hL_tin : cL₀ (extra := extra) u v ⟨idx, by omega⟩ ∈ t_in := by
            have : cι₀ m k' extra (cL₀ (extra := extra) u v ⟨idx, by omega⟩) ∈ t_in.image (cι₀ m k' extra) := heq ▸ hL_in
            obtain ⟨y, hyt, hy⟩ := Finset.mem_image.mp this
            exact ((cι₀ m k' extra).injective hy) ▸ hyt
          rcases Finset.mem_union.mp htin with ht_top | ht_bot
          · rcases Finset.mem_union.mp ht_top with hA | hB
            · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA
              have hi_eq : i.val = idx - 1 := by
                simp only [cTopA₀, Finset.mem_insert, Finset.mem_singleton] at hL_tin
                rcases hL_tin with h | h | h
                · have hv := congrArg Fin.val h; rw [cL₀_val, cQ₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
                · have hv := congrArg Fin.val h; rw [cL₀_val, cQ₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
                · have hv := congrArg Fin.val h; rw [cL₀_val, cL₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
              apply hnot_old ⟨1, by omega⟩; rw [heq, show i = ⟨idx - 1, by omega⟩ from Fin.ext hi_eq]
              have hp1 : Pold ⟨1, by omega⟩ = cι₀ m k' extra (cQ₀ (extra := extra) u v ⟨idx - 1, by omega⟩) := by simp only [Pold, Fin.val_mk, Nat.reduceEqDiff, ↓reduceIte]
              have hp2 : Pold ⟨2, by omega⟩ = cι₀ m k' extra (cQ₀ (extra := extra) u v ⟨idx, by omega⟩) := by simp only [Pold, Fin.val_mk, Nat.reduceEqDiff, ↓reduceIte]
              simp only [Fin.val_one, Nat.reduceAdd]; rw [hp1, hp2]; dsimp only [cTopA₀]; rw [hb1, Finset.image_insert, Finset.image_insert, Finset.image_singleton]
              ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; (clear * -; tauto)
            · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hB
              have hi_or : i.val = idx - 2 ∨ i.val = idx - 1 := by
                simp only [cTopB₀, Finset.mem_insert, Finset.mem_singleton] at hL_tin
                rcases hL_tin with h | h | h
                · have hv := congrArg Fin.val h; rw [cL₀_val, cQ₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
                · have hv := congrArg Fin.val h; rw [cL₀_val, cL₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
                · have hv := congrArg Fin.val h; rw [cL₀_val, cL₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
              rcases hi_or with hi_eq | hi_eq
              · apply hnot_old ⟨0, by omega⟩; rw [heq, show i = ⟨idx - 2, by omega⟩ from Fin.ext hi_eq]
                have hp0 : Pold ⟨0, by omega⟩ = cι₀ m k' extra (cL₀ (extra := extra) u v ⟨idx - 1, by omega⟩) := by simp only [Pold, Fin.val_mk, ↓reduceIte]
                have hp1 : Pold ⟨1, by omega⟩ = cι₀ m k' extra (cQ₀ (extra := extra) u v ⟨idx - 1, by omega⟩) := by simp only [Pold, Fin.val_mk, Nat.reduceEqDiff, ↓reduceIte]
                simp only [Fin.val_zero, zero_add]; rw [hp0, hp1]; dsimp only [cTopB₀]; rw [ha1, ha2, Finset.image_insert, Finset.image_insert, Finset.image_singleton]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; (clear * -; tauto)
              · apply hnot_old ⟨2, by omega⟩; rw [heq, show i = ⟨idx - 1, by omega⟩ from Fin.ext hi_eq]
                have hp2 : Pold ⟨2, by omega⟩ = cι₀ m k' extra (cQ₀ (extra := extra) u v ⟨idx, by omega⟩) := by simp only [Pold, Fin.val_mk, Nat.reduceEqDiff, ↓reduceIte]
                have hp3 : Pold ⟨3, by omega⟩ = cι₀ m k' extra (cL₀ (extra := extra) u v ⟨idx + 1, by omega⟩) := by simp only [Pold, Fin.val_mk, Nat.reduceEqDiff, ↓reduceIte]
                simp only [Fin.val_two, Nat.reduceAdd]; rw [hp2, hp3]; dsimp only [cTopB₀]; rw [hb1, hb2, Finset.image_insert, Finset.image_insert, Finset.image_singleton]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; (clear * -; tauto)
          · rcases Finset.mem_union.mp ht_bot with hC | hD
            · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hC
              simp only [cBotC₀, Finset.mem_insert, Finset.mem_singleton] at hL_tin
              rcases hL_tin with h | h | h
              · have hv := congrArg Fin.val h; rw [cL₀_val, cQ₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
              · have hv := congrArg Fin.val h; rw [cL₀_val, cQ₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
              · have hv := congrArg Fin.val h; rw [cL₀_val, cR₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
            · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hD
              simp only [cBotD₀, Finset.mem_insert, Finset.mem_singleton] at hL_tin
              rcases hL_tin with h | h | h
              · have hv := congrArg Fin.val h; rw [cL₀_val, cQ₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
              · have hv := congrArg Fin.val h; rw [cL₀_val, cR₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
              · have hv := congrArg Fin.val h; rw [cL₀_val, cR₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
        · obtain ⟨htop, hL_in⟩ := (htop_iff _).mpr ⟨a, rfl⟩; exact ⟨Or.inr (Or.inl htop), hL_in⟩

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4096 in
private lemma corridor_int_R {m k' extra : ℕ} (hk' : 1 ≤ k') {u v : Fin m} (huv : u ≠ v)
    {T₀ : Finset (Finset (Fin ((m + 2 * k' + extra + k') + 3)))}
    {S_n' : Finset (Finset (Fin ((m + 2 * k' + extra + k') + 5)))}
    (hTin_sub : cTin (extra := extra) u v ⊆ T₀)
    (hsphere₀ : IsSphereTriangulation ((m + 2 * k' + extra + k') + 3) (insert (outerTri ((m + 2 * k' + extra + k'))) T₀))
    (hS_match : ∀ t' : Finset (Fin ((m + 2 * k' + extra + k') + 5)),
      t' ∈ S_n' ↔
        ((t' ∈ (insert (outerTri ((m + 2 * k' + extra + k'))) T₀).image (Finset.image (cι₀ m k' extra)) ∧
            ∀ t_in ∈ cTin (extra := extra) u v, t' ≠ t_in.image (cι₀ m k' extra)) ∨
         t' ∈ (cTtop_n (k' := k') (extra := extra) u v).image (Finset.image (cι_n u)) ∨
         t' ∈ (cTbot_n (k' := k') (extra := extra) u v).image (Finset.image (cι_n u))))
    (idx : ℕ) (hidx1 : 1 ≤ idx) (hidxk : idx ≤ k') :
    IsInteriorVertex S_n' (cι₀ m k' extra (cR₀ (extra := extra) u v ⟨idx, by omega⟩)) := by
  have hu_lt := u.isLt; have hv_lt := v.isLt
  have huv_val : u.val ≠ v.val := fun he => huv (Fin.ext he)
  obtain ⟨d, hd, cyc, hcyc_inj, hcyc_ne, hlink⟩ :=
    isInteriorVertex_to_image_emb (cι₀ m k' extra) (hsphere₀.2.1 (cR₀ (extra := extra) u v ⟨idx, by omega⟩))
  have hcbot_fresh : ∀ a : Fin d, cι_n (k' := k') (extra := extra) u (cBotC m k' extra) ≠ cyc a := by
    intro a h
    have hmem := (hlink _).mpr ⟨a, rfl⟩
    obtain ⟨t₀, _, hteq⟩ := Finset.mem_image.mp hmem.1
    have : cι_n u (cBotC m k' extra) ∈ t₀.image (cι₀ m k' extra) := hteq ▸ h ▸ by simp
    obtain ⟨y, _, hy⟩ := Finset.mem_image.mp this
    have hv := congrArg Fin.val hy; rw [cι_n_cbot] at hv; dsimp [cι₀] at hv; have := y.isLt; omega
  let Pnew : Fin 3 → Fin ((m + 2 * k' + extra + k') + 5) := fun a =>
    if a.val = 0 then cι₀ m k' extra (cR₀ (extra := extra) u v ⟨idx - 1, by omega⟩)
    else if a.val = 1 then cι_n u (cBotC m k' extra)
    else cι₀ m k' extra (cR₀ (extra := extra) u v ⟨idx + 1, by omega⟩)
  have hPnew_inj : Function.Injective Pnew := fin_inj_of_lt_ne fun a b hab heq => by
    have hv := congrArg Fin.val heq
    fin_cases a <;> fin_cases b <;> simp only [Pnew, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk,
      Nat.reduceEqDiff, ↓reduceIte] at hab hv
    all_goals first | omega | (rw [cι_n_cbot] at hv; dsimp [cι₀] at hv; rw [cR₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega) | (dsimp [cι₀] at hv; rw [cR₀_val, cR₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega)
  have hPnew_ne : ∀ a : Fin 3, Pnew a ≠ cι₀ m k' extra (cR₀ (extra := extra) u v ⟨idx, by omega⟩) := fun a h => by
    have hv := congrArg Fin.val h
    fin_cases a <;> simp only [Pnew, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk,
      Nat.reduceEqDiff, ↓reduceIte] at hv
    · dsimp [cι₀] at hv; rw [cR₀_val, cR₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
    · rw [cι_n_cbot] at hv; dsimp [cι₀] at hv; rw [cR₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
    · dsimp [cι₀] at hv; rw [cR₀_val, cR₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
  have htop_noR : ∀ t' ∈ (cTtop_n (k' := k') (extra := extra) u v).image (Finset.image (cι_n u)),
      cι₀ m k' extra (cR₀ (extra := extra) u v ⟨idx, by omega⟩) ∉ t' := by
    intro t' ht' hmem
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp ht'
    obtain ⟨y, hyt, hy⟩ := Finset.mem_image.mp hmem
    have hyR : y = cR_n (extra := extra) u v ⟨idx, by omega⟩ := (cι_n u).injective (hy.trans (cι_n_R u v _).symm)
    rw [hyR] at hyt
    have hyval : (cR_n (k' := k') (extra := extra) u v ⟨idx, by omega⟩).val = m + k' + (idx - 1) := by
      rw [cR_n_val]; dsimp; split_ifs <;> omega
    rcases Finset.mem_insert.mp ht with rfl | htop'
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hyt
      rcases hyt with h | h | h <;> (have hv := congrArg Fin.val h; rw [hyval] at hv; dsimp [cTopC, cu_n, cv_n] at hv; omega)
    · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp htop'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hyt
      rcases hyt with h | h | h
      · have hv := congrArg Fin.val h; rw [hyval] at hv; dsimp [cTopC] at hv; omega
      · have hv := congrArg Fin.val h; rw [hyval, cL_n_val] at hv; dsimp at hv; split_ifs at hv <;> omega
      · have hv := congrArg Fin.val h; rw [hyval, cL_n_val] at hv; dsimp at hv; split_ifs at hv <;> omega
  have hbot_iff : ∀ t',
      (t' ∈ (cTbot_n (k' := k') (extra := extra) u v).image (Finset.image (cι_n u)) ∧
        cι₀ m k' extra (cR₀ (extra := extra) u v ⟨idx, by omega⟩) ∈ t') ↔
        ∃ a : Fin 2, t' = {cι₀ m k' extra (cR₀ (extra := extra) u v ⟨idx, by omega⟩), Pnew ⟨a.val, by omega⟩, Pnew ⟨a.val + 1, by omega⟩} := by
    intro t'; constructor
    · rintro ⟨hbot, hR_in⟩
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hbot
      obtain ⟨y, hyt, hy⟩ := Finset.mem_image.mp hR_in
      have hyR : y = cR_n (extra := extra) u v ⟨idx, by omega⟩ := (cι_n u).injective (hy.trans (cι_n_R u v _).symm)
      rw [hyR] at hyt
      have hyval : (cR_n (k' := k') (extra := extra) u v ⟨idx, by omega⟩).val = m + k' + (idx - 1) := by
        rw [cR_n_val]; dsimp; split_ifs <;> omega
      rcases Finset.mem_insert.mp ht with rfl | hbot'
      · exfalso; simp only [Finset.mem_insert, Finset.mem_singleton] at hyt
        rcases hyt with h | h | h <;> (have hv := congrArg Fin.val h; rw [hyval] at hv; dsimp [cBotC, cu_n, cv_n] at hv; omega)
      · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hbot'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hyt
        rcases hyt with h | h | h
        · exfalso; have hv := congrArg Fin.val h; rw [hyval] at hv; dsimp [cBotC] at hv; omega
        · have ha_eq : a.val = idx := by
            have hv := congrArg Fin.val h; rw [hyval, cR_n_val] at hv; dsimp at hv; split_ifs at hv <;> omega
          refine ⟨⟨1, by omega⟩, ?_⟩
          have h1 : cR_n (k' := k') (extra := extra) u v ⟨a.val, by omega⟩ = cR_n (extra := extra) u v ⟨idx, by omega⟩ :=
            congrArg (cR_n (extra := extra) u v) (Fin.ext ha_eq)
          have h2 : cR_n (k' := k') (extra := extra) u v ⟨a.val + 1, by omega⟩ = cR_n (extra := extra) u v ⟨idx + 1, by omega⟩ :=
            congrArg (cR_n (extra := extra) u v) (Fin.ext (by dsimp; omega))
          rw [h1, h2]; simp only [Pnew, Finset.image_insert, Finset.image_singleton, cι_n_R, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte]
          ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; try (clear * -; tauto)
        · have ha_eq : a.val = idx - 1 := by
            have hv := congrArg Fin.val h; rw [hyval, cR_n_val] at hv; dsimp at hv; split_ifs at hv <;> omega
          refine ⟨⟨0, by omega⟩, ?_⟩
          have h1 : cR_n (k' := k') (extra := extra) u v ⟨a.val, by omega⟩ = cR_n (extra := extra) u v ⟨idx - 1, by omega⟩ :=
            congrArg (cR_n (extra := extra) u v) (Fin.ext ha_eq)
          have h2 : cR_n (k' := k') (extra := extra) u v ⟨a.val + 1, by omega⟩ = cR_n (extra := extra) u v ⟨idx, by omega⟩ :=
            congrArg (cR_n (extra := extra) u v) (Fin.ext (by dsimp; omega))
          rw [h1, h2]; simp only [Pnew, Finset.image_insert, Finset.image_singleton, cι_n_R, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte]
          ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; try (clear * -; tauto)
    · rintro ⟨a, rfl⟩
      refine ⟨?_, by simp⟩; fin_cases a
      · refine Finset.mem_image.mpr ⟨{cBotC m k' extra, cR_n (extra := extra) u v ⟨idx - 1, by omega⟩, cR_n (extra := extra) u v ⟨idx, by omega⟩},
          Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨idx - 1, by omega⟩, Finset.mem_univ _, by
            have hidx1 : (⟨idx - 1 + 1, by omega⟩ : Fin (k' + 2)) = ⟨idx, by omega⟩ := Fin.ext (by dsimp; omega); rw [hidx1]⟩), ?_⟩
        have hp0 : Pnew ⟨0, by omega⟩ = cι₀ m k' extra (cR₀ (extra := extra) u v ⟨idx - 1, by omega⟩) := by simp only [Pnew, Fin.val_mk, ↓reduceIte]
        have hp1 : Pnew ⟨1, by omega⟩ = cι_n u (cBotC m k' extra) := by simp only [Pnew, Fin.val_mk, Nat.reduceEqDiff, ↓reduceIte]
        simp only [Fin.val_zero, zero_add]; rw [hp0, hp1, Finset.image_insert, Finset.image_insert, Finset.image_singleton, cι_n_R, cι_n_R]
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; (clear * -; tauto)
      · refine Finset.mem_image.mpr ⟨{cBotC m k' extra, cR_n (extra := extra) u v ⟨idx, by omega⟩, cR_n (extra := extra) u v ⟨idx + 1, by omega⟩},
          Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨idx, by omega⟩, Finset.mem_univ _, rfl⟩), ?_⟩
        have hp1 : Pnew ⟨1, by omega⟩ = cι_n u (cBotC m k' extra) := by simp only [Pnew, Fin.val_mk, Nat.reduceEqDiff, ↓reduceIte]
        have hp2 : Pnew ⟨2, by omega⟩ = cι₀ m k' extra (cR₀ (extra := extra) u v ⟨idx + 1, by omega⟩) := by simp only [Pnew, Fin.val_mk, Nat.reduceEqDiff, ↓reduceIte]
        simp only [Fin.val_one, Nat.reduceAdd]; rw [hp1, hp2, Finset.image_insert, Finset.image_insert, Finset.image_singleton, cι_n_R, cι_n_R]
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; (clear * -; tauto)
  by_cases hidx_eq1 : idx = 1
  · let Pold : Fin 3 → Fin ((m + 2 * k' + extra + k') + 5) := fun a =>
      if a.val = 0 then cι₀ m k' extra (cR₀ (extra := extra) u v ⟨idx - 1, by omega⟩)
      else if a.val = 1 then cι₀ m k' extra (cQ₀ (extra := extra) u v ⟨idx, by omega⟩)
      else cι₀ m k' extra (cR₀ (extra := extra) u v ⟨idx + 1, by omega⟩)
    have hPold_inj : Function.Injective Pold := fin_inj_of_lt_ne fun a b hab heq => by
      have hv := congrArg Fin.val heq
      fin_cases a <;> fin_cases b <;> simp only [Pold, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk,
        Nat.reduceEqDiff, ↓reduceIte] at hab hv
      all_goals first | omega | (rw [cι₀_val, cι₀_val] at hv; first | (rw [cR₀_val, cQ₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega) | (rw [cQ₀_val, cR₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega) | (rw [cR₀_val, cR₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega))
    have hRQ0 : cR₀ (k' := k') (extra := extra) u v ⟨idx - 1, by omega⟩ = cQ₀ (k' := k') (extra := extra) u v ⟨0, by omega⟩ := by
      apply Fin.ext; rw [cR₀_val, cQ₀_val]; simp [hidx_eq1]
    have h1 : (⟨idx, by omega⟩ : Fin (k' + 2)) = ⟨1, by omega⟩ := Fin.ext hidx_eq1
    have h2 : (⟨idx + 1, by omega⟩ : Fin (k' + 2)) = ⟨2, by omega⟩ := Fin.ext (by dsimp; omega)
    refine cycle_splice hd cyc hcyc_inj hcyc_ne hlink (r := 1) (s := 1) (by omega) (by omega)
      Pold hPold_inj ?_ Pnew hPnew_inj hPnew_ne (by simp only [Pnew, Pold, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte]) (by simp only [Pnew, Pold, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte])
      (fun a ha0 halast k_idx => by fin_cases a <;> dsimp at ha0 halast; omega; exact hcbot_fresh k_idx; omega) ?_
    · intro a; fin_cases a
      · refine Finset.mem_image.mpr ⟨cBotC₀ (extra := extra) u v ⟨0, by omega⟩,
          Finset.mem_insert_of_mem (hTin_sub (Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_image_of_mem _ (Finset.mem_univ _))))), ?_⟩
        simp only [cBotC₀, Pold, Finset.image_insert, Finset.image_singleton, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte]; rw [hRQ0, h1]; try (ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; (clear * -; tauto))
      · refine Finset.mem_image.mpr ⟨cBotD₀ (extra := extra) u v ⟨0, by omega⟩,
          Finset.mem_insert_of_mem (hTin_sub (Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_image_of_mem _ (Finset.mem_univ _))))), ?_⟩
        simp only [cBotD₀, Pold, Finset.image_insert, Finset.image_singleton, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte]; rw [h1, h2]; try (ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; (clear * -; tauto))
    · intro t'; rw [hS_match t']; constructor
      · rintro ⟨hmem | htop | hbot, hR_in⟩
        · left; refine ⟨hmem.1, hR_in, fun a heq => ?_⟩
          fin_cases a
          · apply hmem.2 (cBotC₀ (extra := extra) u v ⟨0, by omega⟩) (Finset.mem_union_right _ (Finset.mem_union_left _
              (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
            rw [heq]; simp only [cBotC₀, Pold, Finset.image_insert, Finset.image_singleton, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte]; rw [hRQ0, h1]; try (ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; (clear * -; tauto))
          · apply hmem.2 (cBotD₀ (extra := extra) u v ⟨0, by omega⟩) (Finset.mem_union_right _ (Finset.mem_union_right _
              (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
            rw [heq]; simp only [cBotD₀, Pold, Finset.image_insert, Finset.image_singleton, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte]; rw [h1, h2]; try (ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; (clear * -; tauto))
        · exact absurd hR_in (htop_noR t' htop)
        · right; exact (hbot_iff t').mp ⟨hbot, hR_in⟩
      · rintro (⟨htS', hR_in, hnot_old⟩ | ⟨a, rfl⟩)
        · refine ⟨Or.inl ⟨htS', fun t_in htin heq => ?_⟩, hR_in⟩
          have hR_tin : cR₀ (extra := extra) u v ⟨idx, by omega⟩ ∈ t_in := by
            have : cι₀ m k' extra (cR₀ (extra := extra) u v ⟨idx, by omega⟩) ∈ t_in.image (cι₀ m k' extra) := heq ▸ hR_in
            obtain ⟨y, hyt, hy⟩ := Finset.mem_image.mp this
            exact ((cι₀ m k' extra).injective hy) ▸ hyt
          rcases Finset.mem_union.mp htin with ht_top | ht_bot
          · rcases Finset.mem_union.mp ht_top with hA | hB
            · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA
              simp only [cTopA₀, Finset.mem_insert, Finset.mem_singleton] at hR_tin
              rcases hR_tin with h | h | h
              · have hv := congrArg Fin.val h; rw [cR₀_val, cQ₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
              · have hv := congrArg Fin.val h; rw [cR₀_val, cQ₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
              · have hv := congrArg Fin.val h; rw [cR₀_val, cL₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
            · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hB
              simp only [cTopB₀, Finset.mem_insert, Finset.mem_singleton] at hR_tin
              rcases hR_tin with h | h | h
              · have hv := congrArg Fin.val h; rw [cR₀_val, cQ₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
              · have hv := congrArg Fin.val h; rw [cR₀_val, cL₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
              · have hv := congrArg Fin.val h; rw [cR₀_val, cL₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
          · rcases Finset.mem_union.mp ht_bot with hC | hD
            · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hC
              have hi0 : i.val = 0 := by
                simp only [cBotC₀, Finset.mem_insert, Finset.mem_singleton] at hR_tin
                rcases hR_tin with h | h | h
                · have hv := congrArg Fin.val h; rw [cR₀_val, cQ₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
                · have hv := congrArg Fin.val h; rw [cR₀_val, cQ₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
                · have hv := congrArg Fin.val h; rw [cR₀_val, cR₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
              apply hnot_old ⟨0, by omega⟩; rw [heq, show i = ⟨0, by omega⟩ from Fin.ext hi0]
              simp only [cBotC₀, Pold, Finset.image_insert, Finset.image_singleton, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte]; rw [hRQ0, h1]; try (ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; (clear * -; tauto))
            · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hD
              have hi0 : i.val = 0 := by
                simp only [cBotD₀, Finset.mem_insert, Finset.mem_singleton] at hR_tin
                rcases hR_tin with h | h | h
                · have hv := congrArg Fin.val h; rw [cR₀_val, cQ₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
                · have hv := congrArg Fin.val h; rw [cR₀_val, cR₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
                · have hv := congrArg Fin.val h; rw [cR₀_val, cR₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
              apply hnot_old ⟨1, by omega⟩; rw [heq, show i = ⟨0, by omega⟩ from Fin.ext hi0]
              simp only [cBotD₀, Pold, Finset.image_insert, Finset.image_singleton, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte]; rw [h1, h2]; try (ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; (clear * -; tauto))
        · obtain ⟨hbot, hR_in⟩ := (hbot_iff _).mpr ⟨a, rfl⟩; exact ⟨Or.inr (Or.inr hbot), hR_in⟩
  · have hidx2 : 2 ≤ idx := by omega
    let Pold : Fin 4 → Fin ((m + 2 * k' + extra + k') + 5) := fun a =>
      if a.val = 0 then cι₀ m k' extra (cR₀ (extra := extra) u v ⟨idx - 1, by omega⟩)
      else if a.val = 1 then cι₀ m k' extra (cQ₀ (extra := extra) u v ⟨idx - 1, by omega⟩)
      else if a.val = 2 then cι₀ m k' extra (cQ₀ (extra := extra) u v ⟨idx, by omega⟩)
      else cι₀ m k' extra (cR₀ (extra := extra) u v ⟨idx + 1, by omega⟩)
    have hPold_inj : Function.Injective Pold := fin_inj_of_lt_ne fun a b hab heq => by
      have hv := congrArg Fin.val heq
      fin_cases a <;> fin_cases b <;> simp only [Pold, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk,
        Nat.reduceEqDiff, ↓reduceIte] at hab hv
      all_goals first
        | omega
        | (rw [cι₀_val, cι₀_val] at hv; first
            | (rw [cR₀_val, cQ₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega)
            | (rw [cQ₀_val, cR₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega)
            | (rw [cR₀_val, cR₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega)
            | (rw [cQ₀_val, cQ₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega))
    have ha1 : (⟨idx - 2 + 1, by omega⟩ : Fin (k' + 2)) = ⟨idx - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    have ha2 : (⟨idx - 2 + 2, by omega⟩ : Fin (k' + 2)) = ⟨idx, by omega⟩ := Fin.ext (by dsimp; omega)
    have hb1 : (⟨idx - 1 + 1, by omega⟩ : Fin (k' + 2)) = ⟨idx, by omega⟩ := Fin.ext (by dsimp; omega)
    have hb2 : (⟨idx - 1 + 2, by omega⟩ : Fin (k' + 2)) = ⟨idx + 1, by omega⟩ := Fin.ext (by dsimp; omega)
    refine cycle_splice hd cyc hcyc_inj hcyc_ne hlink (r := 2) (s := 1) (by omega) (by omega)
      Pold hPold_inj ?_ Pnew hPnew_inj hPnew_ne (by simp only [Pnew, Pold, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte]) (by simp only [Pnew, Pold, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte])
      (fun a ha0 halast k_idx => by fin_cases a <;> dsimp at ha0 halast; omega; exact hcbot_fresh k_idx; omega) ?_
    · intro a; fin_cases a
      · refine Finset.mem_image.mpr ⟨cBotD₀ (extra := extra) u v ⟨idx - 2, by omega⟩,
          Finset.mem_insert_of_mem (hTin_sub (Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_image_of_mem _ (Finset.mem_univ _))))), ?_⟩
        have hp0 : Pold ⟨0, by omega⟩ = cι₀ m k' extra (cR₀ (extra := extra) u v ⟨idx - 1, by omega⟩) := by simp only [Pold, Fin.val_mk, ↓reduceIte]
        have hp1 : Pold ⟨1, by omega⟩ = cι₀ m k' extra (cQ₀ (extra := extra) u v ⟨idx - 1, by omega⟩) := by simp only [Pold, Fin.val_mk, Nat.reduceEqDiff, ↓reduceIte]
        simp only [Fin.val_zero, zero_add]; rw [hp0, hp1]; dsimp only [cBotD₀]; rw [ha1, ha2, Finset.image_insert, Finset.image_insert, Finset.image_singleton]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; (clear * -; tauto)
      · refine Finset.mem_image.mpr ⟨cBotC₀ (extra := extra) u v ⟨idx - 1, by omega⟩,
          Finset.mem_insert_of_mem (hTin_sub (Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_image_of_mem _ (Finset.mem_univ _))))), ?_⟩
        have hp1 : Pold ⟨1, by omega⟩ = cι₀ m k' extra (cQ₀ (extra := extra) u v ⟨idx - 1, by omega⟩) := by simp only [Pold, Fin.val_mk, Nat.reduceEqDiff, ↓reduceIte]
        have hp2 : Pold ⟨2, by omega⟩ = cι₀ m k' extra (cQ₀ (extra := extra) u v ⟨idx, by omega⟩) := by simp only [Pold, Fin.val_mk, Nat.reduceEqDiff, ↓reduceIte]
        simp only [Fin.val_one, Nat.reduceAdd]; rw [hp1, hp2]; dsimp only [cBotC₀]; rw [hb1, Finset.image_insert, Finset.image_insert, Finset.image_singleton]
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; (clear * -; tauto)
      · refine Finset.mem_image.mpr ⟨cBotD₀ (extra := extra) u v ⟨idx - 1, by omega⟩,
          Finset.mem_insert_of_mem (hTin_sub (Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_image_of_mem _ (Finset.mem_univ _))))), ?_⟩
        have hp2 : Pold ⟨2, by omega⟩ = cι₀ m k' extra (cQ₀ (extra := extra) u v ⟨idx, by omega⟩) := by simp only [Pold, Fin.val_mk, Nat.reduceEqDiff, ↓reduceIte]
        have hp3 : Pold ⟨3, by omega⟩ = cι₀ m k' extra (cR₀ (extra := extra) u v ⟨idx + 1, by omega⟩) := by simp only [Pold, Fin.val_mk, Nat.reduceEqDiff, ↓reduceIte]
        simp only [Fin.val_two, Nat.reduceAdd]; rw [hp2, hp3]; dsimp only [cBotD₀]; rw [hb1, hb2, Finset.image_insert, Finset.image_insert, Finset.image_singleton]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; (clear * -; tauto)
    · intro t'; rw [hS_match t']; constructor
      · rintro ⟨hmem | htop | hbot, hR_in⟩
        · left; refine ⟨hmem.1, hR_in, fun a heq => ?_⟩
          fin_cases a
          · apply hmem.2 (cBotD₀ (extra := extra) u v ⟨idx - 2, by omega⟩) (Finset.mem_union_right _ (Finset.mem_union_right _
              (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
            rw [heq]
            have hp0 : Pold ⟨0, by omega⟩ = cι₀ m k' extra (cR₀ (extra := extra) u v ⟨idx - 1, by omega⟩) := by simp only [Pold, Fin.val_mk, ↓reduceIte]
            have hp1 : Pold ⟨1, by omega⟩ = cι₀ m k' extra (cQ₀ (extra := extra) u v ⟨idx - 1, by omega⟩) := by simp only [Pold, Fin.val_mk, Nat.reduceEqDiff, ↓reduceIte]
            simp only [Fin.val_zero, zero_add]; rw [hp0, hp1]; dsimp only [cBotD₀]; rw [ha1, ha2, Finset.image_insert, Finset.image_insert, Finset.image_singleton]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; (clear * -; tauto)
          · apply hmem.2 (cBotC₀ (extra := extra) u v ⟨idx - 1, by omega⟩) (Finset.mem_union_right _ (Finset.mem_union_left _
              (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
            rw [heq]
            have hp1 : Pold ⟨1, by omega⟩ = cι₀ m k' extra (cQ₀ (extra := extra) u v ⟨idx - 1, by omega⟩) := by simp only [Pold, Fin.val_mk, Nat.reduceEqDiff, ↓reduceIte]
            have hp2 : Pold ⟨2, by omega⟩ = cι₀ m k' extra (cQ₀ (extra := extra) u v ⟨idx, by omega⟩) := by simp only [Pold, Fin.val_mk, Nat.reduceEqDiff, ↓reduceIte]
            simp only [Fin.val_one, Nat.reduceAdd]; rw [hp1, hp2]; dsimp only [cBotC₀]; rw [hb1, Finset.image_insert, Finset.image_insert, Finset.image_singleton]
            ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; (clear * -; tauto)
          · apply hmem.2 (cBotD₀ (extra := extra) u v ⟨idx - 1, by omega⟩) (Finset.mem_union_right _ (Finset.mem_union_right _
              (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
            rw [heq]
            have hp2 : Pold ⟨2, by omega⟩ = cι₀ m k' extra (cQ₀ (extra := extra) u v ⟨idx, by omega⟩) := by simp only [Pold, Fin.val_mk, Nat.reduceEqDiff, ↓reduceIte]
            have hp3 : Pold ⟨3, by omega⟩ = cι₀ m k' extra (cR₀ (extra := extra) u v ⟨idx + 1, by omega⟩) := by simp only [Pold, Fin.val_mk, Nat.reduceEqDiff, ↓reduceIte]
            simp only [Fin.val_two, Nat.reduceAdd]; rw [hp2, hp3]; dsimp only [cBotD₀]; rw [hb1, hb2, Finset.image_insert, Finset.image_insert, Finset.image_singleton]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; (clear * -; tauto)
        · exact absurd hR_in (htop_noR t' htop)
        · right; exact (hbot_iff t').mp ⟨hbot, hR_in⟩
      · rintro (⟨htS', hR_in, hnot_old⟩ | ⟨a, rfl⟩)
        · refine ⟨Or.inl ⟨htS', fun t_in htin heq => ?_⟩, hR_in⟩
          have hR_tin : cR₀ (extra := extra) u v ⟨idx, by omega⟩ ∈ t_in := by
            have : cι₀ m k' extra (cR₀ (extra := extra) u v ⟨idx, by omega⟩) ∈ t_in.image (cι₀ m k' extra) := heq ▸ hR_in
            obtain ⟨y, hyt, hy⟩ := Finset.mem_image.mp this
            exact ((cι₀ m k' extra).injective hy) ▸ hyt
          rcases Finset.mem_union.mp htin with ht_top | ht_bot
          · rcases Finset.mem_union.mp ht_top with hA | hB
            · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA
              simp only [cTopA₀, Finset.mem_insert, Finset.mem_singleton] at hR_tin
              rcases hR_tin with h | h | h
              · have hv := congrArg Fin.val h; rw [cR₀_val, cQ₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
              · have hv := congrArg Fin.val h; rw [cR₀_val, cQ₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
              · have hv := congrArg Fin.val h; rw [cR₀_val, cL₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
            · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hB
              simp only [cTopB₀, Finset.mem_insert, Finset.mem_singleton] at hR_tin
              rcases hR_tin with h | h | h
              · have hv := congrArg Fin.val h; rw [cR₀_val, cQ₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
              · have hv := congrArg Fin.val h; rw [cR₀_val, cL₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
              · have hv := congrArg Fin.val h; rw [cR₀_val, cL₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
          · rcases Finset.mem_union.mp ht_bot with hC | hD
            · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hC
              have hi_eq : i.val = idx - 1 := by
                simp only [cBotC₀, Finset.mem_insert, Finset.mem_singleton] at hR_tin
                rcases hR_tin with h | h | h
                · have hv := congrArg Fin.val h; rw [cR₀_val, cQ₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
                · have hv := congrArg Fin.val h; rw [cR₀_val, cQ₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
                · have hv := congrArg Fin.val h; rw [cR₀_val, cR₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
              apply hnot_old ⟨1, by omega⟩; rw [heq, show i = ⟨idx - 1, by omega⟩ from Fin.ext hi_eq]
              have hp1 : Pold ⟨1, by omega⟩ = cι₀ m k' extra (cQ₀ (extra := extra) u v ⟨idx - 1, by omega⟩) := by simp only [Pold, Fin.val_mk, Nat.reduceEqDiff, ↓reduceIte]
              have hp2 : Pold ⟨2, by omega⟩ = cι₀ m k' extra (cQ₀ (extra := extra) u v ⟨idx, by omega⟩) := by simp only [Pold, Fin.val_mk, Nat.reduceEqDiff, ↓reduceIte]
              simp only [Fin.val_one, Nat.reduceAdd]; rw [hp1, hp2]; dsimp only [cBotC₀]; rw [hb1, Finset.image_insert, Finset.image_insert, Finset.image_singleton]
              ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; (clear * -; tauto)
            · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hD
              have hi_or : i.val = idx - 2 ∨ i.val = idx - 1 := by
                simp only [cBotD₀, Finset.mem_insert, Finset.mem_singleton] at hR_tin
                rcases hR_tin with h | h | h
                · have hv := congrArg Fin.val h; rw [cR₀_val, cQ₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
                · have hv := congrArg Fin.val h; rw [cR₀_val, cR₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
                · have hv := congrArg Fin.val h; rw [cR₀_val, cR₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
              rcases hi_or with hi_eq | hi_eq
              · apply hnot_old ⟨0, by omega⟩; rw [heq, show i = ⟨idx - 2, by omega⟩ from Fin.ext hi_eq]
                have hp0 : Pold ⟨0, by omega⟩ = cι₀ m k' extra (cR₀ (extra := extra) u v ⟨idx - 1, by omega⟩) := by simp only [Pold, Fin.val_mk, ↓reduceIte]
                have hp1 : Pold ⟨1, by omega⟩ = cι₀ m k' extra (cQ₀ (extra := extra) u v ⟨idx - 1, by omega⟩) := by simp only [Pold, Fin.val_mk, Nat.reduceEqDiff, ↓reduceIte]
                simp only [Fin.val_zero, zero_add]; rw [hp0, hp1]; dsimp only [cBotD₀]; rw [ha1, ha2, Finset.image_insert, Finset.image_insert, Finset.image_singleton]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; (clear * -; tauto)
              · apply hnot_old ⟨2, by omega⟩; rw [heq, show i = ⟨idx - 1, by omega⟩ from Fin.ext hi_eq]
                have hp2 : Pold ⟨2, by omega⟩ = cι₀ m k' extra (cQ₀ (extra := extra) u v ⟨idx, by omega⟩) := by simp only [Pold, Fin.val_mk, Nat.reduceEqDiff, ↓reduceIte]
                have hp3 : Pold ⟨3, by omega⟩ = cι₀ m k' extra (cR₀ (extra := extra) u v ⟨idx + 1, by omega⟩) := by simp only [Pold, Fin.val_mk, Nat.reduceEqDiff, ↓reduceIte]
                simp only [Fin.val_two, Nat.reduceAdd]; rw [hp2, hp3]; dsimp only [cBotD₀]; rw [hb1, hb2, Finset.image_insert, Finset.image_insert, Finset.image_singleton]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; (clear * -; tauto)
        · obtain ⟨hbot, hR_in⟩ := (hbot_iff _).mpr ⟨a, rfl⟩; exact ⟨Or.inr (Or.inr hbot), hR_in⟩


set_option maxHeartbeats 800000 in
set_option maxHeartbeats 800000 in
private lemma corridor_sphere {m k' extra : ℕ} (hk' : 1 ≤ k') {u v : Fin m} (huv : u ≠ v)
    {T₀ : Finset (Finset (Fin ((m + 2 * k' + extra + k') + 3)))}
    (hTin_sub : cTin (extra := extra) u v ⊆ T₀)
    (houter₀_not : outerTri ((m + 2 * k' + extra + k')) ∉ T₀)
    (huv_notT₀ : ∀ t ∈ T₀, ¬ (cu₀ (k' := k') (extra := extra) u ∈ t ∧ cv₀ (k' := k') (extra := extra) v ∈ t))
    (hsphere₀ : IsSphereTriangulation ((m + 2 * k' + extra + k') + 3) (insert (outerTri ((m + 2 * k' + extra + k'))) T₀)) :
    let T_ext := T₀ \ cTin (extra := extra) u v
    let T_n := T_ext.image (Finset.image (cRemap (k' := k') (extra := extra) u)) ∪ cTtop_n (extra := extra) u v ∪ cTbot_n (extra := extra) u v
    (cOuter_n m k' extra).card = 3 ∧
    cOuter_n m k' extra ∉ T_n ∧
    IsSphereTriangulation ((m + 2 * k' + extra + 5)) (insert (cOuter_n m k' extra) T_n) := by
  intro T_ext T_n
  let S₀ := insert (outerTri ((m + 2 * k' + extra + k'))) T₀
  let S_n := insert (cOuter_n m k' extra) T_n
  let T_ext_n := T_ext.image (Finset.image (cRemap (k' := k') (extra := extra) u))
  have hTin_iff := corridor_Tin_iff hk' huv hTin_sub hsphere₀
  have hT_ext_noQ : ∀ t ∈ T_ext, ∀ w ∈ t, w.val < (m + 2 * k' + extra) ∨ (m + 2 * k' + extra + k') ≤ w.val := by
    intro t ht w hwt; by_contra hmid; push Not at hmid
    let r : Fin k' := ⟨w.val - (m + 2 * k' + extra), by omega⟩
    have hweq : w = cQ₀ (extra := extra) u v ⟨r.val + 1, by omega⟩ := by
      apply Fin.ext; rw [cQ₀_val]; dsimp [r]; split_ifs <;> omega
    exact (Finset.mem_sdiff.mp ht).2 ((hTin_iff t).mpr ⟨Finset.mem_insert_of_mem (Finset.mem_sdiff.mp ht).1, r, hweq ▸ hwt⟩)
  have houter_n_card : (cOuter_n m k' extra).card = 3 := by
    refine Finset.card_eq_three.mpr ⟨⟨(m + 2 * k' + extra), by omega⟩, ⟨(m + 2 * k' + extra) + 1, by omega⟩,
      ⟨(m + 2 * k' + extra) + 2, by omega⟩, ?_, ?_, ?_, rfl⟩
    all_goals (intro h; have := congrArg Fin.val h; dsimp at this; omega)
  have hT_ext_n_no_c : ∀ t ∈ T_ext_n, cTopC m k' extra ∉ t ∧ cBotC m k' extra ∉ t := by
    intro t ht; obtain ⟨t₀, ht₀, rfl⟩ := Finset.mem_image.mp ht
    constructor
    · intro hc; obtain ⟨w, hwt, hwc⟩ := Finset.mem_image.mp hc
      have hlt := cRemap_lt u w (hT_ext_noQ t₀ ht₀ w hwt); rw [hwc] at hlt; dsimp [cTopC] at hlt; omega
    · intro hc; obtain ⟨w, hwt, hwc⟩ := Finset.mem_image.mp hc
      have hlt := cRemap_lt u w (hT_ext_noQ t₀ ht₀ w hwt); rw [hwc] at hlt; dsimp [cBotC] at hlt; omega
  have hT_top_has_c : ∀ t ∈ cTtop_n (k' := k') (extra := extra) u v,
      cTopC m k' extra ∈ t ∧ cBotC m k' extra ∉ t := by
    intro t ht; rcases Finset.mem_insert.mp ht with rfl | ht'
    · refine ⟨by simp, ?_⟩; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
        (have := congrArg Fin.val h; dsimp [cBotC, cTopC, cu_n, cv_n] at this; have := u.isLt; have := v.isLt; omega)
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht'
      refine ⟨by simp, ?_⟩; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
      · have := congrArg Fin.val h; dsimp [cBotC, cTopC] at this; omega
      · have hv := congrArg Fin.val h; rw [cL_n_val] at hv; dsimp [cBotC] at hv; have := u.isLt; have := v.isLt; split_ifs at hv <;> omega
      · have hv := congrArg Fin.val h; rw [cL_n_val] at hv; dsimp [cBotC] at hv; have := u.isLt; have := v.isLt; split_ifs at hv <;> omega
  have hT_bot_has_c : ∀ t ∈ cTbot_n (k' := k') (extra := extra) u v,
      cBotC m k' extra ∈ t ∧ cTopC m k' extra ∉ t := by
    intro t ht; rcases Finset.mem_insert.mp ht with rfl | ht'
    · refine ⟨by simp, ?_⟩; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
        (have := congrArg Fin.val h; dsimp [cBotC, cTopC, cu_n, cv_n] at this; have := u.isLt; have := v.isLt; omega)
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht'
      refine ⟨by simp, ?_⟩; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
      · have := congrArg Fin.val h; dsimp [cBotC, cTopC] at this; omega
      · have hv := congrArg Fin.val h; rw [cR_n_val] at hv; dsimp [cTopC] at hv; have := u.isLt; have := v.isLt; split_ifs at hv <;> omega
      · have hv := congrArg Fin.val h; rw [cR_n_val] at hv; dsimp [cTopC] at hv; have := u.isLt; have := v.isLt; split_ifs at hv <;> omega
  have houter_n_not : cOuter_n m k' extra ∉ T_n := by
    intro hmem
    have hct_not : cTopC m k' extra ∉ cOuter_n m k' extra := by
      simp only [cOuter_n, Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> (have := congrArg Fin.val h; dsimp [cTopC] at this; omega)
    have hcb_not : cBotC m k' extra ∉ cOuter_n m k' extra := by
      simp only [cOuter_n, Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> (have := congrArg Fin.val h; dsimp [cBotC] at this; omega)
    rcases Finset.mem_union.mp hmem with h1 | hbot
    · rcases Finset.mem_union.mp h1 with hext | htop
      · obtain ⟨t₀, ht₀, heq⟩ := Finset.mem_image.mp hext
        have ht₀_eq : t₀ = outerTri ((m + 2 * k' + extra + k')) := by
          have h1 : t₀.image (cUnmap (k' := k') (extra := extra) u ∘ cRemap (k' := k') (extra := extra) u) = t₀ := by
            ext w; constructor
            · intro hw; obtain ⟨y, hyt, rfl⟩ := Finset.mem_image.mp hw
              dsimp; rwa [cUnmap_cRemap (k' := k') (extra := extra) u y (hT_ext_noQ t₀ ht₀ y hyt)]
            · intro hw; exact Finset.mem_image.mpr ⟨w, hw, cUnmap_cRemap (k' := k') (extra := extra) u w (hT_ext_noQ t₀ ht₀ w hw)⟩
          have h2 : (outerTri ((m + 2 * k' + extra + k'))).image (cUnmap (k' := k') (extra := extra) u ∘ cRemap (k' := k') (extra := extra) u) = outerTri ((m + 2 * k' + extra + k')) := by
            ext w; constructor
            · intro hw; obtain ⟨y, hyt, rfl⟩ := Finset.mem_image.mp hw
              have hy : (m + 2 * k' + extra + k') ≤ y.val := by
                simp only [outerTri, Finset.mem_insert, Finset.mem_singleton] at hyt
                rcases hyt with rfl | rfl | rfl <;> (dsimp [vA, vB, vC]; omega)
              dsimp; rwa [cUnmap_cRemap (k' := k') (extra := extra) u y (Or.inr hy)]
            · intro hw
              have hwr : (m + 2 * k' + extra + k') ≤ w.val := by
                simp only [outerTri, Finset.mem_insert, Finset.mem_singleton] at hw
                rcases hw with rfl | rfl | rfl <;> (dsimp [vA, vB, vC]; omega)
              exact Finset.mem_image.mpr ⟨w, hw, cUnmap_cRemap (k' := k') (extra := extra) u w (Or.inr hwr)⟩
          rw [← h1, ← h2, ← Finset.image_image, ← Finset.image_image, heq, cOuter_remap u]
        exact houter₀_not (ht₀_eq ▸ (Finset.mem_sdiff.mp ht₀).1)
      · exact hct_not (hT_top_has_c _ htop).1
    · exact hcb_not (hT_bot_has_c _ hbot).1
  have hS_n_card3 : ∀ t ∈ S_n, t.card = 3 := by
    intro t ht; rcases Finset.mem_insert.mp ht with rfl | ht'
    · exact houter_n_card
    · rcases Finset.mem_union.mp ht' with h1 | hbot
      · rcases Finset.mem_union.mp h1 with hext | htop
        · obtain ⟨t₀, ht₀, rfl⟩ := Finset.mem_image.mp hext
          rw [Finset.card_image_of_injOn fun a ha b hb hab => by
            have := congrArg (cUnmap (k' := k') (extra := extra) u) hab
            rwa [cUnmap_cRemap (k' := k') (extra := extra) u a (hT_ext_noQ t₀ ht₀ a ha), cUnmap_cRemap (k' := k') (extra := extra) u b (hT_ext_noQ t₀ ht₀ b hb)] at this]
          exact hsphere₀.1 t₀ (Finset.mem_insert_of_mem (Finset.mem_sdiff.mp ht₀).1)
        · rcases Finset.mem_insert.mp htop with rfl | htop'
          · refine Finset.card_eq_three.mpr ⟨cTopC m k' extra, cu_n (k' := k') (extra := extra) u, cv_n (k' := k') (extra := extra) v, ?_, ?_, ?_, rfl⟩
            · intro h; have := congrArg Fin.val h; dsimp [cTopC, cu_n] at this; have := u.isLt; omega
            · intro h; have := congrArg Fin.val h; dsimp [cTopC, cv_n] at this; have := v.isLt; omega
            · intro h; exact huv (Fin.ext (by have := congrArg Fin.val h; exact this))
          · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp htop'
            refine Finset.card_eq_three.mpr ⟨cTopC m k' extra, cL_n (extra := extra) u v ⟨i.val, by omega⟩, cL_n (extra := extra) u v ⟨i.val + 1, by omega⟩,
              ?_, ?_, ?_, rfl⟩
            · intro h; have hv := congrArg Fin.val h; rw [cL_n_val] at hv; dsimp [cTopC] at hv; have := u.isLt; have := v.isLt; split_ifs at hv <;> omega
            · intro h; have hv := congrArg Fin.val h; rw [cL_n_val] at hv; dsimp [cTopC] at hv; have := u.isLt; have := v.isLt; split_ifs at hv <;> omega
            · intro h; have := congrArg Fin.val (cL_n_inj huv h); dsimp at this; omega
      · rcases Finset.mem_insert.mp hbot with rfl | hbot'
        · refine Finset.card_eq_three.mpr ⟨cBotC m k' extra, cu_n (k' := k') (extra := extra) u, cv_n (k' := k') (extra := extra) v, ?_, ?_, ?_, rfl⟩
          · intro h; have := congrArg Fin.val h; dsimp [cBotC, cu_n] at this; have := u.isLt; omega
          · intro h; have := congrArg Fin.val h; dsimp [cBotC, cv_n] at this; have := v.isLt; omega
          · intro h; exact huv (Fin.ext (by have := congrArg Fin.val h; exact this))
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hbot'
          refine Finset.card_eq_three.mpr ⟨cBotC m k' extra, cR_n (extra := extra) u v ⟨i.val, by omega⟩, cR_n (extra := extra) u v ⟨i.val + 1, by omega⟩,
            ?_, ?_, ?_, rfl⟩
          · intro h; have hv := congrArg Fin.val h; rw [cR_n_val] at hv; dsimp [cBotC] at hv; have := u.isLt; have := v.isLt; split_ifs at hv <;> omega
          · intro h; have hv := congrArg Fin.val h; rw [cR_n_val] at hv; dsimp [cBotC] at hv; have := u.isLt; have := v.isLt; split_ifs at hv <;> omega
          · intro h; have := congrArg Fin.val (cR_n_inj huv h); dsimp at this; omega
  have hS_match : ∀ t' : Finset (Fin ((m + 2 * k' + extra + k') + 5)),
      t' ∈ S_n.image (Finset.image (cι_n u)) ↔
        ((t' ∈ S₀.image (Finset.image (cι₀ m k' extra)) ∧
            ∀ t_in ∈ cTin (extra := extra) u v, t' ≠ t_in.image (cι₀ m k' extra)) ∨
         t' ∈ (cTtop_n (k' := k') (extra := extra) u v).image (Finset.image (cι_n u)) ∨
         t' ∈ (cTbot_n (k' := k') (extra := extra) u v).image (Finset.image (cι_n u))) := by
    intro t'
    have houter_img : (cOuter_n m k' extra).image (cι_n u) = (outerTri ((m + 2 * k' + extra + k'))).image (cι₀ m k' extra) := by
      rw [← cOuter_remap u, Finset.image_image]
      refine Finset.image_congr fun w hw => cι_n_remap u w (Or.inr ?_)
      simp only [Finset.mem_coe, outerTri, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> (dsimp [vA, vB, vC]; omega)
    have hT_ext_img : ∀ t ∈ T_ext, (t.image (cRemap (k' := k') (extra := extra) u)).image (cι_n u) = t.image (cι₀ m k' extra) := fun t ht => by
      rw [Finset.image_image]; exact Finset.image_congr fun w hw => cι_n_remap u w (hT_ext_noQ t ht w hw)
    constructor
    · intro ht'; obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp ht'
      rcases Finset.mem_insert.mp ht with rfl | htT
      · left; rw [houter_img]
        refine ⟨Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _), fun t_in htin heq =>
          houter₀_not ((Finset.image_injective (cι₀ m k' extra).injective heq) ▸ hTin_sub htin)⟩
      · rcases Finset.mem_union.mp htT with h1 | hbot
        · rcases Finset.mem_union.mp h1 with hext | htop
          · left; obtain ⟨t₀, ht₀, rfl⟩ := Finset.mem_image.mp hext
            rw [hT_ext_img t₀ ht₀]
            exact ⟨Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem (Finset.mem_sdiff.mp ht₀).1),
              fun t_in htin heq => (Finset.mem_sdiff.mp ht₀).2
                ((Finset.image_injective (cι₀ m k' extra).injective heq) ▸ htin)⟩
          · exact Or.inr (Or.inl (Finset.mem_image_of_mem _ htop))
        · exact Or.inr (Or.inr (Finset.mem_image_of_mem _ hbot))
    · rintro (⟨ht₀', hnot_in⟩ | htop | hbot)
      · obtain ⟨t₀, ht₀S, rfl⟩ := Finset.mem_image.mp ht₀'
        rcases Finset.mem_insert.mp ht₀S with rfl | ht₀T
        · exact Finset.mem_image.mpr ⟨cOuter_n m k' extra, Finset.mem_insert_self _ _, houter_img⟩
        · have ht₀_ext : t₀ ∈ T_ext := Finset.mem_sdiff.mpr ⟨ht₀T, fun htin => hnot_in t₀ htin rfl⟩
          exact Finset.mem_image.mpr ⟨t₀.image (cRemap (k' := k') (extra := extra) u),
            Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_image_of_mem _ ht₀_ext))), hT_ext_img t₀ ht₀_ext⟩
      · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp htop
        exact Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _ ht)))
      · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hbot
        exact Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem (Finset.mem_union_right _ ht))
  have hS_n_int : ∀ z : Fin ((m + 2 * k' + extra + 5)), IsInteriorVertex S_n z := by
    intro z; have hu_lt := u.isLt; have hv_lt := v.isLt
    by_cases hz_ctop : z = cTopC m k' extra
    · subst hz_ctop
      refine ⟨k' + 2, by omega, cL_n (extra := extra) u v, cL_n_inj huv, fun a h => ?_, fun t => ?_⟩
      · have hv := congrArg Fin.val h; rw [cL_n_val] at hv; dsimp [cTopC] at hv; split_ifs at hv <;> omega
      · constructor
        · rintro ⟨htS, hct⟩
          have htT : t ∈ cTtop_n (k' := k') (extra := extra) u v := by
            rcases Finset.mem_insert.mp htS with rfl | htT
            · exfalso; simp only [cOuter_n, Finset.mem_insert, Finset.mem_singleton] at hct
              rcases hct with h | h | h <;> (have := congrArg Fin.val h; dsimp [cTopC] at this; omega)
            · rcases Finset.mem_union.mp htT with h1 | hbot
              · rcases Finset.mem_union.mp h1 with hext | htop
                · exact absurd hct (hT_ext_n_no_c t hext).1
                · exact htop
              · exact absurd hct (hT_bot_has_c t hbot).2
          rcases Finset.mem_insert.mp htT with rfl | htop'
          · refine ⟨⟨k' + 1, by omega⟩, ?_⟩
            have hmod : (k' + 1 + 1) % (k' + 2) = 0 := by rw [show k' + 1 + 1 = k' + 2 by omega, Nat.mod_self]
            have hL1 : cL_n (extra := extra) u v ⟨k' + 1, by omega⟩ = cv_n (k' := k') (extra := extra) v := by simp [cL_n]
            have hL0 : cL_n (extra := extra) u v ⟨(k' + 1 + 1) % (k' + 2), Nat.mod_lt _ (by omega)⟩ = cu_n (k' := k') (extra := extra) u := by dsimp [cL_n]; rw [if_pos hmod]
            rw [hL1, hL0]; try (ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
          · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp htop'
            refine ⟨⟨i.val, by omega⟩, ?_⟩
            simp only [Nat.mod_eq_of_lt (show i.val + 1 < k' + 2 by omega)]
        · rintro ⟨a, rfl⟩
          by_cases halast : a.val = k' + 1
          · have hmod : (a.val + 1) % (k' + 2) = 0 := by rw [halast, show k' + 1 + 1 = k' + 2 by omega, Nat.mod_self]
            have hLa : cL_n (extra := extra) u v a = cv_n (k' := k') (extra := extra) v := by dsimp [cL_n]; rw [if_neg (by omega), if_pos halast]
            have hLa1 : cL_n (extra := extra) u v ⟨(a.val + 1) % (k' + 2), Nat.mod_lt _ (by omega)⟩ = cu_n (k' := k') (extra := extra) u := by dsimp [cL_n]; rw [if_pos hmod]
            rw [hLa, hLa1, show ({cTopC m k' extra, cv_n (k' := k') (extra := extra) v, cu_n (k' := k') (extra := extra) u} : Finset _) = {cTopC m k' extra, cu_n (k' := k') (extra := extra) u, cv_n (k' := k') (extra := extra) v} by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; try tauto]
            exact ⟨Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_insert_self _ _))), by simp⟩
          · have hlt : a.val < k' + 1 := by omega
            have h2 : cL_n (k' := k') (extra := extra) u v ⟨(a.val + 1) % (k' + 2), Nat.mod_lt _ (by omega)⟩ = cL_n (extra := extra) u v ⟨a.val + 1, by omega⟩ :=
              congrArg (cL_n (extra := extra) u v) (Fin.ext (Nat.mod_eq_of_lt (by omega)))
            rw [h2]
            exact ⟨Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨a.val, hlt⟩, Finset.mem_univ _, rfl⟩)))), by simp⟩
    · by_cases hz_cbot : z = cBotC m k' extra
      · subst hz_cbot
        refine ⟨k' + 2, by omega, cR_n (extra := extra) u v, cR_n_inj huv, fun a h => ?_, fun t => ?_⟩
        · have hv := congrArg Fin.val h; rw [cR_n_val] at hv; dsimp [cBotC] at hv; split_ifs at hv <;> omega
        · constructor
          · rintro ⟨htS, hcb⟩
            have htB : t ∈ cTbot_n (k' := k') (extra := extra) u v := by
              rcases Finset.mem_insert.mp htS with rfl | htT
              · exfalso; simp only [cOuter_n, Finset.mem_insert, Finset.mem_singleton] at hcb
                rcases hcb with h | h | h <;> (have := congrArg Fin.val h; dsimp [cBotC] at this; omega)
              · rcases Finset.mem_union.mp htT with h1 | hbot
                · rcases Finset.mem_union.mp h1 with hext | htop
                  · exact absurd hcb (hT_ext_n_no_c t hext).2
                  · exact absurd hcb (hT_top_has_c t htop).2
                · exact hbot
            rcases Finset.mem_insert.mp htB with rfl | hbot'
            · refine ⟨⟨k' + 1, by omega⟩, ?_⟩
              have hmod : (k' + 1 + 1) % (k' + 2) = 0 := by rw [show k' + 1 + 1 = k' + 2 by omega, Nat.mod_self]
              have hR1 : cR_n (extra := extra) u v ⟨k' + 1, by omega⟩ = cv_n (k' := k') (extra := extra) v := by simp [cR_n]
              have hR0 : cR_n (extra := extra) u v ⟨(k' + 1 + 1) % (k' + 2), Nat.mod_lt _ (by omega)⟩ = cu_n (k' := k') (extra := extra) u := by dsimp [cR_n]; rw [if_pos hmod]
              rw [hR1, hR0]; try (ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
            · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hbot'
              refine ⟨⟨i.val, by omega⟩, ?_⟩
              simp only [Nat.mod_eq_of_lt (show i.val + 1 < k' + 2 by omega)]
          · rintro ⟨a, rfl⟩
            by_cases halast : a.val = k' + 1
            · have hmod : (a.val + 1) % (k' + 2) = 0 := by rw [halast, show k' + 1 + 1 = k' + 2 by omega, Nat.mod_self]
              have hRa : cR_n (extra := extra) u v a = cv_n (k' := k') (extra := extra) v := by dsimp [cR_n]; rw [if_neg (by omega), if_pos halast]
              have hRa1 : cR_n (extra := extra) u v ⟨(a.val + 1) % (k' + 2), Nat.mod_lt _ (by omega)⟩ = cu_n (k' := k') (extra := extra) u := by dsimp [cR_n]; rw [if_pos hmod]
              rw [hRa, hRa1, show ({cBotC m k' extra, cv_n (k' := k') (extra := extra) v, cu_n (k' := k') (extra := extra) u} : Finset _) = {cBotC m k' extra, cu_n (k' := k') (extra := extra) u, cv_n (k' := k') (extra := extra) v} by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; try tauto]
              exact ⟨Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_insert_self _ _)), by simp⟩
            · have hlt : a.val < k' + 1 := by omega
              have h2 : cR_n (k' := k') (extra := extra) u v ⟨(a.val + 1) % (k' + 2), Nat.mod_lt _ (by omega)⟩ = cR_n (extra := extra) u v ⟨a.val + 1, by omega⟩ :=
                congrArg (cR_n (extra := extra) u v) (Fin.ext (Nat.mod_eq_of_lt (by omega)))
              rw [h2]
              exact ⟨Finset.mem_insert_of_mem (Finset.mem_union_right _
                (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨a.val, hlt⟩, Finset.mem_univ _, rfl⟩))), by simp⟩
      · apply isInteriorVertex_of_image_emb (cι_n u)
        have hz_lt : z.val < (m + 2 * k' + extra) + 3 := by
          have := z.isLt; have h1 : z.val ≠ (m + 2 * k' + extra) + 3 := fun h => hz_ctop (Fin.ext h)
          have h2 : z.val ≠ (m + 2 * k' + extra) + 4 := fun h => hz_cbot (Fin.ext h); omega
        have hιz : cι_n u z = cι₀ m k' extra (cUnmap (k' := k') (extra := extra) u z) := by
          rw [cι_n_apply, dif_pos hz_lt]
        rw [hιz]
        by_cases hzu : z = cu_n (k' := k') (extra := extra) u
        · rw [show cUnmap (k' := k') (extra := extra) u z = cu₀ (k' := k') (extra := extra) u by subst hzu; dsimp [cUnmap, cu_n, cu₀]; rw [dif_pos (by omega)]]
          exact corridor_int_u hk' huv hTin_sub huv_notT₀ hsphere₀ hS_match
        · by_cases hzv : z = cv_n (k' := k') (extra := extra) v
          · rw [show cUnmap (k' := k') (extra := extra) u z = cv₀ (k' := k') (extra := extra) v by subst hzv; dsimp [cUnmap, cv_n, cv₀]; rw [dif_pos (by omega)]]
            exact corridor_int_v hk' huv hTin_sub huv_notT₀ hsphere₀ hS_match
          · by_cases hzL : m ≤ z.val ∧ z.val < m + k'
            · let idx : ℕ := z.val - m + 1
              rw [show cUnmap (k' := k') (extra := extra) u z = cL₀ (extra := extra) u v ⟨idx, by dsimp [idx]; omega⟩ by
                apply Fin.ext; dsimp [cUnmap]; rw [dif_pos (by omega), cL₀_val]; dsimp [idx]
                split_ifs <;> omega]
              exact corridor_int_L hk' huv hTin_sub hsphere₀ hS_match idx (by dsimp [idx]; omega) (by dsimp [idx]; omega)
            · by_cases hzR : m + k' ≤ z.val ∧ z.val < m + 2 * k'
              · let idx : ℕ := z.val - (m + k') + 1
                rw [show cUnmap (k' := k') (extra := extra) u z = cR₀ (extra := extra) u v ⟨idx, by dsimp [idx]; omega⟩ by
                  apply Fin.ext; dsimp [cUnmap]; rw [dif_pos (by omega), cR₀_val]; dsimp [idx]
                  split_ifs <;> omega]
                exact corridor_int_R hk' huv hTin_sub hsphere₀ hS_match idx (by dsimp [idx]; omega) (by dsimp [idx]; omega)
              · let w₀ := cUnmap (k' := k') (extra := extra) u z
                have hzu_val : z.val ≠ u.val := fun h => hzu (Fin.ext h)
                have hzv_val : z.val ≠ v.val := fun h => hzv (Fin.ext h)
                have hw₀_val : w₀.val ≠ u.val ∧ w₀.val ≠ v.val ∧
                    ¬ (m ≤ w₀.val ∧ w₀.val < m + 2 * k') ∧ ¬ ((m + 2 * k' + extra) ≤ w₀.val ∧ w₀.val < (m + 2 * k' + extra + k')) := by
                  dsimp only [w₀, cUnmap]; by_cases h1 : z.val < (m + 2 * k' + extra)
                  · rw [dif_pos h1]; dsimp; omega
                  · rw [dif_neg h1, dif_pos hz_lt]; dsimp; omega
                obtain ⟨d, hd, cyc, hcyc_inj, hcyc_ne, hlink⟩ :=
                  isInteriorVertex_to_image_emb (cι₀ m k' extra) (hsphere₀.2.1 w₀)
                refine ⟨d, hd, cyc, hcyc_inj, hcyc_ne, fun t' => ?_⟩
                rw [← hlink t', hS_match t']; constructor
                · rintro ⟨hmem | htop | hbot, hw_in⟩
                  · exact ⟨hmem.1, hw_in⟩
                  · exfalso; obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp htop
                    obtain ⟨y, hyt, hy⟩ := Finset.mem_image.mp hw_in
                    have hyz : y = z := (cι_n u).injective (hy.trans hιz.symm); subst hyz
                    rcases Finset.mem_insert.mp ht with rfl | htop'
                    · simp only [Finset.mem_insert, Finset.mem_singleton] at hyt
                      rcases hyt with h | h | h <;> (have := congrArg Fin.val h; dsimp [cTopC, cu_n, cv_n] at this; omega)
                    · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp htop'
                      simp only [Finset.mem_insert, Finset.mem_singleton] at hyt
                      rcases hyt with h | h | h
                      · have := congrArg Fin.val h; dsimp [cTopC] at this; omega
                      · have hv := congrArg Fin.val h; rw [cL_n_val] at hv; dsimp at hv; split_ifs at hv <;> omega
                      · have hv := congrArg Fin.val h; rw [cL_n_val] at hv; dsimp at hv; split_ifs at hv <;> omega
                  · exfalso; obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hbot
                    obtain ⟨y, hyt, hy⟩ := Finset.mem_image.mp hw_in
                    have hyz : y = z := (cι_n u).injective (hy.trans hιz.symm); subst hyz
                    rcases Finset.mem_insert.mp ht with rfl | hbot'
                    · simp only [Finset.mem_insert, Finset.mem_singleton] at hyt
                      rcases hyt with h | h | h <;> (have := congrArg Fin.val h; dsimp [cBotC, cu_n, cv_n] at this; omega)
                    · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hbot'
                      simp only [Finset.mem_insert, Finset.mem_singleton] at hyt
                      rcases hyt with h | h | h
                      · have := congrArg Fin.val h; dsimp [cBotC] at this; omega
                      · have hv := congrArg Fin.val h; rw [cR_n_val] at hv; dsimp at hv; split_ifs at hv <;> omega
                      · have hv := congrArg Fin.val h; rw [cR_n_val] at hv; dsimp at hv; split_ifs at hv <;> omega
                · rintro ⟨htS', hw_in⟩
                  refine ⟨Or.inl ⟨htS', fun t_in htin heq => ?_⟩, hw_in⟩
                  have hw_tin : w₀ ∈ t_in := by
                    have : cι₀ m k' extra w₀ ∈ t_in.image (cι₀ m k' extra) := heq ▸ hw_in
                    obtain ⟨y, hyt, hy⟩ := Finset.mem_image.mp this
                    exact ((cι₀ m k' extra).injective hy) ▸ hyt
                  clear_value w₀
                  have hnoQ : ∀ i : Fin (k' + 2), w₀ ≠ cQ₀ (extra := extra) u v i := fun i h => by
                    have hv := congrArg Fin.val h; rw [cQ₀_val] at hv; split_ifs at hv <;> omega
                  have hnoL : ∀ i : Fin (k' + 2), w₀ ≠ cL₀ (extra := extra) u v i := fun i h => by
                    have hv := congrArg Fin.val h; rw [cL₀_val] at hv; split_ifs at hv <;> omega
                  have hnoR : ∀ i : Fin (k' + 2), w₀ ≠ cR₀ (extra := extra) u v i := fun i h => by
                    have hv := congrArg Fin.val h; rw [cR₀_val] at hv; split_ifs at hv <;> omega
                  rcases Finset.mem_union.mp htin with ht_top | ht_bot
                  · rcases Finset.mem_union.mp ht_top with hA | hB
                    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA
                      simp only [cTopA₀, Finset.mem_insert, Finset.mem_singleton] at hw_tin
                      rcases hw_tin with h | h | h; exact hnoQ _ h; exact hnoQ _ h; exact hnoL _ h
                    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hB
                      simp only [cTopB₀, Finset.mem_insert, Finset.mem_singleton] at hw_tin
                      rcases hw_tin with h | h | h; exact hnoQ _ h; exact hnoL _ h; exact hnoL _ h
                  · rcases Finset.mem_union.mp ht_bot with hC | hD
                    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hC
                      simp only [cBotC₀, Finset.mem_insert, Finset.mem_singleton] at hw_tin
                      rcases hw_tin with h | h | h; exact hnoQ _ h; exact hnoQ _ h; exact hnoR _ h
                    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hD
                      simp only [cBotD₀, Finset.mem_insert, Finset.mem_singleton] at hw_tin
                      rcases hw_tin with h | h | h; exact hnoQ _ h; exact hnoR _ h; exact hnoR _ h
  have hS_n_conn : (oneSkeleton S_n).Connected := by
    have hctop_u : (oneSkeleton S_n).Adj (cTopC m k' extra) (cu_n (k' := k') (extra := extra) u) :=
      ⟨fun h => by have := congrArg Fin.val h; dsimp [cTopC, cu_n] at this; have := u.isLt; omega,
       {cTopC m k' extra, cu_n (k' := k') (extra := extra) u, cv_n (k' := k') (extra := extra) v}, Finset.mem_insert_of_mem (Finset.mem_union_left _
         (Finset.mem_union_right _ (Finset.mem_insert_self _ _))), by simp, by simp⟩
    have hcbot_u : (oneSkeleton S_n).Adj (cBotC m k' extra) (cu_n (k' := k') (extra := extra) u) :=
      ⟨fun h => by have := congrArg Fin.val h; dsimp [cBotC, cu_n] at this; have := u.isLt; omega,
       {cBotC m k' extra, cu_n (k' := k') (extra := extra) u, cv_n (k' := k') (extra := extra) v}, Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_insert_self _ _)),
       by simp, by simp⟩
    have hL_reach : ∀ i : Fin (k' + 2), (oneSkeleton S_n).Reachable (cu_n (k' := k') (extra := extra) u) (cL_n (extra := extra) u v i) := fun i => by
      have hct : (oneSkeleton S_n).Adj (cTopC m k' extra) (cL_n (extra := extra) u v i) := by
        refine ⟨fun h => by have hv := congrArg Fin.val h; rw [cL_n_val] at hv; dsimp [cTopC] at hv; have := u.isLt; have := v.isLt; split_ifs at hv <;> omega, ?_⟩
        by_cases hi : i.val < k' + 1
        · exact ⟨{cTopC m k' extra, cL_n (extra := extra) u v ⟨i.val, by omega⟩, cL_n (extra := extra) u v ⟨i.val + 1, by omega⟩},
            Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨i.val, hi⟩, Finset.mem_univ _, rfl⟩)))), by simp, by simp⟩
        · rw [show cL_n (extra := extra) u v i = cv_n (k' := k') (extra := extra) v by apply Fin.ext; rw [cL_n_val]; dsimp; split_ifs <;> omega]
          exact ⟨{cTopC m k' extra, cu_n (k' := k') (extra := extra) u, cv_n (k' := k') (extra := extra) v}, Finset.mem_insert_of_mem (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_insert_self _ _))), by simp, by simp⟩
      exact hctop_u.symm.reachable.trans hct.reachable
    have hR_reach : ∀ i : Fin (k' + 2), (oneSkeleton S_n).Reachable (cu_n (k' := k') (extra := extra) u) (cR_n (extra := extra) u v i) := fun i => by
      have hcb : (oneSkeleton S_n).Adj (cBotC m k' extra) (cR_n (extra := extra) u v i) := by
        refine ⟨fun h => by have hv := congrArg Fin.val h; rw [cR_n_val] at hv; dsimp [cBotC] at hv; have := u.isLt; have := v.isLt; split_ifs at hv <;> omega, ?_⟩
        by_cases hi : i.val < k' + 1
        · exact ⟨{cBotC m k' extra, cR_n (extra := extra) u v ⟨i.val, by omega⟩, cR_n (extra := extra) u v ⟨i.val + 1, by omega⟩},
            Finset.mem_insert_of_mem (Finset.mem_union_right _
              (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨i.val, hi⟩, Finset.mem_univ _, rfl⟩))), by simp, by simp⟩
        · rw [show cR_n (extra := extra) u v i = cv_n (k' := k') (extra := extra) v by apply Fin.ext; rw [cR_n_val]; dsimp; split_ifs <;> omega]
          exact ⟨{cBotC m k' extra, cu_n (k' := k') (extra := extra) u, cv_n (k' := k') (extra := extra) v}, Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_insert_self _ _)), by simp, by simp⟩
      exact hcbot_u.symm.reachable.trans hcb.reachable
    have hstep : ∀ x y : Fin ((m + 2 * k' + extra + k') + 3), (oneSkeleton S₀).Adj x y →
        (oneSkeleton S_n).Reachable (cRemap (k' := k') (extra := extra) u x) (cRemap (k' := k') (extra := extra) u y) := by
      rintro x y ⟨_, t, htS₀, hxt, hyt⟩
      by_cases htin : t ∈ cTin (extra := extra) u v
      · have hreach_in : ∀ w ∈ t, (oneSkeleton S_n).Reachable (cu_n (k' := k') (extra := extra) u) (cRemap (k' := k') (extra := extra) u w) := by
          intro w hwt
          have hQ_r : ∀ i : Fin (k' + 2), (oneSkeleton S_n).Reachable (cu_n (k' := k') (extra := extra) u) (cRemap (k' := k') (extra := extra) u (cQ₀ (extra := extra) u v i)) := fun i => by
            by_cases h0 : i.val = 0
            · rw [show cRemap (k' := k') (extra := extra) u (cQ₀ (extra := extra) u v i) = cu_n (k' := k') (extra := extra) u by
                apply Fin.ext; dsimp [cRemap]; rw [dif_pos (by rw [cQ₀_val]; simp [h0]; have := u.isLt; omega), cQ₀_val]; simp [h0, cu_n]]
            · by_cases hk1 : i.val = k' + 1
              · rw [show cRemap (k' := k') (extra := extra) u (cQ₀ (extra := extra) u v i) = cL_n (extra := extra) u v ⟨k' + 1, by omega⟩ by
                  apply Fin.ext; dsimp [cRemap]; rw [dif_pos (by rw [cQ₀_val, if_neg h0, if_pos hk1]; have := v.isLt; omega), cQ₀_val, cL_n_val]; simp [h0, hk1]]
                exact hL_reach _
              · rw [show cRemap (k' := k') (extra := extra) u (cQ₀ (extra := extra) u v i) = cu_n (k' := k') (extra := extra) u by
                  dsimp [cRemap]; rw [dif_neg (by rw [cQ₀_val, if_neg h0, if_neg hk1]; omega),
                    dif_neg (by rw [cQ₀_val, if_neg h0, if_neg hk1]; omega)]]
          rcases Finset.mem_union.mp htin with ht_top | ht_bot
          · rcases Finset.mem_union.mp ht_top with hA | hB
            · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA
              simp only [cTopA₀, Finset.mem_insert, Finset.mem_singleton] at hwt
              rcases hwt with rfl | rfl | rfl
              · exact hQ_r _
              · exact hQ_r _
              · rw [cRemap_L₀]; exact hL_reach _
            · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hB
              simp only [cTopB₀, Finset.mem_insert, Finset.mem_singleton] at hwt
              rcases hwt with rfl | rfl | rfl
              · exact hQ_r _
              · rw [cRemap_L₀]; exact hL_reach _
              · rw [cRemap_L₀]; exact hL_reach _
          · rcases Finset.mem_union.mp ht_bot with hC | hD
            · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hC
              simp only [cBotC₀, Finset.mem_insert, Finset.mem_singleton] at hwt
              rcases hwt with rfl | rfl | rfl
              · exact hQ_r _
              · exact hQ_r _
              · rw [cRemap_R₀]; exact hR_reach _
            · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hD
              simp only [cBotD₀, Finset.mem_insert, Finset.mem_singleton] at hwt
              rcases hwt with rfl | rfl | rfl
              · exact hQ_r _
              · rw [cRemap_R₀]; exact hR_reach _
              · rw [cRemap_R₀]; exact hR_reach _
        exact (hreach_in x hxt).symm.trans (hreach_in y hyt)
      · by_cases hreq : cRemap (k' := k') (extra := extra) u x = cRemap (k' := k') (extra := extra) u y
        · rw [hreq]
        · have ht_img : t.image (cRemap (k' := k') (extra := extra) u) ∈ S_n := by
            rcases Finset.mem_insert.mp htS₀ with rfl | htT₀
            · rw [cOuter_remap u]; exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨htT₀, htin⟩))))
          exact SimpleGraph.Adj.reachable ⟨hreq, t.image (cRemap (k' := k') (extra := extra) u), ht_img,
            Finset.mem_image_of_mem _ hxt, Finset.mem_image_of_mem _ hyt⟩
    have hreach_u : ∀ z : Fin ((m + 2 * k' + extra + 5)), (oneSkeleton S_n).Reachable (cu_n (k' := k') (extra := extra) u) z := fun z => by
      by_cases h1 : z = cTopC m k' extra
      · rw [h1]; exact hctop_u.symm.reachable
      · by_cases h2 : z = cBotC m k' extra
        · rw [h2]; exact hcbot_u.symm.reachable
        · have hz_lt : z.val < (m + 2 * k' + extra) + 3 := by
            have := z.isLt; have ha : z.val ≠ (m + 2 * k' + extra) + 3 := fun h => h1 (Fin.ext h)
            have hb : z.val ≠ (m + 2 * k' + extra) + 4 := fun h => h2 (Fin.ext h); omega
          obtain ⟨w⟩ := hsphere₀.2.2.1 (cu₀ (k' := k') (extra := extra) u) (cUnmap (k' := k') (extra := extra) u z)
          have hru : cRemap (k' := k') (extra := extra) u (cu₀ (k' := k') (extra := extra) u) = cu_n (k' := k') (extra := extra) u := by
            apply Fin.ext; dsimp [cRemap, cu₀, cu_n]; rw [dif_pos (by have := u.isLt; omega)]
          rw [← hru, ← cRemap_cUnmap (k' := k') (extra := extra) u z hz_lt]; clear h1 h2 hz_lt hru
          have hwalk : ∀ {a b : Fin ((m + 2 * k' + extra + k') + 3)},
              (oneSkeleton (insert (outerTri (m + 2 * k' + extra + k')) T₀)).Walk a b →
              (oneSkeleton S_n).Reachable (cRemap (k' := k') (extra := extra) u a) (cRemap (k' := k') (extra := extra) u b) := by
            intro a b pw
            induction pw with
            | nil => exact SimpleGraph.Reachable.refl _
            | cons hadj _ ih => exact (hstep _ _ hadj).trans ih
          exact hwalk w
    exact SimpleGraph.Connected.mk fun a b => (hreach_u a).symm.trans (hreach_u b)
  have hS_n_euler : S_n.card + 4 = 2 * (m + 2 * k' + extra + 5) := by
    have hT_ext_card : T_ext.card + 4 * k' = T₀.card := by
      rw [← corridor_Tin_card (k' := k') (extra := extra) huv]
      exact Finset.card_sdiff_add_card_eq_card hTin_sub
    have hT_ext_n_card : T_ext_n.card = T_ext.card := by
      refine Finset.card_image_of_injOn fun t₁ ht₁ t₂ ht₂ heq => ?_
      have h1 : t₁.image (cUnmap (k' := k') (extra := extra) u ∘ cRemap (k' := k') (extra := extra) u) = t₁ := by
        ext w; constructor
        · intro hw; obtain ⟨y, hyt, rfl⟩ := Finset.mem_image.mp hw; dsimp; rwa [cUnmap_cRemap (k' := k') (extra := extra) u y (hT_ext_noQ t₁ ht₁ y hyt)]
        · intro hw; exact Finset.mem_image.mpr ⟨w, hw, cUnmap_cRemap (k' := k') (extra := extra) u w (hT_ext_noQ t₁ ht₁ w hw)⟩
      have h2 : t₂.image (cUnmap (k' := k') (extra := extra) u ∘ cRemap (k' := k') (extra := extra) u) = t₂ := by
        ext w; constructor
        · intro hw; obtain ⟨y, hyt, rfl⟩ := Finset.mem_image.mp hw; dsimp; rwa [cUnmap_cRemap (k' := k') (extra := extra) u y (hT_ext_noQ t₂ ht₂ y hyt)]
        · intro hw; exact Finset.mem_image.mpr ⟨w, hw, cUnmap_cRemap (k' := k') (extra := extra) u w (hT_ext_noQ t₂ ht₂ w hw)⟩
      rw [← h1, ← h2, ← Finset.image_image, ← Finset.image_image, heq]
    have hT_top_n_card : (cTtop_n (k' := k') (extra := extra) u v).card = k' + 2 := by
      have hu_lt := u.isLt; have hv_lt := v.isLt; have huv_val : u.val ≠ v.val := fun h => huv (Fin.ext h)
      have hnot : ({cTopC m k' extra, cu_n (k' := k') (extra := extra) u, cv_n (k' := k') (extra := extra) v} : Finset _) ∉
          Finset.univ.image (fun i : Fin (k' + 1) => ({cTopC m k' extra, cL_n (extra := extra) u v ⟨i.val, by omega⟩, cL_n (extra := extra) u v ⟨i.val + 1, by omega⟩} : Finset _)) := by
        intro hm; obtain ⟨i, _, heq⟩ := Finset.mem_image.mp hm
        have hu_in : cu_n (k' := k') (extra := extra) u ∈ ({cTopC m k' extra, cL_n (extra := extra) u v ⟨i.val, by omega⟩, cL_n (extra := extra) u v ⟨i.val + 1, by omega⟩} : Finset _) := by rw [heq]; simp
        have hv_in : cv_n (k' := k') (extra := extra) v ∈ ({cTopC m k' extra, cL_n (extra := extra) u v ⟨i.val, by omega⟩, cL_n (extra := extra) u v ⟨i.val + 1, by omega⟩} : Finset _) := by rw [heq]; simp
        have hi0 : i.val = 0 := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in
          rcases hu_in with h | h | h
          · have := congrArg Fin.val h; dsimp [cu_n, cTopC] at this; omega
          · have hv := congrArg Fin.val h; rw [cL_n_val] at hv; dsimp [cu_n] at hv; split_ifs at hv <;> omega
          · have hv := congrArg Fin.val h; rw [cL_n_val] at hv; dsimp [cu_n] at hv; split_ifs at hv <;> omega
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv_in
        rcases hv_in with h | h | h
        · have := congrArg Fin.val h; dsimp [cv_n, cTopC] at this; omega
        · have hv := congrArg Fin.val h; rw [cL_n_val] at hv; dsimp [cv_n] at hv; split_ifs at hv <;> omega
        · have hv := congrArg Fin.val h; rw [cL_n_val] at hv; dsimp [cv_n] at hv; split_ifs at hv <;> omega
      have hinj : Function.Injective (fun i : Fin (k' + 1) =>
          ({cTopC m k' extra, cL_n (extra := extra) u v ⟨i.val, by omega⟩, cL_n (extra := extra) u v ⟨i.val + 1, by omega⟩} : Finset _)) := by
        intro a b hab
        have h1 : cL_n (k' := k') (extra := extra) u v ⟨a.val, by omega⟩ ∈ ({cTopC m k' extra, cL_n (k' := k') (extra := extra) u v ⟨b.val, by omega⟩, cL_n (k' := k') (extra := extra) u v ⟨b.val + 1, by omega⟩} : Finset _) := by dsimp only at hab; rw [← hab]; simp
        have h2 : cL_n (k' := k') (extra := extra) u v ⟨a.val + 1, by omega⟩ ∈ ({cTopC m k' extra, cL_n (k' := k') (extra := extra) u v ⟨b.val, by omega⟩, cL_n (k' := k') (extra := extra) u v ⟨b.val + 1, by omega⟩} : Finset _) := by dsimp only at hab; rw [← hab]; simp
        have hne_c : ∀ x : Fin (k' + 2), cL_n (extra := extra) u v x ≠ cTopC m k' extra := fun x h => by
          have hv := congrArg Fin.val h; rw [cL_n_val] at hv; dsimp [cTopC] at hv; split_ifs at hv <;> omega
        simp only [Finset.mem_insert, Finset.mem_singleton, hne_c, false_or] at h1 h2
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
          (have ha := congrArg Fin.val (cL_n_inj huv h1); have hb := congrArg Fin.val (cL_n_inj huv h2); dsimp at ha hb; apply Fin.ext; omega)
      rw [cTtop_n, Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have hT_bot_n_card : (cTbot_n (k' := k') (extra := extra) u v).card = k' + 2 := by
      have hu_lt := u.isLt; have hv_lt := v.isLt; have huv_val : u.val ≠ v.val := fun h => huv (Fin.ext h)
      have hnot : ({cBotC m k' extra, cu_n (k' := k') (extra := extra) u, cv_n (k' := k') (extra := extra) v} : Finset _) ∉
          Finset.univ.image (fun i : Fin (k' + 1) => ({cBotC m k' extra, cR_n (extra := extra) u v ⟨i.val, by omega⟩, cR_n (extra := extra) u v ⟨i.val + 1, by omega⟩} : Finset _)) := by
        intro hm; obtain ⟨i, _, heq⟩ := Finset.mem_image.mp hm
        have hu_in : cu_n (k' := k') (extra := extra) u ∈ ({cBotC m k' extra, cR_n (extra := extra) u v ⟨i.val, by omega⟩, cR_n (extra := extra) u v ⟨i.val + 1, by omega⟩} : Finset _) := by rw [heq]; simp
        have hv_in : cv_n (k' := k') (extra := extra) v ∈ ({cBotC m k' extra, cR_n (extra := extra) u v ⟨i.val, by omega⟩, cR_n (extra := extra) u v ⟨i.val + 1, by omega⟩} : Finset _) := by rw [heq]; simp
        have hi0 : i.val = 0 := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in
          rcases hu_in with h | h | h
          · have := congrArg Fin.val h; dsimp [cu_n, cBotC] at this; omega
          · have hv := congrArg Fin.val h; rw [cR_n_val] at hv; dsimp [cu_n] at hv; split_ifs at hv <;> omega
          · have hv := congrArg Fin.val h; rw [cR_n_val] at hv; dsimp [cu_n] at hv; split_ifs at hv <;> omega
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv_in
        rcases hv_in with h | h | h
        · have := congrArg Fin.val h; dsimp [cv_n, cBotC] at this; omega
        · have hv := congrArg Fin.val h; rw [cR_n_val] at hv; dsimp [cv_n] at hv; split_ifs at hv <;> omega
        · have hv := congrArg Fin.val h; rw [cR_n_val] at hv; dsimp [cv_n] at hv; split_ifs at hv <;> omega
      have hinj : Function.Injective (fun i : Fin (k' + 1) =>
          ({cBotC m k' extra, cR_n (extra := extra) u v ⟨i.val, by omega⟩, cR_n (extra := extra) u v ⟨i.val + 1, by omega⟩} : Finset _)) := by
        intro a b hab
        have h1 : cR_n (k' := k') (extra := extra) u v ⟨a.val, by omega⟩ ∈ ({cBotC m k' extra, cR_n (k' := k') (extra := extra) u v ⟨b.val, by omega⟩, cR_n (k' := k') (extra := extra) u v ⟨b.val + 1, by omega⟩} : Finset _) := by dsimp only at hab; rw [← hab]; simp
        have h2 : cR_n (k' := k') (extra := extra) u v ⟨a.val + 1, by omega⟩ ∈ ({cBotC m k' extra, cR_n (k' := k') (extra := extra) u v ⟨b.val, by omega⟩, cR_n (k' := k') (extra := extra) u v ⟨b.val + 1, by omega⟩} : Finset _) := by dsimp only at hab; rw [← hab]; simp
        have hne_c : ∀ x : Fin (k' + 2), cR_n (extra := extra) u v x ≠ cBotC m k' extra := fun x h => by
          have hv := congrArg Fin.val h; rw [cR_n_val] at hv; dsimp [cBotC] at hv; split_ifs at hv <;> omega
        simp only [Finset.mem_insert, Finset.mem_singleton, hne_c, false_or] at h1 h2
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
          (have ha := congrArg Fin.val (cR_n_inj huv h1); have hb := congrArg Fin.val (cR_n_inj huv h2); dsimp at ha hb; apply Fin.ext; omega)
      rw [cTbot_n, Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have hd1 : Disjoint T_ext_n (cTtop_n (extra := extra) u v) := Finset.disjoint_left.mpr fun t h1 h2 => (hT_ext_n_no_c t h1).1 (hT_top_has_c t h2).1
    have hd2 : Disjoint (T_ext_n ∪ cTtop_n (extra := extra) u v) (cTbot_n (extra := extra) u v) := Finset.disjoint_left.mpr fun t h1 h2 => by
      rcases Finset.mem_union.mp h1 with hext | htop
      · exact (hT_ext_n_no_c t hext).2 (hT_bot_has_c t h2).1
      · exact (hT_top_has_c t htop).2 (hT_bot_has_c t h2).1
    have hS₀_card := hsphere₀.2.2.2
    rw [Finset.card_insert_of_notMem houter₀_not] at hS₀_card
    dsimp only [S_n, T_n]
    rw [Finset.card_insert_of_notMem houter_n_not, Finset.card_union_of_disjoint hd2,
      Finset.card_union_of_disjoint hd1, hT_ext_n_card, hT_top_n_card, hT_bot_n_card]
    omega
  exact ⟨houter_n_card, houter_n_not, hS_n_card3, hS_n_int, hS_n_conn, hS_n_euler⟩

set_option maxHeartbeats 1800000 in
private lemma survives_corridor {m k' extra : ℕ} (hk' : 1 ≤ k') {u v : Fin m} (huv : u ≠ v)
    {T₀ : Finset (Finset (Fin ((m + 2 * k' + extra + k') + 3)))}
    (huv_notT₀ : ∀ t ∈ T₀, ¬ (cu₀ (k' := k') (extra := extra) u ∈ t ∧ cv₀ (k' := k') (extra := extra) v ∈ t))
    (hsphere₀ : IsSphereTriangulation ((m + 2 * k' + extra + k') + 3) (insert (outerTri ((m + 2 * k' + extra + k'))) T₀))
    (a₀ b₀ : Fin m)
    (hab : a₀ = b₀ ∨ ∃ t ∈ T₀, incM m k' extra ⟨a₀.val, by omega⟩ ∈ t ∧ incM m k' extra ⟨b₀.val, by omega⟩ ∈ t) :
    ∃ t ∈ T₀ \ cTin (k' := k') (extra := extra) u v,
      incM m k' extra ⟨a₀.val, by omega⟩ ∈ t ∧ incM m k' extra ⟨b₀.val, by omega⟩ ∈ t := by
  by_cases hab_eq : a₀ = b₀
  · subst b₀
    let wa : Fin ((m + 2 * k' + extra + k') + 3) := incM m k' extra ⟨a₀.val, by omega⟩
    obtain ⟨d, hd, cyc, hcyc_inj, hcyc_ne, hlink⟩ := hsphere₀.2.1 wa
    have htri_mem : ∀ idx : Fin d, ({wa, cyc idx, cyc ⟨(idx.val + 1) % d, Nat.mod_lt _ (by omega)⟩} : Finset _) ∈ T₀ := fun idx => by
      rcases Finset.mem_insert.mp ((hlink _).mpr ⟨idx, rfl⟩).1 with heq | hT
      · exfalso; have hwa_in : wa ∈ outerTri ((m + 2 * k' + extra + k')) := heq ▸ by simp
        simp only [outerTri, Finset.mem_insert, Finset.mem_singleton] at hwa_in
        rcases hwa_in with h | h | h <;> (have := congrArg Fin.val h; dsimp [wa, incM, vA, vB, vC] at this; have := a₀.isLt; omega)
      · exact hT
    have hdist : Function.Injective (fun idx : Fin d => ({wa, cyc idx, cyc ⟨(idx.val + 1) % d, Nat.mod_lt _ (by omega)⟩} : Finset _)) := by
      intro i₁ i₂ heq
      have hpair : ({cyc i₁, cyc ⟨(i₁.val + 1) % d, Nat.mod_lt _ (by omega)⟩} : Finset _) =
          {cyc i₂, cyc ⟨(i₂.val + 1) % d, Nat.mod_lt _ (by omega)⟩} := by
        ext y; have hy := Finset.ext_iff.mp heq y; by_cases hyw : y = wa
        · subst hyw; simp [Ne.symm (hcyc_ne _)]
        · simp only [Finset.mem_insert, Finset.mem_singleton, hyw, false_or] at hy ⊢; exact hy
      have h1 : cyc i₁ ∈ ({cyc i₂, cyc ⟨(i₂.val + 1) % d, Nat.mod_lt _ (by omega)⟩} : Finset _) := hpair ▸ by simp
      have h2 : cyc ⟨(i₁.val + 1) % d, Nat.mod_lt _ (by omega)⟩ ∈ ({cyc i₂, cyc ⟨(i₂.val + 1) % d, Nat.mod_lt _ (by omega)⟩} : Finset _) := hpair ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact hcyc_inj h1
      · exact hcyc_inj h1
      · exfalso; have hv1 := congrArg Fin.val (hcyc_inj h1); have hv2 := congrArg Fin.val (hcyc_inj h2); dsimp at hv1 hv2
        have hi1 := i₁.isLt; have hi2 := i₂.isLt
        by_cases hl1 : i₁.val + 1 < d <;> by_cases hl2 : i₂.val + 1 < d
        · rw [Nat.mod_eq_of_lt hl1] at hv2; rw [Nat.mod_eq_of_lt hl2] at hv1; omega
        · rw [Nat.mod_eq_of_lt hl1] at hv2; rw [show i₂.val + 1 = d by omega, Nat.mod_self] at hv1; omega
        · rw [show i₁.val + 1 = d by omega, Nat.mod_self] at hv2; rw [Nat.mod_eq_of_lt hl2] at hv1; omega
        · rw [show i₁.val + 1 = d by omega, Nat.mod_self] at hv2; rw [show i₂.val + 1 = d by omega, Nat.mod_self] at hv1; omega
      · exfalso; have hv1 := congrArg Fin.val (hcyc_inj h1); have hv2 := congrArg Fin.val (hcyc_inj h2); dsimp at hv1 hv2
        have hi1 := i₁.isLt; by_cases hl1 : i₁.val + 1 < d
        · rw [Nat.mod_eq_of_lt hl1] at hv2; omega
        · rw [show i₁.val + 1 = d by omega, Nat.mod_self] at hv2; omega
    let U_in := (cTin (k' := k') (extra := extra) u v).filter (fun t => wa ∈ t)
    have hU_card : U_in.card ≤ 2 := by
      have ha_lt := a₀.isLt; have hu_lt := u.isLt; have hv_lt := v.isLt
      have huv_val : u.val ≠ v.val := fun h => huv (Fin.ext h)
      by_cases hau : a₀ = u
      · refine le_trans (Finset.card_le_card (t := {cTopA₀ (k' := k') (extra := extra) u v ⟨0, by omega⟩, cBotC₀ (k' := k') (extra := extra) u v ⟨0, by omega⟩}) ?_) Finset.card_le_two
        intro t ht; obtain ⟨htin, hwa⟩ := Finset.mem_filter.mp ht
        have hwa_val : wa.val = u.val := by subst hau; rfl
        rcases Finset.mem_union.mp htin with htop | hbot
        · rcases Finset.mem_union.mp htop with hA | hB
          · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA
            have hi0 : i.val = 0 := by
              simp only [cTopA₀, Finset.mem_insert, Finset.mem_singleton] at hwa
              rcases hwa with h | h | h
              · have hv := congrArg Fin.val h; rw [hwa_val, cQ₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
              · have hv := congrArg Fin.val h; rw [hwa_val, cQ₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
              · have hv := congrArg Fin.val h; rw [hwa_val, cL₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
            rw [show i = ⟨0, by omega⟩ from Fin.ext hi0]; simp
          · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hB; exfalso
            simp only [cTopB₀, Finset.mem_insert, Finset.mem_singleton] at hwa
            rcases hwa with h | h | h
            · have hv := congrArg Fin.val h; rw [hwa_val, cQ₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
            · have hv := congrArg Fin.val h; rw [hwa_val, cL₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
            · have hv := congrArg Fin.val h; rw [hwa_val, cL₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
        · rcases Finset.mem_union.mp hbot with hC | hD
          · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hC
            have hi0 : i.val = 0 := by
              simp only [cBotC₀, Finset.mem_insert, Finset.mem_singleton] at hwa
              rcases hwa with h | h | h
              · have hv := congrArg Fin.val h; rw [hwa_val, cQ₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
              · have hv := congrArg Fin.val h; rw [hwa_val, cQ₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
              · have hv := congrArg Fin.val h; rw [hwa_val, cR₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
            rw [show i = ⟨0, by omega⟩ from Fin.ext hi0]; simp
          · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hD; exfalso
            simp only [cBotD₀, Finset.mem_insert, Finset.mem_singleton] at hwa
            rcases hwa with h | h | h
            · have hv := congrArg Fin.val h; rw [hwa_val, cQ₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
            · have hv := congrArg Fin.val h; rw [hwa_val, cR₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
            · have hv := congrArg Fin.val h; rw [hwa_val, cR₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
      · by_cases hav : a₀ = v
        · refine le_trans (Finset.card_le_card (t := {cTopB₀ (k' := k') (extra := extra) u v ⟨k' - 1, by omega⟩, cBotD₀ (k' := k') (extra := extra) u v ⟨k' - 1, by omega⟩}) ?_) Finset.card_le_two
          intro t ht; obtain ⟨htin, hwa⟩ := Finset.mem_filter.mp ht
          have hwa_val : wa.val = v.val := by subst hav; rfl
          rcases Finset.mem_union.mp htin with htop | hbot
          · rcases Finset.mem_union.mp htop with hA | hB
            · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA; exfalso
              simp only [cTopA₀, Finset.mem_insert, Finset.mem_singleton] at hwa
              rcases hwa with h | h | h
              · have hv := congrArg Fin.val h; rw [hwa_val, cQ₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
              · have hv := congrArg Fin.val h; rw [hwa_val, cQ₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
              · have hv := congrArg Fin.val h; rw [hwa_val, cL₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
            · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hB
              have hik : i.val = k' - 1 := by
                simp only [cTopB₀, Finset.mem_insert, Finset.mem_singleton] at hwa
                rcases hwa with h | h | h
                · have hv := congrArg Fin.val h; rw [hwa_val, cQ₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
                · have hv := congrArg Fin.val h; rw [hwa_val, cL₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
                · have hv := congrArg Fin.val h; rw [hwa_val, cL₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
              rw [show i = ⟨k' - 1, by omega⟩ from Fin.ext hik]; simp
          · rcases Finset.mem_union.mp hbot with hC | hD
            · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hC; exfalso
              simp only [cBotC₀, Finset.mem_insert, Finset.mem_singleton] at hwa
              rcases hwa with h | h | h
              · have hv := congrArg Fin.val h; rw [hwa_val, cQ₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
              · have hv := congrArg Fin.val h; rw [hwa_val, cQ₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
              · have hv := congrArg Fin.val h; rw [hwa_val, cR₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
            · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hD
              have hik : i.val = k' - 1 := by
                simp only [cBotD₀, Finset.mem_insert, Finset.mem_singleton] at hwa
                rcases hwa with h | h | h
                · have hv := congrArg Fin.val h; rw [hwa_val, cQ₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
                · have hv := congrArg Fin.val h; rw [hwa_val, cR₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
                · have hv := congrArg Fin.val h; rw [hwa_val, cR₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
              rw [show i = ⟨k' - 1, by omega⟩ from Fin.ext hik]; simp
        · have hemp : U_in = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun t ht => by
            obtain ⟨htin, hwa⟩ := Finset.mem_filter.mp ht
            have hwa_u : wa.val ≠ u.val := fun h => hau (Fin.ext h)
            have hwa_v : wa.val ≠ v.val := fun h => hav (Fin.ext h)
            have hwa_m : wa.val < m := a₀.isLt
            rcases Finset.mem_union.mp htin with htop | hbot
            · rcases Finset.mem_union.mp htop with hA | hB
              · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA; simp only [cTopA₀, Finset.mem_insert, Finset.mem_singleton] at hwa
                rcases hwa with h | h | h
                · have hv := congrArg Fin.val h; rw [cQ₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
                · have hv := congrArg Fin.val h; rw [cQ₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
                · have hv := congrArg Fin.val h; rw [cL₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
              · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hB; simp only [cTopB₀, Finset.mem_insert, Finset.mem_singleton] at hwa
                rcases hwa with h | h | h
                · have hv := congrArg Fin.val h; rw [cQ₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
                · have hv := congrArg Fin.val h; rw [cL₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
                · have hv := congrArg Fin.val h; rw [cL₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
            · rcases Finset.mem_union.mp hbot with hC | hD
              · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hC; simp only [cBotC₀, Finset.mem_insert, Finset.mem_singleton] at hwa
                rcases hwa with h | h | h
                · have hv := congrArg Fin.val h; rw [cQ₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
                · have hv := congrArg Fin.val h; rw [cQ₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
                · have hv := congrArg Fin.val h; rw [cR₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
              · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hD; simp only [cBotD₀, Finset.mem_insert, Finset.mem_singleton] at hwa
                rcases hwa with h | h | h
                · have hv := congrArg Fin.val h; rw [cQ₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
                · have hv := congrArg Fin.val h; rw [cR₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
                · have hv := congrArg Fin.val h; rw [cR₀_val] at hv; dsimp at hv; split_ifs at hv <;> omega
          rw [hemp]; simp
    let V_all := Finset.univ.image fun idx : Fin d => ({wa, cyc idx, cyc ⟨(idx.val + 1) % d, Nat.mod_lt _ (by omega)⟩} : Finset _)
    have hnot_sub : ¬ V_all ⊆ U_in := fun hs => by
      have := Finset.card_le_card hs
      rw [Finset.card_image_of_injective _ hdist, Finset.card_univ, Fintype.card_fin] at this; omega
    obtain ⟨t₀, ht₀V, ht₀_not⟩ := Finset.not_subset.mp hnot_sub
    obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp ht₀V
    exact ⟨_, Finset.mem_sdiff.mpr ⟨htri_mem idx, fun htin => ht₀_not (Finset.mem_filter.mpr ⟨htin, by simp⟩)⟩, by simp [wa], by simp [wa]⟩
  · obtain ⟨t₀, ht₀, ha₀_in, hb₀_in⟩ := hab.resolve_left hab_eq
    have hnot_in : t₀ ∉ cTin (k' := k') (extra := extra) u v := fun htin => by
      have hmem_uv : ∀ y : Fin m, incM m k' extra ⟨y.val, by omega⟩ ∈ t₀ → y = u ∨ y = v := fun y hy => by
        have hy_lt := y.isLt
        rcases Finset.mem_union.mp htin with htop | hbot
        · rcases Finset.mem_union.mp htop with hA | hB
          · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA; simp only [cTopA₀, Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with h | h | h
            · have hv := congrArg Fin.val h; rw [cQ₀_val] at hv; dsimp [incM] at hv; split_ifs at hv <;> first | (left; exact Fin.ext hv) | (right; exact Fin.ext hv) | omega
            · have hv := congrArg Fin.val h; rw [cQ₀_val] at hv; dsimp [incM] at hv; split_ifs at hv <;> first | (left; exact Fin.ext hv) | (right; exact Fin.ext hv) | omega
            · have hv := congrArg Fin.val h; rw [cL₀_val] at hv; dsimp [incM] at hv; split_ifs at hv <;> first | (left; exact Fin.ext hv) | (right; exact Fin.ext hv) | omega
          · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hB; simp only [cTopB₀, Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with h | h | h
            · have hv := congrArg Fin.val h; rw [cQ₀_val] at hv; dsimp [incM] at hv; split_ifs at hv <;> first | (left; exact Fin.ext hv) | (right; exact Fin.ext hv) | omega
            · have hv := congrArg Fin.val h; rw [cL₀_val] at hv; dsimp [incM] at hv; split_ifs at hv <;> first | (left; exact Fin.ext hv) | (right; exact Fin.ext hv) | omega
            · have hv := congrArg Fin.val h; rw [cL₀_val] at hv; dsimp [incM] at hv; split_ifs at hv <;> first | (left; exact Fin.ext hv) | (right; exact Fin.ext hv) | omega
        · rcases Finset.mem_union.mp hbot with hC | hD
          · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hC; simp only [cBotC₀, Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with h | h | h
            · have hv := congrArg Fin.val h; rw [cQ₀_val] at hv; dsimp [incM] at hv; split_ifs at hv <;> first | (left; exact Fin.ext hv) | (right; exact Fin.ext hv) | omega
            · have hv := congrArg Fin.val h; rw [cQ₀_val] at hv; dsimp [incM] at hv; split_ifs at hv <;> first | (left; exact Fin.ext hv) | (right; exact Fin.ext hv) | omega
            · have hv := congrArg Fin.val h; rw [cR₀_val] at hv; dsimp [incM] at hv; split_ifs at hv <;> first | (left; exact Fin.ext hv) | (right; exact Fin.ext hv) | omega
          · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hD; simp only [cBotD₀, Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with h | h | h
            · have hv := congrArg Fin.val h; rw [cQ₀_val] at hv; dsimp [incM] at hv; split_ifs at hv <;> first | (left; exact Fin.ext hv) | (right; exact Fin.ext hv) | omega
            · have hv := congrArg Fin.val h; rw [cR₀_val] at hv; dsimp [incM] at hv; split_ifs at hv <;> first | (left; exact Fin.ext hv) | (right; exact Fin.ext hv) | omega
            · have hv := congrArg Fin.val h; rw [cR₀_val] at hv; dsimp [incM] at hv; split_ifs at hv <;> first | (left; exact Fin.ext hv) | (right; exact Fin.ext hv) | omega
      rcases hmem_uv a₀ ha₀_in with h | h
      · subst a₀
        rcases hmem_uv b₀ hb₀_in with h | h
        · subst b₀
          exact hab_eq rfl
        · subst b₀
          exact huv_notT₀ t₀ ht₀ ⟨ha₀_in, hb₀_in⟩
      · subst a₀
        rcases hmem_uv b₀ hb₀_in with h | h
        · subst b₀
          exact huv_notT₀ t₀ ht₀ ⟨hb₀_in, ha₀_in⟩
        · subst b₀
          exact hab_eq rfl
    exact ⟨t₀, Finset.mem_sdiff.mpr ⟨ht₀, hnot_in⟩, ha₀_in, hb₀_in⟩


theorem solve : OMA.R_mo_424953_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2.H3 := by
  intro m k' extra hk' u v huv T₀ hTin_sub houter₀_not huv_notT₀ hsphere₀
  obtain ⟨hc, hnot, hs⟩ := corridor_sphere hk' huv hTin_sub houter₀_not huv_notT₀ hsphere₀
  exact ⟨hc, hnot, hs, survives_corridor hk' huv huv_notT₀ hsphere₀⟩

end OMA.P_mo_424953_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H3

theorem OMA.solution : OMA.R_mo_424953_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2.H3 :=
  OMA.P_mo_424953_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H3.solve
