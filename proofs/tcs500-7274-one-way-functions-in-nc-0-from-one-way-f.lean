import OMAStatements.S_tcs500_7274_one_way_functions_in_nc_0_from_one_way_f

namespace OMA.S_tcs500_7274_one_way_functions_in_nc_0_from_one_way_f

private lemma card_bits (k : ℕ) : Fintype.card (Bits k) = 2 ^ k := by
  simp [Bits]

private lemma aik_security_reduction
    {n m d : ℕ} (f : Bits n → Bits m) (E : PerfectRandomizedEncoding f d)
    (Ahat : Bits E.M → Bits n × Bits E.ρ) :
    ∃ ω : Bits E.σ,
      jointInvCount E.enc Ahat ≤
        2 ^ E.ρ * invCount f (fun y => (Ahat (E.sim y ω)).1) := by
  classical
  have hle1 :
      jointInvCount E.enc Ahat ≤
        (Finset.univ.filter (fun p : Bits n × Bits E.ρ =>
          f (Ahat (E.enc p.1 p.2)).1 = f p.1)).card := by
    unfold jointInvCount
    apply Finset.card_le_card
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    have hdec := congrArg E.dec hp
    rw [E.correct, E.correct] at hdec
    exact hdec
  have hfiber : ∀ x : Bits n,
      2 ^ E.σ * (Finset.univ.filter (fun r : Bits E.ρ =>
          f (Ahat (E.enc x r)).1 = f x)).card =
      2 ^ E.ρ * (Finset.univ.filter (fun ω : Bits E.σ =>
          f (Ahat (E.sim (f x) ω)).1 = f x)).card := by
    intro x
    have hL :
        (Finset.univ.filter (fun r : Bits E.ρ =>
          f (Ahat (E.enc x r)).1 = f x)).card =
        ∑ z ∈ Finset.univ.filter (fun z : Bits E.M => f (Ahat z).1 = f x),
          (Finset.univ.filter (fun r : Bits E.ρ => E.enc x r = z)).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
        constructor
        · intro hr
          exact ⟨E.enc x r, hr, rfl⟩
        · rintro ⟨z, hz, rfl⟩
          exact hz
      · intro z₁ _ z₂ _ hne
        simp only [Function.onFun, Finset.disjoint_left]
        intro r hr₁ hr₂
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂
        exact hne (hr₁.symm.trans hr₂)
    have hR :
        (Finset.univ.filter (fun ω : Bits E.σ =>
          f (Ahat (E.sim (f x) ω)).1 = f x)).card =
        ∑ z ∈ Finset.univ.filter (fun z : Bits E.M => f (Ahat z).1 = f x),
          (Finset.univ.filter (fun ω : Bits E.σ => E.sim (f x) ω = z)).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext ω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
        constructor
        · intro hω
          exact ⟨E.sim (f x) ω, hω, rfl⟩
        · rintro ⟨z, hz, rfl⟩
          exact hz
      · intro z₁ _ z₂ _ hne
        simp only [Function.onFun, Finset.disjoint_left]
        intro ω hω₁ hω₂
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω₁ hω₂
        exact hne (hω₁.symm.trans hω₂)
    rw [hL, hR, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    have hpriv := E.privacy x z
    convert hpriv using 2
  have hsum_eq :
      2 ^ E.σ * (Finset.univ.filter (fun p : Bits n × Bits E.ρ =>
          f (Ahat (E.enc p.1 p.2)).1 = f p.1)).card =
      ∑ ω : Bits E.σ, 2 ^ E.ρ * invCount f (fun y => (Ahat (E.sim y ω)).1) := by
    have hprod :
        (Finset.univ.filter (fun p : Bits n × Bits E.ρ =>
          f (Ahat (E.enc p.1 p.2)).1 = f p.1)).card =
        ∑ x : Bits n, (Finset.univ.filter (fun r : Bits E.ρ =>
          f (Ahat (E.enc x r)).1 = f x)).card := by
      simp_rw [Finset.card_filter]
      rw [Fintype.sum_prod_type]
    rw [hprod, Finset.mul_sum]
    calc
      ∑ x : Bits n, 2 ^ E.σ * (Finset.univ.filter (fun r : Bits E.ρ =>
          f (Ahat (E.enc x r)).1 = f x)).card
          = ∑ x : Bits n, 2 ^ E.ρ * (Finset.univ.filter (fun ω : Bits E.σ =>
              f (Ahat (E.sim (f x) ω)).1 = f x)).card := by
            apply Finset.sum_congr rfl
            intro x _
            exact hfiber x
      _ = 2 ^ E.ρ * ∑ x : Bits n, ∑ ω : Bits E.σ,
            if f (Ahat (E.sim (f x) ω)).1 = f x then 1 else 0 := by
            rw [← Finset.mul_sum]
            congr 1
            apply Finset.sum_congr rfl
            intro x _
            rw [Finset.card_filter]
      _ = 2 ^ E.ρ * ∑ ω : Bits E.σ, ∑ x : Bits n,
            if f (Ahat (E.sim (f x) ω)).1 = f x then 1 else 0 := by
            rw [Finset.sum_comm]
      _ = ∑ ω : Bits E.σ, 2 ^ E.ρ * invCount f (fun y => (Ahat (E.sim y ω)).1) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro ω _
            unfold invCount
            rw [Finset.card_filter]
  have htot :
      2 ^ E.σ * jointInvCount E.enc Ahat ≤
        ∑ ω : Bits E.σ, 2 ^ E.ρ * invCount f (fun y => (Ahat (E.sim y ω)).1) := by
    rw [← hsum_eq]
    exact Nat.mul_le_mul_left _ hle1
  by_contra hcontra
  push Not at hcontra
  have hne : (Finset.univ : Finset (Bits E.σ)).Nonempty :=
    ⟨fun _ => false, Finset.mem_univ _⟩
  have hlt :
      ∑ ω : Bits E.σ, 2 ^ E.ρ * invCount f (fun y => (Ahat (E.sim y ω)).1) <
        ∑ _ω : Bits E.σ, jointInvCount E.enc Ahat :=
    Finset.sum_lt_sum_of_nonempty hne (fun ω _ => hcontra ω)
  rw [Finset.sum_const, Finset.card_univ, card_bits, smul_eq_mul] at hlt
  omega

private def parityEnc {n : ℕ} (x : Bits (n + 1)) (r : Bits n) (j : Fin (n + 1)) : Bool :=
  Bool.xor (x j)
    (Bool.xor
      (if h : 0 < j.val then r ⟨j.val - 1, by omega⟩ else false)
      (if h : j.val < n then r ⟨j.val, h⟩ else false))

private def parityEncInit {n : ℕ} (b : Bool) (x : Bits (n + 1)) (r : Bits n)
    (j : Fin (n + 1)) : Bool :=
  if j.val = 0 then Bool.xor b (parityEnc x r 0) else parityEnc x r j

private def parityDec {n : ℕ} (z : Bits (n + 1)) : Bits 1 :=
  fun _ => xorFin z

private def paritySim {n : ℕ} (y : Bits 1) (ω : Bits n) (j : Fin (n + 1)) : Bool :=
  if h : j.val < n then ω ⟨j.val, h⟩ else Bool.xor (y 0) (xorFin ω)

private lemma parityEncInit_false {n : ℕ} (x : Bits (n + 1)) (r : Bits n) :
    parityEncInit false x r = parityEnc x r := by
  funext j
  unfold parityEncInit
  split_ifs with h
  · have hj : j = 0 := Fin.ext h
    subst hj
    simp
  · rfl

private lemma parityEncInit_succ {n : ℕ} (b : Bool) (x : Bits (n + 2)) (r : Bits (n + 1)) :
    (fun i : Fin (n + 1) => parityEncInit b x r i.succ) =
      parityEncInit (r 0) (fun i => x i.succ) (fun i => r i.succ) := by
  funext i
  simp only [parityEncInit, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
  by_cases hi : i.val = 0
  · have hi0 : i = 0 := Fin.ext hi
    subst hi0
    simp only [Fin.val_zero, ↓reduceIte, parityEnc, Fin.succ_zero_eq_one, Fin.val_one,
      Nat.zero_lt_one, Nat.sub_self, lt_self_iff_false, ↓reduceDIte, Fin.mk_zero]
    by_cases hn : 0 < n
    · have hn' : 1 < n + 1 := by omega
      simp only [hn, hn', ↓reduceDIte]
      have h1 : (⟨1, hn'⟩ : Fin (n + 1)) = (⟨0, hn⟩ : Fin n).succ := rfl
      rw [h1]
      cases x 1 <;> cases r 0 <;> cases r (⟨0, hn⟩ : Fin n).succ <;> rfl
    · have hn' : ¬ (1 < n + 1) := by omega
      simp only [hn, hn', ↓reduceDIte]
      cases x 1 <;> cases r 0 <;> rfl
  · simp only [hi, ↓reduceIte, parityEnc, Fin.val_succ]
    have hpos : 0 < i.val := Nat.pos_of_ne_zero hi
    have hpos1 : 0 < i.val + 1 := by omega
    simp only [hpos, hpos1, ↓reduceDIte]
    have hidxL : (⟨i.val + 1 - 1, by omega⟩ : Fin (n + 1)) = (⟨i.val - 1, by omega⟩ : Fin n).succ := by
      ext
      simp only [Fin.val_succ]
      omega
    rw [hidxL]
    by_cases hlt : i.val < n
    · have hlt' : i.val + 1 < n + 1 := by omega
      simp only [hlt, hlt', ↓reduceDIte]
      rfl
    · have hlt' : ¬ (i.val + 1 < n + 1) := by omega
      simp only [hlt, hlt', ↓reduceDIte]

private lemma xorFin_parityEncInit :
    ∀ {n : ℕ} (b : Bool) (x : Bits (n + 1)) (r : Bits n),
      xorFin (parityEncInit b x r) = Bool.xor b (xorFin x)
  | 0, b, x, r => by
      simp [xorFin, parityEncInit, parityEnc]
  | n + 1, b, x, r => by
      rw [xorFin, parityEncInit_succ, xorFin_parityEncInit]
      have h0 : parityEncInit b x r 0 = Bool.xor b (Bool.xor (x 0) (r 0)) := by
        simp [parityEncInit, parityEnc]
      rw [h0]
      change Bool.xor (Bool.xor b (Bool.xor (x 0) (r 0)))
          (Bool.xor (r 0) (xorFin (fun i => x i.succ))) =
        Bool.xor b (Bool.xor (x 0) (xorFin (fun i => x i.succ)))
      cases b <;> cases x 0 <;> cases r 0 <;> cases xorFin (fun i => x i.succ) <;> rfl

private lemma parityEnc_locality (n : ℕ) : HasJointLocality 3 (parityEnc (n := n)) := by
  intro j
  let s0 : Finset (Fin (n + 1) ⊕ Fin n) := {Sum.inl j}
  let s1 : Finset (Fin (n + 1) ⊕ Fin n) :=
    if h : 0 < j.val then {Sum.inr ⟨j.val - 1, by omega⟩} else ∅
  let s2 : Finset (Fin (n + 1) ⊕ Fin n) :=
    if h : j.val < n then {Sum.inr ⟨j.val, h⟩} else ∅
  refine ⟨s0 ∪ s1 ∪ s2, ?_, ?_⟩
  · have h1 : s1.card ≤ 1 := by
      dsimp [s1]; split_ifs <;> simp
    have h2 : s2.card ≤ 1 := by
      dsimp [s2]; split_ifs <;> simp
    have h0 : s0.card = 1 := by simp [s0]
    have hu1 := Finset.card_union_le (s0 ∪ s1) s2
    have hu2 := Finset.card_union_le s0 s1
    omega
  · intro x₁ x₂ r₁ r₂ hx hr
    unfold parityEnc
    have hxj : x₁ j = x₂ j := hx j (by simp [s0])
    have hr1 : (if h : 0 < j.val then r₁ ⟨j.val - 1, by omega⟩ else false) =
        (if h : 0 < j.val then r₂ ⟨j.val - 1, by omega⟩ else false) := by
      split_ifs with h
      · exact hr ⟨j.val - 1, by omega⟩ (by simp [s1, h])
      · rfl
    have hr2 : (if h : j.val < n then r₁ ⟨j.val, h⟩ else false) =
        (if h : j.val < n then r₂ ⟨j.val, h⟩ else false) := by
      split_ifs with h
      · exact hr ⟨j.val, h⟩ (by simp [s2, h])
      · rfl
    rw [hxj, hr1, hr2]

private lemma xorFin_snoc :
    ∀ {n : ℕ} (z : Bits (n + 1)),
      xorFin z = Bool.xor (xorFin (fun i : Fin n => z i.castSucc)) (z (Fin.last n))
  | 0, z => by
      simp [xorFin, Fin.last]
  | n + 1, z => by
      rw [xorFin, xorFin_snoc (fun i : Fin (n + 1) => z i.succ), xorFin]
      have hlast : (Fin.last n).succ = Fin.last (n + 1) := rfl
      have h0 : (0 : Fin (n + 1)).castSucc = (0 : Fin (n + 2)) := rfl
      have hsucc : (fun i : Fin n => z i.succ.castSucc) = (fun i : Fin n => z i.castSucc.succ) := by
        funext i; rfl
      rw [hlast, h0, hsucc]
      cases z 0 <;> cases xorFin (fun i : Fin n => z i.castSucc.succ) <;> cases z (Fin.last (n + 1)) <;> rfl

private lemma xorFin_paritySim :
    ∀ {n : ℕ} (y : Bits 1) (ω : Bits n), xorFin (paritySim y ω) = y 0
  | 0, y, ω => by
      simp [xorFin, paritySim]
  | n + 1, y, ω => by
      rw [xorFin]
      have h0 : paritySim y ω 0 = ω 0 := by simp [paritySim]
      have htail : (fun i : Fin (n + 1) => paritySim y ω i.succ) =
          paritySim (fun _ => Bool.xor (y 0) (ω 0)) (fun i => ω i.succ) := by
        funext i
        simp only [paritySim, Fin.val_succ]
        by_cases hi : i.val < n
        · have hi' : i.val + 1 < n + 1 := by omega
          simp only [hi, hi', ↓reduceDIte]
          rfl
        · have hi' : ¬ (i.val + 1 < n + 1) := by omega
          simp only [hi, hi', ↓reduceDIte]
          rw [xorFin]
          cases y 0 <;> cases ω 0 <;> cases xorFin (fun j => ω j.succ) <;> rfl
      rw [h0, htail, xorFin_paritySim]
      cases y 0 <;> cases ω 0 <;> rfl

private lemma paritySim_eq_iff {n : ℕ} (y : Bits 1) (ω : Bits n) (z : Bits (n + 1)) :
    paritySim y ω = z ↔ xorFin z = y 0 ∧ ω = fun i : Fin n => z i.castSucc := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rw [← h, xorFin_paritySim]
    · funext i
      have hi := congrFun h i.castSucc
      simpa [paritySim, i.isLt] using hi
  · rintro ⟨hz, rfl⟩
    funext j
    simp only [paritySim]
    split_ifs with hj
    · rfl
    · have hjlast : j = Fin.last n := by
        ext
        simp only [Fin.val_last]
        omega
      subst hjlast
      rw [← hz, xorFin_snoc]
      cases xorFin (fun i : Fin n => z i.castSucc) <;> cases z (Fin.last n) <;> rfl

private def recoverRInit : ∀ {n : ℕ}, Bool → Bits (n + 1) → Bits (n + 1) → Bits n
  | 0, _, _, _ => fun i => i.elim0
  | _ + 1, b, x, z =>
      let r0 := Bool.xor b (Bool.xor (x 0) (z 0))
      Fin.cons r0 (recoverRInit r0 (fun i => x i.succ) (fun i => z i.succ))

private lemma bool_xor_solve {a b c d : Bool} (h : Bool.xor a (Bool.xor b c) = d) :
    c = Bool.xor a (Bool.xor b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

private lemma bool_xor_cancel_head {b x0 z0 xt zt : Bool}
    (h : Bool.xor z0 zt = Bool.xor b (Bool.xor x0 xt)) :
    zt = Bool.xor (Bool.xor b (Bool.xor x0 z0)) xt := by
  cases b <;> cases x0 <;> cases z0 <;> cases xt <;> cases zt <;> simp_all

private lemma parityEncInit_eq_iff :
    ∀ {n : ℕ} (b : Bool) (x : Bits (n + 1)) (r : Bits n) (z : Bits (n + 1)),
      parityEncInit b x r = z ↔ xorFin z = Bool.xor b (xorFin x) ∧ r = recoverRInit b x z
  | 0, b, x, r, z => by
      constructor
      · intro h
        refine ⟨?_, ?_⟩
        · rw [← h, xorFin_parityEncInit]
        · funext i; exact i.elim0
      · rintro ⟨hz, _⟩
        funext j
        have hj : j = 0 := Fin.ext (by omega)
        subst hj
        simp only [xorFin, Bool.xor_false] at hz
        simp only [parityEncInit, parityEnc, Fin.val_zero, ↓reduceIte, lt_self_iff_false,
          ↓reduceDIte, Bool.xor_false]
        exact hz.symm
  | n + 1, b, x, r, z => by
      constructor
      · intro h
        have hpar : xorFin z = Bool.xor b (xorFin x) := by
          rw [← h, xorFin_parityEncInit]
        have h0eq := congrFun h 0
        have h0' : Bool.xor b (Bool.xor (x 0) (r 0)) = z 0 := by
          simpa [parityEncInit, parityEnc] using h0eq
        have hr0 : r 0 = Bool.xor b (Bool.xor (x 0) (z 0)) := bool_xor_solve h0'
        have htail : parityEncInit (r 0) (fun i => x i.succ) (fun i => r i.succ) =
            (fun i => z i.succ) := by
          rw [← parityEncInit_succ b x r]
          funext i
          exact congrFun h i.succ
        have ih := (parityEncInit_eq_iff (r 0) (fun i => x i.succ) (fun i => r i.succ)
            (fun i => z i.succ)).mp htail
        refine ⟨hpar, ?_⟩
        funext i
        refine Fin.cases ?_ ?_ i
        · simp [recoverRInit, hr0]
        · intro k
          simp only [recoverRInit, Fin.cons_succ]
          rw [← hr0]
          exact congrFun ih.2 k
      · rintro ⟨hpar, rfl⟩
        set r0 := Bool.xor b (Bool.xor (x 0) (z 0))
        have hpar' : Bool.xor (z 0) (xorFin (fun i => z i.succ)) =
            Bool.xor b (Bool.xor (x 0) (xorFin (fun i => x i.succ))) := by
          simpa [xorFin] using hpar
        have hpar_tail : xorFin (fun i => z i.succ) = Bool.xor r0 (xorFin (fun i => x i.succ)) :=
          bool_xor_cancel_head hpar'
        have htail := (parityEncInit_eq_iff r0 (fun i => x i.succ)
            (recoverRInit r0 (fun i => x i.succ) (fun i => z i.succ))
            (fun i => z i.succ)).mpr ⟨hpar_tail, rfl⟩
        funext j
        refine Fin.cases ?_ ?_ j
        · simp only [parityEncInit, parityEnc, Fin.val_zero, ↓reduceIte, lt_self_iff_false,
            ↓reduceDIte, Nat.zero_lt_succ, recoverRInit]
          dsimp [r0]
          cases b <;> cases x 0 <;> cases z 0 <;> rfl
        · intro k
          have hk := congrFun (parityEncInit_succ b x (recoverRInit b x z)) k
          rw [hk]
          have hcons0 : recoverRInit b x z 0 = r0 := rfl
          have hconss : (fun i => recoverRInit b x z i.succ) =
              recoverRInit r0 (fun i => x i.succ) (fun i => z i.succ) := by
            funext i; rfl
          rw [hcons0, hconss]
          exact congrFun htail k

private def parityPRE (n : ℕ) : PerfectRandomizedEncoding (parityFn n) 3 where
  ρ := n
  M := n + 1
  σ := n
  enc := parityEnc
  dec := parityDec
  sim := paritySim
  locality := parityEnc_locality n
  correct := by
    intro x r
    funext i
    simp only [parityDec, parityFn]
    rw [← parityEncInit_false, xorFin_parityEncInit]
    simp
  privacy := by
    intro x z
    classical
    congr 1
    by_cases hpar : xorFin z = xorFin x
    · have hL : Finset.univ.filter (fun r : Bits n => parityEnc x r = z) =
          {recoverRInit false x z} := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        rw [← parityEncInit_false, parityEncInit_eq_iff]
        simp [hpar]
      have hR : Finset.univ.filter (fun ω : Bits n => paritySim (parityFn n x) ω = z) =
          {fun i : Fin n => z i.castSucc} := by
        ext ω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        rw [paritySim_eq_iff]
        simp [parityFn, hpar]
      rw [hL, hR]
      simp
    · have hL : Finset.univ.filter (fun r : Bits n => parityEnc x r = z) = ∅ := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rw [← parityEncInit_false, parityEncInit_eq_iff]
        simp [hpar]
      have hR : Finset.univ.filter (fun ω : Bits n => paritySim (parityFn n x) ω = z) = ∅ := by
        ext ω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rw [paritySim_eq_iff]
        simp [parityFn, hpar]
      rw [hL, hR]

end OMA.S_tcs500_7274_one_way_functions_in_nc_0_from_one_way_f

theorem OMA.solution :
    type_of% @OMA.S_tcs500_7274_one_way_functions_in_nc_0_from_one_way_f.main := by
  exact ⟨fun f E Ahat =>
      OMA.S_tcs500_7274_one_way_functions_in_nc_0_from_one_way_f.aik_security_reduction f E Ahat,
    fun n => ⟨OMA.S_tcs500_7274_one_way_functions_in_nc_0_from_one_way_f.parityPRE n⟩⟩
