import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1

/-! Step H1: refuted by CaDiCaL LRAT resolution certificate. -/
-- The checker below is the one of the parent reduction, made generic in the clause lists.

namespace Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1

private def bit (v : Nat) : Nat := Nat.shiftLeft 1 v
private def sat (a : Nat → Bool) (p n : Nat) : Prop :=
  ∃ v, (p.testBit v = true ∧ a v = true) ∨ (n.testBit v = true ∧ a v = false)
private def validCl (a : Nat → Bool) (c : Nat × Nat) : Prop :=
  (c.1 &&& c.2 = 0) ∧ sat a c.1 c.2
private def allBitsBelow (nv : Nat) (c : Nat × Nat) : Prop :=
  ∀ v, (c.1.testBit v = true ∨ c.2.testBit v = true) → v < nv
private lemma testBit_bit (v w : Nat) : (bit v).testBit w = decide (v = w) := by
  change (1 <<< v).testBit w = decide (v = w)
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
private lemma testBit_lor (x y w : Nat) :
    (Nat.lor x y).testBit w = (x.testBit w || y.testBit w) :=
  Nat.testBit_or x y w
private lemma land_comm_local (x y : Nat) : x &&& y = y &&& x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_and, Bool.and_comm]
private lemma lor_comm_local (x y : Nat) : x ||| y = y ||| x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_or, Bool.or_comm]
private lemma testBit_eq_false_of_land_zero {x y : Nat} (h : x &&& y = 0) {v : Nat}
    (hx : x.testBit v = true) : y.testBit v = false := by
  have h0 : (x &&& y).testBit v = false := by rw [h]; simp
  rw [Nat.testBit_and, hx, Bool.true_and] at h0
  exact h0
private lemma exists_pow_two_of_land_pred_zero :
    ∀ d : Nat, d ≠ 0 → d &&& (d - 1) = 0 → ∃ v : Nat, d = 2 ^ v := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd hland
    by_cases h1 : d = 1
    · exact ⟨0, h1⟩
    have hmod : d % 2 = 0 := by
      by_contra hodd
      let k := d / 2
      have hdk : d = 2 * k + 1 := by omega
      have hkp : 1 ≤ k := by omega
      have hpred : d - 1 = 2 * k := by omega
      have heq : d &&& (d - 1) = 2 * k := by
        apply Nat.eq_of_testBit_eq
        intro i
        cases i with
        | zero =>
          rw [Nat.testBit_and, hpred]
          simp [Nat.testBit_zero]
        | succ j =>
          rw [Nat.testBit_and, hpred, hdk, Nat.testBit_succ, Nat.testBit_succ]
          have h1' : (2 * k + 1) / 2 = k := by omega
          have h2' : (2 * k) / 2 = k := by omega
          rw [h1', h2', Bool.and_self]
      rw [hland] at heq
      omega
    let k := d / 2
    have hdk : d = 2 * k := by omega
    have hknz : k ≠ 0 := by omega
    have hkland : k &&& (k - 1) = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      have hi : (d &&& (d - 1)).testBit (i + 1) = false := by rw [hland]; simp
      rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ] at hi
      have hd1 : d / 2 = k := by omega
      have hd2 : (d - 1) / 2 = k - 1 := by omega
      rw [hd1, hd2] at hi
      rw [Nat.testBit_and, Nat.zero_testBit]
      exact hi
    obtain ⟨v, hv⟩ := ih k (by omega) hknz hkland
    refine ⟨v + 1, ?_⟩
    rw [hdk, hv, pow_succ']
private def resStep : Nat × Nat → Nat × Nat → Option (Nat × Nat)
  | (p1, n1), (p2, n2) =>
    let d1 := Nat.land p1 n2
    let d2 := Nat.land n1 p2
    match Nat.beq d2 0 with
    | true =>
      match Nat.beq d1 0 with
      | false =>
        match Nat.beq (Nat.land d1 (Nat.sub d1 1)) 0 with
        | true => some (Nat.xor (Nat.lor p1 p2) d1, Nat.xor (Nat.lor n1 n2) d1)
        | false => none
      | true => none
    | false =>
      match Nat.beq d1 0 with
      | true =>
        match Nat.beq (Nat.land d2 (Nat.sub d2 1)) 0 with
        | true => some (Nat.xor (Nat.lor p1 p2) d2, Nat.xor (Nat.lor n1 n2) d2)
        | false => none
      | false => none
private lemma resDir_sound {a : Nat → Bool} {c1 c2 : Nat × Nat}
    (h1 : validCl a c1) (h2 : validCl a c2)
    (hd2 : c1.2 &&& c2.1 = 0) (hd1ne : c1.1 &&& c2.2 ≠ 0)
    (hpow : (c1.1 &&& c2.2) &&& ((c1.1 &&& c2.2) - 1) = 0) :
    validCl a ((c1.1 ||| c2.1) ^^^ (c1.1 &&& c2.2), (c1.2 ||| c2.2) ^^^ (c1.1 &&& c2.2)) := by
  set d1 := c1.1 &&& c2.2 with hd1def
  obtain ⟨v, hv⟩ := exists_pow_two_of_land_pred_zero d1 hd1ne hpow
  have hdv : ∀ w, d1.testBit w = decide (v = w) := by
    intro w; rw [hv, Nat.testBit_two_pow]
  have hp1v : c1.1.testBit v = true := by
    have h : d1.testBit v = true := by rw [hdv]; simp
    rw [hd1def, Nat.testBit_and, Bool.and_eq_true] at h
    exact h.1
  have hn2v : c2.2.testBit v = true := by
    have h : d1.testBit v = true := by rw [hdv]; simp
    rw [hd1def, Nat.testBit_and, Bool.and_eq_true] at h
    exact h.2
  have hn1v : c1.2.testBit v = false := testBit_eq_false_of_land_zero h1.1 hp1v
  have hp2v : c2.1.testBit v = false := by
    have h0 : (c2.1 &&& c2.2).testBit v = false := by rw [h2.1]; simp
    rw [Nat.testBit_and, hn2v, Bool.and_true] at h0; exact h0
  constructor
  · apply Nat.eq_of_testBit_eq
    intro w
    rw [Nat.zero_testBit, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_xor,
        Nat.testBit_or, Nat.testBit_or, hdv]
    by_cases hvw : v = w
    · subst hvw
      simp [hp1v, hn2v, hn1v, hp2v]
    · simp only [decide_eq_false hvw, Bool.xor_false]
      have h12 : (c1.1 &&& c1.2).testBit w = false := by rw [h1.1]; simp
      have h22 : (c2.1 &&& c2.2).testBit w = false := by rw [h2.1]; simp
      have h12' : (c1.1 &&& c2.2).testBit w = false := by rw [← hd1def, hdv]; simp [hvw]
      have h21' : (c1.2 &&& c2.1).testBit w = false := by rw [hd2]; simp
      rw [Nat.testBit_and] at h12 h22 h12' h21'
      revert h12 h22 h12' h21'
      cases c1.1.testBit w <;> cases c2.1.testBit w <;>
        cases c1.2.testBit w <;> cases c2.2.testBit w <;> simp
  · cases hav : a v
    · obtain ⟨w, hw⟩ := h1.2
      have hne : v ≠ w := by
        rintro rfl
        rcases hw with ⟨_, ha⟩ | ⟨hn, _⟩
        · rw [hav] at ha; cases ha
        · rw [hn1v] at hn; cases hn
      refine ⟨w, ?_⟩
      rcases hw with ⟨hp, ha⟩ | ⟨hn, ha⟩
      · left; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hp]; simp
      · right; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hn]; simp
    · obtain ⟨w, hw⟩ := h2.2
      have hne : v ≠ w := by
        rintro rfl
        rcases hw with ⟨hp, _⟩ | ⟨_, ha⟩
        · rw [hp2v] at hp; cases hp
        · rw [hav] at ha; cases ha
      refine ⟨w, ?_⟩
      rcases hw with ⟨hp, ha⟩ | ⟨hn, ha⟩
      · left; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hp]; simp
      · right; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hn]; simp
theorem resStep_sound {a : Nat → Bool} {c1 c2 c3 : Nat × Nat}
    (h1 : validCl a c1) (h2 : validCl a c2) (hres : resStep c1 c2 = some c3) :
    validCl a c3 := by
  rcases c1 with ⟨p1, n1⟩
  rcases c2 with ⟨p2, n2⟩
  unfold resStep at hres
  dsimp only at hres
  cases he1 : Nat.beq (Nat.land n1 p2) 0 with
  | true =>
    rw [he1] at hres; dsimp only at hres
    cases he2 : Nat.beq (Nat.land p1 n2) 0 with
    | true => rw [he2] at hres; cases hres
    | false =>
      rw [he2] at hres; dsimp only at hres
      cases he3 : Nat.beq (Nat.land (Nat.land p1 n2) (Nat.sub (Nat.land p1 n2) 1)) 0 with
      | false => rw [he3] at hres; cases hres
      | true =>
        rw [he3] at hres; dsimp only at hres
        injection hres with h3; subst h3
        exact resDir_sound h1 h2 (Nat.eq_of_beq_eq_true he1)
          (Nat.ne_of_beq_eq_false he2) (Nat.eq_of_beq_eq_true he3)
  | false =>
    rw [he1] at hres; dsimp only at hres
    cases he2 : Nat.beq (Nat.land p1 n2) 0 with
    | false => rw [he2] at hres; cases hres
    | true =>
      rw [he2] at hres; dsimp only at hres
      cases he3 : Nat.beq (Nat.land (Nat.land n1 p2) (Nat.sub (Nat.land n1 p2) 1)) 0 with
      | false => rw [he3] at hres; cases hres
      | true =>
        rw [he3] at hres; dsimp only at hres
        injection hres with h3; subst h3
        have hcomm : p2 &&& n1 = n1 &&& p2 := land_comm_local _ _
        have hsym := resDir_sound h2 h1
          (by rw [land_comm_local]; exact Nat.eq_of_beq_eq_true he2)
          (by rw [hcomm]; exact Nat.ne_of_beq_eq_false he1)
          (by rw [hcomm]; exact Nat.eq_of_beq_eq_true he3)
        rw [lor_comm_local p2 p1, lor_comm_local n2 n1, hcomm] at hsym
        exact hsym
private inductive BTree (α : Type) where
  | leaf (v : α)
  | node (l r : BTree α)
private def BTree.mkD {α : Type} (a : α) : Nat → BTree α
  | 0 => .leaf a
  | d + 1 => let sub := BTree.mkD a d; .node sub sub
private def BTree.get {α : Type} : BTree α → Nat → α
  | .leaf v, _ => v
  | .node l r, k =>
    match Nat.beq (Nat.land k 1) 0 with
    | true => l.get (Nat.shiftRight k 1)
    | false => r.get (Nat.shiftRight k 1)
private def BTree.set {α : Type} : BTree α → Nat → α → BTree α
  | .leaf _, _, x => .leaf x
  | .node l r, k, x =>
    match Nat.beq (Nat.land k 1) 0 with
    | true => .node (l.set (Nat.shiftRight k 1) x) r
    | false => .node l (r.set (Nat.shiftRight k 1) x)
private def BTree.All {α : Type} (P : α → Prop) : BTree α → Prop
  | .leaf v => P v
  | .node l r => l.All P ∧ r.All P
private lemma BTree.all_mkD {α : Type} {P : α → Prop} {a : α} (ha : P a) :
    ∀ d, (BTree.mkD a d).All P
  | 0 => ha
  | d + 1 => ⟨BTree.all_mkD ha d, BTree.all_mkD ha d⟩
private lemma BTree.get_all {α : Type} {P : α → Prop} :
    ∀ (t : BTree α), t.All P → ∀ k, P (t.get k)
  | .leaf v, hv, _ => hv
  | .node l r, ⟨hl, hr⟩, k => by
    unfold BTree.get
    cases Nat.beq (Nat.land k 1) 0
    · exact r.get_all hr _
    · exact l.get_all hl _
private lemma BTree.set_all {α : Type} {P : α → Prop} :
    ∀ (t : BTree α), t.All P → ∀ k x, P x → (t.set k x).All P
  | .leaf _, _, _, _, hx => hx
  | .node l r, ⟨hl, hr⟩, k, x, hx => by
    unfold BTree.set
    cases Nat.beq (Nat.land k 1) 0
    · exact ⟨hl, r.set_all hr _ _ hx⟩
    · exact ⟨l.set_all hl _ _ hx, hr⟩
private def filterMaskAux {α : Type} : Nat → List α → List α → List α
  | _, [], acc => acc.reverse
  | m, c :: cs, acc =>
    match Nat.beq (Nat.land m 1) 0 with
    | true => filterMaskAux (Nat.shiftRight m 1) cs acc
    | false => filterMaskAux (Nat.shiftRight m 1) cs (c :: acc)
private def filterMask {α : Type} (m : Nat) (cs : List α) : List α :=
  filterMaskAux m cs []
private lemma mem_filterMaskAux {α : Type} :
    ∀ (cs acc : List α) (m : Nat) (x : α),
      x ∈ filterMaskAux m cs acc → x ∈ cs ∨ x ∈ acc
  | [], acc, _, x, hx => by
    simp [filterMaskAux] at hx
    exact Or.inr hx
  | c :: cs, acc, m, x, hx => by
    unfold filterMaskAux at hx
    cases h : Nat.beq (Nat.land m 1) 0
    · rw [h] at hx
      rcases mem_filterMaskAux cs (c :: acc) _ x hx with h1 | h2
      · exact Or.inl (List.mem_cons_of_mem c h1)
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact Or.inl List.mem_cons_self
        · exact Or.inr h3
    · rw [h] at hx
      rcases mem_filterMaskAux cs acc _ x hx with h1 | h2
      · exact Or.inl (List.mem_cons_of_mem c h1)
      · exact Or.inr h2
private lemma mem_filterMask {α : Type} {m : Nat} {cs : List α} {x : α}
    (hx : x ∈ filterMask m cs) : x ∈ cs := by
  rcases mem_filterMaskAux cs [] m x hx with h | h
  · exact h
  · cases h
private def loadTreeAux {α : Type} : BTree α → Nat → List α → BTree α
  | t, _, [] => t
  | t, idx, c :: cs => loadTreeAux (t.set idx c) (idx + 1) cs
private lemma loadTreeAux_all {α : Type} {P : α → Prop} :
    ∀ (cs : List α) (t : BTree α) (idx : Nat),
      t.All P → (∀ c ∈ cs, P c) → (loadTreeAux t idx cs).All P
  | [], _t, _, ht, _ => ht
  | c :: cs, t, idx, ht, hcs =>
    loadTreeAux_all cs (t.set idx c) (idx + 1)
      (t.set_all ht idx c (hcs c List.mem_cons_self))
      (fun x hx => hcs x (List.mem_cons_of_mem c hx))
private def loadTree (depth : Nat) (cs : List (Nat × Nat)) : Option (BTree (Nat × Nat)) :=
  match cs with
  | [] => none
  | c0 :: _ => some (loadTreeAux (BTree.mkD c0 depth) 0 cs)
private lemma loadTree_all {P : (Nat × Nat) → Prop} {depth : Nat} {cs : List (Nat × Nat)}
    {t : BTree (Nat × Nat)} (hcs : ∀ c ∈ cs, P c) (hload : loadTree depth cs = some t) :
    t.All P := by
  cases cs with
  | nil => simp [loadTree] at hload
  | cons c0 rest =>
    simp only [loadTree, Option.some.injEq] at hload
    subst hload
    exact loadTreeAux_all (c0 :: rest) (BTree.mkD c0 depth) 0
      (BTree.all_mkD (hcs c0 List.mem_cons_self) depth) hcs
private inductive BitStream where
  | mk (cur rem : Nat) (chunks : List Nat)
private def BitStream.next (bits mask perChunkM1 : Nat) : BitStream → Option (Nat × BitStream)
  | .mk cur rem chunks =>
    match rem with
    | 0 =>
      match chunks with
      | [] => none
      | w :: ws => some (Nat.land w mask, .mk (Nat.shiftRight w bits) perChunkM1 ws)
    | r + 1 =>
      some (Nat.land cur mask, .mk (Nat.shiftRight cur bits) r chunks)
private def runChain (bits mask perChunkM1 : Nat) (t : BTree (Nat × Nat)) (st : BitStream)
    (acc : Nat × Nat) (fuel : Nat) : Option ((Nat × Nat) × BitStream) :=
  match fuel with
  | 0 => none
  | f + 1 =>
    match st.next bits mask perChunkM1 with
    | none => none
    | some (tok, st1) =>
      match tok with
      | 0 => some (acc, st1)
      | sl + 1 =>
        match resStep acc (t.get sl) with
        | none => none
        | some acc' => runChain bits mask perChunkM1 t st1 acc' f
private lemma runChain_sound {a : Nat → Bool} {bits mask perChunkM1 : Nat}
    {t : BTree (Nat × Nat)} (ht : t.All (validCl a)) :
    ∀ fuel st acc res st', validCl a acc →
      runChain bits mask perChunkM1 t st acc fuel = some (res, st') → validCl a res
  | 0, _, _, _, _, _, h => by simp [runChain] at h
  | f + 1, st, acc, res, st', hacc, h => by
    unfold runChain at h
    cases hnext : st.next bits mask perChunkM1 with
    | none => rw [hnext] at h; cases h
    | some p =>
      rcases p with ⟨tok, st1⟩
      rw [hnext] at h
      cases tok with
      | zero =>
        simp only at h
        injection h with hEq
        have : acc = res := congrArg Prod.fst hEq
        exact this ▸ hacc
      | succ sl =>
        dsimp only at h
        cases hres : resStep acc (t.get sl) with
        | none => rw [hres] at h; cases h
        | some acc' =>
          rw [hres] at h
          have hacc' : validCl a acc' := resStep_sound hacc (t.get_all ht sl) hres
          exact runChain_sound ht f st1 acc' res st' hacc' h
private def runSteps (bits mask perChunkM1 : Nat) (t : BTree (Nat × Nat)) (st : BitStream)
    (steps : Nat) (chainFuel : Nat) : Bool :=
  match steps with
  | 0 => false
  | s + 1 =>
    match st.next bits mask perChunkM1 with
    | none => false
    | some (dstTok, st1) =>
      match dstTok with
      | 0 => false
      | dst + 1 =>
        match st1.next bits mask perChunkM1 with
        | none => false
        | some (firstTok, st2) =>
          match firstTok with
          | 0 => false
          | h0 + 1 =>
            match runChain bits mask perChunkM1 t st2 (t.get h0) chainFuel with
            | none => false
            | some ((p, n), st3) =>
              match Nat.beq p 0, Nat.beq n 0 with
              | true, true => true
              | _, _ => runSteps bits mask perChunkM1 (t.set dst (p, n)) st3 s chainFuel
theorem runSteps_sound {a : Nat → Bool} {bits mask perChunkM1 : Nat} :
    ∀ steps t st cf, t.All (validCl a) →
      runSteps bits mask perChunkM1 t st steps cf = true → False
  | 0, _, _, _, _, h => by simp [runSteps] at h
  | s + 1, t, st, cf, ht, h => by
    unfold runSteps at h
    cases h1 : st.next bits mask perChunkM1 with
    | none => rw [h1] at h; cases h
    | some p1 =>
      rcases p1 with ⟨dstTok, st1⟩
      rw [h1] at h
      cases dstTok with
      | zero => cases h
      | succ dst =>
        dsimp only at h
        cases h2 : st1.next bits mask perChunkM1 with
        | none => rw [h2] at h; cases h
        | some p2 =>
          rcases p2 with ⟨firstTok, st2⟩
          rw [h2] at h
          cases firstTok with
          | zero => cases h
          | succ h0 =>
            dsimp only at h
            cases h3 : runChain bits mask perChunkM1 t st2 (t.get h0) cf with
            | none => rw [h3] at h; cases h
            | some p3 =>
              rcases p3 with ⟨⟨p, n⟩, st3⟩
              rw [h3] at h
              dsimp only at h
              have hcl : validCl a (p, n) := runChain_sound ht cf st2 (t.get h0) (p, n) st3 (t.get_all ht h0) h3
              cases hb1 : Nat.beq p 0 <;> cases hb2 : Nat.beq n 0
              · rw [hb1, hb2] at h; exact runSteps_sound s _ st3 cf (t.set_all ht dst (p, n) hcl) h
              · rw [hb1, hb2] at h; exact runSteps_sound s _ st3 cf (t.set_all ht dst (p, n) hcl) h
              · rw [hb1, hb2] at h; exact runSteps_sound s _ st3 cf (t.set_all ht dst (p, n) hcl) h
              · have hc1 : p = 0 := Nat.eq_of_beq_eq_true hb1
                have hc2 : n = 0 := Nat.eq_of_beq_eq_true hb2
                obtain ⟨v, hv⟩ := hcl.2
                rw [hc1, hc2] at hv
                simp at hv

private def checkAll (depth bits mask perChunkM1 steps fuel m : Nat) (L C : List (Nat × Nat))
    (chunks : List Nat) : Bool :=
  match loadTree depth (filterMask m (L ++ C)) with
  | none => false
  | some t => runSteps bits mask perChunkM1 t (.mk 0 0 chunks) steps fuel

theorem refute (depth bits mask perChunkM1 steps fuel m : Nat) (L C : List (Nat × Nat)) (chunks : List Nat)
    (h : checkAll depth bits mask perChunkM1 steps fuel m L C chunks = true) (a : Nat → Bool)
    (hL : ∀ cl ∈ L, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false))
    (hC : ∀ cl ∈ C, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false)) :
    False := by
  have hAll : ∀ cl ∈ filterMask m (L ++ C), validCl a cl := by
    intro cl hcl
    rcases List.mem_append.mp (mem_filterMask hcl) with h1 | h2
    · exact hL cl h1
    · exact hC cl h2
  unfold checkAll at h
  cases hload : loadTree depth (filterMask m (L ++ C)) with
  | none => rw [hload] at h; cases h
  | some t =>
    rw [hload] at h
    exact runSteps_sound steps t _ fuel (loadTree_all hAll hload) h
set_option maxRecDepth 100000 in
private def cert0 : List Nat := [
  0xa152a8400b7cfe934200506b96fac1ecf600ae5be8357a0802b96fab50401409fdba8485428027f6ea050680009fdba8140004feb95eae002df3fae576b800b7dbab95c005ba7f3f,
  0xb71ed0b5ca4994c2636c2c10e0f082e29200a0214f73fb750e8945583610eb0004fedc853dd72856f6c9c8dc7044b61627da680404a8a4802b96ea15328400ae5ba854ba1002df3f,
  0xa500293447dbf050fc005bedd3f429eebf2c44ac65b60a54bac32558802df6e9fa24e00200d24db447e0a850f2a5002dc6d360904af5a20010a7b975864b43005010b43a2500013f,
  0xa18081e6d362c0ca6131ada88877db845029111c19828005b90a7bae5be7f4936004052cafac5ba62322c0212db052a654307a51f81358002dd3f429ed600f5b04d0f337e4ba6908,
  0x3dd0ab96f449c0dc7230195022808a1968d8a69f402a8588010a7b9fdb850d9432c0016f429ee8549a2d56814da753ea1511400ea75414002856fae4fedc85a4d16814d964b6bf60,
  0xae00802602fa510ea838374c2639288847004a0010a7b844284f2500504f759ad3f001429fdbe9b2d963ec00853dc9670cc004fedc853dd70c065142c10c6e58b60c4b6004fedc85,
  0x11c3516e78085a1400ae5be7f6e92804507c120a5e0e3440900142a753e7000ae5ba7f6f429eebf2c01004507c2f9b0db45a003c212db050d2805a238c522285494016f9fdb90a7b,
  0x572de853dcfedd25008a0f8602f892146f38a294804029f444fa840404d017409512f111002b96f9fdba148a3880802602f88846f280a2c4400ae5bd0a7bb74fc04013017e1422,
  0x570c66112c044e296332c00851508c4acb12802b96fb7214f6283e56df925125028d477d004be613ea90e0716ec20013fb721e90fa005be7e7b42d7e592db04e2875011546a424,
  0xc331669534a0d72e0462445c2c7a461cc3d169765658018026b369bb305d0062308ba5e8397400321f3c60000804385a91005bd22970180c015cb7cfcf92fb10a2616398d924d0a,
  0x3b294160c5329cf48f7119d74180ea480600b7d72dd3f3f98cc2883bae14e1304a5d4a8e2c002df5c42dba7e7b30b60fe63010054871441dd70a70982414a53b23928034b4d66d37,
  0x37804fe180cad4d6686e37ce67453b694c0a3520926b70d864003817bc03a009fdb8f75cb7a14fe6380b19fc3843b15b0663e288060c005710a7bb7985b6d83f98c02b501814b0e1,
  0x2e16c60c20e002df5c429ecfea20cb6006660c802b96e9fdbcf7010098cc2877f2e04e364403ed569b407432b50f8715619001acccba0c864016fb75727e853d8a0c66143ae01e88,
  0x3dac0bedd450541eb40c802b885b7cfedd013fb2e14a20600404380eb9d100c005beb8859fdba03359b4dd992e7d8306a7f31c8d44197f871906935ae4061b43ae018009a8ce42f1,
  0x9bac0f95b7e004bedd389bcd8a402178b729893dc7668624ec625e00332733a34000f685b74feb96f0cac0f95b7e008025f6ea28c01f80b9c525800214f62a11c243e00ae216dd3f,
  0x7e3f8027d52178013fb75beb8853d865607cadbf0025f6e9c4de6c521f40802451826a5d80b9e463c2f309863b94bc460c02695e204422b5cf2a704829425e005bab96f429ee6b36,
  0x52010faf72b12d8107831444c00b71ee7f5cb7920ac6a44ad02228761f0ac00b7214f75cb7b74d8d87b9f0d400429eedd3fae5be03359b4dd992e7dac0bcdd5a1f2b635361bce213,
  0xb0a1527c764f6787a005b8d8793c335ad3d9e1e8016e9f9ed0b0389224ec009fdb9710b441cc01279f1a8016e429ee7f5cb7ca44d359b4dd992e7d8cdba6c37a29b2b4301f02e13,
  0x133305c2c273044c009fd72df653e8126b369bb324e6a2713ecec261d985a73321f8f44e001ed0b6e3d1c0e2dd3d0010b6e3dcfeb96f9acda6ecc973ed9f202c9d8d07a6ea256811,
  0x76100007bb7d710b6e9f830e46e38225c2d8319f2b6b47e090180091830b05e1317018009f9ed0b6eae5bd607cadbf0025f6e9c4de6c52011146094bdc970791928802a1e8fa6d37,
  0x20140422391b8e089794d5ea3c1a9009c5b6130c76e4183009a57881108aae10ba8120a50830016fae100507cadbf045359b4dc491a3b3b07668234ed883127002df5c141f0b84b,
  0xa3d2218361aca82e042008a6a0270bc8c64e2db09863b720c1804d2bc408845570852409052846000b74fe8a861e002b96f9fdb90a7b9183114110a05850fe5c1f2b6633f241f8dd,
  0x1b0c0e0dd0e18c9d1a7bbe4984727cedc6681dc418451180026a2f18af09e00429ee6a5b61b009b10829149c00b7dba7f5c429ed16121417d150d3e05ab6fc00851207d085007946,
  0x3993ca6477595c016fae0a0f9179d9cc00853dcd619101a8d8a2526195c013fb7dbab8853d848507cadbf045359b4dc0210a00f28d472fa2e5417450502d0d4852008053ec308035,
  0x2bc4c8822381fe190d1a8706d359b4dd984521b0d7e5b15abd941e35ad43c003ddbeb96e9fc20505f3e56df9250622c4940a351df417182d0c6e138c35112a114d66d370095cd046,
  0x319fe18e1204d0e071444346a360e15e2668231cc62c40f464563b9096c9cc099936649d05021361e00216df5cb74fcf7081417cf95b7e494188b950928146a3be82e305a18dc271,
  0x970a160fb08a25680c00570f73fb74d66d37664b9f61e0948d0c110618568892f098b80c00572dc853dcfede288417cf95b7e00404241149681359b4dc19466622c2e30a3ca968fa,
  0x22878016f01006502b4e828109b0f002b82906180cab0060027f6e148303c1109218600c0032cb030005ba7e0c391b8e0b10f0442501138a59c29005727f6e3dcd66d3706330c065,
  0x9f9ecbe2808a18c4d843848dcb032bf9006f3fa8c04e9139917088b55a6d01c9acda6ecc1b03ca5020f03c00853dc2945359b4dd992e7dc6c6a367c870b6c3601343d020e0008c1e,
  0x9f830be0f14048380c005beb9238e20438003dd710b6e9fdbcbe6232200501109219b06e37a1d60653fae1fca34400404e9138d46d35855a83b69b40701ec35e9501e00b7a16dd5c,
  0x16965ee1e600cc7299050213c984d0341a009a92092c40f002de0c298966b369bb305c01850757abc168d894997b82810554f8700085b74fedf5c0607c4a2a119fd0d257783c015c,
  0xb72167f6f0617cc464400a0228677360dc6f43ac04ab8831fe6b369b855116d2894946ccb65ac1b288a0b48ec35e8f470f306802de0c12cd66d37660b05c0185400a61c740f586c2,
  0x35999a8d22689c016fb74fc04019acda6ecc973ee803c853d910ed758480e00ae5bd0a7bb74d66d37664b9f7401e4280e7f0201846dd379c54806005727e5f068a02423001ed6d5c,
  0x2d14ce26f36134aa291f8f5e232622f8942b1baed7a34679e4f0d61480184c3600e85200b7db90a7bae4fd6d359b4dd992e7dd007946a3bea10280108e147144374c6b80a41c0653,
  0xa3be84ea402cc85463858c2681699c1cbb061e8d452f3138016d3f5c42e673418002de85b71ee7e0c5b4d66d37664b9f7401e429440211b7514b48384c530615002dc429b4dd9851,
  0x5817dba8a3e56df952a8d4270b4098483201389bcd8a43e810046083c8dda42831444c1f14ca47a3e6107c00262c8980085b7d727eb6064d66d37664b9f7401e4294402118061146,
  0x9bb325cfba00f21500160ba42d02c9d0eac46b128600042d72df6e062d8df359b4dd992e7dd00787f85288022c318ac5abf618f642d026954ead55029e568315002de85b7570f73f,
  0x216dd5c9fdbd6c0c30a1e0d6db65ac1b0729144c6b80acd66d37664b9f7401e1fe14a200c005c2a903c0a6301e974b2f70f30066399f2667a089e394d01b56020000cb71be6b36,
  0x3dada7f6e9acda6ecc973ee803c851fd4402318a1b0110921c10b8440340085ae5b96d3fb7cd66d37664b9f7401e1fe14a2008360e6330a1e0d6d295b2d6080e87250f61691d7a08,
  0x4906c0085b7cfeb8b69acda6ecc973ee803c852880423138443f0730834a608019acccd4691342a00ae216deb69fdba6b369bb325cfba00f2147f51008c687042e1100800572de85,
  0xb8a2101b31b75688a0a800195cb72da7f6f3dcd66d3766154b2be15804bf2e7dd00790a1722c2417a351df51570d9ca04d38a2185161b948a6bd5d8d1fac70a598cf6559a64340a,
  0x4500df08b0c8010a7b9fdb846dd0c9c5daf84585400859acda6ecc973ee803c8501944f70a81cb20700032df5c429ee7f6e9acda6ecc973ee803c8547c64a20101c46555f0ac2a12,
  0x664b9f7401e4280ca2008082a2e8001c3c636a9acc2237685810030a802dc0c360644a19005701885b7ada7f6e9acda6ecc973ee803c850194401010545d0003878c6d53588cde71,
  0x5d060351d8f491081800032deb6429eeb9359b4dd982b16afcfe51618f6425526cb9f7401e429e2a2014005c63309288ec42797054d56c1a4d65f64870015c06216df3f5b4d66d37,
  0x618cc2d345841f14038a2079168c894a4180e002de0c9fdb90a7bae2da6b369bb30562d5fcb9f7401e1fe14a201006006330945863d9095438f6443ac221276ae0b8876c17c066b,
  0x9b4dd992e7dd007806852880423038ba001e0841c065335999a815004feb87b42dbc1e060c8542012a00a0785f3e3754401010702000b70327e1c7685510257c1b43800ae4fedcb6,
  0xa3be8c20d3181a14a20108c0207174003c104585c371670c56345a44146ce3d0c30066fd63852cc67b2acd321a052481a00ae4fd6c633085428165c054000c42dbeb8b6079841b35,
  0xbbb84c4a62018015c9f83cc20d088481008000202a08005727eb6b718cc20f9acda6ecc973ee803ca351df41545835c271068010b5c5b5b8193fb79ec1f359b4dd992e7dd007946,
  0x37501683c2f989b0080050ab96f9fdb90a7b381b8e54d12004047c540a0fa866c01c000c42db8f76f9f83e6b369b8180ecc970b820fba00f2150051004042304374de71452916805,
  0x664b9f7401e42a3f3b0a002df5c9f8308211141f2b6fc114da6ecc1714ca4510b05188c2253b0aa4d5f0ac6ebb5e8d15421102b42000b7d7018283e0c87ce406802dd3fae214f689,
  0x3412980c30a2f06639168140a00b7d710b3fb71ecfa6a9acda6ecc973ee7a2f9e014d0dd38226065990014016e429eeb96f3e814d8716c33e167c3c1f94c0b4e2681c05004d66d37,
  0x31b840c00b75716c06391b8e0053098dc205005ba7eb6ae5bc180603a24e06e39021141114420be7cadb862b167e1f882512900844a87c4da6e0429b305c2c06840b2568d1d9d83d,
  0x5b572de853d8300a72371c112070302114110b0a2105f3e56dc2fc3f00844a89acda6e0b023322113069005cc408131d602000326b369bb30582e23111820b005bab8b6381b8e461,
  0x800a588f6260100010034282800078f02000075001e00073ec1c000401a5c0e000180a0b05800100c170340008660200006038226e08000180f36040000d3503800040f03002dd3f,
  0x5a14210f0b8000a0d0a81c0c4b263100a000983004100a4002a00025beb87f098010b6e9fd72de7b05838040c0681c0c140801560762fd6cb8dd7e1bce28a00ad208a409810fb02,
  0x6c0c15068402614011343cf70a8003606b3874001cb780402000403058080004c04850a041441c00068160e0d86c00853dcfedd108121c360002570c21a0005eb85f0c8000a7b,
  0x202cf6156c17c067189a20a4189114cd666688580085ae006dd6f0e86a7e105b050380e010183604059ec2a1e6c17dc2a445d96ccb80b41006523599830d19414c060002570c61e,
  0xb000076e9fa1c14000c9ec108505c4c120001db8de080006ab96e058183604429ec26100a008380d04005b05f019c626520c059bc7753824149c018003606014fc3d6e0d042b885,
  0x33379648d07000193561af47a3790afcaa090003e7e110280012012980400050085820147b0040016b74fd101600048141a0f2d970160003e7e12090001e100b51a8e0f0000c1548,
  0x2e01090640a0200800087b04214161b5b02a7f6e0f0681a020980c0c070a83226520c1457088940241c67638d86830600f404005b02c2a0842828347b072ea22d1]

private def cert : List Nat := cert0

end Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro a hF hC
  exact Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1.refute 9 9 511 63 208 66 0x30000000000000005200000000000000000000000000000000000000000000000000000000014800000000000000000000000000000000000000000000000000000000052000000148000000520000000000000000000000000000000052000000000000000000000000000000195200000000000000000000000000659134920000000000006595300014d394000000000000000000000000000000000000000052000000148000000528b0e89000304af84040000004083b00140000006003200000000000000000000000000000000040000006003200041000086182000000000000000000009000000180000059000000181000000000000000000041000000180000149100001180000000068106970000000410000000004012200020000400060022020000441620000000000000000000fb7102028026930004000410004000000084002000000000020e220200024844000000000209050000000006400249200000040004280000007f40000802000007fe44000070001fc000522000a01fcbb94943efd6aa49b0824b1b56bff644408410c01ff00020206009577 _ _ Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1.cert (by decide +kernel) a hF hC
