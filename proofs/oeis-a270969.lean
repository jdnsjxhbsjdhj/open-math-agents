import OMAStatements.S_oeis_a270969

-- Direct proof of the weighted conjecture in A270969.
-- Statement by @azmiozgen. Proof by @YhuiYin, from PR #321913.

section
-- Reduction oeis-a270969.R2 of the weighted conjecture in OEIS A270969
-- Credit: @YhuiYin

namespace OMA.R_oeis_a270969_R2

/-!
A different reduction via two classes of ternary forms and simultaneous
projective transfers. For each ternary form x²+2y²+cz² the primes in H2
are chosen so the projective points left after all integral transfers
are incompatible across the indicated primes. H3 is one bounded check
per residue: choose a shift and supply witnesses only below its fourth
power in that residue. In particular H3 is finite, even for c = 13.
The last case only needs a genus representation, H4. Its mod-7 transfer,
mod-21 choice of shift and all small cases are proved here. See also
Ju et al., Prime-universal diagonal quadratic forms, proof of Theorem 2.2.
The four hypotheses are proved below.
-/

def H1 : Prop := ∀ c : ℕ, (c = 11 ∨ c = 12 ∨ c = 13) →
    ∀ m : ℕ, 0 < m → ¬ (if c = 13 then 13 else 2) ∣ m →
    (∃ x y z : ℤ, x^2 + 2*y^2 + (c:ℤ)*z^2 = (m:ℤ)) ∨
    (∃ u v t : ℤ, (if c = 11 then 2*u^2 + 3*v^2 - 2*v*t + 4*t^2 else if c = 12 then 2*u^2 + 3*v^2 + 4*t^2 else u^2 + 5*v^2 - 4*v*t + 6*t^2 : ℤ) = (m:ℤ))

def H2 : Prop := ∀ c : ℕ, (c = 11 ∨ c = 12 ∨ c = 13) →
    ∀ m : ℕ, 0 < m → ¬ (if c = 13 then 13 else 2) ∣ m →
    (∀ p ∈ (if c = 11 then [3,13,29] else if c = 12 then [19,23,43] else [17,19,37,67] : List ℕ),
      ∃ s : ℕ, 0 < s ∧ s < p ∧ p ∣ 2*c*(m % (if c = 11 then 6786 else if c = 12 then 37582 else 10409321 : ℕ)) + s^2) →
    ∀ u v t : ℤ, (if c = 11 then 2*u^2 + 3*v^2 - 2*v*t + 4*t^2 else if c = 12 then 2*u^2 + 3*v^2 + 4*t^2 else u^2 + 5*v^2 - 4*v*t + 6*t^2 : ℤ) = (m:ℤ) → (∃ x y z : ℤ, x^2 + 2*y^2 + (c:ℤ)*z^2 = (m:ℤ))

def H3 : Prop := ∀ c : ℕ, (c = 11 ∨ c = 12 ∨ c = 13) →
    let M := (if c = 11 then 6786 else if c = 12 then 37582 else 10409321 : ℕ)
    ∀ r : ℕ, r < M → ∃ w a : ℕ, w ≤ 982 ∧ a < M ∧ (w^4 + a) % M = r ∧
      ¬ (if c = 13 then 13 else 2) ∣ a ∧
      ((c = 11 ∧ 9 ∣ a) ∨
        (∀ p ∈ (if c = 11 then [3,13,29] else if c = 12 then [19,23,43] else [17,19,37,67] : List ℕ),
          ∃ s : ℕ, 0 < s ∧ s < p ∧ p ∣ 2*c*a + s^2)) ∧
      (∀ n : ℕ, n < w^4 → n % M = r →
        ∃ j x y z : ℕ, j^4 + x^2 + 2*y^2 + c*z^2 = n)

def H4 : Prop := ∀ m : ℕ, 0 < m → ¬ 3 ∣ m →
    (∃ x y z : ℤ, 2*x^2 + 3*y^2 + 5*z^2 = (m:ℤ)) ∨
    (∃ u v t : ℤ, u^2 + v^2 + 30*t^2 = (m:ℤ))



lemma unpack {w n : ℕ} {qs : List ℕ}
    (h : (qs.foldr (fun q v => (w <<< q) ||| v) (0 : ℕ)).testBit n = true) :
    ∃ q ∈ qs, ∃ p, p+q=n ∧ w.testBit p = true := by
  induction qs with
  | nil => simp at h
  | cons q qs ih =>
    simp only [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨hle, ht⟩ | ht
    · exact ⟨q, by simp, n-q, by omega, ht⟩
    · obtain ⟨r, hr, hpr⟩ := ih ht
      exact ⟨r, List.mem_cons_of_mem _ hr, hpr⟩

lemma bit_one {p : ℕ} (h : (1:ℕ).testBit p = true) : p = 0 := by
  cases p with
  | zero => rfl
  | succ p =>
    have lt : 1 < 2^(p+1) := Nat.one_lt_two_pow (by omega)
    rw [Nat.testBit_lt_two_pow lt] at h
    contradiction


/-- Every set bit in one layer gives both a shift and a predecessor bit. -/
lemma layer {v n k : ℕ} {f : ℕ → ℕ}
    (h : (((List.range k).map f).foldr
      (fun q u => (v <<< q) ||| u) (0 : ℕ)).testBit n = true) :
    ∃ i p : ℕ, p + f i = n ∧ v.testBit p = true := by
  obtain ⟨q, hq, p, eq, bit⟩ := unpack h
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hq
  exact ⟨i, p, eq, bit⟩

lemma certify (a b c M W Z Y X : ℕ)
    (cov :
      let u := ((List.range W).map (fun i => i^4)).foldr
        (fun q v => ((1:ℕ) <<< q) ||| v) (0 : ℕ)
      let r := ((List.range Z).map (fun i => c*i^2)).foldr
        (fun q v => (u <<< q) ||| v) (0 : ℕ)
      let s := ((List.range Y).map (fun i => b*i^2)).foldr
        (fun q v => (r <<< q) ||| v) (0 : ℕ)
      let t := ((List.range X).map (fun i => a*i^2)).foldr
        (fun q v => (s <<< q) ||| v) (0 : ℕ)
      t &&& (2^(M+1)-1) = 2^(M+1)-1)
    (n : ℕ) (hn : n ≤ M) :
    ∃ w x y z : ℕ, w^4 + a*x^2 + b*y^2 + c*z^2 = n := by
  dsimp only at cov
  have bit := congrArg (fun v : ℕ => v.testBit n) cov
  have lt : n < M+1 := by omega
  simp only [Nat.testBit_and, Nat.testBit_two_pow_sub_one, lt, decide_true,
    Bool.and_true] at bit
  obtain ⟨x, p, hx, bx⟩ := layer bit
  obtain ⟨y, q, hy, by'⟩ := layer bx
  obtain ⟨z, r, hz, bz⟩ := layer by'
  obtain ⟨w, j, hw, bw⟩ := layer bz
  have hj := bit_one bw
  exact ⟨w, x, y, z, by omega⟩

lemma small (n : ℕ) (hn : n ≤ 1295) :
    ∃ w x y z : ℕ, w^4 + 2*x^2 + 3*y^2 + 5*z^2 = n := by
  exact certify 2 3 5 1295 6 17 21 26 (by decide +kernel) n hn

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private lemma residues : ∀ a b c : Fin 7,
    (((a.val:ℤ)^2 + (b.val:ℤ)^2 + 30*(c.val:ℤ)^2) % 7 = 0 ∨ ((a.val:ℤ)^2 + (b.val:ℤ)^2 + 30*(c.val:ℤ)^2) % 7 = 3 ∨ ((a.val:ℤ)^2 + (b.val:ℤ)^2 + 30*(c.val:ℤ)^2) % 7 = 5 ∨ ((a.val:ℤ)^2 + (b.val:ℤ)^2 + 30*(c.val:ℤ)^2) % 7 = 6) →
      ((7:ℤ) ∣ 4*(a.val:ℤ)+(b.val:ℤ)+(c.val:ℤ) ∨ (7:ℤ) ∣ 4*(a.val:ℤ)+(b.val:ℤ)-(c.val:ℤ) ∨ (7:ℤ) ∣ 4*(a.val:ℤ)-(b.val:ℤ)+(c.val:ℤ) ∨ (7:ℤ) ∣ 4*(a.val:ℤ)-(b.val:ℤ)-(c.val:ℤ)) ∨ ((7:ℤ) ∣ 4*(b.val:ℤ)+(a.val:ℤ)+(c.val:ℤ) ∨ (7:ℤ) ∣ 4*(b.val:ℤ)+(a.val:ℤ)-(c.val:ℤ) ∨ (7:ℤ) ∣ 4*(b.val:ℤ)-(a.val:ℤ)+(c.val:ℤ) ∨ (7:ℤ) ∣ 4*(b.val:ℤ)-(a.val:ℤ)-(c.val:ℤ)) := by
  decide +kernel

private lemma chooseSigns (u v t : ℤ) (h : ((u^2 + v^2 + 30*t^2) % 7 = 0 ∨ (u^2 + v^2 + 30*t^2) % 7 = 3 ∨ (u^2 + v^2 + 30*t^2) % 7 = 5 ∨ (u^2 + v^2 + 30*t^2) % 7 = 6)) :
    ((7:ℤ) ∣ 4*u+(v:ℤ)+(t:ℤ) ∨ (7:ℤ) ∣ 4*u+(v:ℤ)-(t:ℤ) ∨ (7:ℤ) ∣ 4*u-(v:ℤ)+(t:ℤ) ∨ (7:ℤ) ∣ 4*u-(v:ℤ)-(t:ℤ)) ∨ ((7:ℤ) ∣ 4*v+(u:ℤ)+(t:ℤ) ∨ (7:ℤ) ∣ 4*v+(u:ℤ)-(t:ℤ) ∨ (7:ℤ) ∣ 4*v-(u:ℤ)+(t:ℤ) ∨ (7:ℤ) ∣ 4*v-(u:ℤ)-(t:ℤ)) := by
  let a : Fin 7 := ⟨(u%7).toNat, by omega⟩
  let b : Fin 7 := ⟨(v%7).toNat, by omega⟩
  let c : Fin 7 := ⟨(t%7).toNat, by omega⟩
  have ha : (a.val:ℤ) = u%7 := by dsimp [a]; omega
  have hb : (b.val:ℤ) = v%7 := by dsimp [b]; omega
  have hc : (c.val:ℤ) = t%7 := by dsimp [c]; omega
  have e := (((Int.mod_modEq u 7).pow 2).add ((Int.mod_modEq v 7).pow 2)).add
    (((Int.mod_modEq t 7).pow 2).mul_left 30)
  have C := residues a b c
  rw [ha, hb, hc] at C
  have d := C (by rw [e.eq]; exact h)
  clear C h ha hb hc e
  omega

private lemma convertOne (u v t : ℤ) (h : (7:ℤ) ∣ 4*u+v+t) :
    ∃ x y z : ℤ, 2*x^2 + 3*y^2 + 5*z^2 = u^2 + v^2 + 30*t^2 := by
  have h₁ : (7:ℤ) ∣ 4*u+v+15*t := by omega
  have h₂ : (7:ℤ) ∣ 2*u-3*v-10*t := by omega
  have h₃ : (7:ℤ) ∣ u+2*v-12*t := by omega
  obtain ⟨x, hx⟩ := h₁
  obtain ⟨y, hy⟩ := h₂
  obtain ⟨z, hz⟩ := h₃
  refine ⟨x,y,z,?_⟩
  have e : 49*(2*x^2 + 3*y^2 + 5*z^2) = 49*(u^2 + v^2 + 30*t^2) := by
    calc
      _ = 2*(7*x)^2 + 3*(7*y)^2 + 5*(7*z)^2 := by ring
      _ = _ := by rw [←hx, ←hy, ←hz]; ring
  omega

private lemma convertSigned (u v t : ℤ) (h : ((7:ℤ) ∣ 4*u+(v:ℤ)+(t:ℤ) ∨ (7:ℤ) ∣ 4*u+(v:ℤ)-(t:ℤ) ∨ (7:ℤ) ∣ 4*u-(v:ℤ)+(t:ℤ) ∨ (7:ℤ) ∣ 4*u-(v:ℤ)-(t:ℤ))) :
    ∃ x y z : ℤ, 2*x^2 + 3*y^2 + 5*z^2 = u^2 + v^2 + 30*t^2 := by
  rcases h with h|h|h|h
  · exact convertOne u v t h
  · simpa only [neg_sq] using convertOne u v (-t) (by omega)
  · simpa only [neg_sq] using convertOne u (-v) t (by omega)
  · simpa only [neg_sq] using convertOne u (-v) (-t) (by omega)

private lemma transfer (u v t : ℤ) (h : ((u^2 + v^2 + 30*t^2) % 7 = 0 ∨ (u^2 + v^2 + 30*t^2) % 7 = 3 ∨ (u^2 + v^2 + 30*t^2) % 7 = 5 ∨ (u^2 + v^2 + 30*t^2) % 7 = 6)) :
    ∃ x y z : ℤ, 2*x^2 + 3*y^2 + 5*z^2 = u^2 + v^2 + 30*t^2 := by
  rcases chooseSigns u v t h with h|h
  · exact convertSigned u v t h
  · rw [add_comm (u^2) (v^2)]
    exact convertSigned v u t h

private lemma shifted (n : ℕ) (hn : 1296 ≤ n) :
    ∃ w m : ℕ, w^4 + m = n ∧ 0 < m ∧ ¬ 3 ∣ m ∧ ((m:ℤ) % 7 = 0 ∨ (m:ℤ) % 7 = 3 ∨ (m:ℤ) % 7 = 5 ∨ (m:ℤ) % 7 = 6) := by
  have H : ∀ r : Fin 21, ∃ j : Fin 7,
      let m : ℕ := r.val + 1323 - j.val^4
      j.val^4 ≤ 1296 ∧ ¬ 3 ∣ m ∧ ((m:ℤ) % 7 = 0 ∨ (m:ℤ) % 7 = 3 ∨ (m:ℤ) % 7 = 5 ∨ (m:ℤ) % 7 = 6) := by
    decide +kernel
  obtain ⟨j,hj⟩ := H ⟨n%21, by omega⟩
  dsimp only at hj
  refine ⟨j.val, n-j.val^4, ?_⟩
  omega

/-- The only hypothesis is representation by one of the two ternary classes
    in the genus of the diagonal form (2,3,5), for inputs prime to 3. -/
theorem from_genus
    (genus : ∀ m : ℕ, 0 < m → ¬ 3 ∣ m →
      (∃ x y z : ℤ, 2*x^2 + 3*y^2 + 5*z^2 = (m:ℤ)) ∨
      (∃ u v t : ℤ, u^2 + v^2 + 30*t^2 = (m:ℤ)))
    (n : ℕ) : ∃ w x y z : ℕ, w^4 + 2*x^2 + 3*y^2 + 5*z^2 = n := by
  by_cases hn : n ≤ 1295
  · exact small n hn
  obtain ⟨w,m,he,hm,h3,h7⟩ := shifted n (by omega)
  have rep : ∃ x y z : ℤ, 2*x^2 + 3*y^2 + 5*z^2 = (m:ℤ) := by
    rcases genus m hm h3 with h | ⟨u,v,t,h⟩
    · exact h
    · rw [←h] at h7 ⊢
      exact transfer u v t h7
  obtain ⟨x,y,z,e⟩ := rep
  have en : 2*x.natAbs^2 + 3*y.natAbs^2 + 5*z.natAbs^2 = m := by
    have hcast : ((2*x.natAbs^2 + 3*y.natAbs^2 + 5*z.natAbs^2 : ℕ):ℤ) = (m:ℤ) := by
      push_cast
      simpa only [Int.natCast_natAbs, sq_abs] using e
    exact_mod_cast hcast
  exact ⟨w,x.natAbs,y.natAbs,z.natAbs,by omega⟩


lemma nine11 (h : H1) (m : ℕ) (hm : 0 < m) (ho : ¬ 2 ∣ m) (h9 : 9 ∣ m) :
    ∃ x y z : ℤ, x^2 + 2*y^2 + (11:ℤ)*z^2 = (m:ℤ) := by
  obtain ⟨k, rfl⟩ := h9
  have hk : 0 < k := by omega
  have hk' : ¬ 2 ∣ k := by omega
  have rep := h 11 (Or.inl rfl) k hk (by simpa using hk')
  norm_num at rep
  push_cast
  rcases rep with ⟨x,y,z,e⟩ | ⟨u,v,t,e⟩
  · refine ⟨3*x,3*y,3*z,?_⟩
    rw [← e]
    ring
  · refine ⟨4*v-5*t,3*u,v+t,?_⟩
    rw [← e]
    ring

lemma firstThree (h₁ : H1) (h₂ : H2) (h₃ : H3) (c : ℕ)
    (hc : c = 11 ∨ c = 12 ∨ c = 13) (n : ℕ) :
    ∃ w x y z : ℕ, w^4 + x^2 + 2*y^2 + c*z^2 = n := by
  let M := (if c = 11 then 6786 else if c = 12 then 37582 else 10409321 : ℕ)
  have hM : 0 < M := by unfold M; split_ifs <;> decide
  obtain ⟨w,a,_,ha,he,hl,hs,hsmall⟩ := h₃ c hc (n % M) (Nat.mod_lt n hM)
  by_cases hn : n < w^4
  · exact hsmall n hn rfl
  let m := n - w^4
  have hsum : w^4 + m = n := by unfold m; omega
  have ha' : m % M = a := by
    have h : w^4 + m ≡ w^4 + a [MOD M] := by rw [hsum]; exact he.symm
    have e : m % M = a % M := Nat.ModEq.add_left_cancel' (w^4) h
    exact e.trans (Nat.mod_eq_of_lt ha)
  have loc : ¬ (if c = 13 then 13 else 2) ∣ m := by
    rcases hc with rfl|rfl|rfl <;> norm_num [M] at ha' hl ⊢ <;> omega
  have hm : 0 < m := by
    by_contra! h
    exact loc (by rw [Nat.eq_zero_of_le_zero h]; exact dvd_zero _)
  have rep : ∃ x y z : ℤ, x^2 + 2*y^2 + (c:ℤ)*z^2 = (m:ℤ) := by
    rcases hs with ⟨rfl,h9⟩|hs
    · norm_num [M] at ha' loc ⊢
      exact nine11 h₁ m hm (by omega) (by omega)
    rcases h₁ c hc m hm loc with h | ⟨u,v,t,h⟩
    · exact h
    apply h₂ c hc m hm loc _ u v t h
    rw [← ha'] at hs
    exact hs
  obtain ⟨x,y,z,e⟩ := rep
  have natRep : x.natAbs^2 + 2*y.natAbs^2 + c*z.natAbs^2 = m := by
    have hcast : ((x.natAbs^2 + 2*y.natAbs^2 + c*z.natAbs^2 : ℕ):ℤ) = (m:ℤ) := by
      push_cast
      simpa only [Int.natCast_natAbs, sq_abs] using e
    exact_mod_cast hcast
  exact ⟨w,x.natAbs,y.natAbs,z.natAbs,by omega⟩

theorem main : H1 → H2 → H3 → H4 → (∀ a b c : ℕ, (a, b, c) ∈ ({(1, 2, 11), (1, 2, 12), (1, 2, 13), (2, 3, 5)} : Finset (ℕ × ℕ × ℕ)) →
      ∀ n : ℕ, ∃ w x y z : ℕ, w ^ 4 + a * x ^ 2 + b * y ^ 2 + c * z ^ 2 = n) := by
  intro h₁ h₂ h₃ h₄ a b c h n
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · simpa only [one_mul] using firstThree h₁ h₂ h₃ 11 (by decide) n
  · simpa only [one_mul] using firstThree h₁ h₂ h₃ 12 (by decide) n
  · simpa only [one_mul] using firstThree h₁ h₂ h₃ 13 (by decide) n
  · exact from_genus h₄ n

end OMA.R_oeis_a270969_R2
end

section
-- Step oeis-a270969.R2.H1 of the weighted conjecture in OEIS A270969
-- Credit: @YhuiYin

namespace A270969

structure Gram where
  a : ℤ
  b : ℤ
  c : ℤ
  u : ℤ
  v : ℤ
  w : ℤ

namespace Gram
abbrev Pt := ℤ × ℤ × ℤ
def ev (g : Gram) (X : Pt) : ℤ :=
  g.a*X.1^2 + g.b*X.2.1^2 + g.c*X.2.2^2 +
    2*g.u*X.1*X.2.1 + 2*g.v*X.1*X.2.2 + 2*g.w*X.2.1*X.2.2
def det (g : Gram) := g.a*g.b*g.c + 2*g.u*g.v*g.w - g.a*g.w^2 - g.b*g.v^2 - g.c*g.u^2
def cost (g : Gram) := 3*g.a + 2*g.b + g.c
def pos (g : Gram) := ∀ X : Pt, g.ev X ≤ 0 → X = 0

structure Has (m n r D : ℤ) (g : Gram) : Prop where
  pos : g.pos
  det : g.det = D
  pair : ∃ X Y : Pt, g.ev X = m ∧ g.ev Y = n ∧ g.ev (X+Y) = m+n+2*r

variable {m n r D : ℤ} {g : Gram}

theorem pos_of_minors (ha : 0 < g.a) (hb : 0 < g.a*g.b-g.u^2) (hd : 0 < g.det) :
    g.pos := by
  rintro ⟨x,y,z⟩ h
  let B := g.a*g.b-g.u^2
  have hB : 0 < B := hb
  have e : g.a*B * g.ev (x,y,z) =
      B * (g.a*x+g.u*y+g.v*z)^2 +
      (B*y+(g.a*g.w-g.u*g.v)*z)^2 + g.a*g.det*z^2 := by
    simp only [ev,B,det]
    ring
  have hle := mul_nonpos_of_nonneg_of_nonpos (mul_pos ha hB).le h
  rw [e] at hle
  have h₁ := mul_nonneg hB.le (sq_nonneg (g.a*x+g.u*y+g.v*z))
  have h₂ := sq_nonneg (B*y+(g.a*g.w-g.u*g.v)*z)
  have hz : z = 0 := by
    by_contra hne
    have ht := mul_pos (mul_pos ha hd) (sq_pos_of_ne_zero hne)
    linarith only [h₁,h₂,ht,hle]
  subst z
  simp only [mul_zero,add_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true] at hle
  have hy : y = 0 := by
    by_contra hne
    have ht := sq_pos_of_ne_zero (mul_ne_zero hB.ne' hne)
    linarith only [mul_nonneg hB.le (sq_nonneg (g.a*x+g.u*y)),ht,hle]
  subst y
  have hx : x = 0 := by
    by_contra hne
    have ht := mul_pos ha (sq_pos_of_ne_zero hne)
    simp [ev] at h
    linarith only [ht,h]
  subst x
  rfl

theorem initial {a b c u v w : ℤ} (ha : 0<a) (hb : 0<a*b-u^2)
    (hd : a*b*c+2*u*v*w-a*w^2-b*v^2-c*u^2 = D) (hD : 0<D) :
    Has a b u D ⟨a,b,c,u,v,w⟩ := by
  refine ⟨pos_of_minors ha hb (by dsimp [Gram.det]; omega), hd, (1,0,0), (0,1,0), ?_⟩
  simp [ev]

theorem Has.positive (h : Has m n r D g) : 0<g.a ∧ 0<g.b ∧ 0<g.c := by
  have h₁ := mt (h.pos (1,0,0)) (by decide)
  have h₂ := mt (h.pos (0,1,0)) (by decide)
  have h₃ := mt (h.pos (0,0,1)) (by decide)
  simp [ev] at h₁ h₂ h₃
  exact ⟨h₁,h₂,h₃⟩

theorem Has.move (h : Has m n r D g) (g' : Gram) (f i : Pt → Pt)
    (hf : ∀ x, g'.ev x = g.ev (f x))
    (hd : g'.det = g.det)
    (h₁ : ∀ x, f x = 0 → x = 0)
    (h₂ : ∀ x, f (i x) = x)
    (h₃ : ∀ x y, f (i x + i y) = x+y) : Has m n r D g' := by
  refine ⟨fun x hx => h₁ x (h.pos _ (by rwa [← hf])),hd.trans h.det,?_⟩
  obtain ⟨x,y,hx,hy,hxy⟩ := h.pair
  refine ⟨i x,i y,?_⟩
  rw [hf,hf,hf,h₂,h₂,h₃,hx,hy,hxy]; simp

theorem Has.swap₁₂ (h : Has m n r D g) :
    Has m n r D ⟨g.b,g.a,g.c,g.u,g.w,g.v⟩ := by
  apply h.move _ (fun x => (x.2.1,x.1,x.2.2)) (fun x => (x.2.1,x.1,x.2.2))
  · intro x; dsimp [ev]; ring
  · dsimp [Gram.det]; ring
  · rintro ⟨x,y,z⟩ h'; simp at h' ⊢; exact ⟨h'.2.1,h'.1,h'.2.2⟩
  · intro x; rfl
  · intro x y; rfl

theorem Has.swap₂₃ (h : Has m n r D g) :
    Has m n r D ⟨g.a,g.c,g.b,g.v,g.u,g.w⟩ := by
  apply h.move _ (fun x => (x.1,x.2.2,x.2.1)) (fun x => (x.1,x.2.2,x.2.1))
  · intro x; dsimp [ev]; ring
  · dsimp [Gram.det]; ring
  · rintro ⟨x,y,z⟩ h'; simp at h' ⊢; exact ⟨h'.1,h'.2.2,h'.2.1⟩
  · intro x; rfl
  · intro x y; rfl

def add₂ (g : Gram) (k : ℤ) : Gram :=
  ⟨g.a,g.b+2*k*g.u+k^2*g.a,g.c,g.u+k*g.a,g.v,g.w+k*g.v⟩

def add₃ (g : Gram) (k l : ℤ) : Gram :=
  ⟨g.a,g.b,g.c+2*k*g.v+2*l*g.w+k^2*g.a+l^2*g.b+2*k*l*g.u,
    g.u,g.v+k*g.a+l*g.u,g.w+k*g.u+l*g.b⟩

theorem Has.shift₂ (h : Has m n r D g) (k : ℤ) :
    Has m n r D (g.add₂ k) := by
  apply h.move _ (fun x => (x.1+k*x.2.1,x.2.1,x.2.2)) (fun x => (x.1-k*x.2.1,x.2.1,x.2.2))
  · intro x; dsimp [ev,add₂]; ring
  · dsimp [Gram.det,add₂]; ring
  · rintro ⟨x,y,z⟩ h'; simp at h' ⊢
    obtain ⟨h₁,rfl,rfl⟩ := h'; simp_all
  · rintro ⟨x,y,z⟩; simp
  · rintro ⟨x,y,z⟩ ⟨a,b,c⟩; simp; ring

theorem Has.shift₃ (h : Has m n r D g) (k l : ℤ) :
    Has m n r D (g.add₃ k l) := by
  apply h.move _ (fun x => (x.1+k*x.2.2,x.2.1+l*x.2.2,x.2.2))
    (fun x => (x.1-k*x.2.2,x.2.1-l*x.2.2,x.2.2))
  · intro x; dsimp [ev,add₃]; ring
  · dsimp [Gram.det,add₃]; ring
  · rintro ⟨x,y,z⟩ h'; simp at h' ⊢
    obtain ⟨h₁,h₂,rfl⟩ := h'; simp_all
  · rintro ⟨x,y,z⟩; simp
  · rintro ⟨x,y,z⟩ ⟨a,b,c⟩; simp; constructor <;> ring


theorem nearest (x M : ℤ) (hp : 0 < M) :
    ∃ k : ℤ, -M ≤ 2*(x+k*M) ∧ 2*(x+k*M) ≤ M := by
  have h₁ := Int.emod_lt_of_pos x hp
  have h₂ := Int.emod_nonneg x hp.ne'
  have h₃ := Int.emod_add_ediv_mul x M
  by_cases h : 2*(x%M) ≤ M
  · refine ⟨-(x/M),?_⟩
    rw [neg_mul]
    omega
  · refine ⟨-(x/M)-1,?_⟩
    rw [sub_mul,neg_mul,one_mul]
    omega

theorem sqBound {x A : ℤ} (h : -A ≤ 2*x ∧ 2*x ≤ A) :
    4*x^2 ≤ A^2 := by
  linarith only [mul_nonneg (show 0 ≤ A+2*x by omega) (show 0 ≤ A-2*x by omega)]

theorem minimize (h : Has m n r D g) :
    ∃ q : Gram, Has m n r D q ∧ ∀ t : Gram, Has m n r D t → q.cost ≤ t.cost := by
  classical
  let P (k : ℕ) := ∃ t : Gram, Has m n r D t ∧ t.cost.toNat = k
  have ex : ∃ k : ℕ, P k := ⟨_,g,h,rfl⟩
  obtain ⟨q,hq,e⟩ := Nat.find_spec ex
  refine ⟨q,hq,?_⟩
  intro t ht
  have hle := Nat.find_min' ex (m:=t.cost.toNat) ⟨t,ht,rfl⟩
  rw [← e] at hle
  obtain ⟨ha,hb,hc⟩ := ht.positive
  unfold cost at hle ⊢
  omega

structure Reduced (q : Gram) (D : ℤ) : Prop where
  a : 0 < q.a
  ab : q.a ≤ q.b
  bc : q.b ≤ q.c
  u : -q.a ≤ 2*q.u ∧ 2*q.u ≤ q.a
  v : -q.a ≤ 2*q.v ∧ 2*q.v ≤ q.a
  w : -q.b ≤ 2*q.w ∧ 2*q.w ≤ q.b
  bound : 3*q.a*q.b*q.c ≤ 8*D

theorem reduce (h : Has m n r D g) :
    ∃ q : Gram, Has m n r D q ∧ Reduced q D := by
  obtain ⟨q,hq,low⟩ := minimize h
  obtain ⟨ha,hb,hc⟩ := hq.positive
  have hab : q.a ≤ q.b := by
    have H := low _ hq.swap₁₂
    dsimp [cost] at H
    omega
  have hbc : q.b ≤ q.c := by
    have H := low _ hq.swap₂₃
    dsimp [cost] at H
    omega
  have hu : -q.a ≤ 2*q.u ∧ 2*q.u ≤ q.a := by
    have X := low _ (hq.shift₂ 1)
    have Y := low _ (hq.shift₂ (-1))
    norm_num [cost,add₂] at X Y
    omega
  have hv : -q.a ≤ 2*q.v ∧ 2*q.v ≤ q.a := by
    have X := low _ (hq.shift₃ 1 0)
    have Y := low _ (hq.shift₃ (-1) 0)
    norm_num [cost,add₃] at X Y
    omega
  have hw : -q.b ≤ 2*q.w ∧ 2*q.w ≤ q.b := by
    have X := low _ (hq.shift₃ 0 1)
    have Y := low _ (hq.shift₃ 0 (-1))
    norm_num [cost,add₃] at X Y
    omega
  refine ⟨q,hq,ha,hab,hbc,hu,hv,hw,?_⟩
  let B := q.a*q.b-q.u^2
  have ha₂ : q.a^2 ≤ q.a*q.b := by rw [sq]; exact mul_le_mul_of_nonneg_left hab ha.le
  have hB₃ : 3*q.a*q.b ≤ 4*B := by dsimp [B]; linarith only [sqBound hu,ha₂]
  have hB : 0<B := by linarith only [hB₃, mul_pos ha hb]
  obtain ⟨l,hl⟩ := nearest (q.a*q.w-q.u*q.v) B hB
  obtain ⟨k,hk⟩ := nearest (q.v+l*q.u) q.a ha
  let t := q.add₃ k l
  have htc : q.c ≤ t.c := by
    have X := low _ (hq.shift₃ k l)
    dsimp [t,cost,add₃] at X ⊢
    omega
  have hV : 4*t.v^2 ≤ q.a^2 := by
    rw [show t.v = q.v+l*q.u+k*q.a by dsimp [t,add₃]; ring]
    exact sqBound hk
  have hW : 4*(q.a*t.w-q.u*t.v)^2 ≤ B^2 := by
    rw [show q.a*t.w-q.u*t.v = q.a*q.w-q.u*q.v+l*B by dsimp [t,add₃,B]; ring]
    exact sqBound hl
  have eq : q.a*D = B*(q.a*t.c-t.v^2)-(q.a*t.w-q.u*t.v)^2 := by
    rw [← (hq.shift₃ k l).det]
    dsimp [Gram.det,B,t,add₃]
    ring
  have hAC : q.a*q.b ≤ q.a*q.c := mul_le_mul_of_nonneg_left hbc ha.le
  have hBA : B ≤ q.a*q.c := by unfold B; linarith only [hAC,sq_nonneg q.u]
  have h2 : B*q.c ≤ 2*D := by
    apply le_of_mul_le_mul_left _ ha
    linarith only [eq, hW, mul_le_mul_of_nonneg_left hV hB.le,
      mul_le_mul_of_nonneg_left (ha₂.trans hAC) hB.le,
      mul_le_mul_of_nonneg_left hBA hB.le,
      mul_le_mul_of_nonneg_left htc (mul_pos ha hB).le]
  linarith only [h2,mul_le_mul_of_nonneg_right hB₃ hc.le]



theorem pair_minor (h : Has m n r D g) :
    ∃ x y z X Y Z : ℤ, g.ev (x,y,z) = m ∧ g.ev (X,Y,Z) = n ∧
      g.a*x*X+g.b*y*Y+g.c*z*Z+g.u*(x*Y+y*X)+g.v*(x*Z+z*X)+g.w*(y*Z+z*Y) = r := by
  obtain ⟨⟨x,y,z⟩,⟨X,Y,Z⟩,hm,hn,hr⟩ := h.pair
  refine ⟨x,y,z,X,Y,Z,hm,hn,?_⟩
  simp only [ev,Prod.fst_add,Prod.snd_add] at hm hn hr
  linarith only [hr,hm,hn]

theorem reduced3 (hq : Has m n r 3 g) (hr : Reduced g 3) :
    g = ⟨1,1,3,0,0,0⟩ ∨ g = ⟨1,2,2,0,0,1⟩ ∨ g = ⟨1,2,2,0,0,-1⟩ := by
  have hdet := hq.det
  rcases g with ⟨a,b,c,u,v,w⟩
  rcases hr with ⟨ha,hab,hbc,hu,hv,hw,h⟩
  simp only [det] at *
  have hb : b ≤ 2 := by
    by_contra! hn
    have h₁ := mul_le_mul_of_nonneg_right (show (3:ℤ)*1 ≤ 3*a by omega)
      (show 0 ≤ b by omega)
    have h₂ := mul_le_mul_of_nonneg_right (show 9 ≤ 3*a*b by omega) (show 0 ≤ c by omega)
    omega
  have ea : a = 1 := by
    by_contra hn
    have ea : a = 2 := by omega
    have eb : b = 2 := by omega
    subst a b
    have ec : c = 2 := by omega
    subst c
    have : 2*(4+u*v*w-w^2-v^2-u^2)=3 := by linarith only [hdet]
    omega
  subst a
  have eu : u = 0 := by omega
  have ev : v = 0 := by omega
  subst u v
  rcases (show b=1 ∨ b=2 by omega) with rfl | rfl
  · have ew : w = 0 := by omega
    subst w
    have ec : c = 3 := by norm_num at hdet; omega
    subst c
    exact .inl rfl
  · rcases (show w=1 ∨ w=0 ∨ w= -1 by omega) with rfl | rfl | rfl
    · have ec : c = 2 := by norm_num at hdet; omega
      subst c
      exact .inr (.inl rfl)
    · norm_num at hdet
      omega
    · have ec : c = 2 := by norm_num at hdet; omega
      subst c
      exact .inr (.inr rfl)

theorem nonsq3 (t : ℤ) : t^2%3 ≠ 2 := by
  rw [pow_two,Int.mul_emod]
  rcases (show t%3=0 ∨ t%3=1 ∨ t%3=2 by omega) with h|h|h <;> rw [h] <;> decide

theorem exclude3 {s : ℤ} (hs : s=1 ∨ s= -1)
    (h : Has m n r 3 ⟨1,2,2,0,0,s⟩) (hm : (m*n-r^2)%3 = 1) : False := by
  obtain ⟨x,y,z,X,Y,Z,hx,hy,he⟩ := pair_minor h
  let S := (x*Y-y*X)-s*(x*Z-z*X)
  let T := (x*Y-y*X)^2+(x*Z-z*X)^2+(y*Z-z*Y)^2
  have e : m*n-r^2+S^2 = 3*T := by
    rw [← hx,← hy,← he]
    rcases hs with rfl | rfl <;> dsimp [ev,S,T] <;> ring
  have ht := nonsq3 S
  omega

end Gram

theorem det3_cover (a b c u v w : ℤ) (ha : 0 < a) (hB : 0 < a*b-u^2)
    (hd : a*b*c + 2*u*v*w - a*w^2 - b*v^2 - c*u^2 = 3)
    (hmod : (a*b-u^2)%3 = 1) : ∃ x y z : ℤ, x^2 + y^2 + 3*z^2 = a := by
  obtain ⟨g,hg,hr⟩ := Gram.reduce (Gram.initial ha hB hd (by decide))
  rcases Gram.reduced3 hg hr with rfl | rfl | rfl
  · obtain ⟨⟨x,y,z⟩,_,hx,_⟩ := hg.pair
    exact ⟨x,y,z,by simpa [Gram.ev] using hx⟩
  · exact (Gram.exclude3 (.inl rfl) hg hmod).elim
  · exact (Gram.exclude3 (.inr rfl) hg hmod).elim

end A270969

namespace A270969
namespace Gram
variable {m n r D : ℤ} {g : Gram}

theorem major (h : Has m n r D g) :
    ∃ T U : ℤ, (g.a*g.b-g.u^2)*(m*n-r^2) = T^2 + D*U := by
  obtain ⟨x,y,z,X,Y,Z,hx,hy,he⟩ := pair_minor h
  let A := y*Z-z*Y
  let B := z*X-x*Z
  let C := x*Y-y*X
  refine ⟨(g.u*g.w-g.b*g.v)*A + (g.u*g.v-g.a*g.w)*B +
      (g.a*g.b-g.u^2)*C, g.b*A^2-2*g.u*A*B+g.a*B^2,?_⟩
  rw [← hx,← hy,← he,← h.det]
  dsimp [ev,det,A,B,C]
  ring

theorem det1_cover (h : Has m n r 1 g) :
    ∃ x y z : ℤ, x^2 + y^2 + z^2 = m := by
  obtain ⟨⟨a,b,c,u,v,w⟩,hq,hr⟩ := reduce h
  obtain ⟨⟨x,y,z⟩,_,hx,_⟩ := hq.pair
  rcases hr with ⟨ha,hab,hbc,hu,hv,hw,hb⟩
  simp only [ev] at hx ha hab hbc hu hv hw hb
  have hb₁ : b = 1 := by
    by_contra hn
    have e₁ := mul_le_mul_of_nonneg_right (show (3:ℤ) ≤ 3*a by omega)
      (show 0 ≤ b by omega)
    have e₂ := mul_le_mul_of_nonneg_right (show 6 ≤ 3*a*b by omega)
      (show 0 ≤ c by omega)
    omega
  have ha₁ : a = 1 := by omega
  subst a b
  have eu : u = 0 := by omega
  have ev : v = 0 := by omega
  have ew : w = 0 := by omega
  have hd := hq.det
  subst u v w
  norm_num [Gram.det] at hd
  subst c
  exact ⟨x,y,z,by simpa using hx⟩

abbrev Eleven (g : Gram) :=
  (g.a=1 ∧ g.b=2 ∧ g.c=11 ∧ g.u=0 ∧ g.v=0 ∧ g.w=0) ∨
  (g.a=2 ∧ g.b=3 ∧ g.c=4 ∧ g.u=0 ∧ g.v=0 ∧ (g.w=1 ∨ g.w= -1))

abbrev Thirteen (g : Gram) :=
  (g.a=1 ∧ g.b=2 ∧ g.c=13 ∧ g.u=0 ∧ g.v=0 ∧ g.w=0) ∨
  (g.a=1 ∧ g.b=5 ∧ g.c=6 ∧ g.u=0 ∧ g.v=0 ∧ (g.w=2 ∨ g.w= -2)) ∨
  (g.a=2 ∧ g.b=4 ∧ g.c=4 ∧ g.u=0 ∧ g.v^2=1 ∧ g.w^2=1) ∨
  (g.a=2 ∧ g.b=4 ∧ g.c=4 ∧ g.u^2=1 ∧ g.v=0 ∧ g.w^2=1) ∨
  (g.a=2 ∧ g.b=4 ∧ g.c=6 ∧ g.u^2=1 ∧ g.v^2=1 ∧ g.w= -2*g.u*g.v)

abbrev Sieve (D p R : ℤ) (Accept : Gram → Prop) :=
  ∀ i : Fin 5, let a := (i.val : ℤ);
    0 < a → ∀ j : Fin 9, let b := (j.val : ℤ);
    a ≤ b → 3*a*b*b ≤ 8*D →
    ∀ s : Fin 5, let u := (s.val : ℤ)-2;
    -a ≤ 2*u → 2*u ≤ a →
    (∃ t : Fin 13, (t.val:ℤ)^2 % p = ((a*b-u^2)*R) % p) →
    ∀ e : Fin 5, let v := (e.val : ℤ)-2;
    -a ≤ 2*v → 2*v ≤ a →
    ∀ f : Fin 9, let w := (f.val : ℤ)-4;
    -b ≤ 2*w → 2*w ≤ b →
    let c := (D+a*w^2+b*v^2-2*u*v*w)/(a*b-u^2);
    b ≤ c → 3*a*b*c ≤ 8*D →
    a*b*c+2*u*v*w-a*w^2-b*v^2-c*u^2=D →
    Accept ⟨a,b,c,u,v,w⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem sieve11 : Sieve 22 11 10 Eleven := by
  simp only [Sieve, Eleven]
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
set_option synthInstance.maxSize 4096 in
theorem sieve13 : Sieve 26 13 2 Thirteen := by
  simp only [Sieve, Thirteen]
  decide +kernel

end Gram
end A270969

namespace A270969
namespace Gram
variable {m n r D : ℤ} {g : Gram}

theorem classify {Accept : Gram → Prop} {p R : ℤ}
    (hd : D=2*p) (hi : 0<p) (hj : p≤13)
    (sieve : Sieve D p R Accept) (h : Has m n r D g) (red : Reduced g D)
    (hm : (m*n-r^2)%p=R) : Accept g := by
  obtain ⟨T,U,hT⟩ := major h
  have hdet := h.det
  rcases g with ⟨a,b,c,u,v,w⟩
  rcases red with ⟨ha,hab,hbc,hu,hv,hw,hbound⟩
  simp only [det] at ha hab hbc hu hv hw hbound hT hdet
  have hb : 0<b := by omega
  have h₀ : 3*a*b*b ≤ 8*D :=
    le_trans (mul_le_mul_of_nonneg_left hbc (by positivity : 0 ≤ 3*a*b)) hbound
  have hb9 : b < 9 := by
    by_contra! hn
    have h₁ := mul_le_mul_of_nonneg_right (show (3:ℤ) ≤ 3*a by omega) hb.le
    have h₂ := mul_le_mul_of_nonneg_right (show (27:ℤ) ≤ 3*a*b by omega) hb.le
    omega
  have ha5 : a < 5 := by
    by_contra! hn
    have h₁ := mul_le_mul_of_nonneg_right (show (15:ℤ) ≤ 3*a by omega) hb.le
    have h₂ := mul_le_mul_of_nonneg_right (show (75:ℤ) ≤ 3*a*b by omega) hb.le
    omega
  have hB : 0<a*b-u^2 := by
    have hA : a^2 ≤ a*b := by rw [sq]; exact mul_le_mul_of_nonneg_left hab ha.le
    linarith only [sqBound hu,hA,mul_pos ha hb]
  have hc : (D+a*w^2+b*v^2-2*u*v*w)/(a*b-u^2) = c := by
    rw [show D+a*w^2+b*v^2-2*u*v*w = c*(a*b-u^2) by linarith only [hdet]]
    exact Int.mul_ediv_cancel _ hB.ne'
  have hsq : ∃ t : Fin 13,(t.val:ℤ)^2 % p = ((a*b-u^2)*R) % p := by
    have h₁ := Int.emod_nonneg T hi.ne'
    have h₂ := Int.emod_lt_of_pos T hi
    let t : Fin 13 := ⟨(T%p).toNat, by omega⟩
    refine ⟨t,?_⟩
    have et : (t.val:ℤ)=T%p := by unfold t; simp;omega
    rw [et,←hm]
    have em : T^2 ≡ (a*b-u^2)*(m*n-r^2) [ZMOD p] := by
      rw [hT,Int.modEq_iff_dvd]
      refine ⟨2*U,?_⟩
      rw [hd]
      ring
    exact (((Int.mod_modEq T p).pow 2).trans (em.trans
      ((Int.mod_modEq (m*n-r^2) p).symm.mul_left (a*b-u^2)))).eq
  let i : Fin 5 := ⟨a.toNat,by omega⟩
  let j : Fin 9 := ⟨b.toNat,by omega⟩
  let s : Fin 5 := ⟨(u+2).toNat,by omega⟩
  let t : Fin 5 := ⟨(v+2).toNat,by omega⟩
  let f : Fin 9 := ⟨(w+4).toNat,by omega⟩
  have ei : (i.val:ℤ) = a := by unfold i; simp;omega
  have ej : (j.val:ℤ) = b := by unfold j; simp;omega
  have es : (s.val:ℤ)-2 = u := by unfold s; simp;omega
  have et : (t.val:ℤ)-2 = v := by unfold t; simp;omega
  have ef : (f.val:ℤ)-4 = w := by unfold f; simp;omega
  have A := sieve i
  dsimp only at A
  rw [ei] at A
  have B := A ha j
  rw [ej] at B
  have C := B hab h₀ s
  rw [es] at C
  have E := C hu.1 hu.2 hsq t
  rw [et] at E
  have F := E hv.1 hv.2 f
  rw [ef,hc] at F
  exact F hw.1 hw.2 hbc hbound hdet
end Gram
end A270969

namespace A270969

def Either11 (m : ℤ) :=
    (∃ x y z : ℤ, x^2+2*y^2+11*z^2 = m) ∨
    (∃ u v t : ℤ, 2*u^2+3*v^2-2*v*t+4*t^2 = m)

def Either13 (m : ℤ) :=
    (∃ x y z : ℤ, x^2+2*y^2+13*z^2 = m) ∨
    (∃ u v t : ℤ, u^2+5*v^2-4*v*t+6*t^2 = m)

def Even26 (x y z : ℤ) := 2*x^2+4*y^2+4*z^2+2*x*y+2*y*z

theorem even26_cover (x y z : ℤ) : Either13 (Even26 x y z) := by
  by_cases h : 2 ∣ y
  · obtain ⟨k,rfl⟩ := h
    exact Or.inl ⟨k+2*z,x+k,k,by unfold Even26; ring⟩
  by_cases h' : 2 ∣ x+y+z
  · obtain ⟨k,hk⟩ := h'
    have he : x = 2*k-y-z := by omega
    exact Or.inr ⟨-k+2*y+z,-k+z,-k,by rw [he]; unfold Even26; ring⟩
  · obtain ⟨k,hk⟩ : 2 ∣ x+z := by omega
    have he : x = 2*k-z := by omega
    exact Or.inr ⟨-k-2*y,-k,-k+z,by rw [he]; unfold Even26; ring⟩

theorem eleven_cover (g : Gram) (hg : Gram.Eleven g) (x y z : ℤ) :
    Either11 (g.ev (x,y,z)) := by
  rcases g with ⟨a,b,c,u,v,w⟩
  simp only [Gram.Eleven] at hg
  rcases hg with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,h⟩
  · exact Or.inl ⟨x,y,z,by dsimp [Gram.ev]; ring⟩
  · rcases h with rfl | rfl
    · exact Or.inr ⟨x,y,-z,by dsimp [Gram.ev]; ring⟩
    · exact Or.inr ⟨x,y,z,by dsimp [Gram.ev]; ring⟩

theorem thirteen_cover (g : Gram) (hg : Gram.Thirteen g) (x y z : ℤ) :
    Either13 (g.ev (x,y,z)) := by
  rcases g with ⟨a,b,c,u,v,w⟩
  simp only [Gram.Thirteen] at hg
  rcases hg with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,h⟩ |
    ⟨rfl,rfl,rfl,rfl,hv,hw⟩ | ⟨rfl,rfl,rfl,hu,rfl,hw⟩ | ⟨rfl,rfl,rfl,hu,hv,rfl⟩
  · exact Or.inl ⟨x,y,z,by dsimp [Gram.ev]; ring⟩
  · rcases h with rfl | rfl
    · exact Or.inr ⟨x,y,-z,by dsimp [Gram.ev]; ring⟩
    · exact Or.inr ⟨x,y,z,by dsimp [Gram.ev]; ring⟩
  · have he : (Gram.mk 2 4 4 0 v w).ev (x,y,z) = Even26 (v*x) z (w*y) := by
      dsimp [Gram.ev,Even26]
      rw [mul_pow v x,mul_pow w y,hv,hw]
      ring
    rw [he]
    exact even26_cover _ _ _
  · have he : (Gram.mk 2 4 4 u 0 w).ev (x,y,z) = Even26 (u*x) y (w*z) := by
      dsimp [Gram.ev,Even26]
      rw [mul_pow u x,mul_pow w z,hu,hw]
      ring
    rw [he]
    exact even26_cover _ _ _
  · have he : (Gram.mk 2 4 6 u v (-2*u*v)).ev (x,y,z) =
        Even26 (x+v*z) (u*y-v*z) (v*z) := by
      dsimp [Gram.ev,Even26]
      linear_combination -4*y^2*hu - 6*z^2*hv
    rw [he]
    exact even26_cover _ _ _

theorem det22_cover (a b c u v w : ℤ) (ha : 0 < a) (hB : 0 < a*b-u^2)
    (hd : a*b*c + 2*u*v*w - a*w^2 - b*v^2 - c*u^2 = 22)
    (hmod : (a*b-u^2)%11 = 10) : Either11 a := by
  obtain ⟨g,hg,hr⟩ := Gram.reduce (Gram.initial ha hB hd (by decide))
  have hh := Gram.classify rfl (by decide) (by decide) Gram.sieve11 hg hr hmod
  obtain ⟨⟨x,y,z⟩,_,hx,_⟩ := hg.pair
  rw [← hx]
  exact eleven_cover _ hh x y z

theorem det26_cover (a b c u v w : ℤ) (ha : 0 < a) (hB : 0 < a*b-u^2)
    (hd : a*b*c + 2*u*v*w - a*w^2 - b*v^2 - c*u^2 = 26)
    (hmod : (a*b-u^2)%13 = 2) : Either13 a := by
  obtain ⟨g,hg,hr⟩ := Gram.reduce (Gram.initial ha hB hd (by decide))
  have hh := Gram.classify rfl (by decide) (by decide) Gram.sieve13 hg hr hmod
  obtain ⟨⟨x,y,z⟩,_,hx,_⟩ := hg.pair
  rw [← hx]
  exact thirteen_cover _ hh x y z

end A270969

/-! Auxiliary primes for determinant 22, 26 and 1 lattices.
All uses of Dirichlet's theorem are in explicitly coprime residue classes. -/

namespace A270969

private theorem coprime_residue {x y n : ℕ} (hy : y.Coprime n)
    (h : x ≡ y [MOD n]) : x.Coprime n := by
  rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, show x%n=y%n from h,
      ← Nat.gcd_rec, Nat.gcd_comm]
  exact hy

private theorem tailored_prime (B M K a : ℕ) (hM : 0 < M) (hK : 0 < K)
    (hMK : M.Coprime K) (ha : a.Coprime K) (hlt : a < K) :
    ∃ q : ℕ, B < q ∧ q.Prime ∧ M ∣ q+1 ∧ q%K=a := by
  obtain ⟨r,h₁,h₂⟩ := Nat.chineseRemainder hMK (M-1) a
  have hcM : r.Coprime M :=
    coprime_residue ((Nat.coprime_self_sub_left hM).mpr (by simp)) h₁
  have hcK := coprime_residue ha h₂
  obtain ⟨q,hq,hp,he⟩ := Nat.forall_exists_prime_gt_and_modEq B
    (q:=M*K) (by positivity) (hcM.mul_right hcK)
  refine ⟨q,hq,hp,?_,?_⟩
  · have h := ((he.of_dvd (dvd_mul_right M K)).trans h₁).add_right 1
    exact (h.dvd_iff (dvd_refl M)).mpr (by rw [Nat.sub_add_cancel hM])
  · exact Eq.trans ((he.of_dvd (dvd_mul_left K M)).trans h₂) (Nat.mod_eq_of_lt hlt)

private theorem odd_coprime_eight {n : ℕ} (h : ¬ 2 ∣ n) : n.Coprime 8 := by
  have h2 := (Nat.prime_two.coprime_iff_not_dvd.mpr h).symm
  exact (h2.mul_right h2).mul_right h2

private theorem square_dvd_aux {q : ℕ} [Fact q.Prime] (h4 : q%4=3)
    (n : ℕ) (hd : n ∣ q+1) (hs : 2 ∣ n → q%8=7) : IsSquare (n : ZMod q) := by
  induction n using Nat.recOnMul with
  | zero => simp
  | one => simp
  | mul a b ha hb =>
    rw [Nat.cast_mul]
    exact (ha ((dvd_mul_right a b).trans hd) (fun e => hs (e.trans (dvd_mul_right _ _)))).mul
      (hb ((dvd_mul_left b a).trans hd) (fun e => hs (e.trans (dvd_mul_left _ _))))
  | prime p hp =>
    have : Fact p.Prime := ⟨hp⟩
    have hnq : q ≠ 2 := by omega
    rcases hp.eq_two_or_odd with rfl|hp2
    · rw [Nat.cast_ofNat]
      exact (ZMod.exists_sq_eq_two_iff hnq).mpr (.inr (hs (dvd_refl 2)))
    have hm : (q : ZMod p) = -1 := by
      have e := (ZMod.natCast_eq_zero_iff (q+1) p).mpr hd
      rw [Nat.cast_add, Nat.cast_one] at e
      exact eq_neg_of_add_eq_zero_left e
    rcases (show p%4=1 ∨ p%4=3 by omega) with hp4|hp4
    · rw [← ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one hp4 hnq, hm]
      exact ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
    · have hne : q ≠ p := by
        intro h
        subst q
        rw [ZMod.natCast_self] at hm
        exact one_ne_zero (neg_eq_zero.mp hm.symm)
      rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three h4 hp4 hne, hm,
        ZMod.exists_sq_eq_neg_one_iff]
      omega

private theorem square_from_J {q : ℕ} [Fact q.Prime] {a : ℤ}
    (h : jacobiSym a q = 1) : IsSquare (a : ZMod q) := by
  by_contra hbad
  have hne := (legendreSym.eq_neg_one_iff q).mpr hbad
  rw [jacobiSym.legendreSym.to_jacobiSym] at hne
  omega

private theorem lattice_data {n q : ℕ} [Fact q.Prime] (D : ℕ)
    (hn : 0 < n) (hq : n < q) (hd : n ∣ q+1)
    (hD : IsSquare (-(D:ZMod q))) (hs : IsSquare (n:ZMod q)) :
    ∃ b c h : ℤ, (n:ℤ)*b-1=(q:ℤ) ∧
      (n:ℤ)*b*c - (n:ℤ)*h^2 - c = (D:ℤ) := by
  obtain ⟨t,ht⟩ := hD.div hs
  have hnq : (n:ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => (Nat.not_le.mpr hq) (Nat.le_of_dvd hn h)
  have hdiv : q ∣ D+n*t.val^2 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
      ZMod.natCast_zmod_val, pow_two, ← ht]
    field_simp
    ring
  obtain ⟨b,hb⟩ := hd
  obtain ⟨c,hc⟩ := hdiv
  have hb' : (q:ℤ)+1 = (n:ℤ)*b := by exact_mod_cast hb
  have hc' : (D:ℤ)+(n:ℤ)*(t.val:ℤ)^2 = (q:ℤ)*c := by exact_mod_cast hc
  refine ⟨b,c,t.val,by omega,?_⟩
  rw [← hb']
  linarith

theorem det_22_data {n : ℕ} (hn : 0 < n) (hodd : ¬ 2 ∣ n) :
    ∃ b c h : ℤ, 0 < (n:ℤ)*b-1 ∧
      (n:ℤ)*b*c - (n:ℤ)*h^2 - c = 22 ∧ ((n:ℤ)*b-1)%11 = 10 := by
  obtain ⟨q,hq,hp,hd,h8⟩ := tailored_prime n (11*n) 8 3 (by omega) (by decide)
    (odd_coprime_eight (by omega)) (by decide) (by decide)
  have : Fact q.Prime := ⟨hp⟩
  have h11 := (dvd_mul_right 11 n).trans hd
  have hdn := (dvd_mul_left n 11).trans hd
  have hs := square_dvd_aux (show q%4=3 by omega) n hdn (by omega)
  have hD : IsSquare (-22:ZMod q) := by
    have he : jacobiSym (-22) q = 1 := by
      rw [jacobiSym.mod_right (-22) (Nat.odd_iff.mpr (by omega : q%2=1))]
      have ht : q % (4*(-22:ℤ).natAbs) = 43 := by norm_num; omega
      rw [ht]
      norm_num
    simpa using square_from_J he
  obtain ⟨b,c,h,hb,hc⟩ := lattice_data 22 hn hq hdn (by simpa using hD) hs
  exact ⟨b,c,h,by omega,by simpa using hc,by omega⟩

theorem det_26_data {n : ℕ} (hn : 0 < n) (h13 : ¬ 13 ∣ n) :
    ∃ b c h : ℤ, 0 < (n:ℤ)*b-1 ∧
      (n:ℤ)*b*c - (n:ℤ)*h^2 - c = 26 ∧ ((n:ℤ)*b-1)%13 = 2 := by
  have hc13 : (8*n).Coprime 13 :=
    ((show Nat.Prime 13 by decide).coprime_iff_not_dvd.mpr (by omega)).symm
  obtain ⟨q,hq,hp,hd,hq13⟩ := tailored_prime n (8*n) 13 2 (by omega) (by decide)
    hc13 (by decide) (by decide)
  have : Fact q.Prime := ⟨hp⟩
  have h8 := (dvd_mul_right 8 n).trans hd
  have hdn := (dvd_mul_left n 8).trans hd
  have hs := square_dvd_aux (show q%4=3 by omega) n hdn (by omega)
  have hD : IsSquare (-26:ZMod q) := by
    have he : jacobiSym (-26) q = 1 := by
      rw [jacobiSym.mod_right (-26) (Nat.odd_iff.mpr (by omega : q%2=1))]
      have ht : q % (4*(-26:ℤ).natAbs) = 15 := by norm_num; omega
      rw [ht]
      norm_num
    simpa using square_from_J he
  obtain ⟨b,c,h,hb,hc⟩ := lattice_data 26 hn hq hdn (by simpa using hD) hs
  exact ⟨b,c,h,by omega,by simpa using hc,by omega⟩


private theorem square_D1 {k q : ℕ} [Fact q.Prime] (hk : k%2=1)
    (hd : k ∣ q+1) (h8 : (k%4=1 ∧ q%8=1) ∨ (k%4=3 ∧ q%8=5)) :
    IsSquare ((2*k:ℕ) : ZMod q) := by
  have h4 : q%4=1 := by omega
  have ho : Odd k := Nat.odd_iff.mpr hk
  have hq : Odd q := Nat.odd_iff.mpr (by omega)
  have ht : jacobiSym (k:ℤ) q = jacobiSym (-1) k := by
    rw [jacobiSym.quadratic_reciprocity_one_mod_four' ho h4]
    apply jacobiSym.mod_left'
    apply Int.modEq_iff_dvd.mpr
    have h' : (k:ℤ) ∣ (q:ℤ)+1 := by exact_mod_cast hd
    rw [show (-1:ℤ)-(q:ℤ) = -((q:ℤ)+1) by ring]
    exact dvd_neg.mpr h'
  have h : jacobiSym ((2*k:ℕ):ℤ) q = 1 := by
    rw [Nat.cast_mul, Nat.cast_ofNat, jacobiSym.mul_left, ht,
      jacobiSym.mod_right 2 hq, jacobiSym.mod_right (-1) ho]
    change jacobiSym 2 (q%8) * jacobiSym (-1) (k%4) = 1
    rcases h8 with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> rw [h₁,h₂] <;> norm_num
  simpa using square_from_J h

/-- Integral determinant-one data for the part of the three-square
theorem needed here, namely numbers congruent to two modulo four. -/
theorem det_one_data {n : ℕ} (hn : 0 < n) (h2 : n%4=2) :
    ∃ b c h : ℤ, 0 < (n:ℤ)*b-1 ∧
      (n:ℤ)*b*c - (n:ℤ)*h^2 - c = 1 := by
  let k := n/2
  have hnk : n = 2*k := by unfold k; omega
  have hk : k%2=1 := by omega
  have hc : k.Coprime 8 := odd_coprime_eight (by omega)
  have aux : ∃ q : ℕ, n<q ∧ q.Prime ∧ k ∣ q+1 ∧
      ((k%4=1 ∧ q%8=1) ∨ (k%4=3 ∧ q%8=5)) := by
    rcases (show k%4=1 ∨ k%4=3 by omega) with h|h
    · obtain ⟨q,hq,hp,hd,hr⟩ := tailored_prime n k 8 1 (by omega) (by decide) hc
        (by decide) (by decide)
      exact ⟨q,hq,hp,hd,Or.inl ⟨h,hr⟩⟩
    · obtain ⟨q,hq,hp,hd,hr⟩ := tailored_prime n k 8 5 (by omega) (by decide) hc
        (by decide) (by decide)
      exact ⟨q,hq,hp,hd,Or.inr ⟨h,hr⟩⟩
  obtain ⟨q,hq,hp,hd,h8⟩ := aux
  have : Fact q.Prime := ⟨hp⟩
  have hs : IsSquare (n:ZMod q) := by rw [hnk]; exact square_D1 hk hd h8
  have hdn : n ∣ q+1 := by
    rw [hnk]
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬ 2 ∣ k)).mul_dvd_of_dvd_of_dvd
      (by omega) hd
  have hD : IsSquare (-1:ZMod q) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
  obtain ⟨b,c,h,hb,he⟩ := lattice_data 1 hn hq hdn (by simpa using hD) hs
  exact ⟨b,c,h,by omega,by simpa using he⟩


end A270969

/-!
The two integral substitutions used after a three-square representation
has been ordered by parity and its signs normalized modulo 3.
-/

namespace A270969

def F12 (x y z : ℤ) := x^2 + 2*y^2 + 12*z^2
def G12 (x y z : ℤ) := 2*x^2 + 3*y^2 + 4*z^2

theorem cover12_of_normalized_squares {m a b c : ℤ}
    (h : a^2 + b^2 + c^2 = 6*m)
    (ha : a % 2 = 1) (hb : b % 2 = 1) (hc : c % 2 = 0)
    (hab : a % 3 = b % 3) (hac : a % 3 = c % 3) :
    (∃ x y z, F12 x y z = m) ∨ (∃ x y z, G12 x y z = m) := by
  have h1 : 6*((a+b-2*c)/6) = a+b-2*c := by omega
  have h2 : 6*((a+b+c)/6) = a+b+c := by omega
  by_cases h4 : a % 4 = b % 4
  · left
    have h3 : 12*((b-a)/12) = b-a := by omega
    refine ⟨(a+b-2*c)/6, (a+b+c)/6, (b-a)/12, ?_⟩
    apply mul_left_cancel₀ (show (144 : ℤ) ≠ 0 by decide)
    calc
      _ = 4*(6*((a+b-2*c)/6))^2 + 8*(6*((a+b+c)/6))^2 +
          12*(12*((b-a)/12))^2 := by unfold F12; ring
      _ = 24*(a^2+b^2+c^2) := by rw [h1, h2, h3]; ring
      _ = 144*m := by rw [h]; ring
  · right
    have h3 : 6*((a-b)/6) = a-b := by omega
    have h4' : 12*((a+b-2*c)/12) = a+b-2*c := by omega
    refine ⟨(a+b+c)/6, (a-b)/6, (a+b-2*c)/12, ?_⟩
    apply mul_left_cancel₀ (show (144 : ℤ) ≠ 0 by decide)
    calc
      _ = 8*(6*((a+b+c)/6))^2 + 12*(6*((a-b)/6))^2 +
          4*(12*((a+b-2*c)/12))^2 := by unfold G12; ring
      _ = 24*(a^2+b^2+c^2) := by rw [h2, h3, h4']; ring
      _ = 144*m := by rw [h]; ring

private def fix3 (x : ℤ) := if x % 3 = 2 then -x else x

private theorem sq_mod_four (x : ℤ) : x^2 % 4 = x % 2 := by
  rw [pow_two, Int.mul_emod]
  have e : x%4=0 ∨ x%4=1 ∨ x%4=2 ∨ x%4=3 := by omega
  rcases e with e | e | e | e <;> rw [e] <;> omega

private theorem fix3_sq (x : ℤ) : (fix3 x)^2 = x^2 := by
  unfold fix3
  split <;> ring

private theorem fix3_mod (x : ℤ) :
    (fix3 x)%3 = x^2%3 ∧ x^2%3 ≤ 1 ∧ (fix3 x)%2 = x%2 := by
  rw [pow_two, Int.mul_emod]
  have e : x%3=0 ∨ x%3=1 ∨ x%3=2 := by omega
  unfold fix3
  rcases e with e | e | e <;> rw [e] <;> norm_num <;> omega

private theorem cover12_of_ordered_squares {m a b c : ℤ}
    (h : a^2 + b^2 + c^2 = 6*m)
    (ha : a % 2 = 1) (hb : b % 2 = 1) (hc : c % 2 = 0) :
    (∃ x y z, F12 x y z = m) ∨ (∃ x y z, G12 x y z = m) := by
  have ha' := fix3_mod a
  have hb' := fix3_mod b
  have hc' := fix3_mod c
  let k := 2*m - a^2/3 - b^2/3 - c^2/3
  have hsum : a^2%3 + b^2%3 + c^2%3 = 3*k := by unfold k; omega
  have he : a^2%3 = b^2%3 ∧ a^2%3 = c^2%3 := by
    have ha1 := ha'.2.1
    have hb1 := hb'.2.1
    have hc1 := hc'.2.1
    clear ha' hb' hc'
    by_cases hk : k ≤ 0 <;> omega
  apply cover12_of_normalized_squares (a := fix3 a) (b := fix3 b) (c := fix3 c)
  · rwa [fix3_sq, fix3_sq, fix3_sq]
  · exact ha'.2.2.trans ha
  · exact hb'.2.2.trans hb
  · exact hc'.2.2.trans hc
  · exact ha'.1.trans (he.1.trans hb'.1.symm)
  · exact ha'.1.trans (he.2.trans hc'.1.symm)

/-- Legendre's theorem supplies the premise for every positive odd m. -/
theorem cover12_of_three_squares {m : ℤ} (hm : m % 2 = 1)
    (h : ∃ a b c : ℤ, a^2 + b^2 + c^2 = 6*m) :
    (∃ x y z, F12 x y z = m) ∨ (∃ x y z, G12 x y z = m) := by
  obtain ⟨a,b,c,h⟩ := h
  have ha := sq_mod_four a
  have hb := sq_mod_four b
  have hc := sq_mod_four c
  by_cases e : c%2=0
  · exact cover12_of_ordered_squares h (by omega) (by omega) e
  by_cases f : b%2=0
  · exact cover12_of_ordered_squares (a:=a) (b:=c) (c:=b) (m:=m)
      (by omega) (by omega) (by omega) f
  exact cover12_of_ordered_squares (a:=b) (b:=c) (c:=a) (m:=m)
      (by omega) (by omega) (by omega) (by omega)

end A270969

namespace A270969
theorem three_squares_two_mod_four {n : ℕ} (hn : 0<n) (h2 : n%4=2) :
    ∃ x y z : ℤ, x^2 + y^2 + z^2 = (n:ℤ) := by
  obtain ⟨b,c,w,hB,hd⟩ := det_one_data hn h2
  have h : Gram.Has (n:ℤ) b 1 1 ⟨n,b,c,1,0,w⟩ := by
    apply Gram.initial (by omega)
    · simpa using hB
    · simpa using hd
    · decide
  exact Gram.det1_cover h

theorem all11 {n : ℕ} (hn : 0<n) (h2 : ¬ 2 ∣ n) : Either11 (n:ℤ) := by
  obtain ⟨b,c,w,hB,hd,hmod⟩ := det_22_data hn h2
  exact det22_cover n b c 1 0 w (by omega) (by simpa using hB)
    (by simpa using hd) (by simpa using hmod)

theorem all13 {n : ℕ} (hn : 0<n) (h13 : ¬ 13 ∣ n) : Either13 (n:ℤ) := by
  obtain ⟨b,c,w,hB,hd,hmod⟩ := det_26_data hn h13
  exact det26_cover n b c 1 0 w (by omega) (by simpa using hB)
    (by simpa using hd) (by simpa using hmod)

theorem all12 {n : ℕ} (hn : 0<n) (h2 : ¬ 2 ∣ n) :
    (∃ x y z : ℤ, x^2+2*y^2+12*z^2 = (n:ℤ)) ∨
    (∃ u v t : ℤ, 2*u^2+3*v^2+4*t^2 = (n:ℤ)) := by
  apply cover12_of_three_squares (m:=(n:ℤ)) (by omega)
  simpa using three_squares_two_mod_four (n:=6*n) (by omega) (by omega)
end A270969

namespace OMA.R_oeis_a270969_R2
theorem proveH1 : H1 := by
  intro c hc n hn hl
  rcases hc with rfl | rfl | rfl
  · norm_num at hl ⊢
    exact A270969.all11 hn (by omega)
  · norm_num at hl ⊢
    exact A270969.all12 hn (by omega)
  · norm_num at hl ⊢
    exact A270969.all13 hn hl

end OMA.R_oeis_a270969_R2

theorem OMA.solutionH1 : OMA.R_oeis_a270969_R2.H1 := OMA.R_oeis_a270969_R2.proveH1
end

section
-- Step oeis-a270969.R2.H2 of the weighted conjecture in OEIS A270969
-- Credit: @YhuiYin

/-!
Joint transfer proof for Sun's three ternary forms. A point denotes a
nonzero scalar multiple of a vector mod p. A direct matrix gives the target
representation. A self matrix yields another representation of the same
integer, and must take the remaining coordinates into the current projection.
The code of a projection need not be injective: collisions can only retain
extra candidates. All inclusions and the terminal empty list are checked here.
-/

namespace Joint
structure V where
  x : ℤ
  y : ℤ
  z : ℤ
  deriving DecidableEq, BEq, Repr

structure Mat where
  a : V
  b : V
  c : V
  deriving DecidableEq, BEq, Repr

structure Form where
  i : ℤ
  j : ℤ
  k : ℤ
  l : ℤ
  deriving Repr

def f (c : ℕ) : Form := ⟨1,2,c,0⟩
def g (c : ℕ) : Form :=
  if c = 11 then ⟨2,3,4,-2⟩ else if c = 12 then ⟨2,3,4,0⟩ else ⟨1,5,6,-4⟩
def V.dot (u v : V) : ℤ := u.x*v.x + u.y*v.y + u.z*v.z
def Mat.act (T : Mat) (v : V) : V := ⟨T.a.dot v, T.b.dot v, T.c.dot v⟩
def Form.eval (F : Form) (v : V) : ℤ := F.i*v.x^2 + F.j*v.y^2 + F.k*v.z^2 + F.l*v.y*v.z
def V.scale (a : ℤ) (v : V) : V := ⟨a*v.x,a*v.y,a*v.z⟩
def V.plus (v w : V) : V := ⟨v.x+w.x,v.y+w.y,v.z+w.z⟩
def Mat.col1 (T : Mat) : V := ⟨T.a.x,T.b.x,T.c.x⟩
def Mat.col2 (T : Mat) : V := ⟨T.a.y,T.b.y,T.c.y⟩
def Mat.col3 (T : Mat) : V := ⟨T.a.z,T.b.z,T.c.z⟩
def Form.cross (F : Form) (v w : V) : ℤ :=
  2*(F.i*v.x*w.x + F.j*v.y*w.y + F.k*v.z*w.z) + F.l*(v.y*w.z+v.z*w.y)

def valid (G H : Form) (p : ℕ) (T : Mat) : Bool :=
  let a := T.col1
  let b := T.col2
  let c := T.col3
  let d := (p:ℤ)^2
  H.eval a == d*G.i && H.eval b == d*G.j && H.eval c == d*G.k &&
  H.cross a b == 0 && H.cross a c == 0 && H.cross b c == d*G.l

lemma correct {G H : Form} {p : ℕ} {T : Mat} (h : valid G H p T = true) (v : V) :
    H.eval (T.act v) = (p:ℤ)^2 * G.eval v := by
  simp only [valid, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,he⟩,hf⟩ := h
  calc
    _ = H.eval T.col1 * v.x^2 + H.eval T.col2 * v.y^2 + H.eval T.col3 * v.z^2 +
        H.cross T.col1 T.col2 * v.x*v.y + H.cross T.col1 T.col3 * v.x*v.z +
        H.cross T.col2 T.col3 * v.y*v.z := by
          simp only [Form.eval, Form.cross, Mat.act, V.dot, Mat.col1, Mat.col2, Mat.col3]
          ring
    _ = _ := by rw [ha,hb,hc,hd,he,hf]; unfold Form.eval; ring

def AtDir (p : ℕ) (v x : V) : Prop :=
  ∃ a : ZMod p, a ≠ 0 ∧ (v.x : ZMod p) = a*x.x ∧ (v.y : ZMod p) = a*x.y ∧
    (v.z : ZMod p) = a*x.z

def zeroAt (p : ℕ) (v : V) : Bool :=
  v.x % (p:ℤ) == 0 && v.y % (p:ℤ) == 0 && v.z % (p:ℤ) == 0

lemma zero_spec {p : ℕ} {v : V} : zeroAt p v = true ↔
    (v.x : ZMod p) = 0 ∧ (v.y : ZMod p) = 0 ∧ (v.z : ZMod p) = 0 := by
  simp only [zeroAt, Bool.and_eq_true, beq_iff_eq, ZMod.intCast_zmod_eq_zero_iff_dvd,
    Int.dvd_iff_emod_eq_zero, and_assoc]

lemma AtDir.act {p : ℕ} {v x : V} (h : AtDir p v x) (T : Mat) :
    AtDir p (T.act v) (T.act x) := by
  obtain ⟨a,hn,hx,hy,hz⟩ := h
  refine ⟨a,hn,?_,?_,?_⟩ <;> simp only [Mat.act, V.dot, Int.cast_add, Int.cast_mul, hx,hy,hz] <;> ring

lemma liftAct {G H : Form} {p : ℕ} [Fact p.Prime] {v x : V} {T : Mat}
    (hv : valid G H p T = true) (hd : AtDir p v x) (hk : zeroAt p (T.act v) = true) :
    ∃ y : V, H.eval y = G.eval x ∧ T.act x = y.scale p := by
  obtain ⟨a,hn,hx,hy,hz⟩ := hd.act T
  rw [zero_spec,hx,hy,hz] at hk
  simp only [mul_eq_zero, hn, false_or,ZMod.intCast_zmod_eq_zero_iff_dvd] at hk
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩,⟨k,hk⟩⟩ := hk
  let y : V := ⟨i,j,k⟩
  have eq : T.act x = y.scale p := by
    cases e : T.act x
    rw [e] at hi hj hk
    cases hi; cases hj; cases hk; rfl
  refine ⟨y,?_,eq⟩
  have hp : (p:ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  apply mul_left_cancel₀ (pow_ne_zero 2 hp)
  rw [← correct hv,eq]
  simp only [Form.eval,V.scale]; ring

def chart (p : ℕ) : List V :=
  let r := List.range p
  (⟨0,0,1⟩ : V) :: (r.map (fun (j : ℕ) => (⟨0,1,j⟩ : V)) ++
    r.flatMap (fun (i : ℕ) => r.map (fun (j : ℕ) => (⟨1,i,j⟩ : V))))

lemma at_chart {p : ℕ} [Fact p.Prime] (x : V) (hn : ¬zeroAt p x = true) :
    ∃ v ∈ chart p, AtDir p v x := by
  rw [zero_spec] at hn
  by_cases hx : (x.x : ZMod p) = 0
  · by_cases hy : (x.y : ZMod p) = 0
    · have hz : (x.z : ZMod p) ≠ 0 := fun h => hn ⟨hx,hy,h⟩
      exact ⟨⟨0,0,1⟩, List.mem_cons_self, (x.z : ZMod p)⁻¹, inv_ne_zero hz, by simp [hx],
        by simp [hy], by simp [hz]⟩
    let a := (x.y : ZMod p)⁻¹
    let j := a * (x.z : ZMod p)
    refine ⟨⟨0,1,j.val⟩,List.mem_cons_of_mem _ (List.mem_append_left _
      (List.mem_map.mpr ⟨j.val, List.mem_range.mpr j.val_lt, rfl⟩)),a,inv_ne_zero hy,?_,?_,?_⟩
    · simp [hx]
    · simp [a,hy]
    · simp [j]
  let a := (x.x : ZMod p)⁻¹
  let i := a * (x.y : ZMod p)
  let j := a * (x.z : ZMod p)
  refine ⟨⟨1,i.val,j.val⟩,List.mem_cons_of_mem _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨i.val,List.mem_range.mpr i.val_lt,
      List.mem_map.mpr ⟨j.val, List.mem_range.mpr j.val_lt,rfl⟩⟩)),a,inv_ne_zero hx,?_,?_,?_⟩
  · simp [a,hx]
  · simp [i]
  · simp [j]

def splitAt (G : Form) (d : ℤ) (p : ℕ) (v : V) : Bool :=
  let r := (-d*G.eval v) % (p:ℤ)
  (List.range p).any (fun i => i != 0 && (i:ℤ)^2 % (p:ℤ) == r)

def Splits (G : Form) (d : ℤ) (p : ℕ) (x : V) : Prop :=
  ∃ k : ZMod p, k ≠ 0 ∧ k^2 = -(d : ZMod p) * (G.eval x : ZMod p)

lemma split_chart {G : Form} {d : ℤ} {p : ℕ} [Fact p.Prime] {x : V}
    (h : Splits G d p x) : ∃ v ∈ chart p, AtDir p v x ∧ splitAt G d p v = true := by
  obtain ⟨s,hs,eq⟩ := h
  have hn : ¬zeroAt p x = true := by
    rw [zero_spec]
    rintro ⟨hx,hy,hz⟩
    simp [Form.eval,hx,hy,hz,hs] at eq
  obtain ⟨v,hv,hdir⟩ := at_chart x hn
  refine ⟨v,hv,hdir,?_⟩
  obtain ⟨a,ha,hx,hy,hz⟩ := hdir
  have he : (a*s)^2 = -(d : ZMod p) * (G.eval v : ZMod p) := by
    rw [mul_pow,eq]
    simp only [Form.eval, Int.cast_add,Int.cast_mul,Int.cast_pow,hx,hy,hz]
    ring
  refine List.any_eq_true.mpr ⟨(a*s).val,List.mem_range.mpr (a*s).val_lt,?_⟩
  rw [Bool.and_eq_true, bne_iff_ne,beq_iff_eq]
  constructor
  · exact fun hz => (mul_ne_zero ha hs) (by simpa [hz] using (ZMod.natCast_zmod_val (a*s)).symm)
  · rw [← ZMod.intCast_eq_intCast_iff']
    simpa only [Int.cast_pow,Int.cast_natCast,ZMod.natCast_zmod_val,Int.cast_mul,Int.cast_neg] using he

end Joint


namespace Joint

def res (p : ℕ) (z : ℤ) : ℕ := (z % ↑p).toNat
def rat (p a b : ℕ) : ℕ := ((a ^ (p-2)) * b) % p
def index (p : ℕ) (v : V) : ℕ :=
  let i := res p v.x
  let j := res p v.y
  let k := res p v.z
  if i = 0 then (if j = 0 then p*p+p else p*p+rat p j k)
  else p*rat p i j + rat p i k

lemma res_eq {p : ℕ} [NeZero p] (z : ℤ) : res p z = (z : ZMod p).val := by
  unfold res
  rw [← ZMod.val_intCast, Int.toNat_natCast]

lemma rat_eq {p : ℕ} [NeZero p] (x y : ZMod p) :
    rat p x.val y.val = (x^(p-2)*y).val := by
  have he := ZMod.val_natCast p (x.val^(p-2)*y.val)
  simpa only [Nat.cast_mul,Nat.cast_pow,ZMod.natCast_zmod_val,rat] using he.symm

lemma rat_mul {p : ℕ} [Fact p.Prime] (a x y : ZMod p) (ha : a ≠ 0) :
    rat p (a*x).val (a*y).val = rat p x.val y.val := by
  rw [rat_eq,rat_eq,mul_pow]
  have h := ZMod.pow_card_sub_one_eq_one ha
  have h2 := (Fact.out : p.Prime).two_le
  rw [show p-1 = p-2+1 by omega,pow_succ] at h
  rw [show a^(p-2)*x^(p-2)*(a*y) = a^(p-2)*a*(x^(p-2)*y) by ring,h,one_mul]

lemma AtDir.key {p : ℕ} [Fact p.Prime] {v x : V} (h : AtDir p v x) :
    index p v = index p x := by
  obtain ⟨a,ha,hx,hy,hz⟩ := h
  simp only [index,res_eq,hx,hy,hz,rat_mul a _ _ ha,ZMod.val_eq_zero,mul_eq_zero,ha,false_or]

lemma AtDir.change {p : ℕ} [Fact p.Prime] {v x y : V} (h : AtDir p v x)
    (T : Mat) {r : ℕ} (hn : ¬p ∣ r) (e : T.act x = y.scale r) :
    AtDir p (T.act v) y := by
  obtain ⟨a,ha,hx,hy,hz⟩ := h.act T
  rw [e] at hx hy hz
  refine ⟨a*r,mul_ne_zero ha (by rwa [Ne, ZMod.natCast_eq_zero_iff]),?_,?_,?_⟩ <;>
    simp_all only [V.scale,Int.cast_mul,Int.cast_natCast,mul_assoc]

abbrev State := List (ℕ × V)
def Realizes (s : State) (P : List ℕ) (x : V) : Prop :=
  s.map Prod.fst = P ∧ ∀ a ∈ s, AtDir a.1 a.2 x

def Encloses (G : Form) (m : ℤ) (P : List ℕ) (C : List State) : Prop :=
  ∀ x : V, G.eval x = m → ∃ s ∈ C, Realizes s P x

def code (s : State) : ℕ :=
  s.foldr (fun t n => index t.1 t.2 + 5003*n) 0 % 245983

def dropPrime (r : ℕ) (s : State) : State := s.filter (fun a => a.1 != r)
def actRest (r : ℕ) (T : Mat) (s : State) : State :=
  (dropPrime r s).map (fun a => (a.1,T.act a.2))
def signature (P : List ℕ) (x : V) : State := P.map (fun p => (p,x))

lemma real_code {s : State} {P : List ℕ} {x : V} (hr : Realizes s P x)
    (hp : ∀ p ∈ P, Nat.Prime p) : code s = code (signature P x) := by
  unfold code
  congr 1
  rcases hr with ⟨rfl,h⟩
  induction s with
  | nil => rfl
  | cons t ts ih =>
    have : Fact t.1.Prime := ⟨hp _ (by simp)⟩
    simp only [signature,List.map_cons,List.foldr_cons]
    rw [(h t (by simp)).key]
    rw [ih (fun a ha => h a (List.mem_cons_of_mem _ ha)) (fun q hq => hp q (List.mem_cons_of_mem _ hq))]
    rfl

lemma real_dropPrime {s : State} {P : List ℕ} {x : V} (hr : Realizes s P x) (r : ℕ) :
    Realizes (dropPrime r s) (P.filter (· != r)) x := by
  rcases hr with ⟨rfl,h⟩
  constructor
  · unfold dropPrime
    simp [List.filter_map, Function.comp_def]
  · intro a ha; exact h a (List.mem_filter.mp ha).1

lemma real_change {s : State} {P : List ℕ} {x y : V} (hr : Realizes s P x)
    (hp : ∀ p ∈ P, Nat.Prime p) {r : ℕ} (prime : r.Prime) {T : Mat} (e : T.act x = y.scale r) :
    Realizes (actRest r T s) (P.filter (· != r)) y := by
  have h := real_dropPrime hr r
  constructor
  · simpa only [actRest,List.map_map,Function.comp_def] using h.1
  · intro a ha
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha
    have hm : t.1 ∈ P := hr.1 ▸ List.mem_map_of_mem (f:=Prod.fst) (List.mem_filter.mp ht).1
    have : Fact t.1.Prime := ⟨hp _ hm⟩
    have hn : t.1 ≠ r := bne_iff_ne.mp (List.mem_filter.mp ht).2
    exact (h.2 t ht).change T (fun hd => hn ((Nat.prime_dvd_prime_iff_eq (hp _ hm) prime).mp hd)) e

def mask (r : ℕ) (C : List State) : ℕ :=
  C.foldr (fun s n => ((1:ℕ) <<< code (dropPrime r s)) ||| n) 0

lemma mask_mem {s : State} {C : List State} (h : s ∈ C) (r : ℕ) :
    (mask r C).testBit (code (dropPrime r s)) = true := by
  induction C with
  | nil => contradiction
  | cons a l ih =>
    rw [show mask r (a::l) = ((1:ℕ) <<< code (dropPrime r a)) ||| mask r l from rfl, Nat.testBit_or]
    rcases List.mem_cons.mp h with rfl | h
    · simp [Nat.testBit_shiftLeft]
    · simp [ih h]

lemma compatible {G : Form} {m : ℤ} {P : List ℕ} {C : List State}
    (cover : Encloses G m P C) (hp : ∀ p ∈ P, Nat.Prime p) {x : V} {s : State}
    (hx : G.eval x = m) (hr : Realizes s P x)
    {p : ℕ} (prime : p.Prime) {v : V} (hd : AtDir p v x) {T : Mat}
    (hv : valid G G p T = true) (hk : zeroAt p (T.act v) = true) :
    (mask p C).testBit (code (actRest p T s)) = true := by
  have : Fact p.Prime := ⟨prime⟩
  obtain ⟨y,hy,he⟩ := liftAct hv hd hk
  obtain ⟨t,ht,hr'⟩ := cover y (hy.trans hx)
  have hq : ∀ q ∈ P.filter (· != p), Nat.Prime q := fun q h => hp _ (List.mem_filter.mp h).1
  rw [real_code (real_change hr hp prime he) hq, ← real_code (real_dropPrime hr' p) hq]
  exact mask_mem ht p

end Joint



namespace Joint

def hits (p : ℕ) (v : V) (T : Mat) : Bool := zeroAt p (T.act v)
def notDirect (p : ℕ) (D : List Mat) (v : V) : Bool := !(D.any (hits p v))
def bad (G : Form) (d : ℤ) (p : ℕ) (D : List Mat) : List V :=
  (chart p).filter (fun v => splitAt G d p v && notDirect p D v)

def possible (p : ℕ) (b : ℕ) (s : State) (T : Mat) : Bool :=
  b.testBit (code (actRest p T s))

def choices (p : ℕ) (L : List V) (K : List Mat) (s : State) : List State :=
  if K.length < 2 then [] else
  (L.filter (fun v => decide (2 ≤ (K.filter (hits p v)).length))).map (fun v => (p,v)::s)

def next (p : ℕ) (L : List V) (B : List Mat) (C : List State) : List State :=
  let b := mask p C
  C.flatMap (fun s => choices p L (B.filter (possible p b s)) s)

def clear (p : ℕ) (B : List Mat) (C : List State) : List State :=
  let b := mask p C
  C.filter fun s => s.all fun a => a.1 != p ||
    B.all fun T => !(hits p a.2 T) || possible p b s T

lemma keep_two {p : ℕ} {L : List V} {B : List Mat} {s : State} {v : V} (hv : v ∈ L)
    (ht : 2 ≤ (B.filter (hits p v)).length) (b : ℕ)
    (h : ∀ T ∈ B, hits p v T = true → possible p b s T = true) :
    (p,v)::s ∈ choices p L (B.filter (possible p b s)) s := by
  have eq : (B.filter (possible p b s)).filter (hits p v) = B.filter (hits p v) := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro T hT
    cases he : hits p v T
    · simp
    · simp [h T hT he]
  rw [← eq] at ht
  have hle : 2 ≤ (B.filter (possible p b s)).length :=
    ht.trans (List.length_filter_le _ _)
  unfold choices
  rw [if_neg (not_lt.mpr hle)]
  exact List.mem_map.mpr ⟨v,List.mem_filter.mpr ⟨hv,decide_eq_true ht⟩,rfl⟩

lemma advance {G F : Form} {d m : ℤ} {P : List ℕ} {C : List State}
    (cover : Encloses G m P C) (hp : ∀ p ∈ P, Nat.Prime p)
    (hF : ∀ y : V, F.eval y ≠ m) (p : ℕ) (prime : p.Prime)
    (hq : ∀ x, G.eval x = m → Splits G d p x)
    (D B : List Mat) (L : List V)
    (dOK : D.all (valid G F p) = true)
    (bOK : B.all (valid G G p) = true)
    (bads : bad G d p D = L)
    (pairs : L.all (fun v => decide (2 ≤ (B.filter (hits p v)).length)) = true) :
    Encloses G m (p::P) (next p L B C) := by
  have : Fact p.Prime := ⟨prime⟩
  intro x hx
  obtain ⟨s,hs,hr⟩ := cover x hx
  obtain ⟨v,hv,hd,hb⟩ := split_chart (hq x hx)
  have hnd : notDirect p D v = true := by
    unfold notDirect
    by_cases htest : D.any (hits p v) = true
    · obtain ⟨A,hA,ha⟩ := List.any_eq_true.mp htest
      obtain ⟨y,hy,_⟩ := liftAct (List.all_eq_true.mp dOK A hA) hd ha
      exact (hF y (hy.trans hx)).elim
    · simp [htest]
  have hl : v ∈ L := by rw [← bads]; exact List.mem_filter.mpr ⟨hv,by simp [hb,hnd]⟩
  refine ⟨(p,v)::s,List.mem_flatMap.mpr ⟨s,hs,?_⟩,?_⟩
  · apply keep_two hl (of_decide_eq_true (List.all_eq_true.mp pairs v hl))
    intro T hT h
    exact compatible cover hp hx hr prime hd (List.all_eq_true.mp bOK T hT) h
  · refine ⟨by simp [hr.1], ?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · exact hd
    · exact hr.2 a ha

lemma prune {G : Form} {m : ℤ} {P : List ℕ} {C : List State}
    (cover : Encloses G m P C) (hp : ∀ p ∈ P, Nat.Prime p)
    (p : ℕ) (prime : p.Prime) (B : List Mat)
    (bOK : B.all (valid G G p) = true) :
    Encloses G m P (clear p B C) := by
  intro x hx
  obtain ⟨s,hs,hr⟩ := cover x hx
  refine ⟨s,List.mem_filter.mpr ⟨hs,List.all_eq_true.mpr ?_⟩,hr⟩
  rintro ⟨q,v⟩ hq
  by_cases eq : q = p
  · subst q
    rw [Bool.or_eq_true]
    right
    refine List.all_eq_true.mpr fun T hT => ?_
    cases he : hits p v T
    · simp
    · simpa only [possible,Bool.not_true, Bool.false_or] using (compatible cover hp hx hr prime
        (hr.2 (p,v) hq) (List.all_eq_true.mp bOK T hT) he)
  · simp [eq]

lemma beginCover (G : Form) (m : ℤ) : Encloses G m [] [[]] := by
  intro x _
  exact ⟨[],by simp, rfl,by simp⟩

lemma getSplit (G : Form) (c m M p : ℕ) (hp : p.Prime) (hM : p ∣ M)
    (hs : ∃ s : ℕ, 0 < s ∧ s < p ∧ p ∣ 2*c*(m % M) + s^2)
    (x : V) (he : G.eval x = m) : Splits G (2*c) p x := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨s,hpos,hlt,hdiv⟩ := hs
  refine ⟨s,?_,?_⟩
  · rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hpos hlt
  have h := (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
  have modEq : ((m % M : ℕ) : ZMod p) = m :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr ((Nat.mod_modEq m M).of_dvd hM)
  push_cast at h
  rw [modEq] at h
  rw [he]
  push_cast
  linear_combination h

end Joint


namespace Joint

namespace C11

def D3 : List Mat := [
    ⟨⟨0,4,-5⟩,⟨3,0,0⟩,⟨0,1,1⟩⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma D3ok : D3.all (valid (g 11) (f 11) 3) = true := by decide +kernel

def B3 : List Mat := [
    ⟨⟨-1,-1,4⟩,⟨0,-3,0⟩,⟨2,-1,1⟩⟩,
    ⟨⟨-1,1,-4⟩,⟨0,3,0⟩,⟨2,1,-1⟩⟩,
    ⟨⟨-3,0,0⟩,⟨0,3,-2⟩,⟨0,0,-3⟩⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma B3ok : B3.all (valid (g 11) (g 11) 3) = true := by decide +kernel

def L3 := bad (g 11) (2*11) 3 D3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma two3 : L3.all (fun v => decide (2 ≤ (B3.filter (hits 3 v)).length)) = true := by decide +kernel

def next3 : List State := next 3 L3 B3 ([[]] : List State)

def table3 : List State := [
    [(3,⟨0,1,1⟩)],
    [(3,⟨1,1,0⟩)],
    [(3,⟨1,2,0⟩)]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma cut3 : next3 = table3 := by decide +kernel

def D13 : List Mat := [
    ⟨⟨14,13,3⟩,⟨7,-13,8⟩,⟨2,0,-7⟩⟩,
    ⟨⟨14,-13,-3⟩,⟨7,13,-8⟩,⟨2,0,7⟩⟩,
    ⟨⟨12,4,17⟩,⟨3,14,-12⟩,⟨4,-3,-3⟩⟩,
    ⟨⟨12,-4,-17⟩,⟨3,-14,12⟩,⟨4,3,3⟩⟩,
    ⟨⟨8,20,-3⟩,⟨7,-2,-14⟩,⟨4,-3,5⟩⟩,
    ⟨⟨8,-20,3⟩,⟨7,2,14⟩,⟨4,3,-5⟩⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma D13ok : D13.all (valid (g 11) (f 11) 13) = true := by decide +kernel

def B13 : List Mat := [
    ⟨⟨-3,-8,-12⟩,⟨8,-9,6⟩,⟨8,4,-7⟩⟩,
    ⟨⟨-3,8,12⟩,⟨8,9,-6⟩,⟨8,-4,7⟩⟩,
    ⟨⟨-7,-9,14⟩,⟨8,1,10⟩,⟨6,-9,1⟩⟩,
    ⟨⟨-7,9,-14⟩,⟨8,-1,-10⟩,⟨6,9,-1⟩⟩,
    ⟨⟨-9,-11,0⟩,⟨8,-9,0⟩,⟨2,1,-13⟩⟩,
    ⟨⟨-9,11,0⟩,⟨8,9,0⟩,⟨2,-1,13⟩⟩,
    ⟨⟨-7,-9,-8⟩,⟨4,7,-14⟩,⟨-6,9,-5⟩⟩,
    ⟨⟨-7,9,8⟩,⟨4,-7,14⟩,⟨-6,-9,5⟩⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma B13ok : B13.all (valid (g 11) (g 11) 13) = true := by decide +kernel

def L13 := bad (g 11) (2*11) 13 D13

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma two13 : L13.all (fun v => decide (2 ≤ (B13.filter (hits 13 v)).length)) = true := by decide +kernel

def next13 : List State := next 13 L13 B13 table3

def prune13 := clear 3 B3 next13

def table13 : List State := [
    [(13,⟨1,11,0⟩),(3,⟨1,1,0⟩)],
    [(13,⟨1,12,10⟩),(3,⟨1,1,0⟩)],
    [(13,⟨1,1,3⟩),(3,⟨1,2,0⟩)],
    [(13,⟨1,2,0⟩),(3,⟨1,2,0⟩)]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma cut13 : prune13 = table13 := by decide +kernel

def D29 : List Mat := [
    ⟨⟨28,4,39⟩,⟨19,-18,-16⟩,⟨4,13,-11⟩⟩,
    ⟨⟨28,-4,-39⟩,⟨19,18,16⟩,⟨4,-13,11⟩⟩,
    ⟨⟨6,37,-49⟩,⟨25,-15,-6⟩,⟨6,8,9⟩⟩,
    ⟨⟨6,-37,49⟩,⟨25,15,6⟩,⟨6,-8,-9⟩⟩,
    ⟨⟨20,8,45⟩,⟨17,-28,2⟩,⟨8,9,-11⟩⟩,
    ⟨⟨20,-8,-45⟩,⟨17,28,-2⟩,⟨8,-9,11⟩⟩,
    ⟨⟨16,40,-39⟩,⟨19,4,28⟩,⟨8,-9,-5⟩⟩,
    ⟨⟨16,-40,39⟩,⟨19,-4,-28⟩,⟨8,9,5⟩⟩,
    ⟨⟨2,19,45⟩,⟨17,-27,20⟩,⟨10,8,-7⟩⟩,
    ⟨⟨2,-19,-45⟩,⟨17,27,-20⟩,⟨10,-8,7⟩⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma D29ok : D29.all (valid (g 11) (f 11) 29) = true := by decide +kernel

def B29 : List Mat := [
    ⟨⟨-7,-33,0⟩,⟨24,-7,0⟩,⟨6,-9,29⟩⟩,
    ⟨⟨-7,33,0⟩,⟨24,7,0⟩,⟨6,9,-29⟩⟩,
    ⟨⟨-7,-22,-22⟩,⟨20,9,-20⟩,⟨16,-16,13⟩⟩,
    ⟨⟨-7,22,22⟩,⟨20,-9,20⟩,⟨16,16,-13⟩⟩,
    ⟨⟨-17,-17,-20⟩,⟨20,-9,-14⟩,⟨6,-23,19⟩⟩,
    ⟨⟨-17,17,20⟩,⟨20,9,14⟩,⟨6,23,-19⟩⟩,
    ⟨⟨-7,-33,22⟩,⟨20,-1,20⟩,⟨-6,9,23⟩⟩,
    ⟨⟨-7,33,-22⟩,⟨20,1,-20⟩,⟨-6,-9,-23⟩⟩,
    ⟨⟨-17,-27,-2⟩,⟨16,-7,-22⟩,⟨14,-17,17⟩⟩,
    ⟨⟨-17,27,2⟩,⟨16,7,22⟩,⟨14,17,-17⟩⟩,
    ⟨⟨-19,-18,28⟩,⟨16,-23,10⟩,⟨-4,-16,-17⟩⟩,
    ⟨⟨-19,18,-28⟩,⟨16,23,-10⟩,⟨-4,16,17⟩⟩,
    ⟨⟨-25,-18,6⟩,⟨12,-25,18⟩,⟨0,0,29⟩⟩,
    ⟨⟨-25,18,-6⟩,⟨12,25,-18⟩,⟨0,0,-29⟩⟩,
    ⟨⟨-25,-15,16⟩,⟨8,-1,32⟩,⟨10,-23,11⟩⟩,
    ⟨⟨-25,15,-16⟩,⟨8,1,-32⟩,⟨10,23,-11⟩⟩,
    ⟨⟨-25,-7,-16⟩,⟨8,15,-32⟩,⟨-6,25,-5⟩⟩,
    ⟨⟨-25,7,16⟩,⟨8,-15,32⟩,⟨-6,-25,5⟩⟩,
    ⟨⟨-19,-26,16⟩,⟨8,-15,-22⟩,⟨-12,8,-25⟩⟩,
    ⟨⟨-19,26,-16⟩,⟨8,15,22⟩,⟨-12,-8,25⟩⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma B29ok : B29.all (valid (g 11) (g 11) 29) = true := by decide +kernel

def L29 := bad (g 11) (2*11) 29 D29

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma two29 : L29.all (fun v => decide (2 ≤ (B29.filter (hits 29 v)).length)) = true := by decide +kernel

def next29 : List State := next 29 L29 B29 table13

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma cut29 : next29 = [] := by decide +kernel

end C11
end Joint
namespace Joint.C11
lemma done (m : ℕ) (hs : ∀ p ∈ ([3, 13, 29] : List ℕ),
    ∃ s : ℕ, 0 < s ∧ s < p ∧ p ∣ 2*11*(m % 6786) + s^2)
    (v : V) (hg : (g 11).eval v = m) : ∃ y : V, (f 11).eval y = m := by
  by_contra! hf
  have h0 := beginCover (g 11) m
  have stage3 := advance h0 (by decide) hf 3 (by decide)
    (getSplit (g 11) 11 m 6786 3 (by decide) (by decide) (hs 3 (by decide)))
    D3 B3 L3 D3ok B3ok rfl two3
  have h1 := stage3
  change Encloses _ _ _ next3 at h1
  rw [cut3] at h1
  have stage13 := advance h1 (by decide) hf 13 (by decide)
    (getSplit (g 11) 11 m 6786 13 (by decide) (by decide) (hs 13 (by decide)))
    D13 B13 L13 D13ok B13ok rfl two13
  have h2 := prune stage13 (by decide) 3 (by decide) B3 B3ok
  change Encloses _ _ _ prune13 at h2
  rw [cut13] at h2
  have stage29 := advance h2 (by decide) hf 29 (by decide)
    (getSplit (g 11) 11 m 6786 29 (by decide) (by decide) (hs 29 (by decide)))
    D29 B29 L29 D29ok B29ok rfl two29
  have h3 := stage29
  change Encloses _ _ _ next29 at h3
  rw [cut29] at h3
  obtain ⟨s,hs,_⟩ := h3 v hg
  exact List.not_mem_nil hs
end Joint.C11


namespace Joint

namespace C12

def D19 : List Mat := [
    ⟨⟨6,27,20⟩,⟨17,-9,6⟩,⟨3,4,-9⟩⟩,
    ⟨⟨6,27,-20⟩,⟨17,-9,-6⟩,⟨3,4,9⟩⟩,
    ⟨⟨6,-27,20⟩,⟨17,9,6⟩,⟨3,-4,-9⟩⟩,
    ⟨⟨6,-27,-20⟩,⟨17,9,-6⟩,⟨3,-4,9⟩⟩,
    ⟨⟨18,3,28⟩,⟨7,-21,-6⟩,⟨5,4,-7⟩⟩,
    ⟨⟨18,3,-28⟩,⟨7,-21,6⟩,⟨5,4,7⟩⟩,
    ⟨⟨18,-3,28⟩,⟨7,21,-6⟩,⟨5,-4,-7⟩⟩,
    ⟨⟨18,-3,-28⟩,⟨7,21,6⟩,⟨5,-4,7⟩⟩,
    ⟨⟨6,21,28⟩,⟨7,15,-18⟩,⟨7,-4,1⟩⟩,
    ⟨⟨6,21,-28⟩,⟨7,15,18⟩,⟨7,-4,-1⟩⟩,
    ⟨⟨6,-21,28⟩,⟨7,-15,-18⟩,⟨7,4,1⟩⟩,
    ⟨⟨6,-21,-28⟩,⟨7,-15,18⟩,⟨7,4,-1⟩⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma D19ok : D19.all (valid (g 12) (f 12) 19) = true := by decide +kernel

def B19 : List Mat := [
    ⟨⟨-7,-6,-24⟩,⟨4,17,-8⟩,⟨12,-6,-5⟩⟩,
    ⟨⟨-7,-6,24⟩,⟨4,17,8⟩,⟨12,-6,5⟩⟩,
    ⟨⟨-7,6,-24⟩,⟨4,-17,-8⟩,⟨12,6,-5⟩⟩,
    ⟨⟨-7,6,24⟩,⟨4,-17,8⟩,⟨12,6,5⟩⟩,
    ⟨⟨-17,0,-12⟩,⟨0,19,0⟩,⟨6,0,-17⟩⟩,
    ⟨⟨-17,0,12⟩,⟨0,19,0⟩,⟨6,0,17⟩⟩,
    ⟨⟨-19,0,0⟩,⟨0,13,16⟩,⟨0,12,-13⟩⟩,
    ⟨⟨-19,0,0⟩,⟨0,13,-16⟩,⟨0,12,13⟩⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma B19ok : B19.all (valid (g 12) (g 12) 19) = true := by decide +kernel

def L19 := bad (g 12) (2*12) 19 D19

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma two19 : L19.all (fun v => decide (2 ≤ (B19.filter (hits 19 v)).length)) = true := by decide +kernel

def next19 : List State := next 19 L19 B19 ([[]] : List State)

def table19 : List State := [
    [(19,⟨0,1,0⟩)],
    [(19,⟨0,1,5⟩)],
    [(19,⟨0,1,14⟩)],
    [(19,⟨1,0,0⟩)],
    [(19,⟨1,0,9⟩)],
    [(19,⟨1,0,10⟩)],
    [(19,⟨1,2,0⟩)],
    [(19,⟨1,3,6⟩)],
    [(19,⟨1,3,13⟩)],
    [(19,⟨1,4,8⟩)],
    [(19,⟨1,4,11⟩)],
    [(19,⟨1,5,3⟩)],
    [(19,⟨1,5,16⟩)],
    [(19,⟨1,8,3⟩)],
    [(19,⟨1,8,16⟩)],
    [(19,⟨1,9,3⟩)],
    [(19,⟨1,9,16⟩)],
    [(19,⟨1,10,3⟩)],
    [(19,⟨1,10,16⟩)],
    [(19,⟨1,11,3⟩)],
    [(19,⟨1,11,16⟩)],
    [(19,⟨1,14,3⟩)],
    [(19,⟨1,14,16⟩)],
    [(19,⟨1,15,8⟩)],
    [(19,⟨1,15,11⟩)],
    [(19,⟨1,16,6⟩)],
    [(19,⟨1,16,13⟩)],
    [(19,⟨1,17,0⟩)]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma cut19 : next19 = table19 := by decide +kernel

def D23 : List Mat := [
    ⟨⟨18,33,4⟩,⟨19,-15,-6⟩,⟨1,-2,13⟩⟩,
    ⟨⟨18,33,-4⟩,⟨19,-15,6⟩,⟨1,-2,-13⟩⟩,
    ⟨⟨18,-33,4⟩,⟨19,15,-6⟩,⟨1,2,13⟩⟩,
    ⟨⟨18,-33,-4⟩,⟨19,15,6⟩,⟨1,2,-13⟩⟩,
    ⟨⟨30,15,4⟩,⟨5,-9,-30⟩,⟨3,-10,5⟩⟩,
    ⟨⟨30,15,-4⟩,⟨5,-9,30⟩,⟨3,-10,-5⟩⟩,
    ⟨⟨30,-15,4⟩,⟨5,9,-30⟩,⟨3,10,5⟩⟩,
    ⟨⟨30,-15,-4⟩,⟨5,9,30⟩,⟨3,10,-5⟩⟩,
    ⟨⟨6,39,4⟩,⟨19,-3,-18⟩,⟨5,-2,11⟩⟩,
    ⟨⟨6,39,-4⟩,⟨19,-3,18⟩,⟨5,-2,-11⟩⟩,
    ⟨⟨6,-39,4⟩,⟨19,3,-18⟩,⟨5,2,11⟩⟩,
    ⟨⟨6,-39,-4⟩,⟨19,3,18⟩,⟨5,2,-11⟩⟩,
    ⟨⟨6,9,44⟩,⟨5,-27,6⟩,⟨9,2,-3⟩⟩,
    ⟨⟨6,9,-44⟩,⟨5,-27,-6⟩,⟨9,2,3⟩⟩,
    ⟨⟨6,-9,44⟩,⟨5,27,6⟩,⟨9,-2,-3⟩⟩,
    ⟨⟨6,-9,-44⟩,⟨5,27,-6⟩,⟨9,-2,3⟩⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma D23ok : D23.all (valid (g 12) (f 12) 23) = true := by decide +kernel

def B23 : List Mat := [
    ⟨⟨-5,-18,-24⟩,⟨12,11,-16⟩,⟨12,-12,7⟩⟩,
    ⟨⟨-5,-18,24⟩,⟨12,11,16⟩,⟨12,-12,-7⟩⟩,
    ⟨⟨-5,18,-24⟩,⟨12,-11,-16⟩,⟨12,12,7⟩⟩,
    ⟨⟨-5,18,24⟩,⟨12,-11,16⟩,⟨12,12,-7⟩⟩,
    ⟨⟨-19,-12,-12⟩,⟨8,-1,-24⟩,⟨6,-18,5⟩⟩,
    ⟨⟨-19,-12,12⟩,⟨8,-1,24⟩,⟨6,-18,-5⟩⟩,
    ⟨⟨-19,12,-12⟩,⟨8,1,-24⟩,⟨6,18,5⟩⟩,
    ⟨⟨-19,12,12⟩,⟨8,1,24⟩,⟨6,18,-5⟩⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma B23ok : B23.all (valid (g 12) (g 12) 23) = true := by decide +kernel

def L23 := bad (g 12) (2*12) 23 D23

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma two23 : L23.all (fun v => decide (2 ≤ (B23.filter (hits 23 v)).length)) = true := by decide +kernel

def next23 : List State := next 23 L23 B23 table19

def table23 : List State := [
    [(23,⟨0,1,5⟩),(19,⟨0,1,5⟩)],
    [(23,⟨0,1,18⟩),(19,⟨0,1,14⟩)],
    [(23,⟨1,11,19⟩),(19,⟨1,9,3⟩)],
    [(23,⟨1,11,4⟩),(19,⟨1,9,16⟩)],
    [(23,⟨1,12,19⟩),(19,⟨1,10,3⟩)],
    [(23,⟨1,12,4⟩),(19,⟨1,10,16⟩)]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma cut23 : next23 = table23 := by decide +kernel

def D43 : List Mat := [
    ⟨⟨42,51,20⟩,⟨31,-33,-18⟩,⟨1,-8,23⟩⟩,
    ⟨⟨42,51,-20⟩,⟨31,-33,18⟩,⟨1,-8,-23⟩⟩,
    ⟨⟨42,-51,20⟩,⟨31,33,-18⟩,⟨1,8,23⟩⟩,
    ⟨⟨42,-51,-20⟩,⟨31,33,18⟩,⟨1,8,-23⟩⟩,
    ⟨⟨18,27,76⟩,⟨41,-3,-18⟩,⟨1,-20,9⟩⟩,
    ⟨⟨18,27,-76⟩,⟨41,-3,18⟩,⟨1,-20,-9⟩⟩,
    ⟨⟨18,-27,76⟩,⟨41,3,-18⟩,⟨1,20,9⟩⟩,
    ⟨⟨18,-27,-76⟩,⟨41,3,18⟩,⟨1,20,-9⟩⟩,
    ⟨⟨6,45,68⟩,⟨41,-15,6⟩,⟨5,16,-15⟩⟩,
    ⟨⟨6,45,-68⟩,⟨41,-15,-6⟩,⟨5,16,15⟩⟩,
    ⟨⟨6,-45,68⟩,⟨41,15,6⟩,⟨5,-16,-15⟩⟩,
    ⟨⟨6,-45,-68⟩,⟨41,15,-6⟩,⟨5,-16,15⟩⟩,
    ⟨⟨18,69,20⟩,⟨31,-3,-42⟩,⟨11,-8,17⟩⟩,
    ⟨⟨18,69,-20⟩,⟨31,-3,42⟩,⟨11,-8,-17⟩⟩,
    ⟨⟨18,-69,20⟩,⟨31,3,-42⟩,⟨11,8,17⟩⟩,
    ⟨⟨18,-69,-20⟩,⟨31,3,42⟩,⟨11,8,-17⟩⟩,
    ⟨⟨30,27,68⟩,⟨7,45,-30⟩,⟨15,-8,-9⟩⟩,
    ⟨⟨30,27,-68⟩,⟨7,45,30⟩,⟨15,-8,9⟩⟩,
    ⟨⟨30,-27,68⟩,⟨7,-45,-30⟩,⟨15,8,-9⟩⟩,
    ⟨⟨30,-27,-68⟩,⟨7,-45,30⟩,⟨15,8,9⟩⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma D43ok : D43.all (valid (g 12) (f 12) 43) = true := by decide +kernel

def B43 : List Mat := [
    ⟨⟨-5,-48,-24⟩,⟨32,-11,16⟩,⟨12,12,-37⟩⟩,
    ⟨⟨-5,-48,24⟩,⟨32,-11,-16⟩,⟨12,12,37⟩⟩,
    ⟨⟨-5,48,-24⟩,⟨32,11,16⟩,⟨12,-12,-37⟩⟩,
    ⟨⟨-5,48,24⟩,⟨32,11,-16⟩,⟨12,-12,37⟩⟩,
    ⟨⟨-5,-6,-60⟩,⟨28,25,-8⟩,⟨18,-30,1⟩⟩,
    ⟨⟨-5,-6,60⟩,⟨28,25,8⟩,⟨18,-30,-1⟩⟩,
    ⟨⟨-5,6,-60⟩,⟨28,-25,-8⟩,⟨18,30,1⟩⟩,
    ⟨⟨-5,6,60⟩,⟨28,-25,8⟩,⟨18,30,-1⟩⟩,
    ⟨⟨-31,-30,-24⟩,⟨20,-7,-40⟩,⟨12,-30,19⟩⟩,
    ⟨⟨-31,-30,24⟩,⟨20,-7,40⟩,⟨12,-30,-19⟩⟩,
    ⟨⟨-31,30,-24⟩,⟨20,7,-40⟩,⟨12,30,19⟩⟩,
    ⟨⟨-31,30,24⟩,⟨20,7,40⟩,⟨12,30,-19⟩⟩,
    ⟨⟨-41,-12,-12⟩,⟨8,-5,-48⟩,⟨6,-36,7⟩⟩,
    ⟨⟨-41,-12,12⟩,⟨8,-5,48⟩,⟨6,-36,-7⟩⟩,
    ⟨⟨-41,12,-12⟩,⟨8,5,-48⟩,⟨6,36,7⟩⟩,
    ⟨⟨-41,12,12⟩,⟨8,5,48⟩,⟨6,36,-7⟩⟩,
    ⟨⟨-5,-42,-36⟩,⟨4,25,-40⟩,⟨30,-6,1⟩⟩,
    ⟨⟨-5,-42,36⟩,⟨4,25,40⟩,⟨30,-6,-1⟩⟩,
    ⟨⟨-5,42,-36⟩,⟨4,-25,-40⟩,⟨30,6,1⟩⟩,
    ⟨⟨-5,42,36⟩,⟨4,-25,40⟩,⟨30,6,-1⟩⟩,
    ⟨⟨-7,0,-60⟩,⟨0,43,0⟩,⟨30,0,-7⟩⟩,
    ⟨⟨-7,0,60⟩,⟨0,43,0⟩,⟨30,0,7⟩⟩,
    ⟨⟨-43,0,0⟩,⟨0,11,48⟩,⟨0,36,-11⟩⟩,
    ⟨⟨-43,0,0⟩,⟨0,11,-48⟩,⟨0,36,11⟩⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma B43ok : B43.all (valid (g 12) (g 12) 43) = true := by decide +kernel

def L43 := bad (g 12) (2*12) 43 D43

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma two43 : L43.all (fun v => decide (2 ≤ (B43.filter (hits 43 v)).length)) = true := by decide +kernel

def next43 : List State := next 43 L43 B43 table23

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma cut43 : next43 = [] := by decide +kernel

end C12
end Joint
namespace Joint.C12
lemma done (m : ℕ) (hs : ∀ p ∈ ([19, 23, 43] : List ℕ),
    ∃ s : ℕ, 0 < s ∧ s < p ∧ p ∣ 2*12*(m % 37582) + s^2)
    (v : V) (hg : (g 12).eval v = m) : ∃ y : V, (f 12).eval y = m := by
  by_contra! hf
  have h0 := beginCover (g 12) m
  have stage19 := advance h0 (by decide) hf 19 (by decide)
    (getSplit (g 12) 12 m 37582 19 (by decide) (by decide) (hs 19 (by decide)))
    D19 B19 L19 D19ok B19ok rfl two19
  have h1 := stage19
  change Encloses _ _ _ next19 at h1
  rw [cut19] at h1
  have stage23 := advance h1 (by decide) hf 23 (by decide)
    (getSplit (g 12) 12 m 37582 23 (by decide) (by decide) (hs 23 (by decide)))
    D23 B23 L23 D23ok B23ok rfl two23
  have h2 := stage23
  change Encloses _ _ _ next23 at h2
  rw [cut23] at h2
  have stage43 := advance h2 (by decide) hf 43 (by decide)
    (getSplit (g 12) 12 m 37582 43 (by decide) (by decide) (hs 43 (by decide)))
    D43 B43 L43 D43ok B43ok rfl two43
  have h3 := stage43
  change Encloses _ _ _ next43 at h3
  rw [cut43] at h3
  obtain ⟨s,hs,_⟩ := h3 v hg
  exact List.not_mem_nil hs
end Joint.C12


namespace Joint

namespace C13

def D17 : List Mat := [
    ⟨⟨17,0,0⟩,⟨0,14,-29⟩,⟨0,9,2⟩⟩,
    ⟨⟨10,3,30⟩,⟨6,-22,1⟩,⟨3,6,-8⟩⟩,
    ⟨⟨10,-3,-30⟩,⟨6,22,-1⟩,⟨3,-6,8⟩⟩,
    ⟨⟨7,28,-32⟩,⟨4,-18,-11⟩,⟨4,-1,6⟩⟩,
    ⟨⟨7,-28,32⟩,⟨4,18,11⟩,⟨4,1,-6⟩⟩,
    ⟨⟨3,36,-4⟩,⟨6,4,-25⟩,⟨4,-3,6⟩⟩,
    ⟨⟨3,-36,4⟩,⟨6,-4,25⟩,⟨4,3,-6⟩⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma D17ok : D17.all (valid (g 13) (f 13) 17) = true := by decide +kernel

def B17 : List Mat := [
    ⟨⟨-1,-32,-8⟩,⟨8,1,-4⟩,⟨4,-8,15⟩⟩,
    ⟨⟨-1,32,8⟩,⟨8,-1,4⟩,⟨4,8,-15⟩⟩,
    ⟨⟨-10,-23,30⟩,⟨5,-14,2⟩,⟨-2,-8,-11⟩⟩,
    ⟨⟨-10,23,-30⟩,⟨5,14,-2⟩,⟨-2,8,11⟩⟩,
    ⟨⟨-14,-19,18⟩,⟨3,-2,18⟩,⟨4,-14,7⟩⟩,
    ⟨⟨-14,19,-18⟩,⟨3,2,-18⟩,⟨4,14,-7⟩⟩,
    ⟨⟨-14,-7,-18⟩,⟨3,10,-18⟩,⟨-2,16,-5⟩⟩,
    ⟨⟨-14,7,18⟩,⟨3,-10,18⟩,⟨-2,-16,5⟩⟩,
    ⟨⟨-10,-29,22⟩,⟨3,-10,-10⟩,⟨-4,2,-15⟩⟩,
    ⟨⟨-10,29,-22⟩,⟨3,10,10⟩,⟨-4,-2,15⟩⟩,
    ⟨⟨-17,0,0⟩,⟨0,7,-20⟩,⟨0,-12,-7⟩⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma B17ok : B17.all (valid (g 13) (g 13) 17) = true := by decide +kernel

def L17 := bad (g 13) (2*13) 17 D17

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma two17 : L17.all (fun v => decide (2 ≤ (B17.filter (hits 17 v)).length)) = true := by decide +kernel

def next17 : List State := next 17 L17 B17 ([[]] : List State)

def table17 : List State := [
    [(17,⟨0,1,2⟩)],
    [(17,⟨0,1,7⟩)],
    [(17,⟨0,1,10⟩)],
    [(17,⟨0,1,13⟩)],
    [(17,⟨0,1,16⟩)],
    [(17,⟨1,0,2⟩)],
    [(17,⟨1,0,3⟩)],
    [(17,⟨1,0,14⟩)],
    [(17,⟨1,0,15⟩)],
    [(17,⟨1,1,1⟩)],
    [(17,⟨1,1,13⟩)],
    [(17,⟨1,2,0⟩)],
    [(17,⟨1,2,7⟩)],
    [(17,⟨1,3,3⟩)],
    [(17,⟨1,3,7⟩)],
    [(17,⟨1,3,10⟩)],
    [(17,⟨1,3,16⟩)],
    [(17,⟨1,4,3⟩)],
    [(17,⟨1,4,5⟩)],
    [(17,⟨1,4,11⟩)],
    [(17,⟨1,4,15⟩)],
    [(17,⟨1,5,7⟩)],
    [(17,⟨1,5,12⟩)],
    [(17,⟨1,5,13⟩)],
    [(17,⟨1,6,9⟩)],
    [(17,⟨1,6,12⟩)],
    [(17,⟨1,6,14⟩)],
    [(17,⟨1,7,4⟩)],
    [(17,⟨1,7,5⟩)],
    [(17,⟨1,7,8⟩)],
    [(17,⟨1,8,11⟩)],
    [(17,⟨1,8,13⟩)],
    [(17,⟨1,9,4⟩)],
    [(17,⟨1,9,6⟩)],
    [(17,⟨1,10,9⟩)],
    [(17,⟨1,10,12⟩)],
    [(17,⟨1,10,13⟩)],
    [(17,⟨1,11,3⟩)],
    [(17,⟨1,11,5⟩)],
    [(17,⟨1,11,8⟩)],
    [(17,⟨1,12,4⟩)],
    [(17,⟨1,12,5⟩)],
    [(17,⟨1,12,10⟩)],
    [(17,⟨1,13,2⟩)],
    [(17,⟨1,13,6⟩)],
    [(17,⟨1,13,12⟩)],
    [(17,⟨1,13,14⟩)],
    [(17,⟨1,14,1⟩)],
    [(17,⟨1,14,7⟩)],
    [(17,⟨1,14,10⟩)],
    [(17,⟨1,14,14⟩)],
    [(17,⟨1,15,0⟩)],
    [(17,⟨1,15,10⟩)],
    [(17,⟨1,16,4⟩)],
    [(17,⟨1,16,16⟩)]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma cut17 : next17 = table17 := by decide +kernel



def sweep (p : ℕ) (L : List V) (B : List Mat) (b : ℕ) (C : List State) : List State :=
  C.flatMap (fun s => choices p L (B.filter (possible p b s)) s)

lemma sweep_append (p : ℕ) (L : List V) (B : List Mat) (b : ℕ) (A C : List State) :
    sweep p L B b (A ++ C) = sweep p L B b A ++ sweep p L B b C :=
  List.flatMap_append



def D19 : List Mat := [
    ⟨⟨9,36,-4⟩,⟨6,-14,29⟩,⟨4,-3,-6⟩⟩,
    ⟨⟨9,-36,4⟩,⟨6,14,-29⟩,⟨4,3,6⟩⟩,
    ⟨⟨5,4,40⟩,⟨8,-24,7⟩,⟨4,7,-6⟩⟩,
    ⟨⟨5,-4,-40⟩,⟨8,24,-7⟩,⟨4,-7,6⟩⟩,
    ⟨⟨2,41,-6⟩,⟨4,6,-31⟩,⟨5,-2,4⟩⟩,
    ⟨⟨2,-41,6⟩,⟨4,-6,31⟩,⟨5,2,-4⟩⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma D19ok : D19.all (valid (g 13) (f 13) 19) = true := by decide +kernel

def B19 : List Mat := [
    ⟨⟨-2,-11,46⟩,⟨9,2,2⟩,⟨4,-16,3⟩⟩,
    ⟨⟨-2,11,-46⟩,⟨9,-2,-2⟩,⟨4,16,-3⟩⟩,
    ⟨⟨-6,-39,26⟩,⟨7,-2,14⟩,⟨-2,6,15⟩⟩,
    ⟨⟨-6,39,-26⟩,⟨7,2,-14⟩,⟨-2,-6,-15⟩⟩,
    ⟨⟨-17,-16,-4⟩,⟨4,-13,-8⟩,⟨2,-16,15⟩⟩,
    ⟨⟨-17,16,4⟩,⟨4,13,8⟩,⟨2,16,-15⟩⟩,
    ⟨⟨-15,-24,20⟩,⟨4,-5,20⟩,⟨-2,12,9⟩⟩,
    ⟨⟨-15,24,-20⟩,⟨4,5,-20⟩,⟨-2,-12,-9⟩⟩,
    ⟨⟨-11,-28,32⟩,⟨4,5,16⟩,⟨-4,14,3⟩⟩,
    ⟨⟨-11,28,-32⟩,⟨4,-5,-16⟩,⟨-4,-14,-3⟩⟩,
    ⟨⟨-2,-37,-6⟩,⟨1,-10,22⟩,⟨8,-4,5⟩⟩,
    ⟨⟨-2,37,6⟩,⟨1,10,-22⟩,⟨8,4,-5⟩⟩,
    ⟨⟨-18,-9,14⟩,⟨1,10,14⟩,⟨-2,18,-9⟩⟩,
    ⟨⟨-18,9,-14⟩,⟨1,-10,-14⟩,⟨-2,-18,9⟩⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma B19ok : B19.all (valid (g 13) (g 13) 19) = true := by decide +kernel



def L19 : List V := [⟨0,1,2⟩, ⟨0,1,5⟩, ⟨0,1,8⟩, ⟨0,1,11⟩, ⟨0,1,15⟩, ⟨0,1,16⟩, ⟨0,1,18⟩, ⟨1,0,4⟩, ⟨1,0,5⟩, ⟨1,0,9⟩, ⟨1,0,10⟩, ⟨1,0,14⟩, ⟨1,0,15⟩, ⟨1,1,1⟩, ⟨1,1,3⟩, ⟨1,1,6⟩, ⟨1,1,13⟩, ⟨1,2,0⟩, ⟨1,2,2⟩, ⟨1,2,12⟩, ⟨1,3,0⟩, ⟨1,3,2⟩, ⟨1,3,4⟩, ⟨1,3,10⟩, ⟨1,3,11⟩, ⟨1,3,16⟩, ⟨1,4,1⟩, ⟨1,4,12⟩, ⟨1,4,13⟩, ⟨1,4,16⟩, ⟨1,5,7⟩, ⟨1,5,8⟩, ⟨1,5,9⟩, ⟨1,5,10⟩, ⟨1,6,5⟩, ⟨1,6,7⟩, ⟨1,6,8⟩, ⟨1,6,15⟩, ⟨1,6,18⟩, ⟨1,7,1⟩, ⟨1,7,4⟩, ⟨1,7,10⟩, ⟨1,7,11⟩, ⟨1,8,1⟩, ⟨1,8,2⟩, ⟨1,8,6⟩, ⟨1,8,12⟩, ⟨1,8,16⟩, ⟨1,9,3⟩, ⟨1,9,5⟩, ⟨1,9,11⟩, ⟨1,9,14⟩, ⟨1,10,5⟩, ⟨1,10,8⟩, ⟨1,10,14⟩, ⟨1,10,16⟩, ⟨1,11,3⟩, ⟨1,11,7⟩, ⟨1,11,13⟩, ⟨1,11,17⟩, ⟨1,11,18⟩, ⟨1,12,8⟩, ⟨1,12,9⟩, ⟨1,12,15⟩, ⟨1,12,18⟩, ⟨1,13,1⟩, ⟨1,13,4⟩, ⟨1,13,11⟩, ⟨1,13,12⟩, ⟨1,13,14⟩, ⟨1,14,9⟩, ⟨1,14,10⟩, ⟨1,14,11⟩, ⟨1,14,12⟩, ⟨1,15,3⟩, ⟨1,15,6⟩, ⟨1,15,7⟩, ⟨1,15,18⟩, ⟨1,16,0⟩, ⟨1,16,3⟩, ⟨1,16,8⟩, ⟨1,16,9⟩, ⟨1,16,15⟩, ⟨1,16,17⟩, ⟨1,17,0⟩, ⟨1,17,7⟩, ⟨1,17,17⟩, ⟨1,18,6⟩, ⟨1,18,13⟩, ⟨1,18,16⟩, ⟨1,18,18⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma bad19 : bad (g 13) (2*13) 19 D19 = L19 := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma two19 : L19.all (fun v => decide (2 ≤ (B19.filter (hits 19 v)).length)) = true := by decide +kernel


def next19 : List State := next 19 L19 B19 table17

def bits19 : ℕ := eval% (mask 19 table17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma bits19eq : mask 19 table17 = bits19 := by decide +kernel


def old19_0 : List State := [[(17,⟨0,1,2⟩)],
    [(17,⟨0,1,7⟩)],
    [(17,⟨0,1,10⟩)],
    [(17,⟨0,1,13⟩)],
    [(17,⟨0,1,16⟩)]]


def res19_0 : List State := [[(19,⟨0,1,2⟩),(17,⟨0,1,2⟩)],
    [(19,⟨0,1,5⟩),(17,⟨0,1,2⟩)],
    [(19,⟨0,1,16⟩),(17,⟨0,1,2⟩)],
    [(19,⟨1,0,4⟩),(17,⟨0,1,2⟩)],
    [(19,⟨1,0,15⟩),(17,⟨0,1,2⟩)],
    [(19,⟨1,2,0⟩),(17,⟨0,1,2⟩)],
    [(19,⟨1,5,10⟩),(17,⟨0,1,2⟩)],
    [(19,⟨1,6,7⟩),(17,⟨0,1,2⟩)],
    [(19,⟨1,8,1⟩),(17,⟨0,1,2⟩)],
    [(19,⟨1,9,3⟩),(17,⟨0,1,2⟩)],
    [(19,⟨1,10,16⟩),(17,⟨0,1,2⟩)],
    [(19,⟨1,11,18⟩),(17,⟨0,1,2⟩)],
    [(19,⟨1,13,12⟩),(17,⟨0,1,2⟩)],
    [(19,⟨1,14,9⟩),(17,⟨0,1,2⟩)],
    [(19,⟨1,17,0⟩),(17,⟨0,1,2⟩)],
    [(19,⟨0,1,5⟩),(17,⟨0,1,7⟩)],
    [(19,⟨0,1,8⟩),(17,⟨0,1,7⟩)],
    [(19,⟨0,1,11⟩),(17,⟨0,1,7⟩)],
    [(19,⟨0,1,16⟩),(17,⟨0,1,7⟩)],
    [(19,⟨1,1,1⟩),(17,⟨0,1,7⟩)],
    [(19,⟨1,1,3⟩),(17,⟨0,1,7⟩)],
    [(19,⟨1,3,0⟩),(17,⟨0,1,7⟩)],
    [(19,⟨1,3,4⟩),(17,⟨0,1,7⟩)],
    [(19,⟨1,4,16⟩),(17,⟨0,1,7⟩)],
    [(19,⟨1,5,7⟩),(17,⟨0,1,7⟩)],
    [(19,⟨1,5,10⟩),(17,⟨0,1,7⟩)],
    [(19,⟨1,6,7⟩),(17,⟨0,1,7⟩)],
    [(19,⟨1,6,15⟩),(17,⟨0,1,7⟩)],
    [(19,⟨1,7,4⟩),(17,⟨0,1,7⟩)],
    [(19,⟨1,7,11⟩),(17,⟨0,1,7⟩)],
    [(19,⟨1,8,2⟩),(17,⟨0,1,7⟩)],
    [(19,⟨1,11,17⟩),(17,⟨0,1,7⟩)],
    [(19,⟨1,12,8⟩),(17,⟨0,1,7⟩)],
    [(19,⟨1,12,15⟩),(17,⟨0,1,7⟩)],
    [(19,⟨1,13,4⟩),(17,⟨0,1,7⟩)],
    [(19,⟨1,13,12⟩),(17,⟨0,1,7⟩)],
    [(19,⟨1,14,9⟩),(17,⟨0,1,7⟩)],
    [(19,⟨1,14,12⟩),(17,⟨0,1,7⟩)],
    [(19,⟨1,15,3⟩),(17,⟨0,1,7⟩)],
    [(19,⟨1,16,0⟩),(17,⟨0,1,7⟩)],
    [(19,⟨1,16,15⟩),(17,⟨0,1,7⟩)],
    [(19,⟨1,18,16⟩),(17,⟨0,1,7⟩)],
    [(19,⟨1,18,18⟩),(17,⟨0,1,7⟩)],
    [(19,⟨0,1,2⟩),(17,⟨0,1,10⟩)],
    [(19,⟨0,1,11⟩),(17,⟨0,1,10⟩)],
    [(19,⟨1,7,10⟩),(17,⟨0,1,10⟩)],
    [(19,⟨1,9,14⟩),(17,⟨0,1,10⟩)],
    [(19,⟨1,10,5⟩),(17,⟨0,1,10⟩)],
    [(19,⟨1,12,9⟩),(17,⟨0,1,10⟩)],
    [(19,⟨0,1,15⟩),(17,⟨0,1,13⟩)],
    [(19,⟨0,1,18⟩),(17,⟨0,1,13⟩)],
    [(19,⟨1,5,9⟩),(17,⟨0,1,13⟩)],
    [(19,⟨1,8,16⟩),(17,⟨0,1,13⟩)],
    [(19,⟨1,11,3⟩),(17,⟨0,1,13⟩)],
    [(19,⟨1,14,10⟩),(17,⟨0,1,13⟩)],
    [(19,⟨0,1,2⟩),(17,⟨0,1,16⟩)],
    [(19,⟨0,1,8⟩),(17,⟨0,1,16⟩)],
    [(19,⟨0,1,11⟩),(17,⟨0,1,16⟩)],
    [(19,⟨0,1,15⟩),(17,⟨0,1,16⟩)],
    [(19,⟨1,0,9⟩),(17,⟨0,1,16⟩)],
    [(19,⟨1,0,10⟩),(17,⟨0,1,16⟩)],
    [(19,⟨1,1,6⟩),(17,⟨0,1,16⟩)],
    [(19,⟨1,2,2⟩),(17,⟨0,1,16⟩)],
    [(19,⟨1,3,10⟩),(17,⟨0,1,16⟩)],
    [(19,⟨1,4,12⟩),(17,⟨0,1,16⟩)],
    [(19,⟨1,5,7⟩),(17,⟨0,1,16⟩)],
    [(19,⟨1,5,8⟩),(17,⟨0,1,16⟩)],
    [(19,⟨1,6,5⟩),(17,⟨0,1,16⟩)],
    [(19,⟨1,7,10⟩),(17,⟨0,1,16⟩)],
    [(19,⟨1,8,2⟩),(17,⟨0,1,16⟩)],
    [(19,⟨1,8,12⟩),(17,⟨0,1,16⟩)],
    [(19,⟨1,9,14⟩),(17,⟨0,1,16⟩)],
    [(19,⟨1,10,5⟩),(17,⟨0,1,16⟩)],
    [(19,⟨1,11,7⟩),(17,⟨0,1,16⟩)],
    [(19,⟨1,11,17⟩),(17,⟨0,1,16⟩)],
    [(19,⟨1,12,9⟩),(17,⟨0,1,16⟩)],
    [(19,⟨1,13,14⟩),(17,⟨0,1,16⟩)],
    [(19,⟨1,14,11⟩),(17,⟨0,1,16⟩)],
    [(19,⟨1,14,12⟩),(17,⟨0,1,16⟩)],
    [(19,⟨1,15,7⟩),(17,⟨0,1,16⟩)],
    [(19,⟨1,16,9⟩),(17,⟨0,1,16⟩)],
    [(19,⟨1,17,17⟩),(17,⟨0,1,16⟩)],
    [(19,⟨1,18,13⟩),(17,⟨0,1,16⟩)]]


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma gain19_0 : sweep 19 L19 B19 bits19 old19_0 = res19_0 := by decide +kernel


def old19_5 : List State := [[(17,⟨1,0,2⟩)],
    [(17,⟨1,0,3⟩)],
    [(17,⟨1,0,14⟩)],
    [(17,⟨1,0,15⟩)],
    [(17,⟨1,1,1⟩)]]


def res19_5 : List State := [[(19,⟨0,1,15⟩),(17,⟨1,0,2⟩)],
    [(19,⟨1,0,10⟩),(17,⟨1,0,2⟩)],
    [(19,⟨1,0,14⟩),(17,⟨1,0,2⟩)],
    [(19,⟨1,5,8⟩),(17,⟨1,0,2⟩)],
    [(19,⟨1,5,9⟩),(17,⟨1,0,2⟩)],
    [(19,⟨1,6,5⟩),(17,⟨1,0,2⟩)],
    [(19,⟨1,6,8⟩),(17,⟨1,0,2⟩)],
    [(19,⟨1,9,14⟩),(17,⟨1,0,2⟩)],
    [(19,⟨1,11,3⟩),(17,⟨1,0,2⟩)],
    [(19,⟨1,13,1⟩),(17,⟨1,0,2⟩)],
    [(19,⟨1,14,12⟩),(17,⟨1,0,2⟩)],
    [(19,⟨1,15,7⟩),(17,⟨1,0,2⟩)],
    [(19,⟨1,16,9⟩),(17,⟨1,0,2⟩)],
    [(19,⟨1,17,17⟩),(17,⟨1,0,2⟩)],
    [(19,⟨1,18,13⟩),(17,⟨1,0,2⟩)],
    [(19,⟨0,1,2⟩),(17,⟨1,0,3⟩)],
    [(19,⟨1,0,10⟩),(17,⟨1,0,3⟩)],
    [(19,⟨1,0,15⟩),(17,⟨1,0,3⟩)],
    [(19,⟨1,1,6⟩),(17,⟨1,0,3⟩)],
    [(19,⟨1,3,2⟩),(17,⟨1,0,3⟩)],
    [(19,⟨1,4,1⟩),(17,⟨1,0,3⟩)],
    [(19,⟨1,4,16⟩),(17,⟨1,0,3⟩)],
    [(19,⟨1,7,11⟩),(17,⟨1,0,3⟩)],
    [(19,⟨1,8,16⟩),(17,⟨1,0,3⟩)],
    [(19,⟨1,9,3⟩),(17,⟨1,0,3⟩)],
    [(19,⟨1,9,14⟩),(17,⟨1,0,3⟩)],
    [(19,⟨1,10,8⟩),(17,⟨1,0,3⟩)],
    [(19,⟨1,11,13⟩),(17,⟨1,0,3⟩)],
    [(19,⟨1,11,18⟩),(17,⟨1,0,3⟩)],
    [(19,⟨1,12,9⟩),(17,⟨1,0,3⟩)],
    [(19,⟨1,13,11⟩),(17,⟨1,0,3⟩)],
    [(19,⟨1,14,9⟩),(17,⟨1,0,3⟩)],
    [(19,⟨1,15,7⟩),(17,⟨1,0,3⟩)],
    [(19,⟨1,16,3⟩),(17,⟨1,0,3⟩)],
    [(19,⟨1,17,0⟩),(17,⟨1,0,3⟩)],
    [(19,⟨1,17,7⟩),(17,⟨1,0,3⟩)],
    [(19,⟨0,1,2⟩),(17,⟨1,0,14⟩)],
    [(19,⟨1,0,4⟩),(17,⟨1,0,14⟩)],
    [(19,⟨1,0,9⟩),(17,⟨1,0,14⟩)],
    [(19,⟨1,2,0⟩),(17,⟨1,0,14⟩)],
    [(19,⟨1,2,12⟩),(17,⟨1,0,14⟩)],
    [(19,⟨1,3,16⟩),(17,⟨1,0,14⟩)],
    [(19,⟨1,4,12⟩),(17,⟨1,0,14⟩)],
    [(19,⟨1,5,10⟩),(17,⟨1,0,14⟩)],
    [(19,⟨1,6,8⟩),(17,⟨1,0,14⟩)],
    [(19,⟨1,7,10⟩),(17,⟨1,0,14⟩)],
    [(19,⟨1,8,1⟩),(17,⟨1,0,14⟩)],
    [(19,⟨1,8,6⟩),(17,⟨1,0,14⟩)],
    [(19,⟨1,9,11⟩),(17,⟨1,0,14⟩)],
    [(19,⟨1,10,5⟩),(17,⟨1,0,14⟩)],
    [(19,⟨1,10,16⟩),(17,⟨1,0,14⟩)],
    [(19,⟨1,11,3⟩),(17,⟨1,0,14⟩)],
    [(19,⟨1,12,8⟩),(17,⟨1,0,14⟩)],
    [(19,⟨1,15,3⟩),(17,⟨1,0,14⟩)],
    [(19,⟨1,15,18⟩),(17,⟨1,0,14⟩)],
    [(19,⟨1,16,17⟩),(17,⟨1,0,14⟩)],
    [(19,⟨1,18,13⟩),(17,⟨1,0,14⟩)],
    [(19,⟨0,1,15⟩),(17,⟨1,0,15⟩)],
    [(19,⟨1,0,5⟩),(17,⟨1,0,15⟩)],
    [(19,⟨1,0,9⟩),(17,⟨1,0,15⟩)],
    [(19,⟨1,1,6⟩),(17,⟨1,0,15⟩)],
    [(19,⟨1,2,2⟩),(17,⟨1,0,15⟩)],
    [(19,⟨1,3,10⟩),(17,⟨1,0,15⟩)],
    [(19,⟨1,4,12⟩),(17,⟨1,0,15⟩)],
    [(19,⟨1,5,7⟩),(17,⟨1,0,15⟩)],
    [(19,⟨1,6,18⟩),(17,⟨1,0,15⟩)],
    [(19,⟨1,8,16⟩),(17,⟨1,0,15⟩)],
    [(19,⟨1,10,5⟩),(17,⟨1,0,15⟩)],
    [(19,⟨1,13,11⟩),(17,⟨1,0,15⟩)],
    [(19,⟨1,13,14⟩),(17,⟨1,0,15⟩)],
    [(19,⟨1,14,10⟩),(17,⟨1,0,15⟩)],
    [(19,⟨1,14,11⟩),(17,⟨1,0,15⟩)],
    [(19,⟨0,1,8⟩),(17,⟨1,1,1⟩)],
    [(19,⟨0,1,11⟩),(17,⟨1,1,1⟩)],
    [(19,⟨1,0,9⟩),(17,⟨1,1,1⟩)],
    [(19,⟨1,1,1⟩),(17,⟨1,1,1⟩)],
    [(19,⟨1,4,16⟩),(17,⟨1,1,1⟩)],
    [(19,⟨1,5,7⟩),(17,⟨1,1,1⟩)],
    [(19,⟨1,5,8⟩),(17,⟨1,1,1⟩)],
    [(19,⟨1,8,2⟩),(17,⟨1,1,1⟩)],
    [(19,⟨1,11,17⟩),(17,⟨1,1,1⟩)],
    [(19,⟨1,12,18⟩),(17,⟨1,1,1⟩)],
    [(19,⟨1,13,4⟩),(17,⟨1,1,1⟩)],
    [(19,⟨1,13,14⟩),(17,⟨1,1,1⟩)],
    [(19,⟨1,14,12⟩),(17,⟨1,1,1⟩)],
    [(19,⟨1,16,0⟩),(17,⟨1,1,1⟩)],
    [(19,⟨1,17,17⟩),(17,⟨1,1,1⟩)]]


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma gain19_5 : sweep 19 L19 B19 bits19 old19_5 = res19_5 := by decide +kernel


def old19_10 : List State := [[(17,⟨1,1,13⟩)],
    [(17,⟨1,2,0⟩)],
    [(17,⟨1,2,7⟩)],
    [(17,⟨1,3,3⟩)],
    [(17,⟨1,3,7⟩)]]


def res19_10 : List State := [[(19,⟨0,1,11⟩),(17,⟨1,1,13⟩)],
    [(19,⟨1,0,10⟩),(17,⟨1,1,13⟩)],
    [(19,⟨1,1,1⟩),(17,⟨1,1,13⟩)],
    [(19,⟨1,2,2⟩),(17,⟨1,1,13⟩)],
    [(19,⟨1,3,4⟩),(17,⟨1,1,13⟩)],
    [(19,⟨1,4,16⟩),(17,⟨1,1,13⟩)],
    [(19,⟨1,5,7⟩),(17,⟨1,1,13⟩)],
    [(19,⟨1,7,11⟩),(17,⟨1,1,13⟩)],
    [(19,⟨1,10,8⟩),(17,⟨1,1,13⟩)],
    [(19,⟨1,11,17⟩),(17,⟨1,1,13⟩)],
    [(19,⟨1,14,9⟩),(17,⟨1,1,13⟩)],
    [(19,⟨1,14,11⟩),(17,⟨1,1,13⟩)],
    [(19,⟨1,16,0⟩),(17,⟨1,1,13⟩)],
    [(19,⟨1,16,3⟩),(17,⟨1,1,13⟩)],
    [(19,⟨1,18,16⟩),(17,⟨1,1,13⟩)],
    [(19,⟨0,1,2⟩),(17,⟨1,2,0⟩)],
    [(19,⟨0,1,11⟩),(17,⟨1,2,0⟩)],
    [(19,⟨1,0,9⟩),(17,⟨1,2,0⟩)],
    [(19,⟨1,0,14⟩),(17,⟨1,2,0⟩)],
    [(19,⟨1,2,12⟩),(17,⟨1,2,0⟩)],
    [(19,⟨1,4,12⟩),(17,⟨1,2,0⟩)],
    [(19,⟨1,5,8⟩),(17,⟨1,2,0⟩)],
    [(19,⟨1,6,8⟩),(17,⟨1,2,0⟩)],
    [(19,⟨1,7,10⟩),(17,⟨1,2,0⟩)],
    [(19,⟨1,8,2⟩),(17,⟨1,2,0⟩)],
    [(19,⟨1,9,14⟩),(17,⟨1,2,0⟩)],
    [(19,⟨1,10,5⟩),(17,⟨1,2,0⟩)],
    [(19,⟨1,11,3⟩),(17,⟨1,2,0⟩)],
    [(19,⟨1,11,7⟩),(17,⟨1,2,0⟩)],
    [(19,⟨1,12,9⟩),(17,⟨1,2,0⟩)],
    [(19,⟨1,13,1⟩),(17,⟨1,2,0⟩)],
    [(19,⟨1,14,12⟩),(17,⟨1,2,0⟩)],
    [(19,⟨1,16,9⟩),(17,⟨1,2,0⟩)],
    [(19,⟨1,16,17⟩),(17,⟨1,2,0⟩)],
    [(19,⟨1,17,17⟩),(17,⟨1,2,0⟩)],
    [(19,⟨1,18,13⟩),(17,⟨1,2,0⟩)],
    [(19,⟨1,1,6⟩),(17,⟨1,2,7⟩)],
    [(19,⟨1,4,1⟩),(17,⟨1,2,7⟩)],
    [(19,⟨1,8,16⟩),(17,⟨1,2,7⟩)],
    [(19,⟨1,13,11⟩),(17,⟨1,2,7⟩)],
    [(19,⟨1,16,3⟩),(17,⟨1,2,7⟩)],
    [(19,⟨1,17,0⟩),(17,⟨1,2,7⟩)],
    [(19,⟨1,0,9⟩),(17,⟨1,3,3⟩)],
    [(19,⟨1,2,12⟩),(17,⟨1,3,3⟩)],
    [(19,⟨1,3,4⟩),(17,⟨1,3,3⟩)],
    [(19,⟨1,4,12⟩),(17,⟨1,3,3⟩)],
    [(19,⟨1,9,5⟩),(17,⟨1,3,3⟩)],
    [(19,⟨1,10,5⟩),(17,⟨1,3,3⟩)],
    [(19,⟨1,11,3⟩),(17,⟨1,3,3⟩)],
    [(19,⟨1,15,6⟩),(17,⟨1,3,3⟩)],
    [(19,⟨1,16,17⟩),(17,⟨1,3,3⟩)],
    [(19,⟨1,17,0⟩),(17,⟨1,3,3⟩)],
    [(19,⟨0,1,18⟩),(17,⟨1,3,7⟩)],
    [(19,⟨1,0,14⟩),(17,⟨1,3,7⟩)],
    [(19,⟨1,1,3⟩),(17,⟨1,3,7⟩)],
    [(19,⟨1,10,14⟩),(17,⟨1,3,7⟩)],
    [(19,⟨1,13,1⟩),(17,⟨1,3,7⟩)],
    [(19,⟨1,14,12⟩),(17,⟨1,3,7⟩)],
    [(19,⟨1,15,18⟩),(17,⟨1,3,7⟩)],
    [(19,⟨1,16,15⟩),(17,⟨1,3,7⟩)],
    [(19,⟨1,17,7⟩),(17,⟨1,3,7⟩)],
    [(19,⟨1,18,6⟩),(17,⟨1,3,7⟩)]]


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma gain19_10 : sweep 19 L19 B19 bits19 old19_10 = res19_10 := by decide +kernel


def old19_15 : List State := [[(17,⟨1,3,10⟩)],
    [(17,⟨1,3,16⟩)],
    [(17,⟨1,4,3⟩)],
    [(17,⟨1,4,5⟩)],
    [(17,⟨1,4,11⟩)]]


def res19_15 : List State := [[(19,⟨0,1,11⟩),(17,⟨1,3,10⟩)],
    [(19,⟨1,0,14⟩),(17,⟨1,3,10⟩)],
    [(19,⟨1,1,3⟩),(17,⟨1,3,10⟩)],
    [(19,⟨1,2,12⟩),(17,⟨1,3,10⟩)],
    [(19,⟨1,3,0⟩),(17,⟨1,3,10⟩)],
    [(19,⟨1,5,10⟩),(17,⟨1,3,10⟩)],
    [(19,⟨1,8,2⟩),(17,⟨1,3,10⟩)],
    [(19,⟨1,8,6⟩),(17,⟨1,3,10⟩)],
    [(19,⟨1,12,8⟩),(17,⟨1,3,10⟩)],
    [(19,⟨1,13,1⟩),(17,⟨1,3,10⟩)],
    [(19,⟨1,14,12⟩),(17,⟨1,3,10⟩)],
    [(19,⟨1,15,3⟩),(17,⟨1,3,10⟩)],
    [(19,⟨1,15,18⟩),(17,⟨1,3,10⟩)],
    [(19,⟨1,16,15⟩),(17,⟨1,3,10⟩)],
    [(19,⟨1,18,18⟩),(17,⟨1,3,10⟩)],
    [(19,⟨0,1,2⟩),(17,⟨1,3,16⟩)],
    [(19,⟨0,1,11⟩),(17,⟨1,3,16⟩)],
    [(19,⟨1,0,10⟩),(17,⟨1,3,16⟩)],
    [(19,⟨1,0,15⟩),(17,⟨1,3,16⟩)],
    [(19,⟨1,1,1⟩),(17,⟨1,3,16⟩)],
    [(19,⟨1,1,6⟩),(17,⟨1,3,16⟩)],
    [(19,⟨1,2,2⟩),(17,⟨1,3,16⟩)],
    [(19,⟨1,3,10⟩),(17,⟨1,3,16⟩)],
    [(19,⟨1,4,16⟩),(17,⟨1,3,16⟩)],
    [(19,⟨1,5,7⟩),(17,⟨1,3,16⟩)],
    [(19,⟨1,7,10⟩),(17,⟨1,3,16⟩)],
    [(19,⟨1,8,12⟩),(17,⟨1,3,16⟩)],
    [(19,⟨1,9,3⟩),(17,⟨1,3,16⟩)],
    [(19,⟨1,9,14⟩),(17,⟨1,3,16⟩)],
    [(19,⟨1,10,5⟩),(17,⟨1,3,16⟩)],
    [(19,⟨1,10,8⟩),(17,⟨1,3,16⟩)],
    [(19,⟨1,11,17⟩),(17,⟨1,3,16⟩)],
    [(19,⟨1,12,9⟩),(17,⟨1,3,16⟩)],
    [(19,⟨1,14,11⟩),(17,⟨1,3,16⟩)],
    [(19,⟨1,15,7⟩),(17,⟨1,3,16⟩)],
    [(19,⟨1,16,0⟩),(17,⟨1,3,16⟩)],
    [(19,⟨1,0,14⟩),(17,⟨1,4,3⟩)],
    [(19,⟨1,1,3⟩),(17,⟨1,4,3⟩)],
    [(19,⟨1,2,0⟩),(17,⟨1,4,3⟩)],
    [(19,⟨1,3,16⟩),(17,⟨1,4,3⟩)],
    [(19,⟨1,5,8⟩),(17,⟨1,4,3⟩)],
    [(19,⟨1,6,8⟩),(17,⟨1,4,3⟩)],
    [(19,⟨1,9,14⟩),(17,⟨1,4,3⟩)],
    [(19,⟨1,11,3⟩),(17,⟨1,4,3⟩)],
    [(19,⟨1,13,1⟩),(17,⟨1,4,3⟩)],
    [(19,⟨1,14,12⟩),(17,⟨1,4,3⟩)],
    [(19,⟨1,15,18⟩),(17,⟨1,4,3⟩)],
    [(19,⟨1,16,9⟩),(17,⟨1,4,3⟩)],
    [(19,⟨1,16,15⟩),(17,⟨1,4,3⟩)],
    [(19,⟨1,17,17⟩),(17,⟨1,4,3⟩)],
    [(19,⟨1,18,13⟩),(17,⟨1,4,3⟩)],
    [(19,⟨0,1,5⟩),(17,⟨1,4,5⟩)],
    [(19,⟨0,1,16⟩),(17,⟨1,4,5⟩)],
    [(19,⟨1,0,9⟩),(17,⟨1,4,5⟩)],
    [(19,⟨1,1,1⟩),(17,⟨1,4,5⟩)],
    [(19,⟨1,3,4⟩),(17,⟨1,4,5⟩)],
    [(19,⟨1,3,16⟩),(17,⟨1,4,5⟩)],
    [(19,⟨1,5,10⟩),(17,⟨1,4,5⟩)],
    [(19,⟨1,6,7⟩),(17,⟨1,4,5⟩)],
    [(19,⟨1,9,11⟩),(17,⟨1,4,5⟩)],
    [(19,⟨1,12,8⟩),(17,⟨1,4,5⟩)],
    [(19,⟨1,12,18⟩),(17,⟨1,4,5⟩)],
    [(19,⟨1,13,12⟩),(17,⟨1,4,5⟩)],
    [(19,⟨1,14,9⟩),(17,⟨1,4,5⟩)],
    [(19,⟨1,15,3⟩),(17,⟨1,4,5⟩)],
    [(19,⟨1,15,6⟩),(17,⟨1,4,5⟩)],
    [(19,⟨0,1,2⟩),(17,⟨1,4,11⟩)],
    [(19,⟨1,0,4⟩),(17,⟨1,4,11⟩)],
    [(19,⟨1,0,10⟩),(17,⟨1,4,11⟩)],
    [(19,⟨1,1,6⟩),(17,⟨1,4,11⟩)],
    [(19,⟨1,3,2⟩),(17,⟨1,4,11⟩)],
    [(19,⟨1,7,1⟩),(17,⟨1,4,11⟩)],
    [(19,⟨1,8,16⟩),(17,⟨1,4,11⟩)],
    [(19,⟨1,9,14⟩),(17,⟨1,4,11⟩)],
    [(19,⟨1,10,16⟩),(17,⟨1,4,11⟩)],
    [(19,⟨1,12,9⟩),(17,⟨1,4,11⟩)],
    [(19,⟨1,13,11⟩),(17,⟨1,4,11⟩)],
    [(19,⟨1,15,7⟩),(17,⟨1,4,11⟩)],
    [(19,⟨1,16,8⟩),(17,⟨1,4,11⟩)],
    [(19,⟨1,17,7⟩),(17,⟨1,4,11⟩)],
    [(19,⟨1,18,18⟩),(17,⟨1,4,11⟩)]]


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma gain19_15 : sweep 19 L19 B19 bits19 old19_15 = res19_15 := by decide +kernel


def old19_20 : List State := [[(17,⟨1,4,15⟩)],
    [(17,⟨1,5,7⟩)],
    [(17,⟨1,5,12⟩)],
    [(17,⟨1,5,13⟩)],
    [(17,⟨1,6,9⟩)]]


def res19_20 : List State := [[(19,⟨0,1,8⟩),(17,⟨1,4,15⟩)],
    [(19,⟨0,1,11⟩),(17,⟨1,4,15⟩)],
    [(19,⟨1,0,14⟩),(17,⟨1,4,15⟩)],
    [(19,⟨1,1,1⟩),(17,⟨1,4,15⟩)],
    [(19,⟨1,1,13⟩),(17,⟨1,4,15⟩)],
    [(19,⟨1,2,12⟩),(17,⟨1,4,15⟩)],
    [(19,⟨1,3,11⟩),(17,⟨1,4,15⟩)],
    [(19,⟨1,4,16⟩),(17,⟨1,4,15⟩)],
    [(19,⟨1,5,7⟩),(17,⟨1,4,15⟩)],
    [(19,⟨1,8,2⟩),(17,⟨1,4,15⟩)],
    [(19,⟨1,11,17⟩),(17,⟨1,4,15⟩)],
    [(19,⟨1,13,1⟩),(17,⟨1,4,15⟩)],
    [(19,⟨1,13,4⟩),(17,⟨1,4,15⟩)],
    [(19,⟨1,14,12⟩),(17,⟨1,4,15⟩)],
    [(19,⟨1,16,0⟩),(17,⟨1,4,15⟩)],
    [(19,⟨0,1,5⟩),(17,⟨1,5,7⟩)],
    [(19,⟨0,1,16⟩),(17,⟨1,5,7⟩)],
    [(19,⟨1,1,1⟩),(17,⟨1,5,7⟩)],
    [(19,⟨1,2,12⟩),(17,⟨1,5,7⟩)],
    [(19,⟨1,3,4⟩),(17,⟨1,5,7⟩)],
    [(19,⟨1,3,11⟩),(17,⟨1,5,7⟩)],
    [(19,⟨1,5,10⟩),(17,⟨1,5,7⟩)],
    [(19,⟨1,6,7⟩),(17,⟨1,5,7⟩)],
    [(19,⟨1,8,6⟩),(17,⟨1,5,7⟩)],
    [(19,⟨1,9,5⟩),(17,⟨1,5,7⟩)],
    [(19,⟨1,12,8⟩),(17,⟨1,5,7⟩)],
    [(19,⟨1,13,12⟩),(17,⟨1,5,7⟩)],
    [(19,⟨1,14,9⟩),(17,⟨1,5,7⟩)],
    [(19,⟨1,15,3⟩),(17,⟨1,5,7⟩)],
    [(19,⟨1,15,18⟩),(17,⟨1,5,7⟩)],
    [(19,⟨1,0,5⟩),(17,⟨1,5,12⟩)],
    [(19,⟨1,0,9⟩),(17,⟨1,5,12⟩)],
    [(19,⟨1,3,4⟩),(17,⟨1,5,12⟩)],
    [(19,⟨1,4,1⟩),(17,⟨1,5,12⟩)],
    [(19,⟨1,5,7⟩),(17,⟨1,5,12⟩)],
    [(19,⟨1,6,18⟩),(17,⟨1,5,12⟩)],
    [(19,⟨1,13,14⟩),(17,⟨1,5,12⟩)],
    [(19,⟨1,14,10⟩),(17,⟨1,5,12⟩)],
    [(19,⟨1,15,6⟩),(17,⟨1,5,12⟩)],
    [(19,⟨1,18,16⟩),(17,⟨1,5,12⟩)],
    [(19,⟨0,1,2⟩),(17,⟨1,5,13⟩)],
    [(19,⟨1,0,4⟩),(17,⟨1,5,13⟩)],
    [(19,⟨1,2,0⟩),(17,⟨1,5,13⟩)],
    [(19,⟨1,5,10⟩),(17,⟨1,5,13⟩)],
    [(19,⟨1,8,1⟩),(17,⟨1,5,13⟩)],
    [(19,⟨1,9,14⟩),(17,⟨1,5,13⟩)],
    [(19,⟨1,10,16⟩),(17,⟨1,5,13⟩)],
    [(19,⟨1,12,9⟩),(17,⟨1,5,13⟩)],
    [(19,⟨1,16,15⟩),(17,⟨1,5,13⟩)],
    [(19,⟨1,18,18⟩),(17,⟨1,5,13⟩)],
    [(19,⟨0,1,2⟩),(17,⟨1,6,9⟩)],
    [(19,⟨1,0,4⟩),(17,⟨1,6,9⟩)],
    [(19,⟨1,0,9⟩),(17,⟨1,6,9⟩)],
    [(19,⟨1,4,12⟩),(17,⟨1,6,9⟩)],
    [(19,⟨1,7,10⟩),(17,⟨1,6,9⟩)],
    [(19,⟨1,9,11⟩),(17,⟨1,6,9⟩)],
    [(19,⟨1,10,5⟩),(17,⟨1,6,9⟩)],
    [(19,⟨1,10,16⟩),(17,⟨1,6,9⟩)],
    [(19,⟨1,15,3⟩),(17,⟨1,6,9⟩)],
    [(19,⟨1,18,13⟩),(17,⟨1,6,9⟩)]]


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma gain19_20 : sweep 19 L19 B19 bits19 old19_20 = res19_20 := by decide +kernel


def old19_25 : List State := [[(17,⟨1,6,12⟩)],
    [(17,⟨1,6,14⟩)],
    [(17,⟨1,7,4⟩)],
    [(17,⟨1,7,5⟩)],
    [(17,⟨1,7,8⟩)]]


def res19_25 : List State := [[(19,⟨1,0,10⟩),(17,⟨1,6,12⟩)],
    [(19,⟨1,3,2⟩),(17,⟨1,6,12⟩)],
    [(19,⟨1,8,16⟩),(17,⟨1,6,12⟩)],
    [(19,⟨1,9,14⟩),(17,⟨1,6,12⟩)],
    [(19,⟨1,15,7⟩),(17,⟨1,6,12⟩)],
    [(19,⟨1,17,7⟩),(17,⟨1,6,12⟩)],
    [(19,⟨0,1,5⟩),(17,⟨1,6,14⟩)],
    [(19,⟨0,1,8⟩),(17,⟨1,6,14⟩)],
    [(19,⟨0,1,11⟩),(17,⟨1,6,14⟩)],
    [(19,⟨0,1,16⟩),(17,⟨1,6,14⟩)],
    [(19,⟨1,0,14⟩),(17,⟨1,6,14⟩)],
    [(19,⟨1,1,1⟩),(17,⟨1,6,14⟩)],
    [(19,⟨1,1,3⟩),(17,⟨1,6,14⟩)],
    [(19,⟨1,1,13⟩),(17,⟨1,6,14⟩)],
    [(19,⟨1,2,12⟩),(17,⟨1,6,14⟩)],
    [(19,⟨1,3,0⟩),(17,⟨1,6,14⟩)],
    [(19,⟨1,3,4⟩),(17,⟨1,6,14⟩)],
    [(19,⟨1,3,11⟩),(17,⟨1,6,14⟩)],
    [(19,⟨1,4,16⟩),(17,⟨1,6,14⟩)],
    [(19,⟨1,5,7⟩),(17,⟨1,6,14⟩)],
    [(19,⟨1,5,10⟩),(17,⟨1,6,14⟩)],
    [(19,⟨1,6,7⟩),(17,⟨1,6,14⟩)],
    [(19,⟨1,6,15⟩),(17,⟨1,6,14⟩)],
    [(19,⟨1,7,4⟩),(17,⟨1,6,14⟩)],
    [(19,⟨1,7,11⟩),(17,⟨1,6,14⟩)],
    [(19,⟨1,8,2⟩),(17,⟨1,6,14⟩)],
    [(19,⟨1,8,6⟩),(17,⟨1,6,14⟩)],
    [(19,⟨1,9,5⟩),(17,⟨1,6,14⟩)],
    [(19,⟨1,11,17⟩),(17,⟨1,6,14⟩)],
    [(19,⟨1,12,8⟩),(17,⟨1,6,14⟩)],
    [(19,⟨1,12,15⟩),(17,⟨1,6,14⟩)],
    [(19,⟨1,13,1⟩),(17,⟨1,6,14⟩)],
    [(19,⟨1,13,4⟩),(17,⟨1,6,14⟩)],
    [(19,⟨1,13,12⟩),(17,⟨1,6,14⟩)],
    [(19,⟨1,14,9⟩),(17,⟨1,6,14⟩)],
    [(19,⟨1,14,12⟩),(17,⟨1,6,14⟩)],
    [(19,⟨1,15,3⟩),(17,⟨1,6,14⟩)],
    [(19,⟨1,15,18⟩),(17,⟨1,6,14⟩)],
    [(19,⟨1,16,0⟩),(17,⟨1,6,14⟩)],
    [(19,⟨1,16,15⟩),(17,⟨1,6,14⟩)],
    [(19,⟨1,18,16⟩),(17,⟨1,6,14⟩)],
    [(19,⟨1,18,18⟩),(17,⟨1,6,14⟩)],
    [(19,⟨1,1,13⟩),(17,⟨1,7,4⟩)],
    [(19,⟨1,2,2⟩),(17,⟨1,7,4⟩)],
    [(19,⟨1,2,12⟩),(17,⟨1,7,4⟩)],
    [(19,⟨1,3,4⟩),(17,⟨1,7,4⟩)],
    [(19,⟨1,5,7⟩),(17,⟨1,7,4⟩)],
    [(19,⟨1,5,9⟩),(17,⟨1,7,4⟩)],
    [(19,⟨1,9,5⟩),(17,⟨1,7,4⟩)],
    [(19,⟨1,14,11⟩),(17,⟨1,7,4⟩)],
    [(19,⟨1,16,3⟩),(17,⟨1,7,4⟩)],
    [(19,⟨1,18,16⟩),(17,⟨1,7,4⟩)],
    [(19,⟨0,1,11⟩),(17,⟨1,7,5⟩)],
    [(19,⟨1,0,5⟩),(17,⟨1,7,5⟩)],
    [(19,⟨1,1,1⟩),(17,⟨1,7,5⟩)],
    [(19,⟨1,3,4⟩),(17,⟨1,7,5⟩)],
    [(19,⟨1,4,1⟩),(17,⟨1,7,5⟩)],
    [(19,⟨1,4,16⟩),(17,⟨1,7,5⟩)],
    [(19,⟨1,5,7⟩),(17,⟨1,7,5⟩)],
    [(19,⟨1,6,18⟩),(17,⟨1,7,5⟩)],
    [(19,⟨1,7,11⟩),(17,⟨1,7,5⟩)],
    [(19,⟨1,11,13⟩),(17,⟨1,7,5⟩)],
    [(19,⟨1,11,17⟩),(17,⟨1,7,5⟩)],
    [(19,⟨1,14,9⟩),(17,⟨1,7,5⟩)],
    [(19,⟨1,16,0⟩),(17,⟨1,7,5⟩)],
    [(19,⟨1,17,7⟩),(17,⟨1,7,5⟩)],
    [(19,⟨1,18,16⟩),(17,⟨1,7,5⟩)],
    [(19,⟨0,1,15⟩),(17,⟨1,7,8⟩)],
    [(19,⟨1,0,10⟩),(17,⟨1,7,8⟩)],
    [(19,⟨1,3,2⟩),(17,⟨1,7,8⟩)],
    [(19,⟨1,5,8⟩),(17,⟨1,7,8⟩)],
    [(19,⟨1,6,5⟩),(17,⟨1,7,8⟩)],
    [(19,⟨1,8,16⟩),(17,⟨1,7,8⟩)],
    [(19,⟨1,9,14⟩),(17,⟨1,7,8⟩)],
    [(19,⟨1,14,10⟩),(17,⟨1,7,8⟩)],
    [(19,⟨1,14,12⟩),(17,⟨1,7,8⟩)],
    [(19,⟨1,15,7⟩),(17,⟨1,7,8⟩)],
    [(19,⟨1,16,9⟩),(17,⟨1,7,8⟩)],
    [(19,⟨1,17,7⟩),(17,⟨1,7,8⟩)],
    [(19,⟨1,17,17⟩),(17,⟨1,7,8⟩)],
    [(19,⟨1,18,6⟩),(17,⟨1,7,8⟩)],
    [(19,⟨1,18,13⟩),(17,⟨1,7,8⟩)]]


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma gain19_25 : sweep 19 L19 B19 bits19 old19_25 = res19_25 := by decide +kernel


def old19_30 : List State := [[(17,⟨1,8,11⟩)],
    [(17,⟨1,8,13⟩)],
    [(17,⟨1,9,4⟩)],
    [(17,⟨1,9,6⟩)],
    [(17,⟨1,10,9⟩)]]


def res19_30 : List State := [[(19,⟨0,1,8⟩),(17,⟨1,8,11⟩)],
    [(19,⟨0,1,11⟩),(17,⟨1,8,11⟩)],
    [(19,⟨1,0,10⟩),(17,⟨1,8,11⟩)],
    [(19,⟨1,0,14⟩),(17,⟨1,8,11⟩)],
    [(19,⟨1,1,1⟩),(17,⟨1,8,11⟩)],
    [(19,⟨1,1,13⟩),(17,⟨1,8,11⟩)],
    [(19,⟨1,2,2⟩),(17,⟨1,8,11⟩)],
    [(19,⟨1,2,12⟩),(17,⟨1,8,11⟩)],
    [(19,⟨1,3,11⟩),(17,⟨1,8,11⟩)],
    [(19,⟨1,4,16⟩),(17,⟨1,8,11⟩)],
    [(19,⟨1,5,7⟩),(17,⟨1,8,11⟩)],
    [(19,⟨1,5,9⟩),(17,⟨1,8,11⟩)],
    [(19,⟨1,6,5⟩),(17,⟨1,8,11⟩)],
    [(19,⟨1,8,2⟩),(17,⟨1,8,11⟩)],
    [(19,⟨1,10,8⟩),(17,⟨1,8,11⟩)],
    [(19,⟨1,11,17⟩),(17,⟨1,8,11⟩)],
    [(19,⟨1,13,1⟩),(17,⟨1,8,11⟩)],
    [(19,⟨1,13,4⟩),(17,⟨1,8,11⟩)],
    [(19,⟨1,14,11⟩),(17,⟨1,8,11⟩)],
    [(19,⟨1,14,12⟩),(17,⟨1,8,11⟩)],
    [(19,⟨1,16,0⟩),(17,⟨1,8,11⟩)],
    [(19,⟨0,1,5⟩),(17,⟨1,8,13⟩)],
    [(19,⟨0,1,16⟩),(17,⟨1,8,13⟩)],
    [(19,⟨1,1,1⟩),(17,⟨1,8,13⟩)],
    [(19,⟨1,2,12⟩),(17,⟨1,8,13⟩)],
    [(19,⟨1,3,4⟩),(17,⟨1,8,13⟩)],
    [(19,⟨1,3,11⟩),(17,⟨1,8,13⟩)],
    [(19,⟨1,5,10⟩),(17,⟨1,8,13⟩)],
    [(19,⟨1,6,7⟩),(17,⟨1,8,13⟩)],
    [(19,⟨1,8,6⟩),(17,⟨1,8,13⟩)],
    [(19,⟨1,9,5⟩),(17,⟨1,8,13⟩)],
    [(19,⟨1,12,8⟩),(17,⟨1,8,13⟩)],
    [(19,⟨1,13,12⟩),(17,⟨1,8,13⟩)],
    [(19,⟨1,14,9⟩),(17,⟨1,8,13⟩)],
    [(19,⟨1,15,3⟩),(17,⟨1,8,13⟩)],
    [(19,⟨1,15,18⟩),(17,⟨1,8,13⟩)],
    [(19,⟨0,1,5⟩),(17,⟨1,9,4⟩)],
    [(19,⟨0,1,16⟩),(17,⟨1,9,4⟩)],
    [(19,⟨1,4,1⟩),(17,⟨1,9,4⟩)],
    [(19,⟨1,4,16⟩),(17,⟨1,9,4⟩)],
    [(19,⟨1,5,10⟩),(17,⟨1,9,4⟩)],
    [(19,⟨1,6,7⟩),(17,⟨1,9,4⟩)],
    [(19,⟨1,7,11⟩),(17,⟨1,9,4⟩)],
    [(19,⟨1,10,14⟩),(17,⟨1,9,4⟩)],
    [(19,⟨1,11,13⟩),(17,⟨1,9,4⟩)],
    [(19,⟨1,13,12⟩),(17,⟨1,9,4⟩)],
    [(19,⟨1,14,9⟩),(17,⟨1,9,4⟩)],
    [(19,⟨1,16,8⟩),(17,⟨1,9,4⟩)],
    [(19,⟨1,16,15⟩),(17,⟨1,9,4⟩)],
    [(19,⟨1,17,7⟩),(17,⟨1,9,4⟩)],
    [(19,⟨1,18,18⟩),(17,⟨1,9,4⟩)],
    [(19,⟨0,1,8⟩),(17,⟨1,9,6⟩)],
    [(19,⟨0,1,11⟩),(17,⟨1,9,6⟩)],
    [(19,⟨1,0,5⟩),(17,⟨1,9,6⟩)],
    [(19,⟨1,0,9⟩),(17,⟨1,9,6⟩)],
    [(19,⟨1,3,0⟩),(17,⟨1,9,6⟩)],
    [(19,⟨1,5,7⟩),(17,⟨1,9,6⟩)],
    [(19,⟨1,5,8⟩),(17,⟨1,9,6⟩)],
    [(19,⟨1,6,15⟩),(17,⟨1,9,6⟩)],
    [(19,⟨1,6,18⟩),(17,⟨1,9,6⟩)],
    [(19,⟨1,8,2⟩),(17,⟨1,9,6⟩)],
    [(19,⟨1,9,11⟩),(17,⟨1,9,6⟩)],
    [(19,⟨1,11,17⟩),(17,⟨1,9,6⟩)],
    [(19,⟨1,13,14⟩),(17,⟨1,9,6⟩)],
    [(19,⟨1,14,10⟩),(17,⟨1,9,6⟩)],
    [(19,⟨1,14,12⟩),(17,⟨1,9,6⟩)],
    [(19,⟨1,15,3⟩),(17,⟨1,9,6⟩)],
    [(19,⟨1,16,8⟩),(17,⟨1,9,6⟩)],
    [(19,⟨1,17,7⟩),(17,⟨1,9,6⟩)],
    [(19,⟨1,17,17⟩),(17,⟨1,9,6⟩)],
    [(19,⟨1,18,6⟩),(17,⟨1,9,6⟩)],
    [(19,⟨1,18,18⟩),(17,⟨1,9,6⟩)],
    [(19,⟨0,1,15⟩),(17,⟨1,10,9⟩)],
    [(19,⟨1,0,9⟩),(17,⟨1,10,9⟩)],
    [(19,⟨1,1,6⟩),(17,⟨1,10,9⟩)],
    [(19,⟨1,1,13⟩),(17,⟨1,10,9⟩)],
    [(19,⟨1,2,2⟩),(17,⟨1,10,9⟩)],
    [(19,⟨1,2,12⟩),(17,⟨1,10,9⟩)],
    [(19,⟨1,3,10⟩),(17,⟨1,10,9⟩)],
    [(19,⟨1,4,12⟩),(17,⟨1,10,9⟩)],
    [(19,⟨1,5,7⟩),(17,⟨1,10,9⟩)],
    [(19,⟨1,5,9⟩),(17,⟨1,10,9⟩)],
    [(19,⟨1,10,5⟩),(17,⟨1,10,9⟩)],
    [(19,⟨1,11,3⟩),(17,⟨1,10,9⟩)],
    [(19,⟨1,13,14⟩),(17,⟨1,10,9⟩)],
    [(19,⟨1,14,11⟩),(17,⟨1,10,9⟩)],
    [(19,⟨1,16,17⟩),(17,⟨1,10,9⟩)]]


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma gain19_30 : sweep 19 L19 B19 bits19 old19_30 = res19_30 := by decide +kernel


def old19_35 : List State := [[(17,⟨1,10,12⟩)],
    [(17,⟨1,10,13⟩)],
    [(17,⟨1,11,3⟩)],
    [(17,⟨1,11,5⟩)],
    [(17,⟨1,11,8⟩)]]


def res19_35 : List State := [[(19,⟨0,1,11⟩),(17,⟨1,10,12⟩)],
    [(19,⟨1,0,14⟩),(17,⟨1,10,12⟩)],
    [(19,⟨1,1,3⟩),(17,⟨1,10,12⟩)],
    [(19,⟨1,2,12⟩),(17,⟨1,10,12⟩)],
    [(19,⟨1,3,0⟩),(17,⟨1,10,12⟩)],
    [(19,⟨1,5,10⟩),(17,⟨1,10,12⟩)],
    [(19,⟨1,8,2⟩),(17,⟨1,10,12⟩)],
    [(19,⟨1,8,6⟩),(17,⟨1,10,12⟩)],
    [(19,⟨1,12,8⟩),(17,⟨1,10,12⟩)],
    [(19,⟨1,13,1⟩),(17,⟨1,10,12⟩)],
    [(19,⟨1,14,12⟩),(17,⟨1,10,12⟩)],
    [(19,⟨1,15,3⟩),(17,⟨1,10,12⟩)],
    [(19,⟨1,15,18⟩),(17,⟨1,10,12⟩)],
    [(19,⟨1,16,15⟩),(17,⟨1,10,12⟩)],
    [(19,⟨1,18,18⟩),(17,⟨1,10,12⟩)],
    [(19,⟨1,1,3⟩),(17,⟨1,10,13⟩)],
    [(19,⟨1,3,16⟩),(17,⟨1,10,13⟩)],
    [(19,⟨1,5,8⟩),(17,⟨1,10,13⟩)],
    [(19,⟨1,10,14⟩),(17,⟨1,10,13⟩)],
    [(19,⟨1,14,10⟩),(17,⟨1,10,13⟩)],
    [(19,⟨1,14,12⟩),(17,⟨1,10,13⟩)],
    [(19,⟨1,16,15⟩),(17,⟨1,10,13⟩)],
    [(19,⟨1,17,7⟩),(17,⟨1,10,13⟩)],
    [(19,⟨1,17,17⟩),(17,⟨1,10,13⟩)],
    [(19,⟨1,18,6⟩),(17,⟨1,10,13⟩)],
    [(19,⟨0,1,5⟩),(17,⟨1,11,3⟩)],
    [(19,⟨0,1,8⟩),(17,⟨1,11,3⟩)],
    [(19,⟨0,1,11⟩),(17,⟨1,11,3⟩)],
    [(19,⟨0,1,16⟩),(17,⟨1,11,3⟩)],
    [(19,⟨1,0,5⟩),(17,⟨1,11,3⟩)],
    [(19,⟨1,1,1⟩),(17,⟨1,11,3⟩)],
    [(19,⟨1,1,3⟩),(17,⟨1,11,3⟩)],
    [(19,⟨1,3,0⟩),(17,⟨1,11,3⟩)],
    [(19,⟨1,3,4⟩),(17,⟨1,11,3⟩)],
    [(19,⟨1,4,1⟩),(17,⟨1,11,3⟩)],
    [(19,⟨1,4,16⟩),(17,⟨1,11,3⟩)],
    [(19,⟨1,5,7⟩),(17,⟨1,11,3⟩)],
    [(19,⟨1,5,10⟩),(17,⟨1,11,3⟩)],
    [(19,⟨1,6,7⟩),(17,⟨1,11,3⟩)],
    [(19,⟨1,6,15⟩),(17,⟨1,11,3⟩)],
    [(19,⟨1,6,18⟩),(17,⟨1,11,3⟩)],
    [(19,⟨1,7,4⟩),(17,⟨1,11,3⟩)],
    [(19,⟨1,7,11⟩),(17,⟨1,11,3⟩)],
    [(19,⟨1,8,2⟩),(17,⟨1,11,3⟩)],
    [(19,⟨1,10,14⟩),(17,⟨1,11,3⟩)],
    [(19,⟨1,11,13⟩),(17,⟨1,11,3⟩)],
    [(19,⟨1,11,17⟩),(17,⟨1,11,3⟩)],
    [(19,⟨1,12,8⟩),(17,⟨1,11,3⟩)],
    [(19,⟨1,12,15⟩),(17,⟨1,11,3⟩)],
    [(19,⟨1,13,4⟩),(17,⟨1,11,3⟩)],
    [(19,⟨1,13,12⟩),(17,⟨1,11,3⟩)],
    [(19,⟨1,14,9⟩),(17,⟨1,11,3⟩)],
    [(19,⟨1,14,12⟩),(17,⟨1,11,3⟩)],
    [(19,⟨1,15,3⟩),(17,⟨1,11,3⟩)],
    [(19,⟨1,16,0⟩),(17,⟨1,11,3⟩)],
    [(19,⟨1,16,8⟩),(17,⟨1,11,3⟩)],
    [(19,⟨1,16,15⟩),(17,⟨1,11,3⟩)],
    [(19,⟨1,17,7⟩),(17,⟨1,11,3⟩)],
    [(19,⟨1,18,6⟩),(17,⟨1,11,3⟩)],
    [(19,⟨1,18,16⟩),(17,⟨1,11,3⟩)],
    [(19,⟨1,18,18⟩),(17,⟨1,11,3⟩)],
    [(19,⟨1,0,9⟩),(17,⟨1,11,5⟩)],
    [(19,⟨1,2,12⟩),(17,⟨1,11,5⟩)],
    [(19,⟨1,4,12⟩),(17,⟨1,11,5⟩)],
    [(19,⟨1,10,5⟩),(17,⟨1,11,5⟩)],
    [(19,⟨1,11,3⟩),(17,⟨1,11,5⟩)],
    [(19,⟨1,16,17⟩),(17,⟨1,11,5⟩)],
    [(19,⟨0,1,2⟩),(17,⟨1,11,8⟩)],
    [(19,⟨1,0,10⟩),(17,⟨1,11,8⟩)],
    [(19,⟨1,0,15⟩),(17,⟨1,11,8⟩)],
    [(19,⟨1,1,6⟩),(17,⟨1,11,8⟩)],
    [(19,⟨1,4,16⟩),(17,⟨1,11,8⟩)],
    [(19,⟨1,9,3⟩),(17,⟨1,11,8⟩)],
    [(19,⟨1,9,14⟩),(17,⟨1,11,8⟩)],
    [(19,⟨1,10,8⟩),(17,⟨1,11,8⟩)],
    [(19,⟨1,12,9⟩),(17,⟨1,11,8⟩)],
    [(19,⟨1,15,7⟩),(17,⟨1,11,8⟩)]]


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma gain19_35 : sweep 19 L19 B19 bits19 old19_35 = res19_35 := by decide +kernel


def old19_40 : List State := [[(17,⟨1,12,4⟩)],
    [(17,⟨1,12,5⟩)],
    [(17,⟨1,12,10⟩)],
    [(17,⟨1,13,2⟩)],
    [(17,⟨1,13,6⟩)]]


def res19_40 : List State := [[(19,⟨0,1,2⟩),(17,⟨1,12,4⟩)],
    [(19,⟨1,0,15⟩),(17,⟨1,12,4⟩)],
    [(19,⟨1,1,1⟩),(17,⟨1,12,4⟩)],
    [(19,⟨1,3,4⟩),(17,⟨1,12,4⟩)],
    [(19,⟨1,7,10⟩),(17,⟨1,12,4⟩)],
    [(19,⟨1,9,3⟩),(17,⟨1,12,4⟩)],
    [(19,⟨1,10,5⟩),(17,⟨1,12,4⟩)],
    [(19,⟨1,11,18⟩),(17,⟨1,12,4⟩)],
    [(19,⟨1,14,9⟩),(17,⟨1,12,4⟩)],
    [(19,⟨1,17,0⟩),(17,⟨1,12,4⟩)],
    [(19,⟨1,0,10⟩),(17,⟨1,12,5⟩)],
    [(19,⟨1,0,14⟩),(17,⟨1,12,5⟩)],
    [(19,⟨1,1,3⟩),(17,⟨1,12,5⟩)],
    [(19,⟨1,4,13⟩),(17,⟨1,12,5⟩)],
    [(19,⟨1,5,9⟩),(17,⟨1,12,5⟩)],
    [(19,⟨1,6,5⟩),(17,⟨1,12,5⟩)],
    [(19,⟨1,13,1⟩),(17,⟨1,12,5⟩)],
    [(19,⟨1,14,12⟩),(17,⟨1,12,5⟩)],
    [(19,⟨1,15,18⟩),(17,⟨1,12,5⟩)],
    [(19,⟨1,16,15⟩),(17,⟨1,12,5⟩)],
    [(19,⟨0,1,5⟩),(17,⟨1,12,10⟩)],
    [(19,⟨0,1,16⟩),(17,⟨1,12,10⟩)],
    [(19,⟨1,4,1⟩),(17,⟨1,12,10⟩)],
    [(19,⟨1,4,16⟩),(17,⟨1,12,10⟩)],
    [(19,⟨1,5,10⟩),(17,⟨1,12,10⟩)],
    [(19,⟨1,6,7⟩),(17,⟨1,12,10⟩)],
    [(19,⟨1,7,11⟩),(17,⟨1,12,10⟩)],
    [(19,⟨1,10,14⟩),(17,⟨1,12,10⟩)],
    [(19,⟨1,11,13⟩),(17,⟨1,12,10⟩)],
    [(19,⟨1,13,12⟩),(17,⟨1,12,10⟩)],
    [(19,⟨1,14,9⟩),(17,⟨1,12,10⟩)],
    [(19,⟨1,16,8⟩),(17,⟨1,12,10⟩)],
    [(19,⟨1,16,15⟩),(17,⟨1,12,10⟩)],
    [(19,⟨1,17,7⟩),(17,⟨1,12,10⟩)],
    [(19,⟨1,18,18⟩),(17,⟨1,12,10⟩)],
    [(19,⟨0,1,8⟩),(17,⟨1,13,2⟩)],
    [(19,⟨0,1,11⟩),(17,⟨1,13,2⟩)],
    [(19,⟨1,0,5⟩),(17,⟨1,13,2⟩)],
    [(19,⟨1,3,0⟩),(17,⟨1,13,2⟩)],
    [(19,⟨1,5,7⟩),(17,⟨1,13,2⟩)],
    [(19,⟨1,6,15⟩),(17,⟨1,13,2⟩)],
    [(19,⟨1,6,18⟩),(17,⟨1,13,2⟩)],
    [(19,⟨1,8,2⟩),(17,⟨1,13,2⟩)],
    [(19,⟨1,11,17⟩),(17,⟨1,13,2⟩)],
    [(19,⟨1,14,12⟩),(17,⟨1,13,2⟩)],
    [(19,⟨1,15,3⟩),(17,⟨1,13,2⟩)],
    [(19,⟨1,16,8⟩),(17,⟨1,13,2⟩)],
    [(19,⟨1,17,7⟩),(17,⟨1,13,2⟩)],
    [(19,⟨1,18,6⟩),(17,⟨1,13,2⟩)],
    [(19,⟨1,18,18⟩),(17,⟨1,13,2⟩)],
    [(19,⟨0,1,2⟩),(17,⟨1,13,6⟩)],
    [(19,⟨1,0,9⟩),(17,⟨1,13,6⟩)],
    [(19,⟨1,0,15⟩),(17,⟨1,13,6⟩)],
    [(19,⟨1,1,1⟩),(17,⟨1,13,6⟩)],
    [(19,⟨1,2,12⟩),(17,⟨1,13,6⟩)],
    [(19,⟨1,3,11⟩),(17,⟨1,13,6⟩)],
    [(19,⟨1,4,12⟩),(17,⟨1,13,6⟩)],
    [(19,⟨1,6,8⟩),(17,⟨1,13,6⟩)],
    [(19,⟨1,7,10⟩),(17,⟨1,13,6⟩)],
    [(19,⟨1,9,3⟩),(17,⟨1,13,6⟩)],
    [(19,⟨1,10,5⟩),(17,⟨1,13,6⟩)],
    [(19,⟨1,11,3⟩),(17,⟨1,13,6⟩)],
    [(19,⟨1,12,18⟩),(17,⟨1,13,6⟩)],
    [(19,⟨1,16,17⟩),(17,⟨1,13,6⟩)],
    [(19,⟨1,18,13⟩),(17,⟨1,13,6⟩)]]


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma gain19_40 : sweep 19 L19 B19 bits19 old19_40 = res19_40 := by decide +kernel


def old19_45 : List State := [[(17,⟨1,13,12⟩)],
    [(17,⟨1,13,14⟩)],
    [(17,⟨1,14,1⟩)],
    [(17,⟨1,14,7⟩)],
    [(17,⟨1,14,10⟩)]]


def res19_45 : List State := [[(19,⟨0,1,5⟩),(17,⟨1,13,12⟩)],
    [(19,⟨0,1,16⟩),(17,⟨1,13,12⟩)],
    [(19,⟨1,0,10⟩),(17,⟨1,13,12⟩)],
    [(19,⟨1,4,13⟩),(17,⟨1,13,12⟩)],
    [(19,⟨1,4,16⟩),(17,⟨1,13,12⟩)],
    [(19,⟨1,5,10⟩),(17,⟨1,13,12⟩)],
    [(19,⟨1,6,7⟩),(17,⟨1,13,12⟩)],
    [(19,⟨1,7,1⟩),(17,⟨1,13,12⟩)],
    [(19,⟨1,7,11⟩),(17,⟨1,13,12⟩)],
    [(19,⟨1,10,8⟩),(17,⟨1,13,12⟩)],
    [(19,⟨1,13,12⟩),(17,⟨1,13,12⟩)],
    [(19,⟨1,14,9⟩),(17,⟨1,13,12⟩)],
    [(19,⟨1,16,3⟩),(17,⟨1,13,12⟩)],
    [(19,⟨1,16,15⟩),(17,⟨1,13,12⟩)],
    [(19,⟨1,18,18⟩),(17,⟨1,13,12⟩)],
    [(19,⟨1,0,5⟩),(17,⟨1,13,14⟩)],
    [(19,⟨1,1,6⟩),(17,⟨1,13,14⟩)],
    [(19,⟨1,2,2⟩),(17,⟨1,13,14⟩)],
    [(19,⟨1,3,4⟩),(17,⟨1,13,14⟩)],
    [(19,⟨1,3,10⟩),(17,⟨1,13,14⟩)],
    [(19,⟨1,4,1⟩),(17,⟨1,13,14⟩)],
    [(19,⟨1,5,7⟩),(17,⟨1,13,14⟩)],
    [(19,⟨1,6,18⟩),(17,⟨1,13,14⟩)],
    [(19,⟨1,8,16⟩),(17,⟨1,13,14⟩)],
    [(19,⟨1,10,5⟩),(17,⟨1,13,14⟩)],
    [(19,⟨1,13,11⟩),(17,⟨1,13,14⟩)],
    [(19,⟨1,14,11⟩),(17,⟨1,13,14⟩)],
    [(19,⟨1,16,3⟩),(17,⟨1,13,14⟩)],
    [(19,⟨1,17,0⟩),(17,⟨1,13,14⟩)],
    [(19,⟨1,18,16⟩),(17,⟨1,13,14⟩)],
    [(19,⟨0,1,2⟩),(17,⟨1,14,1⟩)],
    [(19,⟨0,1,11⟩),(17,⟨1,14,1⟩)],
    [(19,⟨1,0,4⟩),(17,⟨1,14,1⟩)],
    [(19,⟨1,0,9⟩),(17,⟨1,14,1⟩)],
    [(19,⟨1,3,0⟩),(17,⟨1,14,1⟩)],
    [(19,⟨1,4,12⟩),(17,⟨1,14,1⟩)],
    [(19,⟨1,5,8⟩),(17,⟨1,14,1⟩)],
    [(19,⟨1,7,10⟩),(17,⟨1,14,1⟩)],
    [(19,⟨1,8,2⟩),(17,⟨1,14,1⟩)],
    [(19,⟨1,9,11⟩),(17,⟨1,14,1⟩)],
    [(19,⟨1,9,14⟩),(17,⟨1,14,1⟩)],
    [(19,⟨1,10,5⟩),(17,⟨1,14,1⟩)],
    [(19,⟨1,10,16⟩),(17,⟨1,14,1⟩)],
    [(19,⟨1,11,7⟩),(17,⟨1,14,1⟩)],
    [(19,⟨1,12,9⟩),(17,⟨1,14,1⟩)],
    [(19,⟨1,14,12⟩),(17,⟨1,14,1⟩)],
    [(19,⟨1,15,3⟩),(17,⟨1,14,1⟩)],
    [(19,⟨1,16,9⟩),(17,⟨1,14,1⟩)],
    [(19,⟨1,17,17⟩),(17,⟨1,14,1⟩)],
    [(19,⟨1,18,13⟩),(17,⟨1,14,1⟩)],
    [(19,⟨1,18,18⟩),(17,⟨1,14,1⟩)],
    [(19,⟨0,1,11⟩),(17,⟨1,14,7⟩)],
    [(19,⟨1,0,5⟩),(17,⟨1,14,7⟩)],
    [(19,⟨1,1,1⟩),(17,⟨1,14,7⟩)],
    [(19,⟨1,3,4⟩),(17,⟨1,14,7⟩)],
    [(19,⟨1,4,1⟩),(17,⟨1,14,7⟩)],
    [(19,⟨1,4,16⟩),(17,⟨1,14,7⟩)],
    [(19,⟨1,5,7⟩),(17,⟨1,14,7⟩)],
    [(19,⟨1,6,18⟩),(17,⟨1,14,7⟩)],
    [(19,⟨1,7,11⟩),(17,⟨1,14,7⟩)],
    [(19,⟨1,11,13⟩),(17,⟨1,14,7⟩)],
    [(19,⟨1,11,17⟩),(17,⟨1,14,7⟩)],
    [(19,⟨1,14,9⟩),(17,⟨1,14,7⟩)],
    [(19,⟨1,16,0⟩),(17,⟨1,14,7⟩)],
    [(19,⟨1,17,7⟩),(17,⟨1,14,7⟩)],
    [(19,⟨1,18,16⟩),(17,⟨1,14,7⟩)],
    [(19,⟨0,1,18⟩),(17,⟨1,14,10⟩)],
    [(19,⟨1,0,5⟩),(17,⟨1,14,10⟩)],
    [(19,⟨1,1,13⟩),(17,⟨1,14,10⟩)],
    [(19,⟨1,2,12⟩),(17,⟨1,14,10⟩)],
    [(19,⟨1,3,4⟩),(17,⟨1,14,10⟩)],
    [(19,⟨1,4,1⟩),(17,⟨1,14,10⟩)],
    [(19,⟨1,5,7⟩),(17,⟨1,14,10⟩)],
    [(19,⟨1,6,18⟩),(17,⟨1,14,10⟩)],
    [(19,⟨1,9,5⟩),(17,⟨1,14,10⟩)],
    [(19,⟨1,18,16⟩),(17,⟨1,14,10⟩)]]


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma gain19_45 : sweep 19 L19 B19 bits19 old19_45 = res19_45 := by decide +kernel


def old19_50 : List State := [[(17,⟨1,14,14⟩)],
    [(17,⟨1,15,0⟩)],
    [(17,⟨1,15,10⟩)],
    [(17,⟨1,16,4⟩)],
    [(17,⟨1,16,16⟩)]]


def res19_50 : List State := [[(19,⟨1,0,10⟩),(17,⟨1,14,14⟩)],
    [(19,⟨1,2,0⟩),(17,⟨1,14,14⟩)],
    [(19,⟨1,3,2⟩),(17,⟨1,14,14⟩)],
    [(19,⟨1,4,13⟩),(17,⟨1,14,14⟩)],
    [(19,⟨1,8,16⟩),(17,⟨1,14,14⟩)],
    [(19,⟨1,9,14⟩),(17,⟨1,14,14⟩)],
    [(19,⟨1,10,14⟩),(17,⟨1,14,14⟩)],
    [(19,⟨1,15,7⟩),(17,⟨1,14,14⟩)],
    [(19,⟨1,16,15⟩),(17,⟨1,14,14⟩)],
    [(19,⟨1,17,7⟩),(17,⟨1,14,14⟩)],
    [(19,⟨0,1,2⟩),(17,⟨1,15,0⟩)],
    [(19,⟨0,1,11⟩),(17,⟨1,15,0⟩)],
    [(19,⟨1,0,5⟩),(17,⟨1,15,0⟩)],
    [(19,⟨1,0,10⟩),(17,⟨1,15,0⟩)],
    [(19,⟨1,1,6⟩),(17,⟨1,15,0⟩)],
    [(19,⟨1,2,2⟩),(17,⟨1,15,0⟩)],
    [(19,⟨1,3,2⟩),(17,⟨1,15,0⟩)],
    [(19,⟨1,3,10⟩),(17,⟨1,15,0⟩)],
    [(19,⟨1,5,7⟩),(17,⟨1,15,0⟩)],
    [(19,⟨1,6,18⟩),(17,⟨1,15,0⟩)],
    [(19,⟨1,7,10⟩),(17,⟨1,15,0⟩)],
    [(19,⟨1,8,12⟩),(17,⟨1,15,0⟩)],
    [(19,⟨1,8,16⟩),(17,⟨1,15,0⟩)],
    [(19,⟨1,9,14⟩),(17,⟨1,15,0⟩)],
    [(19,⟨1,10,5⟩),(17,⟨1,15,0⟩)],
    [(19,⟨1,11,17⟩),(17,⟨1,15,0⟩)],
    [(19,⟨1,12,9⟩),(17,⟨1,15,0⟩)],
    [(19,⟨1,13,11⟩),(17,⟨1,15,0⟩)],
    [(19,⟨1,14,11⟩),(17,⟨1,15,0⟩)],
    [(19,⟨1,15,7⟩),(17,⟨1,15,0⟩)],
    [(19,⟨1,17,7⟩),(17,⟨1,15,0⟩)],
    [(19,⟨1,2,0⟩),(17,⟨1,15,10⟩)],
    [(19,⟨1,3,16⟩),(17,⟨1,15,10⟩)],
    [(19,⟨1,6,8⟩),(17,⟨1,15,10⟩)],
    [(19,⟨1,11,3⟩),(17,⟨1,15,10⟩)],
    [(19,⟨1,15,18⟩),(17,⟨1,15,10⟩)],
    [(19,⟨1,18,13⟩),(17,⟨1,15,10⟩)],
    [(19,⟨0,1,11⟩),(17,⟨1,16,4⟩)],
    [(19,⟨1,0,9⟩),(17,⟨1,16,4⟩)],
    [(19,⟨1,1,3⟩),(17,⟨1,16,4⟩)],
    [(19,⟨1,3,0⟩),(17,⟨1,16,4⟩)],
    [(19,⟨1,3,16⟩),(17,⟨1,16,4⟩)],
    [(19,⟨1,5,8⟩),(17,⟨1,16,4⟩)],
    [(19,⟨1,5,10⟩),(17,⟨1,16,4⟩)],
    [(19,⟨1,8,2⟩),(17,⟨1,16,4⟩)],
    [(19,⟨1,9,11⟩),(17,⟨1,16,4⟩)],
    [(19,⟨1,12,8⟩),(17,⟨1,16,4⟩)],
    [(19,⟨1,14,12⟩),(17,⟨1,16,4⟩)],
    [(19,⟨1,15,3⟩),(17,⟨1,16,4⟩)],
    [(19,⟨1,16,15⟩),(17,⟨1,16,4⟩)],
    [(19,⟨1,17,17⟩),(17,⟨1,16,4⟩)],
    [(19,⟨1,18,18⟩),(17,⟨1,16,4⟩)],
    [(19,⟨0,1,8⟩),(17,⟨1,16,16⟩)],
    [(19,⟨0,1,11⟩),(17,⟨1,16,16⟩)],
    [(19,⟨1,0,10⟩),(17,⟨1,16,16⟩)],
    [(19,⟨1,2,2⟩),(17,⟨1,16,16⟩)],
    [(19,⟨1,3,0⟩),(17,⟨1,16,16⟩)],
    [(19,⟨1,5,7⟩),(17,⟨1,16,16⟩)],
    [(19,⟨1,6,5⟩),(17,⟨1,16,16⟩)],
    [(19,⟨1,6,15⟩),(17,⟨1,16,16⟩)],
    [(19,⟨1,7,1⟩),(17,⟨1,16,16⟩)],
    [(19,⟨1,8,2⟩),(17,⟨1,16,16⟩)],
    [(19,⟨1,11,17⟩),(17,⟨1,16,16⟩)],
    [(19,⟨1,14,11⟩),(17,⟨1,16,16⟩)],
    [(19,⟨1,14,12⟩),(17,⟨1,16,16⟩)],
    [(19,⟨1,15,3⟩),(17,⟨1,16,16⟩)],
    [(19,⟨1,18,18⟩),(17,⟨1,16,16⟩)]]


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma gain19_50 : sweep 19 L19 B19 bits19 old19_50 = res19_50 := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma sections19 : table17 = old19_0 ++ old19_5 ++ old19_10 ++ old19_15 ++ old19_20 ++ old19_25 ++ old19_30 ++ old19_35 ++ old19_40 ++ old19_45 ++ old19_50 := by decide +kernel


def table19 : List State := res19_0 ++ res19_5 ++ res19_10 ++ res19_15 ++ res19_20 ++ res19_25 ++ res19_30 ++ res19_35 ++ res19_40 ++ res19_45 ++ res19_50


set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
lemma cut19 : next19 = table19 := by
  change sweep 19 L19 B19 (mask 19 table17) table17 = _
  rw [bits19eq, sections19]
  simp only [sweep_append, gain19_0, gain19_5, gain19_10, gain19_15, gain19_20, gain19_25, gain19_30, gain19_35, gain19_40, gain19_45, gain19_50]
  rfl

def D37 : List Mat := [
    ⟨⟨37,0,0⟩,⟨0,58,-31⟩,⟨0,3,22⟩⟩,
    ⟨⟨34,31,-2⟩,⟨10,-54,19⟩,⟨1,2,-24⟩⟩,
    ⟨⟨34,-31,2⟩,⟨10,54,-19⟩,⟨1,-2,24⟩⟩,
    ⟨⟨2,65,26⟩,⟨26,-6,5⟩,⟨1,14,-24⟩⟩,
    ⟨⟨2,-65,-26⟩,⟨26,6,-5⟩,⟨1,-14,24⟩⟩,
    ⟨⟨10,51,42⟩,⟨24,4,-25⟩,⟨3,-18,20⟩⟩,
    ⟨⟨10,-51,-42⟩,⟨24,-4,25⟩,⟨3,18,-20⟩⟩,
    ⟨⟨31,44,-28⟩,⟨10,-24,59⟩,⟨4,-17,-6⟩⟩,
    ⟨⟨31,-44,28⟩,⟨10,24,-59⟩,⟨4,17,6⟩⟩,
    ⟨⟨19,68,-48⟩,⟨20,-18,41⟩,⟨4,-11,-14⟩⟩,
    ⟨⟨19,-68,48⟩,⟨20,18,-41⟩,⟨4,11,14⟩⟩,
    ⟨⟨3,12,-88⟩,⟨24,22,-1⟩,⟨4,-21,6⟩⟩,
    ⟨⟨3,-12,88⟩,⟨24,-22,1⟩,⟨4,21,-6⟩⟩,
    ⟨⟨23,40,36⟩,⟨2,-48,53⟩,⟨8,-7,-10⟩⟩,
    ⟨⟨23,-40,-36⟩,⟨2,48,-53⟩,⟨8,7,10⟩⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma D37ok : D37.all (valid (g 13) (f 13) 37) = true := by decide +kernel

def B37 : List Mat := [
    ⟨⟨-10,-79,42⟩,⟨17,-10,10⟩,⟨4,2,35⟩⟩,
    ⟨⟨-10,79,-42⟩,⟨17,10,-10⟩,⟨4,-2,-35⟩⟩,
    ⟨⟨-6,-3,-82⟩,⟨17,-10,-2⟩,⟨2,-36,15⟩⟩,
    ⟨⟨-6,3,82⟩,⟨17,10,2⟩,⟨2,36,-15⟩⟩,
    ⟨⟨-10,-77,10⟩,⟨15,-14,22⟩,⟨-2,-8,39⟩⟩,
    ⟨⟨-10,77,-10⟩,⟨15,14,-22⟩,⟨-2,8,-39⟩⟩,
    ⟨⟨-19,-36,-48⟩,⟨12,13,-32⟩,⟨12,-24,5⟩⟩,
    ⟨⟨-19,36,48⟩,⟨12,-13,32⟩,⟨12,24,-5⟩⟩,
    ⟨⟨-23,-40,68⟩,⟨12,-29,16⟩,⟨-2,-26,-15⟩⟩,
    ⟨⟨-23,40,-68⟩,⟨12,29,-16⟩,⟨-2,26,15⟩⟩,
    ⟨⟨-2,-65,78⟩,⟨9,-22,-18⟩,⟨16,2,5⟩⟩,
    ⟨⟨-2,65,-78⟩,⟨9,22,18⟩,⟨16,-2,-5⟩⟩,
    ⟨⟨-2,-13,-78⟩,⟨9,-34,18⟩,⟨-10,-28,17⟩⟩,
    ⟨⟨-2,13,78⟩,⟨9,34,-18⟩,⟨-10,28,-17⟩⟩,
    ⟨⟨-5,-8,-80⟩,⟨8,35,-20⟩,⟨16,-4,-3⟩⟩,
    ⟨⟨-5,8,80⟩,⟨8,-35,20⟩,⟨16,4,3⟩⟩,
    ⟨⟨-33,-36,4⟩,⟨8,-35,8⟩,⟨2,-18,39⟩⟩,
    ⟨⟨-33,36,-4⟩,⟨8,35,-8⟩,⟨2,18,-39⟩⟩,
    ⟨⟨-6,-81,22⟩,⟨7,2,-38⟩,⟨16,-6,3⟩⟩,
    ⟨⟨-6,81,-22⟩,⟨7,-2,38⟩,⟨16,6,-3⟩⟩,
    ⟨⟨-23,-64,36⟩,⟨4,-13,-32⟩,⟨-10,14,-31⟩⟩,
    ⟨⟨-23,64,-36⟩,⟨4,13,32⟩,⟨-10,-14,31⟩⟩,
    ⟨⟨-37,0,0⟩,⟨0,19,28⟩,⟨0,36,-19⟩⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma B37ok : B37.all (valid (g 13) (g 13) 37) = true := by decide +kernel



def L37 : List V := [⟨0,1,1⟩, ⟨0,1,2⟩, ⟨0,1,4⟩, ⟨0,1,6⟩, ⟨0,1,7⟩, ⟨0,1,9⟩, ⟨0,1,10⟩, ⟨0,1,11⟩, ⟨0,1,18⟩, ⟨0,1,27⟩, ⟨0,1,32⟩, ⟨1,0,1⟩, ⟨1,0,7⟩, ⟨1,0,10⟩, ⟨1,0,18⟩, ⟨1,0,19⟩, ⟨1,0,27⟩, ⟨1,0,30⟩, ⟨1,0,36⟩, ⟨1,1,3⟩, ⟨1,1,5⟩, ⟨1,1,8⟩, ⟨1,1,22⟩, ⟨1,1,24⟩, ⟨1,1,25⟩, ⟨1,1,32⟩, ⟨1,2,0⟩, ⟨1,2,9⟩, ⟨1,2,17⟩, ⟨1,2,33⟩, ⟨1,2,34⟩, ⟨1,3,2⟩, ⟨1,3,3⟩, ⟨1,3,7⟩, ⟨1,3,12⟩, ⟨1,3,13⟩, ⟨1,3,26⟩, ⟨1,3,36⟩, ⟨1,4,0⟩, ⟨1,4,2⟩, ⟨1,4,6⟩, ⟨1,4,15⟩, ⟨1,4,17⟩, ⟨1,4,29⟩, ⟨1,5,3⟩, ⟨1,5,7⟩, ⟨1,5,11⟩, ⟨1,5,17⟩, ⟨1,5,19⟩, ⟨1,5,27⟩, ⟨1,6,9⟩, ⟨1,6,17⟩, ⟨1,6,18⟩, ⟨1,6,19⟩, ⟨1,6,23⟩, ⟨1,6,24⟩, ⟨1,6,25⟩, ⟨1,7,5⟩, ⟨1,7,9⟩, ⟨1,7,10⟩, ⟨1,7,23⟩, ⟨1,7,25⟩, ⟨1,7,27⟩, ⟨1,7,29⟩, ⟨1,8,6⟩, ⟨1,8,7⟩, ⟨1,8,21⟩, ⟨1,8,23⟩, ⟨1,8,29⟩, ⟨1,8,36⟩, ⟨1,9,2⟩, ⟨1,9,7⟩, ⟨1,9,8⟩, ⟨1,9,11⟩, ⟨1,9,19⟩, ⟨1,9,35⟩, ⟨1,10,4⟩, ⟨1,10,5⟩, ⟨1,10,6⟩, ⟨1,10,12⟩, ⟨1,10,14⟩, ⟨1,10,15⟩, ⟨1,10,17⟩, ⟨1,11,3⟩, ⟨1,11,6⟩, ⟨1,11,9⟩, ⟨1,11,13⟩, ⟨1,11,15⟩, ⟨1,11,22⟩, ⟨1,11,29⟩, ⟨1,12,4⟩, ⟨1,12,10⟩, ⟨1,12,14⟩, ⟨1,12,17⟩, ⟨1,12,23⟩, ⟨1,12,28⟩, ⟨1,12,33⟩, ⟨1,13,2⟩, ⟨1,13,5⟩, ⟨1,13,11⟩, ⟨1,13,19⟩, ⟨1,13,22⟩, ⟨1,13,23⟩, ⟨1,13,33⟩, ⟨1,13,36⟩, ⟨1,14,3⟩, ⟨1,14,6⟩, ⟨1,14,13⟩, ⟨1,14,14⟩, ⟨1,14,16⟩, ⟨1,14,20⟩, ⟨1,15,13⟩, ⟨1,15,23⟩, ⟨1,15,24⟩, ⟨1,15,25⟩, ⟨1,16,2⟩, ⟨1,16,4⟩, ⟨1,16,19⟩, ⟨1,16,20⟩, ⟨1,16,21⟩, ⟨1,16,26⟩, ⟨1,16,35⟩, ⟨1,17,4⟩, ⟨1,17,9⟩, ⟨1,17,10⟩, ⟨1,17,20⟩, ⟨1,17,27⟩, ⟨1,17,32⟩, ⟨1,17,36⟩, ⟨1,18,1⟩, ⟨1,18,6⟩, ⟨1,18,15⟩, ⟨1,18,16⟩, ⟨1,18,18⟩, ⟨1,18,20⟩, ⟨1,18,34⟩, ⟨1,19,3⟩, ⟨1,19,17⟩, ⟨1,19,19⟩, ⟨1,19,21⟩, ⟨1,19,22⟩, ⟨1,19,31⟩, ⟨1,19,36⟩, ⟨1,20,1⟩, ⟨1,20,5⟩, ⟨1,20,10⟩, ⟨1,20,17⟩, ⟨1,20,27⟩, ⟨1,20,28⟩, ⟨1,20,33⟩, ⟨1,21,2⟩, ⟨1,21,11⟩, ⟨1,21,16⟩, ⟨1,21,17⟩, ⟨1,21,18⟩, ⟨1,21,33⟩, ⟨1,21,35⟩, ⟨1,22,12⟩, ⟨1,22,13⟩, ⟨1,22,14⟩, ⟨1,22,24⟩, ⟨1,23,17⟩, ⟨1,23,21⟩, ⟨1,23,23⟩, ⟨1,23,24⟩, ⟨1,23,31⟩, ⟨1,23,34⟩, ⟨1,24,1⟩, ⟨1,24,4⟩, ⟨1,24,14⟩, ⟨1,24,15⟩, ⟨1,24,18⟩, ⟨1,24,26⟩, ⟨1,24,32⟩, ⟨1,24,35⟩, ⟨1,25,4⟩, ⟨1,25,9⟩, ⟨1,25,14⟩, ⟨1,25,20⟩, ⟨1,25,23⟩, ⟨1,25,27⟩, ⟨1,25,33⟩, ⟨1,26,8⟩, ⟨1,26,15⟩, ⟨1,26,22⟩, ⟨1,26,24⟩, ⟨1,26,28⟩, ⟨1,26,31⟩, ⟨1,26,34⟩, ⟨1,27,20⟩, ⟨1,27,22⟩, ⟨1,27,23⟩, ⟨1,27,25⟩, ⟨1,27,31⟩, ⟨1,27,32⟩, ⟨1,27,33⟩, ⟨1,28,2⟩, ⟨1,28,18⟩, ⟨1,28,26⟩, ⟨1,28,29⟩, ⟨1,28,30⟩, ⟨1,28,35⟩, ⟨1,29,1⟩, ⟨1,29,8⟩, ⟨1,29,14⟩, ⟨1,29,16⟩, ⟨1,29,30⟩, ⟨1,29,31⟩, ⟨1,30,8⟩, ⟨1,30,10⟩, ⟨1,30,12⟩, ⟨1,30,14⟩, ⟨1,30,27⟩, ⟨1,30,28⟩, ⟨1,30,32⟩, ⟨1,31,12⟩, ⟨1,31,13⟩, ⟨1,31,14⟩, ⟨1,31,18⟩, ⟨1,31,19⟩, ⟨1,31,20⟩, ⟨1,31,28⟩, ⟨1,32,10⟩, ⟨1,32,18⟩, ⟨1,32,20⟩, ⟨1,32,26⟩, ⟨1,32,30⟩, ⟨1,32,34⟩, ⟨1,33,0⟩, ⟨1,33,8⟩, ⟨1,33,20⟩, ⟨1,33,22⟩, ⟨1,33,31⟩, ⟨1,33,35⟩, ⟨1,34,1⟩, ⟨1,34,11⟩, ⟨1,34,24⟩, ⟨1,34,25⟩, ⟨1,34,30⟩, ⟨1,34,34⟩, ⟨1,34,35⟩, ⟨1,35,0⟩, ⟨1,35,3⟩, ⟨1,35,4⟩, ⟨1,35,20⟩, ⟨1,35,28⟩, ⟨1,36,5⟩, ⟨1,36,12⟩, ⟨1,36,13⟩, ⟨1,36,15⟩, ⟨1,36,29⟩, ⟨1,36,32⟩, ⟨1,36,34⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma bad37 : bad (g 13) (2*13) 37 D37 = L37 := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma two37 : L37.all (fun v => decide (2 ≤ (B37.filter (hits 37 v)).length)) = true := by decide +kernel


def next37 : List State := next 37 L37 B37 table19

def bits37 : ℕ := eval% (mask 37 table19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma bits37eq : mask 37 table19 = bits37 := by decide +kernel


def old37_0 : List State := [[(19,⟨0,1,2⟩),(17,⟨0,1,2⟩)],
    [(19,⟨0,1,5⟩),(17,⟨0,1,2⟩)],
    [(19,⟨0,1,16⟩),(17,⟨0,1,2⟩)],
    [(19,⟨1,0,4⟩),(17,⟨0,1,2⟩)],
    [(19,⟨1,0,15⟩),(17,⟨0,1,2⟩)],
    [(19,⟨1,2,0⟩),(17,⟨0,1,2⟩)],
    [(19,⟨1,5,10⟩),(17,⟨0,1,2⟩)],
    [(19,⟨1,6,7⟩),(17,⟨0,1,2⟩)],
    [(19,⟨1,8,1⟩),(17,⟨0,1,2⟩)],
    [(19,⟨1,9,3⟩),(17,⟨0,1,2⟩)],
    [(19,⟨1,10,16⟩),(17,⟨0,1,2⟩)],
    [(19,⟨1,11,18⟩),(17,⟨0,1,2⟩)],
    [(19,⟨1,13,12⟩),(17,⟨0,1,2⟩)],
    [(19,⟨1,14,9⟩),(17,⟨0,1,2⟩)],
    [(19,⟨1,17,0⟩),(17,⟨0,1,2⟩)],
    [(19,⟨0,1,5⟩),(17,⟨0,1,7⟩)],
    [(19,⟨0,1,8⟩),(17,⟨0,1,7⟩)],
    [(19,⟨0,1,11⟩),(17,⟨0,1,7⟩)],
    [(19,⟨0,1,16⟩),(17,⟨0,1,7⟩)],
    [(19,⟨1,1,1⟩),(17,⟨0,1,7⟩)],
    [(19,⟨1,1,3⟩),(17,⟨0,1,7⟩)],
    [(19,⟨1,3,0⟩),(17,⟨0,1,7⟩)],
    [(19,⟨1,3,4⟩),(17,⟨0,1,7⟩)],
    [(19,⟨1,4,16⟩),(17,⟨0,1,7⟩)],
    [(19,⟨1,5,7⟩),(17,⟨0,1,7⟩)],
    [(19,⟨1,5,10⟩),(17,⟨0,1,7⟩)],
    [(19,⟨1,6,7⟩),(17,⟨0,1,7⟩)],
    [(19,⟨1,6,15⟩),(17,⟨0,1,7⟩)],
    [(19,⟨1,7,4⟩),(17,⟨0,1,7⟩)],
    [(19,⟨1,7,11⟩),(17,⟨0,1,7⟩)],
    [(19,⟨1,8,2⟩),(17,⟨0,1,7⟩)],
    [(19,⟨1,11,17⟩),(17,⟨0,1,7⟩)],
    [(19,⟨1,12,8⟩),(17,⟨0,1,7⟩)],
    [(19,⟨1,12,15⟩),(17,⟨0,1,7⟩)],
    [(19,⟨1,13,4⟩),(17,⟨0,1,7⟩)],
    [(19,⟨1,13,12⟩),(17,⟨0,1,7⟩)]]


def res37_0 : List State := []


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma gain37_0 : sweep 37 L37 B37 bits37 old37_0 = res37_0 := by decide +kernel


def old37_36 : List State := [[(19,⟨1,14,9⟩),(17,⟨0,1,7⟩)],
    [(19,⟨1,14,12⟩),(17,⟨0,1,7⟩)],
    [(19,⟨1,15,3⟩),(17,⟨0,1,7⟩)],
    [(19,⟨1,16,0⟩),(17,⟨0,1,7⟩)],
    [(19,⟨1,16,15⟩),(17,⟨0,1,7⟩)],
    [(19,⟨1,18,16⟩),(17,⟨0,1,7⟩)],
    [(19,⟨1,18,18⟩),(17,⟨0,1,7⟩)],
    [(19,⟨0,1,2⟩),(17,⟨0,1,10⟩)],
    [(19,⟨0,1,11⟩),(17,⟨0,1,10⟩)],
    [(19,⟨1,7,10⟩),(17,⟨0,1,10⟩)],
    [(19,⟨1,9,14⟩),(17,⟨0,1,10⟩)],
    [(19,⟨1,10,5⟩),(17,⟨0,1,10⟩)],
    [(19,⟨1,12,9⟩),(17,⟨0,1,10⟩)],
    [(19,⟨0,1,15⟩),(17,⟨0,1,13⟩)],
    [(19,⟨0,1,18⟩),(17,⟨0,1,13⟩)],
    [(19,⟨1,5,9⟩),(17,⟨0,1,13⟩)],
    [(19,⟨1,8,16⟩),(17,⟨0,1,13⟩)],
    [(19,⟨1,11,3⟩),(17,⟨0,1,13⟩)],
    [(19,⟨1,14,10⟩),(17,⟨0,1,13⟩)],
    [(19,⟨0,1,2⟩),(17,⟨0,1,16⟩)],
    [(19,⟨0,1,8⟩),(17,⟨0,1,16⟩)],
    [(19,⟨0,1,11⟩),(17,⟨0,1,16⟩)],
    [(19,⟨0,1,15⟩),(17,⟨0,1,16⟩)],
    [(19,⟨1,0,9⟩),(17,⟨0,1,16⟩)],
    [(19,⟨1,0,10⟩),(17,⟨0,1,16⟩)],
    [(19,⟨1,1,6⟩),(17,⟨0,1,16⟩)],
    [(19,⟨1,2,2⟩),(17,⟨0,1,16⟩)],
    [(19,⟨1,3,10⟩),(17,⟨0,1,16⟩)],
    [(19,⟨1,4,12⟩),(17,⟨0,1,16⟩)],
    [(19,⟨1,5,7⟩),(17,⟨0,1,16⟩)],
    [(19,⟨1,5,8⟩),(17,⟨0,1,16⟩)],
    [(19,⟨1,6,5⟩),(17,⟨0,1,16⟩)],
    [(19,⟨1,7,10⟩),(17,⟨0,1,16⟩)],
    [(19,⟨1,8,2⟩),(17,⟨0,1,16⟩)],
    [(19,⟨1,8,12⟩),(17,⟨0,1,16⟩)],
    [(19,⟨1,9,14⟩),(17,⟨0,1,16⟩)]]


def res37_36 : List State := []


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma gain37_36 : sweep 37 L37 B37 bits37 old37_36 = res37_36 := by decide +kernel


def old37_72 : List State := [[(19,⟨1,10,5⟩),(17,⟨0,1,16⟩)],
    [(19,⟨1,11,7⟩),(17,⟨0,1,16⟩)],
    [(19,⟨1,11,17⟩),(17,⟨0,1,16⟩)],
    [(19,⟨1,12,9⟩),(17,⟨0,1,16⟩)],
    [(19,⟨1,13,14⟩),(17,⟨0,1,16⟩)],
    [(19,⟨1,14,11⟩),(17,⟨0,1,16⟩)],
    [(19,⟨1,14,12⟩),(17,⟨0,1,16⟩)],
    [(19,⟨1,15,7⟩),(17,⟨0,1,16⟩)],
    [(19,⟨1,16,9⟩),(17,⟨0,1,16⟩)],
    [(19,⟨1,17,17⟩),(17,⟨0,1,16⟩)],
    [(19,⟨1,18,13⟩),(17,⟨0,1,16⟩)],
    [(19,⟨0,1,15⟩),(17,⟨1,0,2⟩)],
    [(19,⟨1,0,10⟩),(17,⟨1,0,2⟩)],
    [(19,⟨1,0,14⟩),(17,⟨1,0,2⟩)],
    [(19,⟨1,5,8⟩),(17,⟨1,0,2⟩)],
    [(19,⟨1,5,9⟩),(17,⟨1,0,2⟩)],
    [(19,⟨1,6,5⟩),(17,⟨1,0,2⟩)],
    [(19,⟨1,6,8⟩),(17,⟨1,0,2⟩)],
    [(19,⟨1,9,14⟩),(17,⟨1,0,2⟩)],
    [(19,⟨1,11,3⟩),(17,⟨1,0,2⟩)],
    [(19,⟨1,13,1⟩),(17,⟨1,0,2⟩)],
    [(19,⟨1,14,12⟩),(17,⟨1,0,2⟩)],
    [(19,⟨1,15,7⟩),(17,⟨1,0,2⟩)],
    [(19,⟨1,16,9⟩),(17,⟨1,0,2⟩)],
    [(19,⟨1,17,17⟩),(17,⟨1,0,2⟩)],
    [(19,⟨1,18,13⟩),(17,⟨1,0,2⟩)],
    [(19,⟨0,1,2⟩),(17,⟨1,0,3⟩)],
    [(19,⟨1,0,10⟩),(17,⟨1,0,3⟩)],
    [(19,⟨1,0,15⟩),(17,⟨1,0,3⟩)],
    [(19,⟨1,1,6⟩),(17,⟨1,0,3⟩)],
    [(19,⟨1,3,2⟩),(17,⟨1,0,3⟩)],
    [(19,⟨1,4,1⟩),(17,⟨1,0,3⟩)],
    [(19,⟨1,4,16⟩),(17,⟨1,0,3⟩)],
    [(19,⟨1,7,11⟩),(17,⟨1,0,3⟩)],
    [(19,⟨1,8,16⟩),(17,⟨1,0,3⟩)],
    [(19,⟨1,9,3⟩),(17,⟨1,0,3⟩)]]


def res37_72 : List State := []


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma gain37_72 : sweep 37 L37 B37 bits37 old37_72 = res37_72 := by decide +kernel


def old37_108 : List State := [[(19,⟨1,9,14⟩),(17,⟨1,0,3⟩)],
    [(19,⟨1,10,8⟩),(17,⟨1,0,3⟩)],
    [(19,⟨1,11,13⟩),(17,⟨1,0,3⟩)],
    [(19,⟨1,11,18⟩),(17,⟨1,0,3⟩)],
    [(19,⟨1,12,9⟩),(17,⟨1,0,3⟩)],
    [(19,⟨1,13,11⟩),(17,⟨1,0,3⟩)],
    [(19,⟨1,14,9⟩),(17,⟨1,0,3⟩)],
    [(19,⟨1,15,7⟩),(17,⟨1,0,3⟩)],
    [(19,⟨1,16,3⟩),(17,⟨1,0,3⟩)],
    [(19,⟨1,17,0⟩),(17,⟨1,0,3⟩)],
    [(19,⟨1,17,7⟩),(17,⟨1,0,3⟩)],
    [(19,⟨0,1,2⟩),(17,⟨1,0,14⟩)],
    [(19,⟨1,0,4⟩),(17,⟨1,0,14⟩)],
    [(19,⟨1,0,9⟩),(17,⟨1,0,14⟩)],
    [(19,⟨1,2,0⟩),(17,⟨1,0,14⟩)],
    [(19,⟨1,2,12⟩),(17,⟨1,0,14⟩)],
    [(19,⟨1,3,16⟩),(17,⟨1,0,14⟩)],
    [(19,⟨1,4,12⟩),(17,⟨1,0,14⟩)],
    [(19,⟨1,5,10⟩),(17,⟨1,0,14⟩)],
    [(19,⟨1,6,8⟩),(17,⟨1,0,14⟩)],
    [(19,⟨1,7,10⟩),(17,⟨1,0,14⟩)],
    [(19,⟨1,8,1⟩),(17,⟨1,0,14⟩)],
    [(19,⟨1,8,6⟩),(17,⟨1,0,14⟩)],
    [(19,⟨1,9,11⟩),(17,⟨1,0,14⟩)],
    [(19,⟨1,10,5⟩),(17,⟨1,0,14⟩)],
    [(19,⟨1,10,16⟩),(17,⟨1,0,14⟩)],
    [(19,⟨1,11,3⟩),(17,⟨1,0,14⟩)],
    [(19,⟨1,12,8⟩),(17,⟨1,0,14⟩)],
    [(19,⟨1,15,3⟩),(17,⟨1,0,14⟩)],
    [(19,⟨1,15,18⟩),(17,⟨1,0,14⟩)],
    [(19,⟨1,16,17⟩),(17,⟨1,0,14⟩)],
    [(19,⟨1,18,13⟩),(17,⟨1,0,14⟩)],
    [(19,⟨0,1,15⟩),(17,⟨1,0,15⟩)],
    [(19,⟨1,0,5⟩),(17,⟨1,0,15⟩)],
    [(19,⟨1,0,9⟩),(17,⟨1,0,15⟩)],
    [(19,⟨1,1,6⟩),(17,⟨1,0,15⟩)]]


def res37_108 : List State := []


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma gain37_108 : sweep 37 L37 B37 bits37 old37_108 = res37_108 := by decide +kernel


def old37_144 : List State := [[(19,⟨1,2,2⟩),(17,⟨1,0,15⟩)],
    [(19,⟨1,3,10⟩),(17,⟨1,0,15⟩)],
    [(19,⟨1,4,12⟩),(17,⟨1,0,15⟩)],
    [(19,⟨1,5,7⟩),(17,⟨1,0,15⟩)],
    [(19,⟨1,6,18⟩),(17,⟨1,0,15⟩)],
    [(19,⟨1,8,16⟩),(17,⟨1,0,15⟩)],
    [(19,⟨1,10,5⟩),(17,⟨1,0,15⟩)],
    [(19,⟨1,13,11⟩),(17,⟨1,0,15⟩)],
    [(19,⟨1,13,14⟩),(17,⟨1,0,15⟩)],
    [(19,⟨1,14,10⟩),(17,⟨1,0,15⟩)],
    [(19,⟨1,14,11⟩),(17,⟨1,0,15⟩)],
    [(19,⟨0,1,8⟩),(17,⟨1,1,1⟩)],
    [(19,⟨0,1,11⟩),(17,⟨1,1,1⟩)],
    [(19,⟨1,0,9⟩),(17,⟨1,1,1⟩)],
    [(19,⟨1,1,1⟩),(17,⟨1,1,1⟩)],
    [(19,⟨1,4,16⟩),(17,⟨1,1,1⟩)],
    [(19,⟨1,5,7⟩),(17,⟨1,1,1⟩)],
    [(19,⟨1,5,8⟩),(17,⟨1,1,1⟩)],
    [(19,⟨1,8,2⟩),(17,⟨1,1,1⟩)],
    [(19,⟨1,11,17⟩),(17,⟨1,1,1⟩)],
    [(19,⟨1,12,18⟩),(17,⟨1,1,1⟩)],
    [(19,⟨1,13,4⟩),(17,⟨1,1,1⟩)],
    [(19,⟨1,13,14⟩),(17,⟨1,1,1⟩)],
    [(19,⟨1,14,12⟩),(17,⟨1,1,1⟩)],
    [(19,⟨1,16,0⟩),(17,⟨1,1,1⟩)],
    [(19,⟨1,17,17⟩),(17,⟨1,1,1⟩)],
    [(19,⟨0,1,11⟩),(17,⟨1,1,13⟩)],
    [(19,⟨1,0,10⟩),(17,⟨1,1,13⟩)],
    [(19,⟨1,1,1⟩),(17,⟨1,1,13⟩)],
    [(19,⟨1,2,2⟩),(17,⟨1,1,13⟩)],
    [(19,⟨1,3,4⟩),(17,⟨1,1,13⟩)],
    [(19,⟨1,4,16⟩),(17,⟨1,1,13⟩)],
    [(19,⟨1,5,7⟩),(17,⟨1,1,13⟩)],
    [(19,⟨1,7,11⟩),(17,⟨1,1,13⟩)],
    [(19,⟨1,10,8⟩),(17,⟨1,1,13⟩)],
    [(19,⟨1,11,17⟩),(17,⟨1,1,13⟩)]]


def res37_144 : List State := []


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma gain37_144 : sweep 37 L37 B37 bits37 old37_144 = res37_144 := by decide +kernel


def old37_180 : List State := [[(19,⟨1,14,9⟩),(17,⟨1,1,13⟩)],
    [(19,⟨1,14,11⟩),(17,⟨1,1,13⟩)],
    [(19,⟨1,16,0⟩),(17,⟨1,1,13⟩)],
    [(19,⟨1,16,3⟩),(17,⟨1,1,13⟩)],
    [(19,⟨1,18,16⟩),(17,⟨1,1,13⟩)],
    [(19,⟨0,1,2⟩),(17,⟨1,2,0⟩)],
    [(19,⟨0,1,11⟩),(17,⟨1,2,0⟩)],
    [(19,⟨1,0,9⟩),(17,⟨1,2,0⟩)],
    [(19,⟨1,0,14⟩),(17,⟨1,2,0⟩)],
    [(19,⟨1,2,12⟩),(17,⟨1,2,0⟩)],
    [(19,⟨1,4,12⟩),(17,⟨1,2,0⟩)],
    [(19,⟨1,5,8⟩),(17,⟨1,2,0⟩)],
    [(19,⟨1,6,8⟩),(17,⟨1,2,0⟩)],
    [(19,⟨1,7,10⟩),(17,⟨1,2,0⟩)],
    [(19,⟨1,8,2⟩),(17,⟨1,2,0⟩)],
    [(19,⟨1,9,14⟩),(17,⟨1,2,0⟩)],
    [(19,⟨1,10,5⟩),(17,⟨1,2,0⟩)],
    [(19,⟨1,11,3⟩),(17,⟨1,2,0⟩)],
    [(19,⟨1,11,7⟩),(17,⟨1,2,0⟩)],
    [(19,⟨1,12,9⟩),(17,⟨1,2,0⟩)],
    [(19,⟨1,13,1⟩),(17,⟨1,2,0⟩)],
    [(19,⟨1,14,12⟩),(17,⟨1,2,0⟩)],
    [(19,⟨1,16,9⟩),(17,⟨1,2,0⟩)],
    [(19,⟨1,16,17⟩),(17,⟨1,2,0⟩)],
    [(19,⟨1,17,17⟩),(17,⟨1,2,0⟩)],
    [(19,⟨1,18,13⟩),(17,⟨1,2,0⟩)],
    [(19,⟨1,1,6⟩),(17,⟨1,2,7⟩)],
    [(19,⟨1,4,1⟩),(17,⟨1,2,7⟩)],
    [(19,⟨1,8,16⟩),(17,⟨1,2,7⟩)],
    [(19,⟨1,13,11⟩),(17,⟨1,2,7⟩)],
    [(19,⟨1,16,3⟩),(17,⟨1,2,7⟩)],
    [(19,⟨1,17,0⟩),(17,⟨1,2,7⟩)],
    [(19,⟨1,0,9⟩),(17,⟨1,3,3⟩)],
    [(19,⟨1,2,12⟩),(17,⟨1,3,3⟩)],
    [(19,⟨1,3,4⟩),(17,⟨1,3,3⟩)],
    [(19,⟨1,4,12⟩),(17,⟨1,3,3⟩)]]


def res37_180 : List State := [[(37,⟨1,10,15⟩),(19,⟨1,11,3⟩),(17,⟨1,2,0⟩)],
    [(37,⟨1,5,17⟩),(19,⟨1,13,11⟩),(17,⟨1,2,7⟩)]]


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma gain37_180 : sweep 37 L37 B37 bits37 old37_180 = res37_180 := by decide +kernel


def old37_216 : List State := [[(19,⟨1,9,5⟩),(17,⟨1,3,3⟩)],
    [(19,⟨1,10,5⟩),(17,⟨1,3,3⟩)],
    [(19,⟨1,11,3⟩),(17,⟨1,3,3⟩)],
    [(19,⟨1,15,6⟩),(17,⟨1,3,3⟩)],
    [(19,⟨1,16,17⟩),(17,⟨1,3,3⟩)],
    [(19,⟨1,17,0⟩),(17,⟨1,3,3⟩)],
    [(19,⟨0,1,18⟩),(17,⟨1,3,7⟩)],
    [(19,⟨1,0,14⟩),(17,⟨1,3,7⟩)],
    [(19,⟨1,1,3⟩),(17,⟨1,3,7⟩)],
    [(19,⟨1,10,14⟩),(17,⟨1,3,7⟩)],
    [(19,⟨1,13,1⟩),(17,⟨1,3,7⟩)],
    [(19,⟨1,14,12⟩),(17,⟨1,3,7⟩)],
    [(19,⟨1,15,18⟩),(17,⟨1,3,7⟩)],
    [(19,⟨1,16,15⟩),(17,⟨1,3,7⟩)],
    [(19,⟨1,17,7⟩),(17,⟨1,3,7⟩)],
    [(19,⟨1,18,6⟩),(17,⟨1,3,7⟩)],
    [(19,⟨0,1,11⟩),(17,⟨1,3,10⟩)],
    [(19,⟨1,0,14⟩),(17,⟨1,3,10⟩)],
    [(19,⟨1,1,3⟩),(17,⟨1,3,10⟩)],
    [(19,⟨1,2,12⟩),(17,⟨1,3,10⟩)],
    [(19,⟨1,3,0⟩),(17,⟨1,3,10⟩)],
    [(19,⟨1,5,10⟩),(17,⟨1,3,10⟩)],
    [(19,⟨1,8,2⟩),(17,⟨1,3,10⟩)],
    [(19,⟨1,8,6⟩),(17,⟨1,3,10⟩)],
    [(19,⟨1,12,8⟩),(17,⟨1,3,10⟩)],
    [(19,⟨1,13,1⟩),(17,⟨1,3,10⟩)],
    [(19,⟨1,14,12⟩),(17,⟨1,3,10⟩)],
    [(19,⟨1,15,3⟩),(17,⟨1,3,10⟩)],
    [(19,⟨1,15,18⟩),(17,⟨1,3,10⟩)],
    [(19,⟨1,16,15⟩),(17,⟨1,3,10⟩)],
    [(19,⟨1,18,18⟩),(17,⟨1,3,10⟩)],
    [(19,⟨0,1,2⟩),(17,⟨1,3,16⟩)],
    [(19,⟨0,1,11⟩),(17,⟨1,3,16⟩)],
    [(19,⟨1,0,10⟩),(17,⟨1,3,16⟩)],
    [(19,⟨1,0,15⟩),(17,⟨1,3,16⟩)],
    [(19,⟨1,1,1⟩),(17,⟨1,3,16⟩)]]


def res37_216 : List State := []


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma gain37_216 : sweep 37 L37 B37 bits37 old37_216 = res37_216 := by decide +kernel


def old37_252 : List State := [[(19,⟨1,1,6⟩),(17,⟨1,3,16⟩)],
    [(19,⟨1,2,2⟩),(17,⟨1,3,16⟩)],
    [(19,⟨1,3,10⟩),(17,⟨1,3,16⟩)],
    [(19,⟨1,4,16⟩),(17,⟨1,3,16⟩)],
    [(19,⟨1,5,7⟩),(17,⟨1,3,16⟩)],
    [(19,⟨1,7,10⟩),(17,⟨1,3,16⟩)],
    [(19,⟨1,8,12⟩),(17,⟨1,3,16⟩)],
    [(19,⟨1,9,3⟩),(17,⟨1,3,16⟩)],
    [(19,⟨1,9,14⟩),(17,⟨1,3,16⟩)],
    [(19,⟨1,10,5⟩),(17,⟨1,3,16⟩)],
    [(19,⟨1,10,8⟩),(17,⟨1,3,16⟩)],
    [(19,⟨1,11,17⟩),(17,⟨1,3,16⟩)],
    [(19,⟨1,12,9⟩),(17,⟨1,3,16⟩)],
    [(19,⟨1,14,11⟩),(17,⟨1,3,16⟩)],
    [(19,⟨1,15,7⟩),(17,⟨1,3,16⟩)],
    [(19,⟨1,16,0⟩),(17,⟨1,3,16⟩)],
    [(19,⟨1,0,14⟩),(17,⟨1,4,3⟩)],
    [(19,⟨1,1,3⟩),(17,⟨1,4,3⟩)],
    [(19,⟨1,2,0⟩),(17,⟨1,4,3⟩)],
    [(19,⟨1,3,16⟩),(17,⟨1,4,3⟩)],
    [(19,⟨1,5,8⟩),(17,⟨1,4,3⟩)],
    [(19,⟨1,6,8⟩),(17,⟨1,4,3⟩)],
    [(19,⟨1,9,14⟩),(17,⟨1,4,3⟩)],
    [(19,⟨1,11,3⟩),(17,⟨1,4,3⟩)],
    [(19,⟨1,13,1⟩),(17,⟨1,4,3⟩)],
    [(19,⟨1,14,12⟩),(17,⟨1,4,3⟩)],
    [(19,⟨1,15,18⟩),(17,⟨1,4,3⟩)],
    [(19,⟨1,16,9⟩),(17,⟨1,4,3⟩)],
    [(19,⟨1,16,15⟩),(17,⟨1,4,3⟩)],
    [(19,⟨1,17,17⟩),(17,⟨1,4,3⟩)],
    [(19,⟨1,18,13⟩),(17,⟨1,4,3⟩)],
    [(19,⟨0,1,5⟩),(17,⟨1,4,5⟩)],
    [(19,⟨0,1,16⟩),(17,⟨1,4,5⟩)],
    [(19,⟨1,0,9⟩),(17,⟨1,4,5⟩)],
    [(19,⟨1,1,1⟩),(17,⟨1,4,5⟩)],
    [(19,⟨1,3,4⟩),(17,⟨1,4,5⟩)]]


def res37_252 : List State := [[(37,⟨1,35,20⟩),(19,⟨1,2,0⟩),(17,⟨1,4,3⟩)],
    [(37,⟨0,1,9⟩),(19,⟨1,5,8⟩),(17,⟨1,4,3⟩)]]


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma gain37_252 : sweep 37 L37 B37 bits37 old37_252 = res37_252 := by decide +kernel


def old37_288 : List State := [[(19,⟨1,3,16⟩),(17,⟨1,4,5⟩)],
    [(19,⟨1,5,10⟩),(17,⟨1,4,5⟩)],
    [(19,⟨1,6,7⟩),(17,⟨1,4,5⟩)],
    [(19,⟨1,9,11⟩),(17,⟨1,4,5⟩)],
    [(19,⟨1,12,8⟩),(17,⟨1,4,5⟩)],
    [(19,⟨1,12,18⟩),(17,⟨1,4,5⟩)],
    [(19,⟨1,13,12⟩),(17,⟨1,4,5⟩)],
    [(19,⟨1,14,9⟩),(17,⟨1,4,5⟩)],
    [(19,⟨1,15,3⟩),(17,⟨1,4,5⟩)],
    [(19,⟨1,15,6⟩),(17,⟨1,4,5⟩)],
    [(19,⟨0,1,2⟩),(17,⟨1,4,11⟩)],
    [(19,⟨1,0,4⟩),(17,⟨1,4,11⟩)],
    [(19,⟨1,0,10⟩),(17,⟨1,4,11⟩)],
    [(19,⟨1,1,6⟩),(17,⟨1,4,11⟩)],
    [(19,⟨1,3,2⟩),(17,⟨1,4,11⟩)],
    [(19,⟨1,7,1⟩),(17,⟨1,4,11⟩)],
    [(19,⟨1,8,16⟩),(17,⟨1,4,11⟩)],
    [(19,⟨1,9,14⟩),(17,⟨1,4,11⟩)],
    [(19,⟨1,10,16⟩),(17,⟨1,4,11⟩)],
    [(19,⟨1,12,9⟩),(17,⟨1,4,11⟩)],
    [(19,⟨1,13,11⟩),(17,⟨1,4,11⟩)],
    [(19,⟨1,15,7⟩),(17,⟨1,4,11⟩)],
    [(19,⟨1,16,8⟩),(17,⟨1,4,11⟩)],
    [(19,⟨1,17,7⟩),(17,⟨1,4,11⟩)],
    [(19,⟨1,18,18⟩),(17,⟨1,4,11⟩)],
    [(19,⟨0,1,8⟩),(17,⟨1,4,15⟩)],
    [(19,⟨0,1,11⟩),(17,⟨1,4,15⟩)],
    [(19,⟨1,0,14⟩),(17,⟨1,4,15⟩)],
    [(19,⟨1,1,1⟩),(17,⟨1,4,15⟩)],
    [(19,⟨1,1,13⟩),(17,⟨1,4,15⟩)],
    [(19,⟨1,2,12⟩),(17,⟨1,4,15⟩)],
    [(19,⟨1,3,11⟩),(17,⟨1,4,15⟩)],
    [(19,⟨1,4,16⟩),(17,⟨1,4,15⟩)],
    [(19,⟨1,5,7⟩),(17,⟨1,4,15⟩)],
    [(19,⟨1,8,2⟩),(17,⟨1,4,15⟩)],
    [(19,⟨1,11,17⟩),(17,⟨1,4,15⟩)]]


def res37_288 : List State := [[(37,⟨1,30,14⟩),(19,⟨1,5,10⟩),(17,⟨1,4,5⟩)],
    [(37,⟨1,6,25⟩),(19,⟨1,6,7⟩),(17,⟨1,4,5⟩)]]


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma gain37_288 : sweep 37 L37 B37 bits37 old37_288 = res37_288 := by decide +kernel


def old37_324 : List State := [[(19,⟨1,13,1⟩),(17,⟨1,4,15⟩)],
    [(19,⟨1,13,4⟩),(17,⟨1,4,15⟩)],
    [(19,⟨1,14,12⟩),(17,⟨1,4,15⟩)],
    [(19,⟨1,16,0⟩),(17,⟨1,4,15⟩)],
    [(19,⟨0,1,5⟩),(17,⟨1,5,7⟩)],
    [(19,⟨0,1,16⟩),(17,⟨1,5,7⟩)],
    [(19,⟨1,1,1⟩),(17,⟨1,5,7⟩)],
    [(19,⟨1,2,12⟩),(17,⟨1,5,7⟩)],
    [(19,⟨1,3,4⟩),(17,⟨1,5,7⟩)],
    [(19,⟨1,3,11⟩),(17,⟨1,5,7⟩)],
    [(19,⟨1,5,10⟩),(17,⟨1,5,7⟩)],
    [(19,⟨1,6,7⟩),(17,⟨1,5,7⟩)],
    [(19,⟨1,8,6⟩),(17,⟨1,5,7⟩)],
    [(19,⟨1,9,5⟩),(17,⟨1,5,7⟩)],
    [(19,⟨1,12,8⟩),(17,⟨1,5,7⟩)],
    [(19,⟨1,13,12⟩),(17,⟨1,5,7⟩)],
    [(19,⟨1,14,9⟩),(17,⟨1,5,7⟩)],
    [(19,⟨1,15,3⟩),(17,⟨1,5,7⟩)],
    [(19,⟨1,15,18⟩),(17,⟨1,5,7⟩)],
    [(19,⟨1,0,5⟩),(17,⟨1,5,12⟩)],
    [(19,⟨1,0,9⟩),(17,⟨1,5,12⟩)],
    [(19,⟨1,3,4⟩),(17,⟨1,5,12⟩)],
    [(19,⟨1,4,1⟩),(17,⟨1,5,12⟩)],
    [(19,⟨1,5,7⟩),(17,⟨1,5,12⟩)],
    [(19,⟨1,6,18⟩),(17,⟨1,5,12⟩)],
    [(19,⟨1,13,14⟩),(17,⟨1,5,12⟩)],
    [(19,⟨1,14,10⟩),(17,⟨1,5,12⟩)],
    [(19,⟨1,15,6⟩),(17,⟨1,5,12⟩)],
    [(19,⟨1,18,16⟩),(17,⟨1,5,12⟩)],
    [(19,⟨0,1,2⟩),(17,⟨1,5,13⟩)],
    [(19,⟨1,0,4⟩),(17,⟨1,5,13⟩)],
    [(19,⟨1,2,0⟩),(17,⟨1,5,13⟩)],
    [(19,⟨1,5,10⟩),(17,⟨1,5,13⟩)],
    [(19,⟨1,8,1⟩),(17,⟨1,5,13⟩)],
    [(19,⟨1,9,14⟩),(17,⟨1,5,13⟩)],
    [(19,⟨1,10,16⟩),(17,⟨1,5,13⟩)]]


def res37_324 : List State := [[(37,⟨1,28,18⟩),(19,⟨1,13,12⟩),(17,⟨1,5,7⟩)],
    [(37,⟨1,28,26⟩),(19,⟨1,9,14⟩),(17,⟨1,5,13⟩)]]


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma gain37_324 : sweep 37 L37 B37 bits37 old37_324 = res37_324 := by decide +kernel


def old37_360 : List State := [[(19,⟨1,12,9⟩),(17,⟨1,5,13⟩)],
    [(19,⟨1,16,15⟩),(17,⟨1,5,13⟩)],
    [(19,⟨1,18,18⟩),(17,⟨1,5,13⟩)],
    [(19,⟨0,1,2⟩),(17,⟨1,6,9⟩)],
    [(19,⟨1,0,4⟩),(17,⟨1,6,9⟩)],
    [(19,⟨1,0,9⟩),(17,⟨1,6,9⟩)],
    [(19,⟨1,4,12⟩),(17,⟨1,6,9⟩)],
    [(19,⟨1,7,10⟩),(17,⟨1,6,9⟩)],
    [(19,⟨1,9,11⟩),(17,⟨1,6,9⟩)],
    [(19,⟨1,10,5⟩),(17,⟨1,6,9⟩)],
    [(19,⟨1,10,16⟩),(17,⟨1,6,9⟩)],
    [(19,⟨1,15,3⟩),(17,⟨1,6,9⟩)],
    [(19,⟨1,18,13⟩),(17,⟨1,6,9⟩)],
    [(19,⟨1,0,10⟩),(17,⟨1,6,12⟩)],
    [(19,⟨1,3,2⟩),(17,⟨1,6,12⟩)],
    [(19,⟨1,8,16⟩),(17,⟨1,6,12⟩)],
    [(19,⟨1,9,14⟩),(17,⟨1,6,12⟩)],
    [(19,⟨1,15,7⟩),(17,⟨1,6,12⟩)],
    [(19,⟨1,17,7⟩),(17,⟨1,6,12⟩)],
    [(19,⟨0,1,5⟩),(17,⟨1,6,14⟩)],
    [(19,⟨0,1,8⟩),(17,⟨1,6,14⟩)],
    [(19,⟨0,1,11⟩),(17,⟨1,6,14⟩)],
    [(19,⟨0,1,16⟩),(17,⟨1,6,14⟩)],
    [(19,⟨1,0,14⟩),(17,⟨1,6,14⟩)],
    [(19,⟨1,1,1⟩),(17,⟨1,6,14⟩)],
    [(19,⟨1,1,3⟩),(17,⟨1,6,14⟩)],
    [(19,⟨1,1,13⟩),(17,⟨1,6,14⟩)],
    [(19,⟨1,2,12⟩),(17,⟨1,6,14⟩)],
    [(19,⟨1,3,0⟩),(17,⟨1,6,14⟩)],
    [(19,⟨1,3,4⟩),(17,⟨1,6,14⟩)],
    [(19,⟨1,3,11⟩),(17,⟨1,6,14⟩)],
    [(19,⟨1,4,16⟩),(17,⟨1,6,14⟩)],
    [(19,⟨1,5,7⟩),(17,⟨1,6,14⟩)],
    [(19,⟨1,5,10⟩),(17,⟨1,6,14⟩)],
    [(19,⟨1,6,7⟩),(17,⟨1,6,14⟩)],
    [(19,⟨1,6,15⟩),(17,⟨1,6,14⟩)]]


def res37_360 : List State := []


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma gain37_360 : sweep 37 L37 B37 bits37 old37_360 = res37_360 := by decide +kernel


def old37_396 : List State := [[(19,⟨1,7,4⟩),(17,⟨1,6,14⟩)],
    [(19,⟨1,7,11⟩),(17,⟨1,6,14⟩)],
    [(19,⟨1,8,2⟩),(17,⟨1,6,14⟩)],
    [(19,⟨1,8,6⟩),(17,⟨1,6,14⟩)],
    [(19,⟨1,9,5⟩),(17,⟨1,6,14⟩)],
    [(19,⟨1,11,17⟩),(17,⟨1,6,14⟩)],
    [(19,⟨1,12,8⟩),(17,⟨1,6,14⟩)],
    [(19,⟨1,12,15⟩),(17,⟨1,6,14⟩)],
    [(19,⟨1,13,1⟩),(17,⟨1,6,14⟩)],
    [(19,⟨1,13,4⟩),(17,⟨1,6,14⟩)],
    [(19,⟨1,13,12⟩),(17,⟨1,6,14⟩)],
    [(19,⟨1,14,9⟩),(17,⟨1,6,14⟩)],
    [(19,⟨1,14,12⟩),(17,⟨1,6,14⟩)],
    [(19,⟨1,15,3⟩),(17,⟨1,6,14⟩)],
    [(19,⟨1,15,18⟩),(17,⟨1,6,14⟩)],
    [(19,⟨1,16,0⟩),(17,⟨1,6,14⟩)],
    [(19,⟨1,16,15⟩),(17,⟨1,6,14⟩)],
    [(19,⟨1,18,16⟩),(17,⟨1,6,14⟩)],
    [(19,⟨1,18,18⟩),(17,⟨1,6,14⟩)],
    [(19,⟨1,1,13⟩),(17,⟨1,7,4⟩)],
    [(19,⟨1,2,2⟩),(17,⟨1,7,4⟩)],
    [(19,⟨1,2,12⟩),(17,⟨1,7,4⟩)],
    [(19,⟨1,3,4⟩),(17,⟨1,7,4⟩)],
    [(19,⟨1,5,7⟩),(17,⟨1,7,4⟩)],
    [(19,⟨1,5,9⟩),(17,⟨1,7,4⟩)],
    [(19,⟨1,9,5⟩),(17,⟨1,7,4⟩)],
    [(19,⟨1,14,11⟩),(17,⟨1,7,4⟩)],
    [(19,⟨1,16,3⟩),(17,⟨1,7,4⟩)],
    [(19,⟨1,18,16⟩),(17,⟨1,7,4⟩)],
    [(19,⟨0,1,11⟩),(17,⟨1,7,5⟩)],
    [(19,⟨1,0,5⟩),(17,⟨1,7,5⟩)],
    [(19,⟨1,1,1⟩),(17,⟨1,7,5⟩)],
    [(19,⟨1,3,4⟩),(17,⟨1,7,5⟩)],
    [(19,⟨1,4,1⟩),(17,⟨1,7,5⟩)],
    [(19,⟨1,4,16⟩),(17,⟨1,7,5⟩)],
    [(19,⟨1,5,7⟩),(17,⟨1,7,5⟩)]]


def res37_396 : List State := []


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma gain37_396 : sweep 37 L37 B37 bits37 old37_396 = res37_396 := by decide +kernel


def old37_432 : List State := [[(19,⟨1,6,18⟩),(17,⟨1,7,5⟩)],
    [(19,⟨1,7,11⟩),(17,⟨1,7,5⟩)],
    [(19,⟨1,11,13⟩),(17,⟨1,7,5⟩)],
    [(19,⟨1,11,17⟩),(17,⟨1,7,5⟩)],
    [(19,⟨1,14,9⟩),(17,⟨1,7,5⟩)],
    [(19,⟨1,16,0⟩),(17,⟨1,7,5⟩)],
    [(19,⟨1,17,7⟩),(17,⟨1,7,5⟩)],
    [(19,⟨1,18,16⟩),(17,⟨1,7,5⟩)],
    [(19,⟨0,1,15⟩),(17,⟨1,7,8⟩)],
    [(19,⟨1,0,10⟩),(17,⟨1,7,8⟩)],
    [(19,⟨1,3,2⟩),(17,⟨1,7,8⟩)],
    [(19,⟨1,5,8⟩),(17,⟨1,7,8⟩)],
    [(19,⟨1,6,5⟩),(17,⟨1,7,8⟩)],
    [(19,⟨1,8,16⟩),(17,⟨1,7,8⟩)],
    [(19,⟨1,9,14⟩),(17,⟨1,7,8⟩)],
    [(19,⟨1,14,10⟩),(17,⟨1,7,8⟩)],
    [(19,⟨1,14,12⟩),(17,⟨1,7,8⟩)],
    [(19,⟨1,15,7⟩),(17,⟨1,7,8⟩)],
    [(19,⟨1,16,9⟩),(17,⟨1,7,8⟩)],
    [(19,⟨1,17,7⟩),(17,⟨1,7,8⟩)],
    [(19,⟨1,17,17⟩),(17,⟨1,7,8⟩)],
    [(19,⟨1,18,6⟩),(17,⟨1,7,8⟩)],
    [(19,⟨1,18,13⟩),(17,⟨1,7,8⟩)],
    [(19,⟨0,1,8⟩),(17,⟨1,8,11⟩)],
    [(19,⟨0,1,11⟩),(17,⟨1,8,11⟩)],
    [(19,⟨1,0,10⟩),(17,⟨1,8,11⟩)],
    [(19,⟨1,0,14⟩),(17,⟨1,8,11⟩)],
    [(19,⟨1,1,1⟩),(17,⟨1,8,11⟩)],
    [(19,⟨1,1,13⟩),(17,⟨1,8,11⟩)],
    [(19,⟨1,2,2⟩),(17,⟨1,8,11⟩)],
    [(19,⟨1,2,12⟩),(17,⟨1,8,11⟩)],
    [(19,⟨1,3,11⟩),(17,⟨1,8,11⟩)],
    [(19,⟨1,4,16⟩),(17,⟨1,8,11⟩)],
    [(19,⟨1,5,7⟩),(17,⟨1,8,11⟩)],
    [(19,⟨1,5,9⟩),(17,⟨1,8,11⟩)],
    [(19,⟨1,6,5⟩),(17,⟨1,8,11⟩)]]


def res37_432 : List State := [[(37,⟨1,3,7⟩),(19,⟨1,6,5⟩),(17,⟨1,8,11⟩)]]


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma gain37_432 : sweep 37 L37 B37 bits37 old37_432 = res37_432 := by decide +kernel


def old37_468 : List State := [[(19,⟨1,8,2⟩),(17,⟨1,8,11⟩)],
    [(19,⟨1,10,8⟩),(17,⟨1,8,11⟩)],
    [(19,⟨1,11,17⟩),(17,⟨1,8,11⟩)],
    [(19,⟨1,13,1⟩),(17,⟨1,8,11⟩)],
    [(19,⟨1,13,4⟩),(17,⟨1,8,11⟩)],
    [(19,⟨1,14,11⟩),(17,⟨1,8,11⟩)],
    [(19,⟨1,14,12⟩),(17,⟨1,8,11⟩)],
    [(19,⟨1,16,0⟩),(17,⟨1,8,11⟩)],
    [(19,⟨0,1,5⟩),(17,⟨1,8,13⟩)],
    [(19,⟨0,1,16⟩),(17,⟨1,8,13⟩)],
    [(19,⟨1,1,1⟩),(17,⟨1,8,13⟩)],
    [(19,⟨1,2,12⟩),(17,⟨1,8,13⟩)],
    [(19,⟨1,3,4⟩),(17,⟨1,8,13⟩)],
    [(19,⟨1,3,11⟩),(17,⟨1,8,13⟩)],
    [(19,⟨1,5,10⟩),(17,⟨1,8,13⟩)],
    [(19,⟨1,6,7⟩),(17,⟨1,8,13⟩)],
    [(19,⟨1,8,6⟩),(17,⟨1,8,13⟩)],
    [(19,⟨1,9,5⟩),(17,⟨1,8,13⟩)],
    [(19,⟨1,12,8⟩),(17,⟨1,8,13⟩)],
    [(19,⟨1,13,12⟩),(17,⟨1,8,13⟩)],
    [(19,⟨1,14,9⟩),(17,⟨1,8,13⟩)],
    [(19,⟨1,15,3⟩),(17,⟨1,8,13⟩)],
    [(19,⟨1,15,18⟩),(17,⟨1,8,13⟩)],
    [(19,⟨0,1,5⟩),(17,⟨1,9,4⟩)],
    [(19,⟨0,1,16⟩),(17,⟨1,9,4⟩)],
    [(19,⟨1,4,1⟩),(17,⟨1,9,4⟩)],
    [(19,⟨1,4,16⟩),(17,⟨1,9,4⟩)],
    [(19,⟨1,5,10⟩),(17,⟨1,9,4⟩)],
    [(19,⟨1,6,7⟩),(17,⟨1,9,4⟩)],
    [(19,⟨1,7,11⟩),(17,⟨1,9,4⟩)],
    [(19,⟨1,10,14⟩),(17,⟨1,9,4⟩)],
    [(19,⟨1,11,13⟩),(17,⟨1,9,4⟩)],
    [(19,⟨1,13,12⟩),(17,⟨1,9,4⟩)],
    [(19,⟨1,14,9⟩),(17,⟨1,9,4⟩)],
    [(19,⟨1,16,8⟩),(17,⟨1,9,4⟩)],
    [(19,⟨1,16,15⟩),(17,⟨1,9,4⟩)]]


def res37_468 : List State := []


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma gain37_468 : sweep 37 L37 B37 bits37 old37_468 = res37_468 := by decide +kernel


def old37_504 : List State := [[(19,⟨1,17,7⟩),(17,⟨1,9,4⟩)],
    [(19,⟨1,18,18⟩),(17,⟨1,9,4⟩)],
    [(19,⟨0,1,8⟩),(17,⟨1,9,6⟩)],
    [(19,⟨0,1,11⟩),(17,⟨1,9,6⟩)],
    [(19,⟨1,0,5⟩),(17,⟨1,9,6⟩)],
    [(19,⟨1,0,9⟩),(17,⟨1,9,6⟩)],
    [(19,⟨1,3,0⟩),(17,⟨1,9,6⟩)],
    [(19,⟨1,5,7⟩),(17,⟨1,9,6⟩)],
    [(19,⟨1,5,8⟩),(17,⟨1,9,6⟩)],
    [(19,⟨1,6,15⟩),(17,⟨1,9,6⟩)],
    [(19,⟨1,6,18⟩),(17,⟨1,9,6⟩)],
    [(19,⟨1,8,2⟩),(17,⟨1,9,6⟩)],
    [(19,⟨1,9,11⟩),(17,⟨1,9,6⟩)],
    [(19,⟨1,11,17⟩),(17,⟨1,9,6⟩)],
    [(19,⟨1,13,14⟩),(17,⟨1,9,6⟩)],
    [(19,⟨1,14,10⟩),(17,⟨1,9,6⟩)],
    [(19,⟨1,14,12⟩),(17,⟨1,9,6⟩)],
    [(19,⟨1,15,3⟩),(17,⟨1,9,6⟩)],
    [(19,⟨1,16,8⟩),(17,⟨1,9,6⟩)],
    [(19,⟨1,17,7⟩),(17,⟨1,9,6⟩)],
    [(19,⟨1,17,17⟩),(17,⟨1,9,6⟩)],
    [(19,⟨1,18,6⟩),(17,⟨1,9,6⟩)],
    [(19,⟨1,18,18⟩),(17,⟨1,9,6⟩)],
    [(19,⟨0,1,15⟩),(17,⟨1,10,9⟩)],
    [(19,⟨1,0,9⟩),(17,⟨1,10,9⟩)],
    [(19,⟨1,1,6⟩),(17,⟨1,10,9⟩)],
    [(19,⟨1,1,13⟩),(17,⟨1,10,9⟩)],
    [(19,⟨1,2,2⟩),(17,⟨1,10,9⟩)],
    [(19,⟨1,2,12⟩),(17,⟨1,10,9⟩)],
    [(19,⟨1,3,10⟩),(17,⟨1,10,9⟩)],
    [(19,⟨1,4,12⟩),(17,⟨1,10,9⟩)],
    [(19,⟨1,5,7⟩),(17,⟨1,10,9⟩)],
    [(19,⟨1,5,9⟩),(17,⟨1,10,9⟩)],
    [(19,⟨1,10,5⟩),(17,⟨1,10,9⟩)],
    [(19,⟨1,11,3⟩),(17,⟨1,10,9⟩)],
    [(19,⟨1,13,14⟩),(17,⟨1,10,9⟩)]]


def res37_504 : List State := [[(37,⟨1,34,30⟩),(19,⟨1,13,14⟩),(17,⟨1,9,6⟩)]]


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma gain37_504 : sweep 37 L37 B37 bits37 old37_504 = res37_504 := by decide +kernel


def old37_540 : List State := [[(19,⟨1,14,11⟩),(17,⟨1,10,9⟩)],
    [(19,⟨1,16,17⟩),(17,⟨1,10,9⟩)],
    [(19,⟨0,1,11⟩),(17,⟨1,10,12⟩)],
    [(19,⟨1,0,14⟩),(17,⟨1,10,12⟩)],
    [(19,⟨1,1,3⟩),(17,⟨1,10,12⟩)],
    [(19,⟨1,2,12⟩),(17,⟨1,10,12⟩)],
    [(19,⟨1,3,0⟩),(17,⟨1,10,12⟩)],
    [(19,⟨1,5,10⟩),(17,⟨1,10,12⟩)],
    [(19,⟨1,8,2⟩),(17,⟨1,10,12⟩)],
    [(19,⟨1,8,6⟩),(17,⟨1,10,12⟩)],
    [(19,⟨1,12,8⟩),(17,⟨1,10,12⟩)],
    [(19,⟨1,13,1⟩),(17,⟨1,10,12⟩)],
    [(19,⟨1,14,12⟩),(17,⟨1,10,12⟩)],
    [(19,⟨1,15,3⟩),(17,⟨1,10,12⟩)],
    [(19,⟨1,15,18⟩),(17,⟨1,10,12⟩)],
    [(19,⟨1,16,15⟩),(17,⟨1,10,12⟩)],
    [(19,⟨1,18,18⟩),(17,⟨1,10,12⟩)],
    [(19,⟨1,1,3⟩),(17,⟨1,10,13⟩)],
    [(19,⟨1,3,16⟩),(17,⟨1,10,13⟩)],
    [(19,⟨1,5,8⟩),(17,⟨1,10,13⟩)],
    [(19,⟨1,10,14⟩),(17,⟨1,10,13⟩)],
    [(19,⟨1,14,10⟩),(17,⟨1,10,13⟩)],
    [(19,⟨1,14,12⟩),(17,⟨1,10,13⟩)],
    [(19,⟨1,16,15⟩),(17,⟨1,10,13⟩)],
    [(19,⟨1,17,7⟩),(17,⟨1,10,13⟩)],
    [(19,⟨1,17,17⟩),(17,⟨1,10,13⟩)],
    [(19,⟨1,18,6⟩),(17,⟨1,10,13⟩)],
    [(19,⟨0,1,5⟩),(17,⟨1,11,3⟩)],
    [(19,⟨0,1,8⟩),(17,⟨1,11,3⟩)],
    [(19,⟨0,1,11⟩),(17,⟨1,11,3⟩)],
    [(19,⟨0,1,16⟩),(17,⟨1,11,3⟩)],
    [(19,⟨1,0,5⟩),(17,⟨1,11,3⟩)],
    [(19,⟨1,1,1⟩),(17,⟨1,11,3⟩)],
    [(19,⟨1,1,3⟩),(17,⟨1,11,3⟩)],
    [(19,⟨1,3,0⟩),(17,⟨1,11,3⟩)],
    [(19,⟨1,3,4⟩),(17,⟨1,11,3⟩)]]


def res37_540 : List State := []


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma gain37_540 : sweep 37 L37 B37 bits37 old37_540 = res37_540 := by decide +kernel


def old37_576 : List State := [[(19,⟨1,4,1⟩),(17,⟨1,11,3⟩)],
    [(19,⟨1,4,16⟩),(17,⟨1,11,3⟩)],
    [(19,⟨1,5,7⟩),(17,⟨1,11,3⟩)],
    [(19,⟨1,5,10⟩),(17,⟨1,11,3⟩)],
    [(19,⟨1,6,7⟩),(17,⟨1,11,3⟩)],
    [(19,⟨1,6,15⟩),(17,⟨1,11,3⟩)],
    [(19,⟨1,6,18⟩),(17,⟨1,11,3⟩)],
    [(19,⟨1,7,4⟩),(17,⟨1,11,3⟩)],
    [(19,⟨1,7,11⟩),(17,⟨1,11,3⟩)],
    [(19,⟨1,8,2⟩),(17,⟨1,11,3⟩)],
    [(19,⟨1,10,14⟩),(17,⟨1,11,3⟩)],
    [(19,⟨1,11,13⟩),(17,⟨1,11,3⟩)],
    [(19,⟨1,11,17⟩),(17,⟨1,11,3⟩)],
    [(19,⟨1,12,8⟩),(17,⟨1,11,3⟩)],
    [(19,⟨1,12,15⟩),(17,⟨1,11,3⟩)],
    [(19,⟨1,13,4⟩),(17,⟨1,11,3⟩)],
    [(19,⟨1,13,12⟩),(17,⟨1,11,3⟩)],
    [(19,⟨1,14,9⟩),(17,⟨1,11,3⟩)],
    [(19,⟨1,14,12⟩),(17,⟨1,11,3⟩)],
    [(19,⟨1,15,3⟩),(17,⟨1,11,3⟩)],
    [(19,⟨1,16,0⟩),(17,⟨1,11,3⟩)],
    [(19,⟨1,16,8⟩),(17,⟨1,11,3⟩)],
    [(19,⟨1,16,15⟩),(17,⟨1,11,3⟩)],
    [(19,⟨1,17,7⟩),(17,⟨1,11,3⟩)],
    [(19,⟨1,18,6⟩),(17,⟨1,11,3⟩)],
    [(19,⟨1,18,16⟩),(17,⟨1,11,3⟩)],
    [(19,⟨1,18,18⟩),(17,⟨1,11,3⟩)],
    [(19,⟨1,0,9⟩),(17,⟨1,11,5⟩)],
    [(19,⟨1,2,12⟩),(17,⟨1,11,5⟩)],
    [(19,⟨1,4,12⟩),(17,⟨1,11,5⟩)],
    [(19,⟨1,10,5⟩),(17,⟨1,11,5⟩)],
    [(19,⟨1,11,3⟩),(17,⟨1,11,5⟩)],
    [(19,⟨1,16,17⟩),(17,⟨1,11,5⟩)],
    [(19,⟨0,1,2⟩),(17,⟨1,11,8⟩)],
    [(19,⟨1,0,10⟩),(17,⟨1,11,8⟩)],
    [(19,⟨1,0,15⟩),(17,⟨1,11,8⟩)]]


def res37_576 : List State := []


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma gain37_576 : sweep 37 L37 B37 bits37 old37_576 = res37_576 := by decide +kernel


def old37_612 : List State := [[(19,⟨1,1,6⟩),(17,⟨1,11,8⟩)],
    [(19,⟨1,4,16⟩),(17,⟨1,11,8⟩)],
    [(19,⟨1,9,3⟩),(17,⟨1,11,8⟩)],
    [(19,⟨1,9,14⟩),(17,⟨1,11,8⟩)],
    [(19,⟨1,10,8⟩),(17,⟨1,11,8⟩)],
    [(19,⟨1,12,9⟩),(17,⟨1,11,8⟩)],
    [(19,⟨1,15,7⟩),(17,⟨1,11,8⟩)],
    [(19,⟨0,1,2⟩),(17,⟨1,12,4⟩)],
    [(19,⟨1,0,15⟩),(17,⟨1,12,4⟩)],
    [(19,⟨1,1,1⟩),(17,⟨1,12,4⟩)],
    [(19,⟨1,3,4⟩),(17,⟨1,12,4⟩)],
    [(19,⟨1,7,10⟩),(17,⟨1,12,4⟩)],
    [(19,⟨1,9,3⟩),(17,⟨1,12,4⟩)],
    [(19,⟨1,10,5⟩),(17,⟨1,12,4⟩)],
    [(19,⟨1,11,18⟩),(17,⟨1,12,4⟩)],
    [(19,⟨1,14,9⟩),(17,⟨1,12,4⟩)],
    [(19,⟨1,17,0⟩),(17,⟨1,12,4⟩)],
    [(19,⟨1,0,10⟩),(17,⟨1,12,5⟩)],
    [(19,⟨1,0,14⟩),(17,⟨1,12,5⟩)],
    [(19,⟨1,1,3⟩),(17,⟨1,12,5⟩)],
    [(19,⟨1,4,13⟩),(17,⟨1,12,5⟩)],
    [(19,⟨1,5,9⟩),(17,⟨1,12,5⟩)],
    [(19,⟨1,6,5⟩),(17,⟨1,12,5⟩)],
    [(19,⟨1,13,1⟩),(17,⟨1,12,5⟩)],
    [(19,⟨1,14,12⟩),(17,⟨1,12,5⟩)],
    [(19,⟨1,15,18⟩),(17,⟨1,12,5⟩)],
    [(19,⟨1,16,15⟩),(17,⟨1,12,5⟩)],
    [(19,⟨0,1,5⟩),(17,⟨1,12,10⟩)],
    [(19,⟨0,1,16⟩),(17,⟨1,12,10⟩)],
    [(19,⟨1,4,1⟩),(17,⟨1,12,10⟩)],
    [(19,⟨1,4,16⟩),(17,⟨1,12,10⟩)],
    [(19,⟨1,5,10⟩),(17,⟨1,12,10⟩)],
    [(19,⟨1,6,7⟩),(17,⟨1,12,10⟩)],
    [(19,⟨1,7,11⟩),(17,⟨1,12,10⟩)],
    [(19,⟨1,10,14⟩),(17,⟨1,12,10⟩)],
    [(19,⟨1,11,13⟩),(17,⟨1,12,10⟩)]]


def res37_612 : List State := [[(37,⟨1,9,11⟩),(19,⟨1,10,5⟩),(17,⟨1,12,4⟩)],
    [(37,⟨1,9,19⟩),(19,⟨1,6,7⟩),(17,⟨1,12,10⟩)]]


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma gain37_612 : sweep 37 L37 B37 bits37 old37_612 = res37_612 := by decide +kernel


def old37_648 : List State := [[(19,⟨1,13,12⟩),(17,⟨1,12,10⟩)],
    [(19,⟨1,14,9⟩),(17,⟨1,12,10⟩)],
    [(19,⟨1,16,8⟩),(17,⟨1,12,10⟩)],
    [(19,⟨1,16,15⟩),(17,⟨1,12,10⟩)],
    [(19,⟨1,17,7⟩),(17,⟨1,12,10⟩)],
    [(19,⟨1,18,18⟩),(17,⟨1,12,10⟩)],
    [(19,⟨0,1,8⟩),(17,⟨1,13,2⟩)],
    [(19,⟨0,1,11⟩),(17,⟨1,13,2⟩)],
    [(19,⟨1,0,5⟩),(17,⟨1,13,2⟩)],
    [(19,⟨1,3,0⟩),(17,⟨1,13,2⟩)],
    [(19,⟨1,5,7⟩),(17,⟨1,13,2⟩)],
    [(19,⟨1,6,15⟩),(17,⟨1,13,2⟩)],
    [(19,⟨1,6,18⟩),(17,⟨1,13,2⟩)],
    [(19,⟨1,8,2⟩),(17,⟨1,13,2⟩)],
    [(19,⟨1,11,17⟩),(17,⟨1,13,2⟩)],
    [(19,⟨1,14,12⟩),(17,⟨1,13,2⟩)],
    [(19,⟨1,15,3⟩),(17,⟨1,13,2⟩)],
    [(19,⟨1,16,8⟩),(17,⟨1,13,2⟩)],
    [(19,⟨1,17,7⟩),(17,⟨1,13,2⟩)],
    [(19,⟨1,18,6⟩),(17,⟨1,13,2⟩)],
    [(19,⟨1,18,18⟩),(17,⟨1,13,2⟩)],
    [(19,⟨0,1,2⟩),(17,⟨1,13,6⟩)],
    [(19,⟨1,0,9⟩),(17,⟨1,13,6⟩)],
    [(19,⟨1,0,15⟩),(17,⟨1,13,6⟩)],
    [(19,⟨1,1,1⟩),(17,⟨1,13,6⟩)],
    [(19,⟨1,2,12⟩),(17,⟨1,13,6⟩)],
    [(19,⟨1,3,11⟩),(17,⟨1,13,6⟩)],
    [(19,⟨1,4,12⟩),(17,⟨1,13,6⟩)],
    [(19,⟨1,6,8⟩),(17,⟨1,13,6⟩)],
    [(19,⟨1,7,10⟩),(17,⟨1,13,6⟩)],
    [(19,⟨1,9,3⟩),(17,⟨1,13,6⟩)],
    [(19,⟨1,10,5⟩),(17,⟨1,13,6⟩)],
    [(19,⟨1,11,3⟩),(17,⟨1,13,6⟩)],
    [(19,⟨1,12,18⟩),(17,⟨1,13,6⟩)],
    [(19,⟨1,16,17⟩),(17,⟨1,13,6⟩)],
    [(19,⟨1,18,13⟩),(17,⟨1,13,6⟩)]]


def res37_648 : List State := []


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma gain37_648 : sweep 37 L37 B37 bits37 old37_648 = res37_648 := by decide +kernel


def old37_684 : List State := [[(19,⟨0,1,5⟩),(17,⟨1,13,12⟩)],
    [(19,⟨0,1,16⟩),(17,⟨1,13,12⟩)],
    [(19,⟨1,0,10⟩),(17,⟨1,13,12⟩)],
    [(19,⟨1,4,13⟩),(17,⟨1,13,12⟩)],
    [(19,⟨1,4,16⟩),(17,⟨1,13,12⟩)],
    [(19,⟨1,5,10⟩),(17,⟨1,13,12⟩)],
    [(19,⟨1,6,7⟩),(17,⟨1,13,12⟩)],
    [(19,⟨1,7,1⟩),(17,⟨1,13,12⟩)],
    [(19,⟨1,7,11⟩),(17,⟨1,13,12⟩)],
    [(19,⟨1,10,8⟩),(17,⟨1,13,12⟩)],
    [(19,⟨1,13,12⟩),(17,⟨1,13,12⟩)],
    [(19,⟨1,14,9⟩),(17,⟨1,13,12⟩)],
    [(19,⟨1,16,3⟩),(17,⟨1,13,12⟩)],
    [(19,⟨1,16,15⟩),(17,⟨1,13,12⟩)],
    [(19,⟨1,18,18⟩),(17,⟨1,13,12⟩)],
    [(19,⟨1,0,5⟩),(17,⟨1,13,14⟩)],
    [(19,⟨1,1,6⟩),(17,⟨1,13,14⟩)],
    [(19,⟨1,2,2⟩),(17,⟨1,13,14⟩)],
    [(19,⟨1,3,4⟩),(17,⟨1,13,14⟩)],
    [(19,⟨1,3,10⟩),(17,⟨1,13,14⟩)],
    [(19,⟨1,4,1⟩),(17,⟨1,13,14⟩)],
    [(19,⟨1,5,7⟩),(17,⟨1,13,14⟩)],
    [(19,⟨1,6,18⟩),(17,⟨1,13,14⟩)],
    [(19,⟨1,8,16⟩),(17,⟨1,13,14⟩)],
    [(19,⟨1,10,5⟩),(17,⟨1,13,14⟩)],
    [(19,⟨1,13,11⟩),(17,⟨1,13,14⟩)],
    [(19,⟨1,14,11⟩),(17,⟨1,13,14⟩)],
    [(19,⟨1,16,3⟩),(17,⟨1,13,14⟩)],
    [(19,⟨1,17,0⟩),(17,⟨1,13,14⟩)],
    [(19,⟨1,18,16⟩),(17,⟨1,13,14⟩)],
    [(19,⟨0,1,2⟩),(17,⟨1,14,1⟩)],
    [(19,⟨0,1,11⟩),(17,⟨1,14,1⟩)],
    [(19,⟨1,0,4⟩),(17,⟨1,14,1⟩)],
    [(19,⟨1,0,9⟩),(17,⟨1,14,1⟩)],
    [(19,⟨1,3,0⟩),(17,⟨1,14,1⟩)],
    [(19,⟨1,4,12⟩),(17,⟨1,14,1⟩)]]


def res37_684 : List State := [[(37,⟨1,31,12⟩),(19,⟨1,13,12⟩),(17,⟨1,13,12⟩)],
    [(37,⟨1,7,23⟩),(19,⟨1,14,9⟩),(17,⟨1,13,12⟩)],
    [(37,⟨0,1,9⟩),(19,⟨1,14,11⟩),(17,⟨1,13,14⟩)],
    [(37,⟨1,2,17⟩),(19,⟨1,17,0⟩),(17,⟨1,13,14⟩)]]


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma gain37_684 : sweep 37 L37 B37 bits37 old37_684 = res37_684 := by decide +kernel


def old37_720 : List State := [[(19,⟨1,5,8⟩),(17,⟨1,14,1⟩)],
    [(19,⟨1,7,10⟩),(17,⟨1,14,1⟩)],
    [(19,⟨1,8,2⟩),(17,⟨1,14,1⟩)],
    [(19,⟨1,9,11⟩),(17,⟨1,14,1⟩)],
    [(19,⟨1,9,14⟩),(17,⟨1,14,1⟩)],
    [(19,⟨1,10,5⟩),(17,⟨1,14,1⟩)],
    [(19,⟨1,10,16⟩),(17,⟨1,14,1⟩)],
    [(19,⟨1,11,7⟩),(17,⟨1,14,1⟩)],
    [(19,⟨1,12,9⟩),(17,⟨1,14,1⟩)],
    [(19,⟨1,14,12⟩),(17,⟨1,14,1⟩)],
    [(19,⟨1,15,3⟩),(17,⟨1,14,1⟩)],
    [(19,⟨1,16,9⟩),(17,⟨1,14,1⟩)],
    [(19,⟨1,17,17⟩),(17,⟨1,14,1⟩)],
    [(19,⟨1,18,13⟩),(17,⟨1,14,1⟩)],
    [(19,⟨1,18,18⟩),(17,⟨1,14,1⟩)],
    [(19,⟨0,1,11⟩),(17,⟨1,14,7⟩)],
    [(19,⟨1,0,5⟩),(17,⟨1,14,7⟩)],
    [(19,⟨1,1,1⟩),(17,⟨1,14,7⟩)],
    [(19,⟨1,3,4⟩),(17,⟨1,14,7⟩)],
    [(19,⟨1,4,1⟩),(17,⟨1,14,7⟩)],
    [(19,⟨1,4,16⟩),(17,⟨1,14,7⟩)],
    [(19,⟨1,5,7⟩),(17,⟨1,14,7⟩)],
    [(19,⟨1,6,18⟩),(17,⟨1,14,7⟩)],
    [(19,⟨1,7,11⟩),(17,⟨1,14,7⟩)],
    [(19,⟨1,11,13⟩),(17,⟨1,14,7⟩)],
    [(19,⟨1,11,17⟩),(17,⟨1,14,7⟩)],
    [(19,⟨1,14,9⟩),(17,⟨1,14,7⟩)],
    [(19,⟨1,16,0⟩),(17,⟨1,14,7⟩)],
    [(19,⟨1,17,7⟩),(17,⟨1,14,7⟩)],
    [(19,⟨1,18,16⟩),(17,⟨1,14,7⟩)],
    [(19,⟨0,1,18⟩),(17,⟨1,14,10⟩)],
    [(19,⟨1,0,5⟩),(17,⟨1,14,10⟩)],
    [(19,⟨1,1,13⟩),(17,⟨1,14,10⟩)],
    [(19,⟨1,2,12⟩),(17,⟨1,14,10⟩)],
    [(19,⟨1,3,4⟩),(17,⟨1,14,10⟩)],
    [(19,⟨1,4,1⟩),(17,⟨1,14,10⟩)]]


def res37_720 : List State := []


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma gain37_720 : sweep 37 L37 B37 bits37 old37_720 = res37_720 := by decide +kernel


def old37_756 : List State := [[(19,⟨1,5,7⟩),(17,⟨1,14,10⟩)],
    [(19,⟨1,6,18⟩),(17,⟨1,14,10⟩)],
    [(19,⟨1,9,5⟩),(17,⟨1,14,10⟩)],
    [(19,⟨1,18,16⟩),(17,⟨1,14,10⟩)],
    [(19,⟨1,0,10⟩),(17,⟨1,14,14⟩)],
    [(19,⟨1,2,0⟩),(17,⟨1,14,14⟩)],
    [(19,⟨1,3,2⟩),(17,⟨1,14,14⟩)],
    [(19,⟨1,4,13⟩),(17,⟨1,14,14⟩)],
    [(19,⟨1,8,16⟩),(17,⟨1,14,14⟩)],
    [(19,⟨1,9,14⟩),(17,⟨1,14,14⟩)],
    [(19,⟨1,10,14⟩),(17,⟨1,14,14⟩)],
    [(19,⟨1,15,7⟩),(17,⟨1,14,14⟩)],
    [(19,⟨1,16,15⟩),(17,⟨1,14,14⟩)],
    [(19,⟨1,17,7⟩),(17,⟨1,14,14⟩)],
    [(19,⟨0,1,2⟩),(17,⟨1,15,0⟩)],
    [(19,⟨0,1,11⟩),(17,⟨1,15,0⟩)],
    [(19,⟨1,0,5⟩),(17,⟨1,15,0⟩)],
    [(19,⟨1,0,10⟩),(17,⟨1,15,0⟩)],
    [(19,⟨1,1,6⟩),(17,⟨1,15,0⟩)],
    [(19,⟨1,2,2⟩),(17,⟨1,15,0⟩)],
    [(19,⟨1,3,2⟩),(17,⟨1,15,0⟩)],
    [(19,⟨1,3,10⟩),(17,⟨1,15,0⟩)],
    [(19,⟨1,5,7⟩),(17,⟨1,15,0⟩)],
    [(19,⟨1,6,18⟩),(17,⟨1,15,0⟩)],
    [(19,⟨1,7,10⟩),(17,⟨1,15,0⟩)],
    [(19,⟨1,8,12⟩),(17,⟨1,15,0⟩)],
    [(19,⟨1,8,16⟩),(17,⟨1,15,0⟩)],
    [(19,⟨1,9,14⟩),(17,⟨1,15,0⟩)],
    [(19,⟨1,10,5⟩),(17,⟨1,15,0⟩)],
    [(19,⟨1,11,17⟩),(17,⟨1,15,0⟩)],
    [(19,⟨1,12,9⟩),(17,⟨1,15,0⟩)],
    [(19,⟨1,13,11⟩),(17,⟨1,15,0⟩)],
    [(19,⟨1,14,11⟩),(17,⟨1,15,0⟩)],
    [(19,⟨1,15,7⟩),(17,⟨1,15,0⟩)],
    [(19,⟨1,17,7⟩),(17,⟨1,15,0⟩)],
    [(19,⟨1,2,0⟩),(17,⟨1,15,10⟩)]]


def res37_756 : List State := [[(37,⟨1,27,22⟩),(19,⟨1,8,16⟩),(17,⟨1,15,0⟩)]]


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma gain37_756 : sweep 37 L37 B37 bits37 old37_756 = res37_756 := by decide +kernel


def old37_792 : List State := [[(19,⟨1,3,16⟩),(17,⟨1,15,10⟩)],
    [(19,⟨1,6,8⟩),(17,⟨1,15,10⟩)],
    [(19,⟨1,11,3⟩),(17,⟨1,15,10⟩)],
    [(19,⟨1,15,18⟩),(17,⟨1,15,10⟩)],
    [(19,⟨1,18,13⟩),(17,⟨1,15,10⟩)],
    [(19,⟨0,1,11⟩),(17,⟨1,16,4⟩)],
    [(19,⟨1,0,9⟩),(17,⟨1,16,4⟩)],
    [(19,⟨1,1,3⟩),(17,⟨1,16,4⟩)],
    [(19,⟨1,3,0⟩),(17,⟨1,16,4⟩)],
    [(19,⟨1,3,16⟩),(17,⟨1,16,4⟩)],
    [(19,⟨1,5,8⟩),(17,⟨1,16,4⟩)],
    [(19,⟨1,5,10⟩),(17,⟨1,16,4⟩)],
    [(19,⟨1,8,2⟩),(17,⟨1,16,4⟩)],
    [(19,⟨1,9,11⟩),(17,⟨1,16,4⟩)],
    [(19,⟨1,12,8⟩),(17,⟨1,16,4⟩)],
    [(19,⟨1,14,12⟩),(17,⟨1,16,4⟩)],
    [(19,⟨1,15,3⟩),(17,⟨1,16,4⟩)],
    [(19,⟨1,16,15⟩),(17,⟨1,16,4⟩)],
    [(19,⟨1,17,17⟩),(17,⟨1,16,4⟩)],
    [(19,⟨1,18,18⟩),(17,⟨1,16,4⟩)],
    [(19,⟨0,1,8⟩),(17,⟨1,16,16⟩)],
    [(19,⟨0,1,11⟩),(17,⟨1,16,16⟩)],
    [(19,⟨1,0,10⟩),(17,⟨1,16,16⟩)],
    [(19,⟨1,2,2⟩),(17,⟨1,16,16⟩)],
    [(19,⟨1,3,0⟩),(17,⟨1,16,16⟩)],
    [(19,⟨1,5,7⟩),(17,⟨1,16,16⟩)],
    [(19,⟨1,6,5⟩),(17,⟨1,16,16⟩)],
    [(19,⟨1,6,15⟩),(17,⟨1,16,16⟩)],
    [(19,⟨1,7,1⟩),(17,⟨1,16,16⟩)],
    [(19,⟨1,8,2⟩),(17,⟨1,16,16⟩)],
    [(19,⟨1,11,17⟩),(17,⟨1,16,16⟩)],
    [(19,⟨1,14,11⟩),(17,⟨1,16,16⟩)],
    [(19,⟨1,14,12⟩),(17,⟨1,16,16⟩)],
    [(19,⟨1,15,3⟩),(17,⟨1,16,16⟩)],
    [(19,⟨1,18,18⟩),(17,⟨1,16,16⟩)]]


def res37_792 : List State := [[(37,⟨1,32,20⟩),(19,⟨1,6,8⟩),(17,⟨1,15,10⟩)]]


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma gain37_792 : sweep 37 L37 B37 bits37 old37_792 = res37_792 := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma sections37 : table19 = old37_0 ++ old37_36 ++ old37_72 ++ old37_108 ++ old37_144 ++ old37_180 ++ old37_216 ++ old37_252 ++ old37_288 ++ old37_324 ++ old37_360 ++ old37_396 ++ old37_432 ++ old37_468 ++ old37_504 ++ old37_540 ++ old37_576 ++ old37_612 ++ old37_648 ++ old37_684 ++ old37_720 ++ old37_756 ++ old37_792 := by decide +kernel


def through37 : List State := res37_0 ++ res37_36 ++ res37_72 ++ res37_108 ++ res37_144 ++ res37_180 ++ res37_216 ++ res37_252 ++ res37_288 ++ res37_324 ++ res37_360 ++ res37_396 ++ res37_432 ++ res37_468 ++ res37_504 ++ res37_540 ++ res37_576 ++ res37_612 ++ res37_648 ++ res37_684 ++ res37_720 ++ res37_756 ++ res37_792


set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
lemma first37 : next37 = through37 := by
  change sweep 37 L37 B37 (mask 37 table19) table19 = _
  rw [bits37eq, sections37]
  simp only [sweep_append, gain37_0, gain37_36, gain37_72, gain37_108, gain37_144, gain37_180, gain37_216, gain37_252, gain37_288, gain37_324, gain37_360, gain37_396, gain37_432, gain37_468, gain37_504, gain37_540, gain37_576, gain37_612, gain37_648, gain37_684, gain37_720, gain37_756, gain37_792]
  rfl

def table37 : List State := [[(37,⟨1,10,15⟩),(19,⟨1,11,3⟩),(17,⟨1,2,0⟩)],
    [(37,⟨1,30,14⟩),(19,⟨1,5,10⟩),(17,⟨1,4,5⟩)],
    [(37,⟨1,3,7⟩),(19,⟨1,6,5⟩),(17,⟨1,8,11⟩)],
    [(37,⟨1,34,30⟩),(19,⟨1,13,14⟩),(17,⟨1,9,6⟩)],
    [(37,⟨1,7,23⟩),(19,⟨1,14,9⟩),(17,⟨1,13,12⟩)],
    [(37,⟨1,27,22⟩),(19,⟨1,8,16⟩),(17,⟨1,15,0⟩)]]


def prune37 := clear 17 B17 next37

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma last37 : clear 17 B17 through37 = table37 := by decide +kernel


lemma cut37 : prune37 = table37 := by unfold prune37; rw [first37,last37]
end C13
end Joint
namespace Joint
namespace C13
def D67 : List Mat := [
    ⟨⟨7,140,-108⟩,⟨46,-18,-11⟩,⟨4,13,34⟩⟩,
    ⟨⟨7,-140,108⟩,⟨46,18,11⟩,⟨4,-13,-34⟩⟩,
    ⟨⟨58,55,30⟩,⟨20,-18,-89⟩,⟨5,-38,28⟩⟩,
    ⟨⟨58,-55,-30⟩,⟨20,18,89⟩,⟨5,38,-28⟩⟩,
    ⟨⟨62,53,-42⟩,⟨2,-48,-77⟩,⟨7,-34,32⟩⟩,
    ⟨⟨62,-53,42⟩,⟨2,48,77⟩,⟨7,34,-32⟩⟩,
    ⟨⟨50,91,-78⟩,⟨26,-84,5⟩,⟨7,-2,40⟩⟩,
    ⟨⟨50,-91,78⟩,⟨26,84,-5⟩,⟨7,2,-40⟩⟩,
    ⟨⟨42,105,-94⟩,⟨24,-74,-25⟩,⟨11,-6,36⟩⟩,
    ⟨⟨42,-105,94⟩,⟨24,74,25⟩,⟨11,6,-36⟩⟩,
    ⟨⟨18,135,-2⟩,⟨36,2,-71⟩,⟨11,-18,36⟩⟩,
    ⟨⟨18,-135,2⟩,⟨36,-2,71⟩,⟨11,18,-36⟩⟩,
    ⟨⟨33,120,4⟩,⟨6,34,-115⟩,⟨16,-21,6⟩⟩,
    ⟨⟨33,-120,-4⟩,⟨6,-34,115⟩,⟨16,21,-6⟩⟩,
    ⟨⟨31,8,132⟩,⟨10,102,-59⟩,⟨16,-11,-14⟩⟩,
    ⟨⟨31,-8,-132⟩,⟨10,-102,59⟩,⟨16,11,14⟩⟩,
    ⟨⟨19,16,-152⟩,⟨20,-96,41⟩,⟨16,17,6⟩⟩,
    ⟨⟨19,-16,152⟩,⟨20,96,-41⟩,⟨16,-17,-6⟩⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma D67ok : D67.all (valid (g 13) (f 13) 67) = true := by decide +kernel

def B67 : List Mat := [
    ⟨⟨-7,-68,-108⟩,⟨32,-5,-4⟩,⟨10,-56,49⟩⟩,
    ⟨⟨-7,68,108⟩,⟨32,5,4⟩,⟨10,56,-49⟩⟩,
    ⟨⟨-3,-144,16⟩,⟨32,-5,8⟩,⟨8,-18,69⟩⟩,
    ⟨⟨-3,144,-16⟩,⟨32,5,-8⟩,⟨8,18,-69⟩⟩,
    ⟨⟨-31,-112,-28⟩,⟨28,-35,8⟩,⟨14,16,-63⟩⟩,
    ⟨⟨-31,112,28⟩,⟨28,35,-8⟩,⟨14,-16,63⟩⟩,
    ⟨⟨-5,-44,-128⟩,⟨28,-35,20⟩,⟨-4,-62,45⟩⟩,
    ⟨⟨-5,44,128⟩,⟨28,35,-20⟩,⟨-4,62,-45⟩⟩,
    ⟨⟨-42,-105,-10⟩,⟨25,-38,-10⟩,⟨10,-42,63⟩⟩,
    ⟨⟨-42,105,10⟩,⟨25,38,10⟩,⟨10,42,-63⟩⟩,
    ⟨⟨-7,-140,4⟩,⟨24,11,-52⟩,⟨26,-16,33⟩⟩,
    ⟨⟨-7,140,-4⟩,⟨24,-11,52⟩,⟨26,16,-33⟩⟩,
    ⟨⟨-46,-101,82⟩,⟨23,-50,26⟩,⟨4,-32,-45⟩⟩,
    ⟨⟨-46,101,-82⟩,⟨23,50,-26⟩,⟨4,32,45⟩⟩,
    ⟨⟨-18,-57,158⟩,⟨23,-50,14⟩,⟨-10,-54,-9⟩⟩,
    ⟨⟨-18,57,-158⟩,⟨23,50,-14⟩,⟨-10,54,9⟩⟩,
    ⟨⟨-5,-148,80⟩,⟨20,-11,-52⟩,⟨28,-2,21⟩⟩,
    ⟨⟨-5,148,-80⟩,⟨20,11,52⟩,⟨28,2,-21⟩⟩,
    ⟨⟨-33,-120,100⟩,⟨20,-43,-20⟩,⟨-10,-12,-57⟩⟩,
    ⟨⟨-33,120,-100⟩,⟨20,43,20⟩,⟨-10,12,57⟩⟩,
    ⟨⟨-46,-107,22⟩,⟨17,-26,-46⟩,⟨-8,28,-69⟩⟩,
    ⟨⟨-46,107,-22⟩,⟨17,26,46⟩,⟨-8,-28,69⟩⟩,
    ⟨⟨-57,-60,76⟩,⟨16,-29,68⟩,⟨10,-60,9⟩⟩,
    ⟨⟨-57,60,-76⟩,⟨16,29,-68⟩,⟨10,60,-9⟩⟩,
    ⟨⟨-50,-39,-78⟩,⟨15,-62,10⟩,⟨18,6,-55⟩⟩,
    ⟨⟨-50,39,78⟩,⟨15,62,-10⟩,⟨18,-6,55⟩⟩,
    ⟨⟨-58,-75,30⟩,⟨15,-58,50⟩,⟨0,0,67⟩⟩,
    ⟨⟨-58,75,-30⟩,⟨15,58,-50⟩,⟨0,0,-67⟩⟩,
    ⟨⟨-59,-36,-48⟩,⟨12,13,-72⟩,⟨12,-54,-5⟩⟩,
    ⟨⟨-59,36,48⟩,⟨12,-13,72⟩,⟨12,54,5⟩⟩,
    ⟨⟨-59,-68,48⟩,⟨12,-35,72⟩,⟨-4,34,43⟩⟩,
    ⟨⟨-59,68,-48⟩,⟨12,35,-72⟩,⟨-4,-34,-43⟩⟩,
    ⟨⟨-31,-96,132⟩,⟨12,35,44⟩,⟨-18,48,1⟩⟩,
    ⟨⟨-31,96,-132⟩,⟨12,-35,-44⟩,⟨-18,-48,-1⟩⟩,
    ⟨⟨-62,-25,62⟩,⟨9,22,58⟩,⟨10,-50,57⟩⟩,
    ⟨⟨-62,25,-62⟩,⟨9,-22,-58⟩,⟨10,50,-57⟩⟩,
    ⟨⟨-57,-60,-28⟩,⟨8,19,-76⟩,⟨-10,60,-39⟩⟩,
    ⟨⟨-57,60,28⟩,⟨8,-19,76⟩,⟨-10,-60,39⟩⟩,
    ⟨⟨-18,-21,154⟩,⟨7,-70,22⟩,⟨28,-12,21⟩⟩,
    ⟨⟨-18,21,-154⟩,⟨7,70,-22⟩,⟨28,12,-21⟩⟩,
    ⟨⟨-58,-23,82⟩,⟨7,-70,34⟩,⟨-10,-34,-39⟩⟩,
    ⟨⟨-58,23,-82⟩,⟨7,70,-34⟩,⟨-10,34,39⟩⟩,
    ⟨⟨-63,0,-52⟩,⟨4,67,-52⟩,⟨10,0,-63⟩⟩,
    ⟨⟨-63,0,52⟩,⟨4,-67,52⟩,⟨10,0,63⟩⟩,
    ⟨⟨-58,-55,74⟩,⟨1,46,38⟩,⟨14,-26,63⟩⟩,
    ⟨⟨-58,55,-74⟩,⟨1,-46,-38⟩,⟨14,26,-63⟩⟩,
    ⟨⟨-62,-25,-42⟩,⟨1,62,-62⟩,⟨-10,50,17⟩⟩,
    ⟨⟨-62,25,42⟩,⟨1,-62,62⟩,⟨-10,-50,-17⟩⟩,
    ⟨⟨-18,-135,106⟩,⟨1,-26,-58⟩,⟨-26,6,-33⟩⟩,
    ⟨⟨-18,135,-106⟩,⟨1,26,58⟩,⟨-26,-6,33⟩⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma B67ok : B67.all (valid (g 13) (g 13) 67) = true := by decide +kernel

def L67 := bad (g 13) (2*13) 67 D67

/- A 12-bit hint for each of the 4557 points. The checked alternatives are
one direct matrix, or two distinct self maps. No property of the packing
is used in the proof. -/
private def hints67 : ℕ := 0x6600009b000011d0000000000003d501000d0d700000000000055f00032800000600000000718c4dc01151b00096b0000010000000008a60000001f106f00000b0004160000020000002cd00000000f0000000000ac0002a90000030047e322d0090000000000007e700500000000100000000b0000060000110070000042d100086539d0c50005ad1df00e0009f116e0006ab00c00000200000800000008f00000062f45c00000000000000300d0000000000000003128a200f9300000000000000000107290000000000060006290070000004610001de0000000000000004f100019300d00000200010b00000800500000000000e0eb82824f21b0035ea7a529500400000000000900b0005700000010000108ed0002e300000000000000039c00000f0000000003e400001100000009bb710000000000020009e900b0000000084a40006de00000000014a001000000000000421000000399b2e00961800e00001000000000c0d00000000004ef0005220000050000000005a701106500000d00032000600a00400700000000f0000003a600f0052254520005140000031a000000000000000000414900000000000901000075e00000d00a000000000b2c96e00000000006a00000e01100012200092736800b8211d10000060000000073da00000000000000000000000000200100000059800000000000000000000f00001000000900000b15500034f00000005d0000005656e90002d70050000000006a00007eb1d84ee0a72538ea00100400629c00000700000000000c3f10000021280000000000000002160000ec00800000a0000030008ad00000000019000000000000000000014f00f00100000000000000c1e15ec000000000000000000a2d00000000a0060008eb00000d7ae5710020007e500000020e00000049b00000b00500800000300000035700000076800025a10a00401000029300067000904200000500d00015c0000000000d100000000000b00f0049670000000060000000070023530002222da6a300000066b0000004693ee8aa0030000000005a60000000007ec0000103af05400e00000100c00000900000000000000000000a0000110850008201680000000009ac00082700000600223100700000000000000000f3a000076200000c00300000100000000a00006b326010000000aee00400000000d4b000000000900000000b00072f01100051e00000e5a10000000000000001992cc55a41800045d0000000070000000004978a800000000d00300005300b00800000072301000000000f3e60000000000d90000b02d846b6ec00900000001176e5e01ed00000000000000000000500000000096f00000000000000000018d00e00400c00000000a0022a70060010050000000080000000000000000000a20009280040002553f000000000029f0090001d400000f00010d00000a7ab0000000003170ea0004ae4e500000100000000000000000000b00000000242919c73100000600000000715900000e4580000037ed5e400051c3110009f07e20000111e000000900000000000100000d000a6c0000000000050000006ad00045f5d800f00000020a00000000411a00226e0000003710000490e10067a700000700000000300000000016500001000000800000000000a00000e00c2e200000e0000006e500000000000000000035e00000000000021c0000000000000000000020570004e000053100a00000000f49f00600c32700342e00000000001000512c000000008000000154baf00d00000000000469b4700112587a68a900000000900000022900000032c00c04d00000000000200400000000b0002710005de0000002a500d45900300065b007001a6b00000041c0002ea0000080000001ae6df0000000000000111700000003640000009ef1170090005150000000000000e200000a3d40050000000000010d50b100000000000000e0000030000000064d700000700000000500000000000000841d0000001eb00a011000004af01a80000009ad24b00f00000c00928d0000005df00b00000000000022f0000506a20003e300d00000011b0000020000000100000000000060000000070005e700000000c00e00800b8640110000004100006b000000055800000000000d00019b0090009ea00000004a147000000a6e00500100f51a0000000000000000023e10a382f00400000036c00000000025100000a00300d7270000000084e12e551700000000000400000011c41a00000000126c0690000090002090009ed00019100036b00000a00000016a0a000000000255e00000032e0000000003e2a7100f00b0000000030100006af00000065d00000000600000000500000035605f00000000000000000020f00000900000000000000000b09000000500000e1251a139800200000000076b0c400000400052a63100d0000000032ce26200092e0005ac29e0000000006e400600f56800700001100000100800000000000000000a00956400028f00000072c00d0002df00000000000200000000000000000019a0000000007b100000e0030000005eb0001290010003ea0001e20003630e500000501100000731c00000000046700b0000007f000400000c66f0005a821200039300025700000200000000000000000000100000000400001000000345419f00000b0000002591d20005180002a000c00001100e00000606c3a30070000000080007ad12773000000d00022e0000000820000000000000000000094a50005ef00000f7610000050009e8bb10030000000003a80001e500000000071c18a00000d0110000000000050005960063df000007000008000563b3008700400000a96a00000000000000000000000026900900046e00128b11200000b00000200061d6660cf000b6f00000000000000f0000c800a00000000029d00000019e0000004e800609300000700830e63000b6ac00000166792500000076d00000082b0000000000095aa0000000000000000020003940000000002db9ee0005e900d4240000040030000000001060006ef00000006000000000010700600000c00700f00000000400014e0000003a72de7208e80004a300000d0000090000000000000020006eb00000000000000a0000100004e60005250037711d000004f62c0005ae00000032100b0110006693540000000000000af00100000000019200000a0005613e700016c00045700f00000900092d0000000000056a400b00065e01000000000000004c0039eb00400000000086a00000100000001100c00000009f00000e0000000002ee29139b00000000000000000d0060000080075af0000000000000090021560000000002a276501005500100000000f0000030002d41310007260003a100000001100000d7e852b00000000042c6ea00a00021700000046d00000000000000000000000600882e00700400b3180000000000000000000001a700000034e0000007a20036e3000460ab100400000000001100000000000000000f00000000b00020b59c26500000010f0002ab000556000000a6a0de37000000600000000700000000000000000c0000000000012e400e00000200951f0450003ac00500000000d14600000000096600000000000020c0000000000004a900000000000500c0000002ec00f00000087000100000800600400000700000000d00000a4550006dc0680000020000e70090000100000001d90002ae3d800b00000300e0000005e117100000001192f00100000039000a00d00000000029a0000000008b000000000000800000666400000705600000000f0000000000020000000000100091e700000000500000000000000349210c5283ec0007f10110040000ee00c2dc0001578e521492600e000000000000000c3000000000005c00800452c00641100000700000000000000200000001008600000000900c00026700000000f0032a100000046a00001100a00000000100d00000021a00000000000069d0005e666816212e00b0000000000000050000e000000000e45b00000700e00200a01000000000000000000d0095da00100500000365f00055c00000b0000009b100000000422b00000000000faec3d30000000000000004ad1a60000000000000006221488a300000006428cbf00000002e800000000800011e0000060000000098af7e400010800e0000110002970000000f121d00000000000000000000000000000035f2d50000003eb00000c00086656a05b76900500a0000000005e58f000016300000000d39a00409800000000000100b0020070000004ec00031342800022700000c000a6f5db00400000000000000e00000000011900000005800d0003a48ac0d200b52600000000026d0010003300000891aa0000000004a20085a300f1e900000200000000000700000000076000000000000000900300500001100035000000004b00061c00000186f0000000000009a80000000000000050a60003de0000000000000000000000000000040082eb0100020005e236a00600016400700a721000000000000003009011aac0004d820841300059a00d2b100b3ae00000000000000000000000000000000000000036f00a27000c55b0003d21c9519000a6d0100080020000000000006e000b0061a50000073ab62300000301132a00900500000000000000000000000100041f0000670040000000000009690000000000008ae0000005dd00008a0000003910000100000040020080000000000007a100000000000600000000100300022800e56200946300000000016b0480002f10000002ac0000000004e700a11386d36500000c0990000000d800000000000f00000000000000561aaae00000d0001e60003e92d200052d00000000600300a00000000000005900535b00c0000001a200093162400000000000b0047a809a5ab8a700000d00042a00000031439e0000000000000000000000000000001dc13000000025600001000000f0c900182586e0080000000000000df000009000000329000000c3124d0a50000008621895e300000000000000016746c000000000000000412b2d00e0000000011ea00500000097000000000a00059d00069e00200000400061b00800c00000000000000001100b00300f00600049a00700000012100000400000000000100a0ef1a36a962700065c0000000000001db00000000c00000000000b0100004ab00000026000200e0000002a600000d0080000000470110000000030000000000000060003d00074ed00500909d000000000bf100000f00000000000f8e71d592419600031d00d12f00000501083000042d4e90cd45300200000000000000400000022600801100000000000300000000000e0000000970060006a500700000900100000087100000000025b00000000000c00b3510000000000000100000001b062000000000f00200000a41926f0002180000000110000081260000030010a971d00049400b00000c0000000060000050070090000008b100000000e32d00000000d0040000000004680000000000001cd0000000000009a70000000008ee00c00000000436d0000844de00800300000f32500000000000000d0000000000000000060000000070003b111faab00000059700026a0000ce0000002a455d1ca00000a00000000e000000000000000010000000000005a704a10007220027630010001870000001660000000000000000000002d900a0050067ef0090070000000000000000000004ac0000001d600000b72b3ed0000000004ea82900c0010100000003600006e70000f031500000200000e0000000000940117a426300000000019700300800038f00000056e00600900000700c00000000000000135a25032f00000000000f00005e00000000d0100000000000008ab000000000005a2a00208d00000000000001169f00000a6650040000000008ec00000800000e4960001ad0004265a000000b00015300000000000006e0000000000003956a800001000a2e000000056f0005ed08e0002117b00024e400052700001100000b00000000000072a00000300000000000000800000c0004620009296e131f36600000118f00000500000000e00600d0000070c60000000000a100000072e0000c70000000000020050003e500c628000a2f31a00000000035500000300000000100000056b0080000000007ea0000007ac0000008e46a600000066d00a5f12cf00900600005200752900000015f00000025c00000000000b10900000e001000000000bae00010e6a75dc00000300000a0000d324a0004af0000082a80000000000000000000000009ab00b000005046af15a200000900000600041e00755700000400000000001000c00014b6dd000000000224000369000000000002b700000000040007a000e00062e0004640080000000000000000000430000001ef00000c0006f10e676c0000090000000063620ad00700000f01000000d2610004d900121329800000000a00015e495002000011000005000000000000000000000000000003a292960003520001d35690006ae00d00000583100000000a4a60010000002dd0060000100040001243a200022300042b0000000e800062a00000000200f00077000000000015b00000000000000000000300000000031e00000c6ed00000024e0005a50080000000000000000000090000000100000065a900e00772500000000025f56d0008ef0002a330f00200000000c5f04eb0000050001057aa0000000000033591600e400f00000400005100a0000000000000000080001ce00100000000000000009e39700000b00400000000700000069c00000066e00001100200000000a00eab04230000000002ef00000059f0030000000611ab00100000b0003aa000150000a2c0001c80000080000a82ad0000000003db0dd0000000050000000004d63245200090000006e600c00000b0002900000000013ad0000000057ee0624200030000000000000004db00e000004aaf00000018608b000000a2b00000815a00000c0000000005990000006710003d10000000108a500a00900f00d0000006260000060000000070000000000110000020030000da00000000c4220006630910001ee00000000000000a61e00000024c00800d00000e28a96c000000169b3100500001000b22a0000003dc00900000000000000400000100600051600700000000200000f00000000000007011400000000000000041500b0001230000000000004d40000080d6a2e0000003a50000001b101000100000000071e16f00000000900032b0003dd000000aaa00000669a00000249800c26400000061f0002b000000a00000000500300000000008c00d2ed0000001e80000000040000008687672990104b165a00500000000000cb6e1950000000090000000ed0040110000000003ef0022e600d00745e00e00000000b4f00005210000960030000000000000000001dd00000000000039f00000000000000000072400100000f00032300800f00000b0000000000090000110001a40000000000020000000060007660071200880003b00000002af0030db0050000001cb00000100e61949e00066c000000004000000000aad00000c000000000000000008000221010000823a310002d04dd00000d82c00200049900f0001980060000010070006f015d3e800300000000a00000000000000000000000052446f00012b2d600000000076a00b0000cc00000e00021500000825e0000000004312940000058e900006300000000000000000000900000000462500726600300b00000000d00500f14c0000000000000000009ae00000000000400000000000000000022c6217af01000000000872d4aa31907100011800000000042700e0000000116e200000100900a09200000200c00000086945600000000000600000049c0003d959b30d15800000000000000056000f0004df0000106ee00000a00000000800000147100c000000005b2f0000000112e70aa00000b00000000000000200d0007a300036100e0000000000000000061f00030070007e600096d0000000001a900000004401000000b00000000000000000000800000d00000000f09536e01100082d00000000056700000000000286b42f4a80000006aa00000066231b1e30003920030060000000070000009a600500e00a00000000011000000000019d00000c0040017e10086b10002520000110050cb29b0007a900000039600000000200000900400a00045a0000001cf0000008240000035b076f00c00092a00000700b0010009ec00000000000000000062d22000d00000000000000000e18e00000000000000000015100008300086c00000200000b00000912d0001d70000000010000000e900300043000d00000000000600025d00700500092b29206652f21982a0006610000000000043160007285a400000009c00000038e00019400a00000800001100000e00000000000000000055900000000000300000000000000000000000041b0060000000070002107e000a3a98e60000e300001000f0000ab0000000009afaed00000000000b00c00079f0000110080000000001880050000000000010001610020004d50004931e400400e36700000000e00000000600500b0072e100000c0000a40105660000000000040004e300052e00000000011100d00100001100000f5d9008aef3580000003e000000000000000018b00000000071f00046500900000000aa28000003000000000bb005a00000000000042500100000000e00035d00000000000000032200092c0110000000005b100000a00800000000000525476462b0021da28e7e912a00f0000000000040090000ca00000300000c15200053000000000000000021f0004a00000000065e80000070000100006e80110000000000000008f100e8632d300000000000000000c00200000000000049d5ee00000004e00000000900000300000d66a0001afa3000000f21e56c00110435c8a400031000500000601000000700000a0000000000000000048260000000000000081ec82200500200026800006d00000000000e00000030c0010000030003d700000a0000ae2300000008670000000000000009aa0004da01051d14d0060000000070002e900059e00000000000011600c0114140000000000000dc0009710006a10005230000000d400000000300000900075f20d0009682f03d600000e0000004a700000000000c0000050000001ac26b0060000000072aa16d00000000400000d00000000046600000000f0004173319a90001cc79e0000080010020000001150000004e20000000000001458e33cf0000009e7006008c710020101c700000004100000000000000000000000000000034d00c6db2cb00a6594510000005d74d3b6d00000000024900400000086100096575d0005550000000000000c30007dfa6900000e000000befaeb000

private def pick67 (v : V) : ℕ :=
  let k := if v.x == 0 then (if v.y == 0 then 0 else 1+v.z.toNat)
    else 68+67*v.y.toNat+v.z.toNat
  (hints67 >>> (12*k)) % 4096

private def validHint67 (v : V) (n : ℕ) : Bool :=
  if n < 64 then
    match D67[n]? with
    | some T => hits 67 v T
    | none => false
  else
    match B67[n/64-1]?, B67[n%64]? with
    | some U, some V' => decide (U ≠ V') && hits 67 v U && hits 67 v V'
    | _, _ => false

private def squares67 : ℕ := 61808106872519771730

private def checkPoint67 (v : V) : Bool :=
  !(squares67.testBit ((-(2*13)*(g 13).eval v) % 67).toNat) ||
    validHint67 v (pick67 v)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
private theorem allHints67 : (chart 67).all checkPoint67 = true := by
  decide +kernel

private theorem splitMask67 (v : V) (h : splitAt (g 13) (2*13) 67 v = true) :
    squares67.testBit ((-(2*13)*(g 13).eval v) % 67).toNat = true := by
  have ht : (List.range 67).all (fun i =>
      i == 0 || squares67.testBit (((i:ℤ)^2)%67).toNat) = true := by decide +kernel
  obtain ⟨i,hi,hm⟩ := List.any_eq_true.mp h
  rw [Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at hm
  have hs := List.all_eq_true.mp ht i hi
  rw [Bool.or_eq_true,beq_iff_eq] at hs
  have hh := hs.resolve_left hm.1
  have e : ((i:ℤ)^2)%67 = (-(2*13)*(g 13).eval v)%67 := by
    simpa only [Nat.cast_ofNat] using hm.2
  rw [e] at hh
  exact hh

private theorem two_mem67 (l : List Mat) {U W : Mat}
    (h : U ≠ W) (hu : U ∈ l) (hw : W ∈ l) : 2 ≤ l.length := by
  rcases l with _ | ⟨a, _ | ⟨b,t⟩⟩
  · contradiction
  · exact (h ((List.mem_singleton.mp hu).trans (List.mem_singleton.mp hw).symm)).elim
  · simp

private theorem validHint67_sound (v : V) (n : ℕ) (h : validHint67 v n = true)
    (hd : notDirect 67 D67 v = true) : 2 ≤ (B67.filter (hits 67 v)).length := by
  unfold validHint67 at h
  split at h
  · cases he : D67[n]? with
    | none => simp only [he] at h; contradiction
    | some T =>
      rw [he] at h
      have he' : D67.any (hits 67 v) = true :=
        List.any_eq_true.mpr ⟨T,List.mem_of_getElem? he,h⟩
      unfold notDirect at hd
      rw [he'] at hd
      contradiction
  · cases hu : B67[n/64-1]? with
    | none => simp only [hu] at h; contradiction
    | some U =>
      cases hw : B67[n%64]? with
      | none => simp only [hu,hw] at h; contradiction
      | some W =>
        simp only [hu,hw,Bool.and_eq_true,decide_eq_true_eq] at h
        exact two_mem67 _ h.1.1
          (List.mem_filter.mpr ⟨List.mem_of_getElem? hu,h.1.2⟩)
          (List.mem_filter.mpr ⟨List.mem_of_getElem? hw,h.2⟩)

lemma two67 : L67.all (fun v => decide (2 ≤ (B67.filter (hits 67 v)).length)) = true := by
  refine List.all_eq_true.mpr fun v hv => decide_eq_true ?_
  obtain ⟨hc,ht⟩ := List.mem_filter.mp hv
  rw [Bool.and_eq_true] at ht
  obtain ⟨hs,hd⟩ := ht
  have he := List.all_eq_true.mp allHints67 v hc
  unfold checkPoint67 at he
  rw [splitMask67 v hs,Bool.not_true,Bool.false_or] at he
  exact validHint67_sound v _ he hd

def next67 : List State := next 67 L67 B67 table37

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma cut67 : next67 = [] := by decide +kernel

end C13
end Joint
namespace Joint.C13
lemma done (m : ℕ) (hs : ∀ p ∈ ([17, 19, 37, 67] : List ℕ),
    ∃ s : ℕ, 0 < s ∧ s < p ∧ p ∣ 2*13*(m % 10409321) + s^2)
    (v : V) (hg : (g 13).eval v = m) : ∃ y : V, (f 13).eval y = m := by
  by_contra! hf
  have h0 := beginCover (g 13) m
  have stage17 := advance h0 (by decide) hf 17 (by decide)
    (getSplit (g 13) 13 m 10409321 17 (by decide) (by decide) (hs 17 (by decide)))
    D17 B17 L17 D17ok B17ok rfl two17
  have h1 := stage17
  change Encloses _ _ _ next17 at h1
  rw [cut17] at h1
  have stage19 := advance h1 (by decide) hf 19 (by decide)
    (getSplit (g 13) 13 m 10409321 19 (by decide) (by decide) (hs 19 (by decide)))
    D19 B19 L19 D19ok B19ok bad19 two19
  have h2 := stage19
  change Encloses _ _ _ next19 at h2
  rw [cut19] at h2
  have stage37 := advance h2 (by decide) hf 37 (by decide)
    (getSplit (g 13) 13 m 10409321 37 (by decide) (by decide) (hs 37 (by decide)))
    D37 B37 L37 D37ok B37ok bad37 two37
  have h3 := prune stage37 (by decide) 17 (by decide) B17 B17ok
  change Encloses _ _ _ prune37 at h3
  rw [cut37] at h3
  have stage67 := advance h3 (by decide) hf 67 (by decide)
    (getSplit (g 13) 13 m 10409321 67 (by decide) (by decide) (hs 67 (by decide)))
    D67 B67 L67 D67ok B67ok rfl two67
  have h4 := stage67
  change Encloses _ _ _ next67 at h4
  rw [cut67] at h4
  obtain ⟨s,hs,_⟩ := h4 v hg
  exact List.not_mem_nil hs
end Joint.C13
namespace OMA.R_oeis_a270969_R2

theorem proveH2 : H2 := by
  intro c hc m _ _ hs u v t e
  rcases hc with rfl | rfl | rfl
  · obtain ⟨y,hy⟩ := Joint.C11.done m hs ⟨u,v,t⟩ (by
      rw [← e]
      norm_num [Joint.g,Joint.Form.eval] <;> ring)
    refine ⟨y.x,y.y,y.z,?_⟩
    simpa [Joint.f,Joint.Form.eval] using hy
  · obtain ⟨y,hy⟩ := Joint.C12.done m hs ⟨u,v,t⟩ (by
      rw [← e]
      norm_num [Joint.g,Joint.Form.eval] <;> ring)
    refine ⟨y.x,y.y,y.z,?_⟩
    simpa [Joint.f,Joint.Form.eval] using hy
  · obtain ⟨y,hy⟩ := Joint.C13.done m hs ⟨u,v,t⟩ (by
      rw [← e]
      norm_num [Joint.g,Joint.Form.eval] <;> ring)
    refine ⟨y.x,y.y,y.z,?_⟩
    simpa [Joint.f,Joint.Form.eval] using hy
end OMA.R_oeis_a270969_R2

theorem OMA.solutionH2 : OMA.R_oeis_a270969_R2.H2 := OMA.R_oeis_a270969_R2.proveH2
end

section
-- Step oeis-a270969.R2.H3 of the weighted conjecture in OEIS A270969
-- Credit: @YhuiYin

namespace OMA.R_oeis_a270969_R2

namespace ShiftCheck


set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
def per (c : ℕ) : ℕ := if c = 11 then 6786 else if c = 12 then 37582 else 10409321

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
def primes (c : ℕ) : List ℕ :=
  if c = 11 then [3,13,29] else if c = 12 then [19,23,43] else [17,19,37,67]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
def possible (c a p : ℕ) : Prop := ∃ s : ℕ, 0 < s ∧ s < p ∧ p ∣ 2*c*a + s^2

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
def good (c a : ℕ) : Prop :=
  ¬ (if c = 13 then 13 else 2) ∣ a ∧
  ((c = 11 ∧ 9 ∣ a) ∨ ∀ p ∈ primes c, possible c a p)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
def eligible (c r w : ℕ) : Prop :=
  w ≤ 982 ∧ ∃ a : ℕ, a < per c ∧ (w^4 + a) % per c = r ∧ good c a

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
def mask (N : ℕ) : ℕ := (1 <<< N) - 1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
def tile (N p b : ℕ) : ℕ := mask (2*N) / mask p * b

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
lemma getMask (N i : ℕ) : (mask N).testBit i = decide (i < N) := by
  simp only [mask, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
def valid (N p b : ℕ) : Prop :=
  (tile N p b >>> p) &&& mask (2*N-p) = tile N p b &&& mask (2*N-p) ∧
  tile N p b &&& mask p = b

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
instance (N p b : ℕ) : Decidable (valid N p b) := by unfold valid; infer_instance

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
lemma project {N p b : ℕ} (hp : 0 < p) (hv : valid N p b)
    (i : ℕ) (hi : i < 2*N) :
    (tile N p b).testBit i = b.testBit (i % p) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases h : i < p
    · have he := congrArg (fun v : ℕ => v.testBit i) hv.2
      simp only [Nat.testBit_and, getMask, h, decide_true, Bool.and_true] at he
      rwa [Nat.mod_eq_of_lt h]
    · have he := congrArg (fun v : ℕ => v.testBit (i-p)) hv.1
      have hl : i-p < 2*N-p := by omega
      have hi' : i-p < i := by omega
      have e : p + (i-p) = i := by omega
      simp only [Nat.testBit_shiftRight, Nat.testBit_and, getMask, hl, decide_true,
        Bool.and_true, e] at he
      rw [he, ih (i-p) hi' (by omega), ← Nat.mod_eq_sub_mod (by omega : p ≤ i)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
lemma localLift {N p b i a : ℕ} (hp : 0 < p) (hd : p ∣ N) (hv : valid N p b)
    (hi : i < 2*N) (h : (tile N p b).testBit i = true) (he : i ≡ a [MOD N]) :
    b.testBit (a % p) = true := by
  rwa [project hp hv i hi, (he.of_dvd hd)] at h

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
lemma squareLift {c p a b : ℕ} (hp : 0 < p)
    (h : ∀ r : Fin p, b.testBit r.val = true →
      ∃ t : Fin p, 0 < t.val ∧ p ∣ 2*c*r.val + t.val^2)
    (hb : b.testBit (a % p) = true) : possible c a p := by
  obtain ⟨t, ht, hd⟩ := h ⟨a % p, Nat.mod_lt _ hp⟩ hb
  have H := ((Nat.mod_modEq a p).mul_left (2*c)).add_right (t.val ^ 2)
  exact ⟨t.val, ht, t.isLt, Nat.modEq_zero_iff_dvd.mp (H.symm.trans hd.modEq_zero_nat)⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
lemma newResidue {r M : ℕ} (hr : r < M) (w : ℕ) :
    ∃ a : ℕ, a < M ∧ (w^4 + a) % M = r := by
  have hw := Nat.mod_lt (w^4) (show 0 < M by omega)
  by_cases h : w^4%M ≤ r
  · refine ⟨r-w^4%M, by omega, ?_⟩
    rw [← Nat.mod_add_mod, Nat.add_sub_of_le h, Nat.mod_eq_of_lt hr]
  · refine ⟨M+r-w^4%M, by omega, ?_⟩
    rw [← Nat.mod_add_mod, Nat.add_sub_of_le (by omega : w^4%M ≤ M+r),
      Nat.add_mod_left, Nat.mod_eq_of_lt hr]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
def shifts (N B : ℕ) (ws : List ℕ) : ℕ :=
  ws.foldr (fun w v => (B <<< (w^4 % N)) ||| v) 0

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
def covered (N B : ℕ) (ws : List ℕ) : Prop :=
  (shifts N B ws >>> N) &&& mask N = mask N

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
instance (N B : ℕ) (ws : List ℕ) : Decidable (covered N B ws) := by
  unfold covered; infer_instance

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
lemma pick {N B : ℕ} {ws : List ℕ} {j : ℕ}
    (h : (shifts N B ws).testBit j = true) :
    ∃ w ∈ ws, w^4%N ≤ j ∧ B.testBit (j-w^4%N) = true := by
  unfold shifts at h
  induction ws with
  | nil => simp at h
  | cons w ws ih =>
    simp only [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with hl | ht
    · exact ⟨w, by simp, hl⟩
    · obtain ⟨u, hu, h⟩ := ih ht
      exact ⟨u, List.mem_cons_of_mem _ hu, h⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
lemma useTable {N B M t : ℕ} {ws : List ℕ} (hp : 0 < N) (hd : N ∣ M)
    (hw : ∀ w ∈ ws, w ≤ 982 ∧ w^4 % 13 ≠ t)
    (cov : covered N B ws) (r : ℕ) (hr : r < M) :
    ∃ w a i : ℕ, w ≤ 982 ∧ w^4 % 13 ≠ t ∧ a < M ∧ (w^4 + a) % M = r ∧
      i < 2*N ∧ B.testBit i = true ∧ i ≡ a [MOD N] := by
  have lr := Nat.mod_lt r hp
  have bit := congrArg (fun v : ℕ => v.testBit (r%N)) cov
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, getMask, lr,
    decide_true, Bool.and_true] at bit
  obtain ⟨w, hw', hl, hb⟩ := pick bit
  obtain ⟨a, ha, he⟩ := newResidue hr w
  refine ⟨w, a, N + r%N - w^4%N, (hw w hw').1, (hw w hw').2, ha, he, by omega, hb, ?_⟩
  have eq : w^4 + a ≡ r [MOD M] := he.trans (Nat.mod_eq_of_lt hr).symm
  apply (Nat.mod_modEq (w^4) N).add_left_cancel
  rw [Nat.add_sub_of_le hl]
  have hN : N + r%N ≡ r [MOD N] := by simp [Nat.ModEq]
  exact hN.trans (eq.of_dvd hd).symm


set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
def B11 : ℕ := tile 6786 2 2 &&& ((tile 6786 3 4 &&& tile 6786 13 5658 &&& tile 6786 29 332473074) ||| tile 6786 9 1)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
lemma sound11 {i a : ℕ} (hi : i < 2*6786) (hb : B11.testBit i = true)
    (he : i ≡ a [MOD 6786]) : good 11 a := by
  simp only [B11, Nat.testBit_and, Nat.testBit_or, Bool.and_eq_true, Bool.or_eq_true] at hb
  obtain ⟨ho, hb⟩ := hb
  have ht := localLift (by decide) (by decide) (by decide +kernel) hi ho he
  refine ⟨?_, ?_⟩
  · intro hd
    change 2 ∣ a at hd
    rw [Nat.mod_eq_zero_of_dvd hd] at ht
    contradiction
  rcases hb with hb | h9
  case inr =>
    have ht := localLift (by decide) (by decide) (by decide +kernel) hi h9 he
    left
    refine ⟨rfl, Nat.dvd_of_mod_eq_zero ?_⟩
    have hr : a % 9 < 9 := Nat.mod_lt _ (by decide)
    have hz : ∀ r : Fin 9, (1:ℕ).testBit r.val = true → r.val = 0 := by decide +kernel
    exact hz ⟨a%9,hr⟩ ht
  right
  obtain ⟨⟨h3, h13⟩, h29⟩ := hb
  have v3 := localLift (by decide) (by decide) (by decide +kernel) hi h3 he
  have p3 : possible 11 a 3 := squareLift (by decide) (by decide +kernel) v3
  have v13 := localLift (by decide) (by decide) (by decide +kernel) hi h13 he
  have p13 : possible 11 a 13 := squareLift (by decide) (by decide +kernel) v13
  have v29 := localLift (by decide) (by decide) (by decide +kernel) hi h29 he
  have p29 : possible 11 a 29 := squareLift (by decide) (by decide +kernel) v29
  intro p hp
  simp [primes] at hp
  rcases hp with rfl | rfl | rfl <;> assumption

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
def ws11_13 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 20, 21, 23, 24, 25, 26, 27, 29, 30, 33, 34, 35, 39, 40, 41, 42, 45, 46, 48, 50, 52, 54, 56, 57, 63, 65, 71, 73, 75, 78, 90, 91, 104, 111, 112, 117, 135, 150, 156, 168, 195, 208, 234, 270, 299, 585]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
lemma cov11_13 : covered 6786 B11 ws11_13 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
lemma range11_13 : ∀ w ∈ ws11_13, w ≤ 982 ∧ w^4 % 13 ≠ 13 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
lemma exists11 (r : ℕ) (hr : r < per 11) : ∃ w, eligible 11 r w := by
  obtain ⟨w, a, i, hw, _, ha, he, hi, hb, he'⟩ :=
    useTable (by decide) (by decide) range11_13 cov11_13 r hr
  exact ⟨w, hw, a, ha, he, sound11 hi hb he'⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
def B12 : ℕ := tile 37582 2 2 &&& (tile 37582 19 324876 &&& tile 37582 23 8047776 &&& tile 37582 43 5117392458156)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
lemma sound12 {i a : ℕ} (hi : i < 2*37582) (hb : B12.testBit i = true)
    (he : i ≡ a [MOD 37582]) : good 12 a := by
  simp only [B12, Nat.testBit_and, Bool.and_eq_true] at hb
  obtain ⟨ho, hb⟩ := hb
  have ht := localLift (by decide) (by decide) (by decide +kernel) hi ho he
  refine ⟨?_, ?_⟩
  · intro hd
    change 2 ∣ a at hd
    rw [Nat.mod_eq_zero_of_dvd hd] at ht
    contradiction
  right
  obtain ⟨⟨h19, h23⟩, h43⟩ := hb
  have v19 := localLift (by decide) (by decide) (by decide +kernel) hi h19 he
  have p19 : possible 12 a 19 := squareLift (by decide) (by decide +kernel) v19
  have v23 := localLift (by decide) (by decide) (by decide +kernel) hi h23 he
  have p23 : possible 12 a 23 := squareLift (by decide) (by decide +kernel) v23
  have v43 := localLift (by decide) (by decide) (by decide +kernel) hi h43 he
  have p43 : possible 12 a 43 := squareLift (by decide) (by decide +kernel) v43
  intro p hp
  simp [primes] at hp
  rcases hp with rfl | rfl | rfl <;> assumption

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
def ws12_13 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 44, 45, 46, 47, 50, 51, 52, 53, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 77, 78, 79, 80, 82, 84, 85, 87, 88, 89, 90, 94, 96, 97, 98, 100, 101, 102, 103, 105, 109, 111, 116, 119, 121, 124, 130, 131, 133, 135, 140, 142, 147, 154, 155]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
lemma cov12_13 : covered 37582 B12 ws12_13 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
lemma range12_13 : ∀ w ∈ ws12_13, w ≤ 982 ∧ w^4 % 13 ≠ 13 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
lemma exists12 (r : ℕ) (hr : r < per 12) : ∃ w, eligible 12 r w := by
  obtain ⟨w, a, i, hw, _, ha, he, hi, hb, he'⟩ :=
    useTable (by decide) (by decide) range12_13 cov12_13 r hr
  exact ⟨w, hw, a, ha, he, sound12 hi hb he'⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
def B13 : ℕ := tile 800717 17 107286 &&& tile 800717 19 324876 &&& tile 800717 37 96068509338 &&& tile 800717 67 85765845717156641196

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
lemma sound13 {i a : ℕ} (hi : i < 2*800717) (hb : B13.testBit i = true)
    (he : i ≡ a [MOD 800717]) (hn : ¬ 13 ∣ a) : good 13 a := by
  simp only [B13, Nat.testBit_and, Bool.and_eq_true] at hb
  refine ⟨hn, ?_⟩
  right
  obtain ⟨⟨⟨h17, h19⟩, h37⟩, h67⟩ := hb
  have v17 := localLift (by decide) (by decide) (by decide +kernel) hi h17 he
  have p17 : possible 13 a 17 := squareLift (by decide) (by decide +kernel) v17
  have v19 := localLift (by decide) (by decide) (by decide +kernel) hi h19 he
  have p19 : possible 13 a 19 := squareLift (by decide) (by decide +kernel) v19
  have v37 := localLift (by decide) (by decide) (by decide +kernel) hi h37 he
  have p37 : possible 13 a 37 := squareLift (by decide) (by decide +kernel) v37
  have v67 := localLift (by decide) (by decide) (by decide +kernel) hi h67 he
  have p67 : possible 13 a 67 := squareLift (by decide) (by decide +kernel) v67
  intro p hp
  simp [primes] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> assumption

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
def ws13_0 : List ℕ := [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 35, 36, 37, 38, 40, 41, 42, 43, 44, 46, 47, 48, 49, 50, 53, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 69, 70, 71, 72, 73, 75, 76, 79, 80, 81, 82, 83, 84, 87, 88, 89, 90, 92, 94, 95, 96, 97, 98, 99, 100, 101, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115, 116, 118, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 131, 132, 133, 134, 135, 137, 139, 140, 141, 142, 144, 145, 147, 148, 150, 151, 154, 155, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 171, 172, 175, 177, 178, 179, 180, 181, 183, 185, 186, 188, 189, 190, 191, 192, 193, 194, 196, 197, 198, 200, 201, 203, 206, 207, 209, 211, 212, 213, 215, 216, 217, 218, 219, 220, 222, 224, 225, 226, 227, 228, 230, 231, 232, 233, 240, 241, 242, 243, 244, 246, 248, 249, 250, 252, 253, 256, 262, 264, 265, 266, 269, 270, 271, 274, 275, 276, 277, 279, 280, 282, 283, 285, 290, 292, 293, 294, 295, 297, 298, 300, 301, 305, 309, 310, 313, 315, 317, 318, 319, 321, 322, 326, 327, 330, 332, 333, 334, 337, 339, 343, 345, 346, 347, 353, 355, 356, 358, 359, 360, 361, 362, 365, 366, 372, 373, 375, 378, 380, 382, 389, 393, 395, 399, 405, 406, 411, 413, 418, 419, 441, 443, 452, 456, 480, 496, 501, 508, 509, 516, 537, 636]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
lemma cov13_0 : covered 800717 B13 ws13_0 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
lemma range13_0 : ∀ w ∈ ws13_0, w ≤ 982 ∧ w^4 % 13 ≠ 0 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
def ws13_1 : List ℕ := [2, 3, 4, 6, 7, 9, 10, 11, 13, 15, 16, 19, 20, 22, 23, 24, 26, 28, 29, 30, 32, 33, 35, 36, 37, 39, 41, 42, 45, 46, 48, 49, 50, 52, 54, 55, 56, 58, 62, 65, 67, 69, 71, 72, 74, 75, 76, 78, 80, 81, 82, 84, 87, 88, 89, 91, 93, 94, 95, 97, 98, 100, 101, 104, 106, 108, 110, 111, 113, 114, 115, 117, 120, 121, 123, 124, 127, 128, 130, 132, 133, 134, 137, 139, 140, 141, 145, 146, 147, 149, 150, 154, 156, 158, 159, 160, 162, 163, 165, 166, 167, 171, 172, 175, 176, 178, 179, 180, 182, 188, 189, 192, 193, 195, 197, 198, 201, 202, 205, 208, 211, 214, 215, 217, 218, 219, 223, 224, 225, 227, 228, 230, 231, 234, 236, 237, 240, 241, 244, 245, 249, 250, 251, 253, 254, 256, 257, 258, 260, 262, 263, 264, 266, 267, 269, 270, 271, 273, 275, 277, 279, 280, 282, 283, 286, 288, 290, 292, 293, 295, 296, 302, 303, 305, 308, 309, 310, 312, 314, 315, 316, 318, 319, 321, 322, 325, 327, 328, 331, 332, 334, 335, 336, 338, 342, 344, 345, 347, 348, 351, 353, 355, 358, 360, 361, 362, 364, 366, 367, 368, 370, 371, 375, 377, 379, 380, 381, 384, 386, 390, 392, 393, 394, 400, 406, 407, 409, 412, 413, 414, 416, 419, 420, 423, 429, 431, 432, 433, 440, 445, 451, 452, 453, 458, 465, 466, 474, 477, 481, 488, 491, 492, 496, 501, 513, 516, 517, 526, 530, 533, 535, 536, 546, 549, 552, 553, 565, 575, 585, 617, 653, 728, 786, 868, 982]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
lemma cov13_1 : covered 800717 B13 ws13_1 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
lemma range13_1 : ∀ w ∈ ws13_1, w ≤ 982 ∧ w^4 % 13 ≠ 1 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
def ws13_3 : List ℕ := [1, 4, 5, 6, 7, 9, 12, 13, 14, 18, 20, 21, 22, 25, 26, 27, 30, 31, 32, 33, 35, 38, 39, 40, 43, 45, 46, 47, 48, 52, 53, 56, 57, 58, 59, 60, 61, 64, 65, 66, 69, 70, 71, 72, 73, 77, 78, 79, 82, 83, 84, 86, 87, 90, 91, 95, 96, 97, 98, 99, 100, 103, 104, 105, 108, 109, 110, 112, 116, 117, 118, 121, 122, 123, 124, 125, 126, 129, 130, 134, 135, 137, 138, 142, 143, 144, 147, 148, 150, 151, 155, 156, 157, 160, 162, 163, 164, 165, 168, 169, 173, 174, 175, 177, 178, 182, 183, 186, 188, 189, 190, 194, 196, 199, 200, 201, 202, 203, 207, 208, 209, 212, 213, 214, 215, 216, 217, 222, 225, 226, 227, 228, 229, 230, 233, 234, 235, 239, 240, 241, 242, 243, 247, 248, 252, 253, 254, 256, 260, 261, 264, 265, 266, 267, 273, 274, 277, 279, 280, 282, 286, 287, 290, 292, 293, 294, 295, 298, 299, 300, 304, 305, 308, 311, 312, 313, 318, 319, 320, 321, 324, 326, 331, 332, 334, 337, 338, 344, 345, 347, 350, 351, 355, 356, 358, 359, 360, 363, 364, 368, 371, 372, 376, 377, 378, 381, 382, 383, 384, 385, 386, 389, 390, 394, 396, 397, 398, 402, 403, 410, 420, 421, 423, 424, 429, 435, 437, 441, 443, 449, 450, 451, 455, 460, 461, 462, 463, 468, 469, 472, 473, 477, 480, 485, 508, 511, 515, 516, 520, 524, 526, 538, 542, 551, 560, 567, 580, 598, 602, 610, 618, 630, 638, 641, 657, 670, 677, 683, 706, 737]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
lemma cov13_3 : covered 800717 B13 ws13_3 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
lemma range13_3 : ∀ w ∈ ws13_3, w ≤ 982 ∧ w^4 % 13 ≠ 3 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
def ws13_9 : List ℕ := [1, 2, 3, 5, 8, 10, 12, 13, 14, 15, 16, 18, 21, 23, 24, 25, 26, 27, 28, 29, 31, 36, 37, 38, 39, 40, 41, 42, 44, 47, 49, 50, 52, 53, 54, 55, 57, 62, 63, 64, 65, 66, 67, 70, 73, 75, 77, 78, 79, 80, 81, 83, 86, 89, 90, 91, 92, 93, 94, 96, 99, 101, 103, 104, 105, 106, 107, 109, 112, 114, 115, 116, 117, 118, 120, 122, 125, 127, 128, 129, 130, 131, 132, 138, 140, 141, 143, 144, 145, 146, 151, 154, 155, 156, 157, 158, 159, 161, 164, 167, 168, 169, 171, 172, 174, 177, 179, 180, 181, 182, 183, 184, 185, 190, 192, 195, 196, 197, 198, 200, 203, 205, 206, 207, 208, 209, 210, 211, 213, 216, 219, 220, 222, 224, 226, 229, 231, 232, 233, 235, 236, 237, 242, 244, 245, 246, 247, 249, 250, 257, 261, 263, 265, 270, 271, 274, 275, 276, 278, 284, 285, 286, 287, 288, 291, 297, 298, 299, 300, 304, 309, 311, 313, 315, 317, 320, 322, 324, 325, 326, 327, 328, 335, 338, 339, 343, 346, 348, 349, 350, 351, 353, 354, 356, 362, 365, 366, 367, 369, 372, 376, 378, 379, 380, 385, 389, 393, 395, 404, 405, 406, 413, 414, 415, 416, 417, 418, 426, 431, 434, 441, 443, 444, 445, 447, 450, 452, 453, 454, 458, 460, 463, 470, 471, 478, 480, 482, 483, 486, 491, 495, 496, 505, 507, 512, 515, 520, 522, 531, 541, 545, 548, 557, 558, 560, 564, 570, 572, 575, 584, 588, 597, 611, 616, 625, 626, 635, 640, 687, 710, 781]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
lemma cov13_9 : covered 800717 B13 ws13_9 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
lemma range13_9 : ∀ w ∈ ws13_9, w ≤ 982 ∧ w^4 % 13 ≠ 9 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
lemma fourth13 (w : ℕ) :
    w^4 % 13 = 0 ∨ w^4 % 13 = 1 ∨ w^4 % 13 = 3 ∨ w^4 % 13 = 9 := by
  have h : ∀ x : Fin 13, x.val^4 % 13 = 0 ∨ x.val^4 % 13 = 1 ∨
      x.val^4 % 13 = 3 ∨ x.val^4 % 13 = 9 := by decide +kernel
  rw [← Nat.ModEq.pow 4 (Nat.mod_modEq w 13)]
  exact h ⟨w%13, Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
lemma exists13 (r : ℕ) (hr : r < per 13) : ∃ w, eligible 13 r w := by
  have go : ∀ (t : ℕ) (ws : List ℕ), (∀ w ∈ ws, w ≤ 982 ∧ w^4 % 13 ≠ t) →
      covered 800717 B13 ws → (∀ w : ℕ, w^4 % 13 = r%13 → w^4 % 13 = t) →
      ∃ w, eligible 13 r w := by
    intro t ws hw hc ht
    obtain ⟨w, a, i, hw', hn, ha, he, hi, hb, he'⟩ :=
      useTable (by decide) (by decide) hw hc r hr
    refine ⟨w, hw', a, ha, he, sound13 hi hb he' ?_⟩
    intro ha'
    have eq : w^4 + a ≡ r [MOD per 13] := he.trans (Nat.mod_eq_of_lt hr).symm
    have eq' : w^4 + a ≡ r [MOD 13] := eq.of_dvd (by decide)
    have eq'' : w^4 + a ≡ w^4 [MOD 13] := by
      simpa only [Nat.add_zero] using ha'.modEq_zero_nat.add_left (w^4)
    exact hn (ht w (eq''.symm.trans eq'))
  by_cases h1 : r%13 = 1
  · exact go _ _ range13_1 cov13_1 (fun _ h => h.trans h1)
  by_cases h3 : r%13 = 3
  · exact go _ _ range13_3 cov13_3 (fun _ h => h.trans h3)
  by_cases h9 : r%13 = 9
  · exact go _ _ range13_9 cov13_9 (fun _ h => h.trans h9)
  refine go _ _ range13_0 cov13_0 ?_
  intro w hw
  have := fourth13 w
  omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem period (c : ℕ) (hc : c = 11 ∨ c = 12 ∨ c = 13)
    (r : ℕ) (hr : r < per c) : ∃ w, eligible c r w := by
  rcases hc with rfl | rfl | rfl
  · exact exists11 r hr
  · exact exists12 r hr
  · exact exists13 r hr

/- The outstanding witnesses are exactly those preceding the first valid shift. -/
set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
def Remainder : Prop :=
  ∀ c : ℕ, (c = 11 ∨ c = 12 ∨ c = 13) →
    ∀ n : ℕ, n < 982^4 →
      (∀ w : ℕ, w^4 ≤ n → ¬ eligible c (n % per c) w) →
      ∃ j x y z : ℕ, j^4 + x^2 + 2*y^2 + c*z^2 = n

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem h3_iff : H3 ↔ Remainder := by
  classical
  constructor
  · intro h c hc n _ hbad
    have hp : 0 < per c := by unfold per; split_ifs <;> decide
    obtain ⟨w, a, hw, ha, he, hn, hg, hs⟩ := h c hc (n % per c) (Nat.mod_lt _ hp)
    apply hs n _ rfl
    exact Nat.lt_of_not_ge (fun hle => hbad w hle ⟨hw, a, ha, he, hn, hg⟩)
  · intro h c hc M r hr
    have hx := period c hc r hr
    obtain ⟨hw, a, ha, he, hn, hg⟩ := Nat.find_spec hx
    refine ⟨Nat.find hx, a, hw, ha, he, hn, hg, ?_⟩
    intro n hl hr'
    apply h c hc n (hl.trans_le (Nat.pow_le_pow_left hw 4))
    intro w hle hw'
    change eligible c (n % M) w at hw'
    rw [hr'] at hw'
    exact hl.not_ge ((Nat.pow_le_pow_left (Nat.find_min' hx hw') 4).trans hle)


end ShiftCheck
end OMA.R_oeis_a270969_R2

namespace OMA.R_oeis_a270969_R2.ShiftCheck

def Residue (r : ℕ) : Prop :=
  r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 6 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12

def miss1 : List ℕ := [10, 325, 355, 385, 415, 420, 500, 535, 585, 670, 785, 1125, 1300, 1460, 2535, 2805, 2875, 3125, 3510, 4725, 5200, 5555, 5780, 5855, 5955, 6180, 6710, 9425, 9980, 10990, 13130, 14040, 15995, 18900, 19845, 23700, 26585, 27040, 28665, 29270, 30555, 34510, 35990, 37595, 38290, 39345, 42640, 42900, 44070, 44315, 44705, 49990, 65670, 66580, 67665, 68595, 69290, 71635, 79580, 87560, 94420, 104020, 112320, 119410, 124155, 125795, 127340, 129045, 137190, 140075, 143290, 146270, 147745, 149765, 158555, 166730, 189170, 199930, 203515, 212180, 293360, 305260, 320470, 322465, 331440, 346015, 527700, 536515, 561295, 623110, 762325, 920925, 1542385, 1627750, 2711735, 3075070, 4501530]

def miss2 : List ℕ := [34, 399, 454, 504, 2414, 3079, 6579, 7094, 10319, 14049, 14454, 15214, 16969, 20184, 31594, 46434, 52219, 64029, 86604, 120449, 128904]

def miss3 : List ℕ := [23, 38, 493, 1178, 1208, 3198, 4748, 5113, 6863, 11708, 18993, 22693, 43633, 56888, 61113, 96228, 170783]

def miss4 : List ℕ := [27, 37, 77, 277, 327, 377, 467, 487, 777, 782, 786, 987, 1197, 1412, 1897, 1907, 1962, 2027, 2742, 2827, 2947, 4307, 5082, 5347, 5572, 6647, 7132, 7492, 8027, 8597, 9897, 10222, 11137, 11347, 11457, 11847, 12117, 13827, 15547, 16007, 16527, 16742, 19837, 21287, 23497, 24862, 25067, 26767, 27767, 29477, 29527, 29717, 31327, 33032, 36577, 36892, 39927, 42527, 45642, 49217, 51687, 52367, 53377, 56237, 57037, 59162, 59702, 61142, 66212, 67402, 86337, 102842, 116837, 126727, 126912, 127997, 139587, 157442, 163032, 177337, 177807, 196962, 198267, 201252, 211742, 229742, 235137, 237197, 254447, 315737, 342237, 444887, 483807, 501557, 528467, 540227, 755397, 775917, 810957, 852637, 884877, 908457, 958827, 1113727, 1114507, 1310547, 1578737, 2597937, 2848057]

def miss6 : List ℕ := [95, 130, 170, 180, 205, 245, 270, 305, 365, 375, 405, 445, 470, 480, 505, 520, 547, 605, 620, 779, 795, 825, 830, 895, 935, 969, 1000, 1095, 1105, 1350, 1545, 1845, 1910, 1945, 2050, 2245, 2400, 2820, 2825, 2845, 3000, 3170, 3210, 3225, 3395, 3625, 3695, 3735, 3764, 3795, 3905, 3945, 4020, 4120, 4250, 4260, 4275, 4445, 4545, 4645, 5000, 5024, 5030, 5170, 5485, 5615, 5625, 5795, 5870, 5900, 5965, 5970, 6045, 6250, 6395, 6420, 6450, 6470, 6655, 6845, 6875, 7045, 7190, 7375, 7475, 7495, 7650, 7720, 7760, 8000, 8280, 8420, 8425, 8455, 8510, 8580, 9125, 9400, 9925, 9995, 10170, 11215, 11610, 11675, 12310, 12375, 12920, 12975, 13420, 13700, 13795, 13940, 14190, 14545, 14780, 15520, 15705, 15770, 16470, 16860, 16990, 17375, 17525, 17570, 18875, 19265, 19605, 19790, 21314, 21735, 22065, 22070, 22075, 22140, 23050, 23455, 24590, 24610, 25085, 25785, 26090, 26375, 26790, 26970, 27195, 28113, 28400, 28575, 28865, 30024, 30080, 30470, 30510, 30645, 31515, 31735, 31825, 32005, 32135, 32215, 32260, 32800, 33110, 33735, 33775, 34360, 34750, 36510, 37025, 37625, 37920, 38180, 38695, 39155, 39785, 40090, 40275, 40340, 40510, 40765, 43940, 44910, 45085, 45330, 45680, 46135, 47440, 47760, 48125, 48710, 49180, 49190, 49195, 49375, 49830, 50135, 50740, 51260, 52155, 52330, 53990, 54605, 55235, 57055, 58070, 58160, 58304, 61010, 61255, 61985, 62810, 63540, 66455, 66665, 67575, 68885, 69850, 70250, 71475, 73680, 74140, 74430, 74835, 74920, 75255, 75615, 77880, 78250, 78950, 79405, 79805, 79990, 80385, 81680, 81740, 82655, 83060, 83500, 85240, 85535, 86490, 87625, 88115, 89675, 90455, 93815, 96240, 96615, 97135, 97215, 98720, 98890, 99165, 101260, 102610, 103040, 103790, 104300, 105545, 107860, 108865, 109045, 109670, 110800, 111175, 111480, 111840, 112410, 112740, 113125, 113205, 114115, 115155, 115935, 119650, 121094, 121510, 123005, 123030, 123390, 123585, 126315, 128025, 128640, 129065, 129505, 129690, 130365, 131270, 133550, 133760, 135615, 135825, 137190, 137395, 138100, 139525, 141335, 145965, 146145, 146290, 149630, 149785, 150645, 151915, 152315, 152465, 152625, 153565, 154090, 154545, 155765, 156235, 156510, 157625, 168390, 169085, 169815, 170000, 176240, 178400, 178920, 180740, 188670, 189515, 192940, 193565, 197055, 197250, 197335, 198665, 201090, 201900, 202025, 205035, 208500, 210625, 212560, 212720, 214045, 214915, 219010, 227780, 227785, 228135, 229025, 231375, 232740, 232920, 234295, 236815, 236900, 242345, 243270, 243835, 244050, 244805, 245005, 245635, 248910, 254994, 255295, 258675, 260300, 265825, 272845, 274000, 274175, 277600, 282385, 283700, 284545, 285975, 288740, 289860, 290505, 290525, 298065, 301510, 302930, 308400, 308775, 309525, 310750, 312205, 312380, 313600, 314640, 317315, 330755, 333670, 341205, 341885, 346490, 348360, 352995, 354425, 354615, 359645, 360380, 360865, 365580, 373400, 379250, 385470, 387490, 397760, 411615, 426690, 430210, 434005, 447805, 448215, 456260, 466530, 472250, 474095, 479350, 480810, 483745, 484205, 489210, 495795, 497550, 503270, 507170, 516710, 522170, 522740, 532050, 540320, 554020, 564940, 568595, 572625, 577170, 582940, 586135, 590120, 601405, 610245, 613390, 616045, 618175, 624740, 644690, 649270, 653875, 654830, 656760, 659335, 659985, 665510, 666730, 672705, 672725, 677025, 682680, 698955, 714650, 716470, 728635, 733030, 738170, 750420, 754025, 760835, 761240, 774430, 775080, 775620, 786645, 789255, 789835, 803465, 819545, 819740, 827100, 834055, 846255, 886730, 886745, 904825, 908095, 915260, 940055, 941765, 949670, 953525, 958735, 961370, 968470, 970360, 989990, 993005, 1042495, 1046655, 1048345, 1076970, 1082625, 1092365, 1114205, 1127755, 1172625, 1202510, 1223710, 1237230, 1245795, 1264595, 1264855, 1267890, 1270400, 1270775, 1282930, 1298330, 1327275, 1337935, 1349830, 1385385, 1400645, 1404585, 1445380, 1453940, 1475395, 1478385, 1523520, 1535255, 1563405, 1621400, 1624630, 1674485, 1688595, 1705880, 1728325, 1772525, 1790965, 1814755, 1860710, 1887800, 1894515, 1899255, 1926685, 1959400, 1973495, 2006570, 2011335, 2016390, 2017555, 2038420, 2044615, 2071830, 2084830, 2088535, 2103170, 2112150, 2112395, 2156025, 2242780, 2260400, 2262665, 2262950, 2312610, 2312805, 2338005, 2354580, 2379735, 2395205, 2398030, 2440215, 2464370, 2507720, 2522995, 2539640, 2551875, 2635380, 2647490, 2661835, 2672115, 2768505, 2853135, 2868605, 3041630, 3060175, 3112940, 3212340, 3336210, 3376055, 3439580, 3539205, 3774805, 3838615, 3850055, 3866875, 3868365, 3935385, 4000140, 4028750, 4031845, 4064015, 4313360, 4550410, 4962035, 4987435, 5017910, 5106970, 5219330]

def miss9 : List ℕ := [62, 97, 122, 182, 197, 322, 602, 1077, 2877, 3242, 4262, 4292, 5102, 6042, 7902, 8617, 8807, 8837, 8942, 9017, 9282, 9397, 10067, 10602, 12517, 13002, 15457, 16107, 16162, 18187, 19942, 23072, 23462, 24242, 27462, 28967, 29977, 34272, 34742, 38662, 41117, 41377, 41462, 44162, 47747, 48037, 52682, 54977, 64142, 65897, 65962, 73877, 75517, 79092, 82582, 82937, 82977, 85982, 107107, 107677, 125807, 127372, 127907, 135057, 147082, 155777, 163247, 167882, 173937, 178087, 190617, 232232, 287897, 296567, 297492, 337777, 339272, 349667, 354777, 360087, 381667, 419677, 426432, 460367, 476567, 583607, 682272, 735507, 827877, 898787, 965667, 1038542, 1066747, 1188642, 1701232, 2429882, 2711572]

set_option maxRecDepth 65536 in
def miss10 : List ℕ := [11, 16, 21, 36, 88, 101, 106, 127, 136, 161, 166, 171, 221, 231, 236, 241, 296, 341, 346, 361, 405, 416, 491, 521, 550, 566, 591, 621, 641, 661, 671, 691, 696, 716, 731, 751, 766, 796, 816, 836, 856, 871, 886, 946, 956, 1011, 1021, 1046, 1081, 1106, 1141, 1186, 1221, 1261, 1271, 1328, 1330, 1361, 1371, 1396, 1486, 1516, 1571, 1596, 1641, 1746, 1796, 1826, 1831, 1856, 1871, 1886, 1921, 1946, 1976, 1991, 2016, 2096, 2121, 2171, 2181, 2196, 2221, 2266, 2281, 2346, 2406, 2446, 2481, 2521, 2546, 2551, 2556, 2566, 2571, 2596, 2621, 2696, 2701, 2766, 2796, 2846, 2896, 2916, 2966, 2971, 2996, 3011, 3016, 3026, 3096, 3121, 3136, 3146, 3160, 3356, 3466, 3646, 4006, 4136, 4266, 4331, 4521, 4581, 4591, 4616, 4801, 4871, 4981, 5071, 5141, 5301, 5306, 5431, 5491, 5555, 5606, 5631, 5711, 5821, 5886, 5891, 5971, 6261, 6341, 6446, 6541, 6731, 6761, 7156, 7191, 7231, 7251, 7321, 7386, 7391, 7581, 7641, 7696, 7706, 7841, 8096, 8301, 8350, 8361, 8571, 8616, 8636, 8731, 8816, 8981, 9011, 9076, 9116, 9326, 9391, 9631, 9656, 9741, 9761, 9766, 9830, 9981, 10031, 10106, 10116, 10176, 10181, 10321, 10366, 10501, 10636, 10891, 10916, 10966, 10986, 11021, 11136, 11141, 11156, 11281, 11470, 11631, 11836, 11856, 11981, 12066, 12106, 12386, 12601, 12641, 12886, 12906, 13041, 13121, 13351, 13366, 13411, 13446, 13511, 13516, 13691, 13766, 13851, 13901, 13946, 14141, 14636, 14816, 14941, 15241, 15266, 15316, 15381, 15396, 15536, 15636, 15641, 15701, 15826, 15851, 15861, 15866, 16141, 16152, 16941, 17006, 17071, 17251, 17261, 17346, 17501, 17611, 17656, 17916, 17926, 17961, 18076, 18761, 18951, 19036, 19071, 19081, 19216, 19541, 19561, 19631, 19731, 19856, 19886, 19946, 20251, 20376, 20511, 20696, 20821, 20936, 21091, 21101, 21166, 21251, 21356, 21491, 21571, 21636, 21746, 21886, 22011, 22341, 22466, 22531, 22676, 22886, 22991, 23001, 23351, 23516, 23606, 23761, 24481, 25281, 26231, 26501, 26756, 26881, 27141, 27471, 27496, 27726, 27866, 27931, 27946, 28376, 28381, 28506, 28511, 28636, 28776, 28836, 29571, 30041, 30411, 30636, 30846, 31756, 31761, 31961, 32276, 32731, 32791, 33071, 33121, 33191, 34181, 34586, 34821, 34896, 35136, 36131, 36196, 36376, 36441, 36886, 37151, 38066, 38126, 39106, 39136, 39421, 39591, 39881, 40011, 40121, 40126, 40261, 40561, 41236, 41376, 41496, 41871, 42061, 42746, 43326, 43591, 44236, 44621, 45321, 46271, 46661, 46726, 46871, 47331, 47596, 47876, 48786, 49111, 49536, 49661, 49691, 49761, 49851, 50111, 50276, 50476, 51131, 51211, 51321, 51386, 51516, 51776, 52751, 52886, 53206, 53401, 54691, 54711, 55026, 55416, 55481, 55811, 55871, 55941, 56001, 56136, 57261, 57301, 57306, 57511, 57626, 57816, 58936, 59126, 60811, 60816, 61071, 61246, 61396, 61981, 62181, 62761, 64126, 64581, 64761, 64886, 65446, 65496, 66231, 66341, 66576, 66726, 66856, 67766, 67966, 68211, 68226, 68681, 68871, 69331, 70111, 70251, 70626, 70856, 70916, 71036, 71446, 71866, 71926, 71976, 72121, 72186, 72256, 73491, 73751, 73826, 74136, 74266, 74531, 74591, 75071, 75541, 76151, 76191, 76236, 76376, 76411, 76521, 76786, 76806, 77066, 78011, 78231, 78336, 78516, 78571, 78751, 78761, 79661, 80116, 80641, 80961, 81291, 81806, 81886, 82071, 82261, 82321, 83761, 84476, 85256, 85466, 85866, 86011, 86386, 86816, 86876, 87396, 87636, 88501, 89071, 89476, 89526, 89636, 89821, 90261, 90391, 90551, 90626, 91181, 91186, 91441, 91756, 91986, 92011, 92326, 92341, 92401, 93196, 93566, 94836, 95001, 95461, 96301, 96886, 97101, 98336, 98906, 99805, 100386, 100851, 102801, 103056, 103511, 105136, 105241, 106166, 106636, 108511, 109366, 109451, 109951, 110081, 110226, 110931, 111191, 111871, 112576, 113206, 113516, 113851, 114141, 114261, 114761, 116251, 116401, 117036, 118076, 118466, 121516, 123601, 123626, 125506, 125941, 127766, 128416, 128531, 130751, 132701, 134136, 135106, 135321, 135461, 135971, 136016, 136341, 137351, 137801, 140116, 141851, 142126, 142146, 142516, 143441, 143751, 144336, 144601, 144986, 145056, 145376, 146481, 147781, 147956, 148301, 149176, 150376, 150891, 151486, 152791, 153436, 154801, 155126, 155376, 155861, 157321, 158446, 158511, 159031, 162276, 162731, 163771, 164051, 164896, 166826, 167066, 167106, 167411, 167726, 167951, 168906, 170876, 172511, 173981, 174236, 175251, 175541, 175731, 176231, 176381, 179631, 180606, 181276, 181456, 183406, 183551, 186136, 186996, 187366, 188816, 189076, 189251, 190556, 190851, 191851, 192726, 192826, 193076, 193351, 195751, 196081, 196401, 196746, 197071, 197801, 198251, 198616, 199916, 200126, 200681, 202271, 202316, 202386, 203551, 203816, 205571, 207026, 207126, 207451, 207906, 208101, 208121, 209401, 209471, 209746, 210511, 211616, 211756, 211941, 212161, 212876, 214946, 215446, 215641, 216446, 218831, 219181, 220456, 221761, 222056, 222406, 223181, 226001, 226106, 226431, 226951, 227321, 227931, 228771, 230591, 230661, 230821, 231011, 232861, 234121, 234151, 234751, 236071, 236151, 236376, 237481, 237696, 238871, 239496, 240001, 240036, 242356, 242896, 244501, 244726, 244961, 247756, 248226, 249311, 250941, 253341, 254351, 254386, 257501, 260881, 262476, 262721, 263481, 264476, 265106, 265961, 266926, 266991, 273526, 274746, 274756, 275011, 275526, 275881, 277976, 280726, 281166, 284276, 284301, 286556, 289446, 293941, 296616, 298001, 299361, 300756, 306121, 307071, 307766, 309746, 315691, 316761, 317431, 317776, 318296, 318341, 319316, 322651, 323376, 324601, 325576, 326421, 327396, 327886, 328761, 331876, 334221, 336706, 338881, 339811, 343321, 344126, 345076, 345851, 350191, 356626, 358726, 361976, 362151, 362771, 364446, 364661, 367696, 367966, 368716, 370066, 373981, 376386, 378521, 381656, 385036, 385291, 386626, 390121, 390466, 393176, 393221, 394656, 394801, 395321, 396246, 397121, 397921, 400516, 403486, 403836, 406401, 407476, 408496, 408946, 411571, 411946, 412936, 413566, 415796, 420136, 422991, 424246, 426116, 426761, 426891, 429036, 429886, 430466, 430726, 431316, 431851, 432046, 435606, 440831, 441601, 443216, 449091, 452196, 456161, 456421, 459321, 461276, 462576, 466281, 468361, 469096, 470071, 471496, 476226, 477446, 483331, 484046, 486111, 486321, 488191, 488886, 493926, 494041, 498021, 499321, 499691, 500011, 503526, 503871, 507756, 507966, 510696, 512971, 513946, 514901, 515356, 515766, 515896, 519126, 519536, 520946, 522071, 525696, 525916, 526021, 527391, 528986, 529631, 531821, 531996, 535071, 536381, 538321, 539016, 542461, 542611, 543386, 545276, 546446, 547161, 549056, 550246, 551561, 556896, 559446, 559871, 560291, 560696, 563461, 564316, 567571, 576676, 577436, 582636, 586471, 588696, 592381, 599161, 599666, 614501, 617731, 622446, 633611, 633791, 640026, 649511, 651391, 651986, 672461, 679111, 681946, 682606, 686746, 687931, 693651, 693816, 699941, 702496, 711136, 712946, 713416, 714066, 723551, 726331, 726996, 730721, 731026, 733631, 735321, 745056, 745261, 747946, 749356, 750691, 764116, 766721, 767556, 767756, 770991, 774841, 776851, 779526, 783941, 785301, 789351, 794371, 794436, 797131, 798956, 799341, 799796, 801636, 803616, 806231, 808461, 808786, 812816, 814571, 820826, 821396, 823456, 828916, 830281, 833401, 838716, 840816, 848341, 855196, 857471, 859071, 863431, 863566, 864406, 873316, 873526, 874481, 878581, 880221, 881521, 886511, 895216, 899896, 913091, 914841, 916086, 928806, 931816, 936611, 939481, 939571, 943086, 948191, 957491, 959446, 959571, 960151, 965826, 965871, 966781, 968946, 969126, 970246, 979131, 979671, 982321, 989796, 993626, 999476, 1002656, 1003186, 1005246, 1010466, 1028096, 1035031, 1040626, 1040771, 1049026, 1049221, 1063246, 1071951, 1072621, 1074226, 1076716, 1087216, 1091796, 1092811, 1094251, 1096981, 1097536, 1112271, 1112901, 1115636, 1118071, 1136321, 1136566, 1139556, 1141696, 1147481, 1151821, 1153221, 1171446, 1171976, 1174481, 1177571, 1178356, 1181806, 1210906, 1228216, 1242321, 1242576, 1243036, 1243316, 1250136, 1252381, 1257526, 1259236, 1280296, 1281696, 1295746, 1296136, 1304216, 1311321, 1320386, 1320921, 1336521, 1344241, 1351776, 1359056, 1361011, 1362481, 1363316, 1366096, 1379401, 1400221, 1414571, 1426491, 1459696, 1471966, 1488731, 1489151, 1489921, 1500566, 1503101, 1512911, 1520991, 1524176, 1529681, 1532821, 1534511, 1536071, 1542176, 1547816, 1562606, 1566316, 1570391, 1585391, 1595136, 1603351, 1612426, 1613081, 1629781, 1657946, 1670601, 1677756, 1677876, 1683296, 1683426, 1687956, 1698231, 1700296, 1749841, 1765831, 1783526, 1784696, 1787411, 1788966, 1801216, 1805236, 1812436, 1813426, 1827251, 1856196, 1887511, 1888026, 1900506, 1901176, 1943731, 1946221, 1968971, 1972296, 1981241, 1981696, 2008086, 2012631, 2023426, 2038636, 2052931, 2053146, 2080511, 2101571, 2106901, 2144796, 2159671, 2166181, 2167806, 2169611, 2179146, 2180506, 2230476, 2234931, 2252676, 2291026, 2319321, 2345466, 2355901, 2360256, 2402831, 2409136, 2412596, 2413876, 2426231, 2433651, 2441306, 2441476, 2451061, 2459186, 2468351, 2474161, 2516671, 2523226, 2523321, 2529581, 2537506, 2541731, 2542386, 2544051, 2549161, 2551026, 2578136, 2629371, 2654186, 2663671, 2691886, 2693631, 2740441, 2746671, 2752986, 2768711, 2818441, 2872456, 2931926, 2940251, 2953316, 2962416, 2996801, 3006091, 3042886, 3045171, 3063686, 3076551, 3091651, 3119196, 3142206, 3146041, 3163526, 3182976, 3215136, 3221196, 3239526, 3257271, 3295296, 3352156, 3409046, 3411106, 3421526, 3442001, 3466686, 3524601, 3541201, 3572176, 3636916, 3644801, 3672931, 3727201, 3745291, 3766221, 3795196, 3803726, 3810421, 3835901, 3879126, 3963951, 3980231, 4019381, 4027631, 4027981, 4034411, 4050776, 4059481, 4065491, 4086996, 4100386, 4100501, 4168401, 4186836, 4241481, 4290821, 4307456, 4371371, 4425756, 4461321, 4587351, 4599976, 4622271, 4660036, 4887261, 4905911, 4949871, 4996001, 4999126, 5010646, 5022021, 5022391, 5026356, 5134601, 5157221, 5191456, 5231176]

def miss11 : List ℕ := [40, 70, 75, 135, 149, 195, 215, 225, 250, 265, 320, 340, 350, 390, 420, 499, 515, 525, 565, 570, 575, 590, 600, 700, 814, 850, 1195, 1215, 1280, 1330, 1440, 1475, 1565, 1605, 1930, 1995, 2065, 2100, 2159, 2215, 2315, 2345, 2406, 2580, 2665, 2805, 2840, 2870, 2970, 2990, 3015, 3070, 3100, 3115, 3290, 3365, 3450, 3595, 3695, 3730, 3840, 3915, 4070, 4165, 4340, 4415, 4490, 4530, 4540, 4555, 4620, 4690, 4695, 4865, 4935, 5025, 5045, 5115, 5190, 5240, 5312, 5500, 5560, 5715, 6090, 6135, 6265, 6320, 6340, 6480, 6505, 6615, 6720, 6830, 6865, 6895, 7125, 7220, 7310, 7670, 7755, 7770, 7840, 7890, 7945, 8190, 8260, 8455, 8715, 9060, 9170, 9395, 9590, 9695, 9765, 9790, 9945, 10024, 10320, 10625, 11030, 11590, 11615, 11795, 12070, 12910, 12980, 13065, 13400, 13445, 13845, 13895, 13970, 13995, 14184, 14215, 14490, 14639, 14740, 14825, 14945, 15025, 15090, 15535, 16515, 16630, 16935, 17870, 17935, 18240, 18335, 19350, 20190, 20515, 21120, 21305, 21315, 21820, 22010, 22540, 22645, 22820, 22990, 23070, 23105, 23235, 23445, 23850, 23915, 24400, 25160, 25260, 25345, 26070, 26240, 26320, 26700, 26945, 26955, 27435, 27475, 27760, 28075, 28180, 29245, 29360, 29475, 29695, 31195, 31520, 31820, 32150, 32405, 32635, 32820, 33000, 33210, 33430, 33445, 33455, 33740, 33915, 34195, 34435, 35180, 35225, 35235, 35244, 35300, 35810, 36015, 36220, 37575, 38330, 38605, 38940, 39325, 40570, 40705, 41160, 41280, 41510, 42100, 42555, 42840, 43200, 43350, 43510, 44025, 44060, 44235, 45100, 45115, 45205, 45285, 45600, 46160, 46775, 46795, 47010, 47045, 47145, 47385, 47550, 47625, 48095, 48480, 48615, 49660, 50240, 50415, 51655, 51735, 51980, 52086, 52430, 52460, 53165, 55310, 56230, 57195, 58235, 59100, 59205, 62395, 62525, 63110, 64685, 64930, 67160, 67865, 69250, 70650, 70660, 70830, 74080, 75185, 75635, 75805, 76305, 76455, 76610, 76950, 77670, 78175, 78510, 78955, 79035, 79275, 80320, 81555, 81905, 82285, 82910, 85380, 86770, 87075, 87680, 88020, 88080, 89480, 89570, 90020, 90085, 90135, 90260, 93970, 94310, 94985, 95025, 95255, 95325, 95335, 96635, 97155, 98470, 99010, 100420, 100810, 100855, 101535, 101785, 102805, 103605, 103720, 104785, 104970, 105215, 105776, 106060, 107765, 107895, 108815, 109520, 110560, 110735, 111385, 112185, 112320, 112650, 112820, 114935, 115110, 116865, 117720, 118435, 118620, 119595, 119905, 120635, 120885, 120945, 121415, 122180, 122465, 123150, 124455, 126845, 127890, 128550, 129600, 129995, 130385, 130710, 130905, 130970, 131605, 132270, 133810, 134360, 135195, 135305, 137535, 137695, 138215, 138430, 138835, 140205, 140460, 140660, 141370, 143060, 143285, 145385, 147845, 147910, 148070, 150470, 150990, 151016, 152095, 152105, 152810, 152945, 153490, 154250, 154350, 154635, 154845, 154965, 155185, 155820, 156585, 157095, 157110, 158465, 158860, 159115, 163715, 165290, 166525, 169320, 170280, 171320, 173220, 174845, 175525, 175665, 177475, 180480, 181260, 181670, 182955, 184575, 185485, 186195, 186304, 193965, 194655, 199450, 200650, 200655, 206760, 207345, 211875, 214570, 217660, 217810, 221305, 224550, 224685, 225545, 227115, 231055, 231700, 233225, 233715, 240690, 242430, 243095, 243445, 244050, 247330, 249695, 251720, 255560, 255705, 259195, 259670, 262920, 263500, 267015, 267445, 270515, 273014, 273825, 274555, 276505, 277010, 280530, 282155, 284930, 290380, 291405, 292095, 296635, 297435, 298865, 300600, 301580, 307445, 309720, 312615, 319030, 319405, 321095, 321290, 321355, 322070, 326490, 328895, 329545, 329790, 333300, 338695, 339295, 340675, 343385, 343910, 346185, 349965, 351435, 354555, 354620, 356845, 357580, 363600, 364125, 364160, 367355, 368870, 371265, 372165, 372890, 373080, 373410, 376040, 376350, 376945, 377060, 378945, 382290, 382520, 383805, 384145, 385660, 386615, 386860, 387070, 387720, 389535, 389995, 393945, 394610, 399205, 399810, 403955, 416820, 417955, 419475, 420205, 420870, 421195, 424770, 424885, 433785, 434895, 438160, 444345, 444580, 453805, 458145, 459150, 460740, 461090, 466240, 492345, 493330, 496270, 497125, 499760, 500815, 502950, 504450, 505420, 509385, 510245, 513610, 514935, 518320, 519280, 521945, 527000, 535115, 536830, 537935, 538790, 548235, 552740, 566195, 572695, 576410, 579990, 582080, 582720, 584650, 588840, 593430, 596685, 609225, 613020, 618205, 618520, 622115, 627160, 627685, 632065, 638955, 644100, 645430, 646560, 646715, 655570, 659210, 663200, 673430, 674240, 679440, 679825, 685335, 685650, 691515, 702960, 706935, 727540, 740215, 747150, 756070, 771245, 784740, 785715, 789240, 799365, 800390, 808320, 811195, 824830, 830675, 838915, 848430, 849655, 850215, 856025, 862200, 863275, 871695, 871955, 883475, 906080, 920960, 926490, 931750, 932430, 949865, 969990, 979545, 981475, 990450, 991865, 992010, 993285, 993570, 995455, 1002015, 1004335, 1011320, 1013200, 1014695, 1014825, 1016840, 1020950, 1029420, 1043370, 1043490, 1051675, 1060645, 1097350, 1099615, 1137150, 1147400, 1154915, 1185640, 1185900, 1198315, 1200850, 1206600, 1209970, 1213165, 1229990, 1230495, 1235205, 1241415, 1247715, 1274730, 1311480, 1315320, 1327865, 1334900, 1336120, 1381515, 1394945, 1398390, 1422225, 1424715, 1427720, 1452990, 1467080, 1469690, 1472310, 1482775, 1505765, 1509405, 1514830, 1527280, 1528560, 1547105, 1567950, 1606015, 1616090, 1620880, 1622395, 1658145, 1679215, 1684675, 1708805, 1725855, 1732355, 1788470, 1791915, 1803745, 1812760, 1813800, 1816990, 1848580, 1853670, 1866125, 1866580, 1870615, 1891150, 1956345, 2003535, 2030575, 2054450, 2082640, 2084330, 2090375, 2100580, 2172280, 2184300, 2188870, 2195610, 2222325, 2224925, 2267845, 2277840, 2277900, 2305200, 2317245, 2331525, 2333085, 2346090, 2353850, 2410830, 2423500, 2439425, 2446900, 2481435, 2491625, 2496710, 2502330, 2503580, 2511900, 2516990, 2551570, 2557335, 2687340, 2708545, 2840350, 2862335, 2913600, 2996930, 3002005, 3038275, 3224970, 3284430, 3339240, 3361125, 3450110, 3460190, 3574650, 3665375, 3715470, 3736910, 3750495, 3779950, 3806250, 3907015, 3935335, 3974390, 3974810, 4002340, 4018975, 4089385, 4095700, 4198070, 4255550, 4307200, 4312660, 4347050, 4362210, 4376605, 4416530, 4442335, 4445000, 4450525, 4815760, 4926780, 5178480, 5210375]

def miss12 : List ℕ := [108, 289, 309, 389, 554, 569, 694, 1094, 1109, 1224, 1403, 1844, 2544, 2559, 2579, 2589, 3034, 3299, 4254, 4308, 5119, 5759, 5829, 6704, 6809, 7094, 7184, 8594, 8759, 8809, 9214, 9734, 9839, 9859, 10064, 10319, 10344, 10589, 11439, 11744, 11889, 12339, 12589, 12719, 14219, 14409, 14754, 14869, 17089, 18054, 18894, 19304, 19834, 20589, 21089, 21499, 21779, 22604, 23839, 23969, 24389, 25049, 27359, 28339, 28399, 28899, 32544, 35149, 38589, 38984, 40304, 40869, 41709, 42704, 43139, 43209, 45804, 48144, 52564, 56849, 60589, 61024, 64089, 65649, 70639, 71559, 73369, 79609, 84479, 91394, 101379, 102959, 120249, 148184, 154964, 177949, 183949, 193679, 197969, 208629, 212529, 235299, 237844, 304459, 308229, 310699, 350219, 361259, 375049, 382199, 503079, 520914, 528939, 540669, 623399, 638949, 646019, 728649, 796819, 902459, 1011379, 1222959, 1267934, 1728529, 1854884, 1937974]

def miss : ℕ → List ℕ
  | 1 => miss1
  | 2 => miss2
  | 3 => miss3
  | 4 => miss4
  | 6 => miss6
  | 9 => miss9
  | 10 => miss10
  | 11 => miss11
  | 12 => miss12
  | _ => []

def AP : Prop :=
  ∀ c r A B D z : ℕ, (c = 11 ∨ c = 12 ∨ c = 13) →
    Residue r → 8 ≤ z → A < 1750000 → B < 3500000 → D < 5250000 →
    A ∈ miss r → B ∈ miss r → D ∈ miss r →
    2*B = 2*A + c*(z-2) → D+A+2*c = 2*B →
    ∃ w x y u : ℕ, w^4 + x^2 + 2*y^2 + c*u^2 = 16*A + r + c*z^2

end OMA.R_oeis_a270969_R2.ShiftCheck

namespace OMA.R_oeis_a270969_R2.ShiftCheck.Sieve

def wall : ℕ := (1 <<< 5250000) - 1

def shifts (v : ℕ) (qs : List ℕ) : ℕ :=
  qs.foldr (fun q u => (v <<< q) ||| u) 0

def layer (v f a n : ℕ) (d k r : ℕ) : ℕ :=
  shifts v ((List.range' a n).map (fun i => (r + f*(d*i+k)^2)/16)) &&& wall

def top (v r k : ℕ) : ℕ :=
  shifts v ((List.range 49).map (fun i => (r + (2*i+k)^4)/16)) &&& wall

def Holds (P : ℕ → Prop) (b : ℕ) : Prop :=
  ∀ i : ℕ, b.testBit i = true → P i

def X (r i : ℕ) : Prop := ∃ x : ℕ, x^2 = 16*i + r

def Y (r i : ℕ) : Prop := ∃ x y : ℕ, x^2 + 2*y^2 = 16*i + r

def W (r i : ℕ) : Prop := ∃ w x y : ℕ, w^4 + x^2 + 2*y^2 = 16*i + r

def Cover (r : ℕ) : Prop := ∀ i : ℕ, i < 5250000 → W r i ∨ i ∈ miss r

lemma liftOr {P : ℕ → Prop} {A B : ℕ} (ha : Holds P A) (hb : Holds P B) :
    Holds P (A ||| B) := by
  intro i h
  rw [Nat.testBit_or, Bool.or_eq_true] at h
  exact h.elim (ha i) (hb i)

lemma single {i : ℕ} (h : (1:ℕ).testBit i = true) : i = 0 := by
  cases i with
  | zero => rfl
  | succ i =>
    have lt : 1 < 2^(i+1) := Nat.one_lt_two_pow (by omega)
    rw [Nat.testBit_lt_two_pow lt] at h
    contradiction

lemma unpack {v i : ℕ} {qs : List ℕ} (h : (shifts v qs).testBit i = true) :
    ∃ q ∈ qs, ∃ j, j+q = i ∧ v.testBit j = true := by
  unfold shifts at h
  induction qs with
  | nil => simp at h
  | cons q qs ih =>
    simp only [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨hle, ht⟩ | ht
    · exact ⟨q, by simp, i-q, by omega, ht⟩
    · obtain ⟨r, hr, hpr⟩ := ih ht
      exact ⟨r, List.mem_cons_of_mem _ hr, hpr⟩

lemma pull {P : ℕ → Prop} {v i b : ℕ} {F : ℕ → ℕ} {ks : List ℕ}
    (hv : Holds P v) (e : b = shifts v (ks.map F) &&& wall) (hb : b.testBit i = true) :
    ∃ j k, P j ∧ j+F k = i := by
  rw [e, Nat.testBit_and, Bool.and_eq_true] at hb
  obtain ⟨q, hq, j, hj, ht⟩ := unpack hb.1
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hq
  exact ⟨j, k, hv j ht, hj⟩

lemma modConst (d k f r e s : ℕ)
    (hv : ∀ i : Fin 16, (r + f*(d*i.val+k)^e) % 16 = s) (j : ℕ) :
    (r + f*(d*j+k)^e) % 16 = s := by
  have hm := ((((Nat.mod_modEq j 16).mul_left d).add_right k).pow e).mul_left f
  exact Eq.trans (hm.add_left r).symm (hv ⟨j%16, Nat.mod_lt _ (by decide)⟩)

lemma fillX (s a n d k : ℕ) {b : ℕ}
    (hv : ∀ i : Fin 16, (0 + 1*(d*i.val+k)^2) % 16 = s)
    (e : b = layer 1 1 a n d k 0) : Holds (X s) b := by
  intro i h
  unfold layer at e
  have h1 : Holds (fun j => j = 0) 1 := fun _ hh => single hh
  obtain ⟨j, u, hj, hu⟩ := pull h1 e h
  have hc := modConst d k 1 0 2 s hv u
  refine ⟨d*u+k, ?_⟩
  simp only [zero_add, one_mul] at hc hu
  omega

lemma fillY (r s a n d k : ℕ) {v b : ℕ} (hx : Holds (X r) v)
    (hv : ∀ i : Fin 16, (r + 2*(d*i.val+k)^2) % 16 = s)
    (e : b = layer v 2 a n d k r) : Holds (Y s) b := by
  intro i h
  unfold layer at e
  obtain ⟨j, u, ⟨x, hj⟩, hu⟩ := pull hx e h
  have hc := modConst d k 2 r 2 s hv u
  refine ⟨x, d*u+k, ?_⟩
  omega

lemma fillW (r s k : ℕ) {v : ℕ} (hy : Holds (Y r) v)
    (hv : ∀ i : Fin 16, (r + 1*(2*i.val+k)^4) % 16 = s) :
    Holds (W s) (top v r k) := by
  intro i h
  unfold top at h
  obtain ⟨j, u, ⟨x, y, hj⟩, hu⟩ := pull hy rfl h
  have hc := modConst 2 k 1 r 4 s hv u
  simp only [one_mul] at hc
  refine ⟨2*u+k, x, y, ?_⟩
  omega

lemma done {r b : ℕ} (h : Holds (W r) b)
    (cov : (b ||| shifts 1 (miss r)) &&& wall = wall) : Cover r := by
  intro i hi
  have hh := congrArg (fun v : ℕ => v.testBit i) cov
  simp only [wall, Nat.shiftLeft_eq, one_mul, Nat.testBit_and, Nat.testBit_or,
    Nat.testBit_two_pow_sub_one, hi, decide_true, Bool.and_true, Bool.or_eq_true] at hh
  rcases hh with ha | hb
  · exact Or.inl (h i ha)
  · obtain ⟨q, hq, j, hj, ht⟩ := unpack hb
    have := single ht
    have he : q = i := by omega
    exact Or.inr (he ▸ hq)



set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def X4_0 : ℕ := eval% (layer 1 1 0 256 4 2 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hX4_0 : Holds (X 4) X4_0 := fillX 4 0 256 4 2 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def X4_1 : ℕ := eval% (layer 1 1 256 256 4 2 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hX4_1 : Holds (X 4) X4_1 := fillX 4 256 256 4 2 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def X4_2 : ℕ := eval% (layer 1 1 512 256 4 2 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hX4_2 : Holds (X 4) X4_2 := fillX 4 512 256 4 2 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def X4_3 : ℕ := eval% (layer 1 1 768 256 4 2 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hX4_3 : Holds (X 4) X4_3 := fillX 4 768 256 4 2 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def X4_4 : ℕ := eval% (layer 1 1 1024 256 4 2 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hX4_4 : Holds (X 4) X4_4 := fillX 4 1024 256 4 2 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def X4_5 : ℕ := eval% (layer 1 1 1280 256 4 2 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hX4_5 : Holds (X 4) X4_5 := fillX 4 1280 256 4 2 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def X4_6 : ℕ := eval% (layer 1 1 1536 256 4 2 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hX4_6 : Holds (X 4) X4_6 := fillX 4 1536 256 4 2 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def X4_7 : ℕ := eval% (layer 1 1 1792 256 4 2 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hX4_7 : Holds (X 4) X4_7 := fillX 4 1792 256 4 2 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def X4_8 : ℕ := eval% (layer 1 1 2048 243 4 2 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hX4_8 : Holds (X 4) X4_8 := fillX 4 2048 243 4 2 (by decide +kernel) (by decide +kernel)
def X4 : ℕ := (((X4_0 ||| X4_1) ||| (X4_2 ||| X4_3)) ||| ((X4_4 ||| X4_5) ||| (X4_6 ||| (X4_7 ||| X4_8))))
lemma hX4 : Holds (X 4) X4 := (liftOr (liftOr (liftOr hX4_0 hX4_1) (liftOr hX4_2 hX4_3)) (liftOr (liftOr hX4_4 hX4_5) (liftOr hX4_6 (liftOr hX4_7 hX4_8))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y4_2_0 : ℕ := eval% (layer X4 2 0 256 2 1 4)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY4_2_0 : Holds (Y 6) Y4_2_0 := fillY 4 6 0 256 2 1 hX4 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y4_2_1 : ℕ := eval% (layer X4 2 256 256 2 1 4)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY4_2_1 : Holds (Y 6) Y4_2_1 := fillY 4 6 256 256 2 1 hX4 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y4_2_2 : ℕ := eval% (layer X4 2 512 256 2 1 4)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY4_2_2 : Holds (Y 6) Y4_2_2 := fillY 4 6 512 256 2 1 hX4 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y4_2_3 : ℕ := eval% (layer X4 2 768 256 2 1 4)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY4_2_3 : Holds (Y 6) Y4_2_3 := fillY 4 6 768 256 2 1 hX4 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y4_2_4 : ℕ := eval% (layer X4 2 1024 256 2 1 4)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY4_2_4 : Holds (Y 6) Y4_2_4 := fillY 4 6 1024 256 2 1 hX4 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y4_2_5 : ℕ := eval% (layer X4 2 1280 256 2 1 4)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY4_2_5 : Holds (Y 6) Y4_2_5 := fillY 4 6 1280 256 2 1 hX4 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y4_2_6 : ℕ := eval% (layer X4 2 1536 256 2 1 4)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY4_2_6 : Holds (Y 6) Y4_2_6 := fillY 4 6 1536 256 2 1 hX4 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y4_2_7 : ℕ := eval% (layer X4 2 1792 256 2 1 4)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY4_2_7 : Holds (Y 6) Y4_2_7 := fillY 4 6 1792 256 2 1 hX4 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y4_2_8 : ℕ := eval% (layer X4 2 2048 256 2 1 4)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY4_2_8 : Holds (Y 6) Y4_2_8 := fillY 4 6 2048 256 2 1 hX4 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y4_2_9 : ℕ := eval% (layer X4 2 2304 256 2 1 4)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY4_2_9 : Holds (Y 6) Y4_2_9 := fillY 4 6 2304 256 2 1 hX4 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y4_2_10 : ℕ := eval% (layer X4 2 2560 256 2 1 4)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY4_2_10 : Holds (Y 6) Y4_2_10 := fillY 4 6 2560 256 2 1 hX4 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y4_2_11 : ℕ := eval% (layer X4 2 2816 256 2 1 4)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY4_2_11 : Holds (Y 6) Y4_2_11 := fillY 4 6 2816 256 2 1 hX4 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y4_2_12 : ℕ := eval% (layer X4 2 3072 168 2 1 4)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY4_2_12 : Holds (Y 6) Y4_2_12 := fillY 4 6 3072 168 2 1 hX4 (by decide +kernel) (by decide +kernel)
def Y4_2 : ℕ := (((Y4_2_0 ||| (Y4_2_1 ||| Y4_2_2)) ||| (Y4_2_3 ||| (Y4_2_4 ||| Y4_2_5))) ||| ((Y4_2_6 ||| (Y4_2_7 ||| Y4_2_8)) ||| ((Y4_2_9 ||| Y4_2_10) ||| (Y4_2_11 ||| Y4_2_12))))
lemma hY4_2 : Holds (Y 6) Y4_2 := (liftOr (liftOr (liftOr hY4_2_0 (liftOr hY4_2_1 hY4_2_2)) (liftOr hY4_2_3 (liftOr hY4_2_4 hY4_2_5))) (liftOr (liftOr hY4_2_6 (liftOr hY4_2_7 hY4_2_8)) (liftOr (liftOr hY4_2_9 hY4_2_10) (liftOr hY4_2_11 hY4_2_12))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y4_0_0 : ℕ := eval% (layer X4 2 0 256 4 0 4)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY4_0_0 : Holds (Y 4) Y4_0_0 := fillY 4 4 0 256 4 0 hX4 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y4_0_1 : ℕ := eval% (layer X4 2 256 256 4 0 4)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY4_0_1 : Holds (Y 4) Y4_0_1 := fillY 4 4 256 256 4 0 hX4 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y4_0_2 : ℕ := eval% (layer X4 2 512 256 4 0 4)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY4_0_2 : Holds (Y 4) Y4_0_2 := fillY 4 4 512 256 4 0 hX4 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y4_0_3 : ℕ := eval% (layer X4 2 768 256 4 0 4)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY4_0_3 : Holds (Y 4) Y4_0_3 := fillY 4 4 768 256 4 0 hX4 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y4_0_4 : ℕ := eval% (layer X4 2 1024 256 4 0 4)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY4_0_4 : Holds (Y 4) Y4_0_4 := fillY 4 4 1024 256 4 0 hX4 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y4_0_5 : ℕ := eval% (layer X4 2 1280 256 4 0 4)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY4_0_5 : Holds (Y 4) Y4_0_5 := fillY 4 4 1280 256 4 0 hX4 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y4_0_6 : ℕ := eval% (layer X4 2 1536 85 4 0 4)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY4_0_6 : Holds (Y 4) Y4_0_6 := fillY 4 4 1536 85 4 0 hX4 (by decide +kernel) (by decide +kernel)
def Y4_0 : ℕ := ((Y4_0_0 ||| (Y4_0_1 ||| Y4_0_2)) ||| ((Y4_0_3 ||| Y4_0_4) ||| (Y4_0_5 ||| Y4_0_6)))
lemma hY4_0 : Holds (Y 4) Y4_0 := (liftOr (liftOr hY4_0_0 (liftOr hY4_0_1 hY4_0_2)) (liftOr (liftOr hY4_0_3 hY4_0_4) (liftOr hY4_0_5 hY4_0_6)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y4_8_0 : ℕ := eval% (layer X4 2 0 256 4 2 4)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY4_8_0 : Holds (Y 12) Y4_8_0 := fillY 4 12 0 256 4 2 hX4 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y4_8_1 : ℕ := eval% (layer X4 2 256 256 4 2 4)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY4_8_1 : Holds (Y 12) Y4_8_1 := fillY 4 12 256 256 4 2 hX4 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y4_8_2 : ℕ := eval% (layer X4 2 512 256 4 2 4)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY4_8_2 : Holds (Y 12) Y4_8_2 := fillY 4 12 512 256 4 2 hX4 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y4_8_3 : ℕ := eval% (layer X4 2 768 256 4 2 4)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY4_8_3 : Holds (Y 12) Y4_8_3 := fillY 4 12 768 256 4 2 hX4 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y4_8_4 : ℕ := eval% (layer X4 2 1024 256 4 2 4)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY4_8_4 : Holds (Y 12) Y4_8_4 := fillY 4 12 1024 256 4 2 hX4 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y4_8_5 : ℕ := eval% (layer X4 2 1280 256 4 2 4)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY4_8_5 : Holds (Y 12) Y4_8_5 := fillY 4 12 1280 256 4 2 hX4 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y4_8_6 : ℕ := eval% (layer X4 2 1536 84 4 2 4)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY4_8_6 : Holds (Y 12) Y4_8_6 := fillY 4 12 1536 84 4 2 hX4 (by decide +kernel) (by decide +kernel)
def Y4_8 : ℕ := ((Y4_8_0 ||| (Y4_8_1 ||| Y4_8_2)) ||| ((Y4_8_3 ||| Y4_8_4) ||| (Y4_8_5 ||| Y4_8_6)))
lemma hY4_8 : Holds (Y 12) Y4_8 := (liftOr (liftOr hY4_8_0 (liftOr hY4_8_1 hY4_8_2)) (liftOr (liftOr hY4_8_3 hY4_8_4) (liftOr hY4_8_5 hY4_8_6)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def X0_0 : ℕ := eval% (layer 1 1 0 256 4 0 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hX0_0 : Holds (X 0) X0_0 := fillX 0 0 256 4 0 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def X0_1 : ℕ := eval% (layer 1 1 256 256 4 0 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hX0_1 : Holds (X 0) X0_1 := fillX 0 256 256 4 0 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def X0_2 : ℕ := eval% (layer 1 1 512 256 4 0 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hX0_2 : Holds (X 0) X0_2 := fillX 0 512 256 4 0 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def X0_3 : ℕ := eval% (layer 1 1 768 256 4 0 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hX0_3 : Holds (X 0) X0_3 := fillX 0 768 256 4 0 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def X0_4 : ℕ := eval% (layer 1 1 1024 256 4 0 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hX0_4 : Holds (X 0) X0_4 := fillX 0 1024 256 4 0 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def X0_5 : ℕ := eval% (layer 1 1 1280 256 4 0 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hX0_5 : Holds (X 0) X0_5 := fillX 0 1280 256 4 0 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def X0_6 : ℕ := eval% (layer 1 1 1536 256 4 0 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hX0_6 : Holds (X 0) X0_6 := fillX 0 1536 256 4 0 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def X0_7 : ℕ := eval% (layer 1 1 1792 256 4 0 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hX0_7 : Holds (X 0) X0_7 := fillX 0 1792 256 4 0 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def X0_8 : ℕ := eval% (layer 1 1 2048 244 4 0 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hX0_8 : Holds (X 0) X0_8 := fillX 0 2048 244 4 0 (by decide +kernel) (by decide +kernel)
def X0 : ℕ := (((X0_0 ||| X0_1) ||| (X0_2 ||| X0_3)) ||| ((X0_4 ||| X0_5) ||| (X0_6 ||| (X0_7 ||| X0_8))))
lemma hX0 : Holds (X 0) X0 := (liftOr (liftOr (liftOr hX0_0 hX0_1) (liftOr hX0_2 hX0_3)) (liftOr (liftOr hX0_4 hX0_5) (liftOr hX0_6 (liftOr hX0_7 hX0_8))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y0_2_0 : ℕ := eval% (layer X0 2 0 256 2 1 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY0_2_0 : Holds (Y 2) Y0_2_0 := fillY 0 2 0 256 2 1 hX0 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y0_2_1 : ℕ := eval% (layer X0 2 256 256 2 1 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY0_2_1 : Holds (Y 2) Y0_2_1 := fillY 0 2 256 256 2 1 hX0 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y0_2_2 : ℕ := eval% (layer X0 2 512 256 2 1 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY0_2_2 : Holds (Y 2) Y0_2_2 := fillY 0 2 512 256 2 1 hX0 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y0_2_3 : ℕ := eval% (layer X0 2 768 256 2 1 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY0_2_3 : Holds (Y 2) Y0_2_3 := fillY 0 2 768 256 2 1 hX0 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y0_2_4 : ℕ := eval% (layer X0 2 1024 256 2 1 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY0_2_4 : Holds (Y 2) Y0_2_4 := fillY 0 2 1024 256 2 1 hX0 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y0_2_5 : ℕ := eval% (layer X0 2 1280 256 2 1 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY0_2_5 : Holds (Y 2) Y0_2_5 := fillY 0 2 1280 256 2 1 hX0 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y0_2_6 : ℕ := eval% (layer X0 2 1536 256 2 1 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY0_2_6 : Holds (Y 2) Y0_2_6 := fillY 0 2 1536 256 2 1 hX0 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y0_2_7 : ℕ := eval% (layer X0 2 1792 256 2 1 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY0_2_7 : Holds (Y 2) Y0_2_7 := fillY 0 2 1792 256 2 1 hX0 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y0_2_8 : ℕ := eval% (layer X0 2 2048 256 2 1 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY0_2_8 : Holds (Y 2) Y0_2_8 := fillY 0 2 2048 256 2 1 hX0 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y0_2_9 : ℕ := eval% (layer X0 2 2304 256 2 1 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY0_2_9 : Holds (Y 2) Y0_2_9 := fillY 0 2 2304 256 2 1 hX0 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y0_2_10 : ℕ := eval% (layer X0 2 2560 256 2 1 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY0_2_10 : Holds (Y 2) Y0_2_10 := fillY 0 2 2560 256 2 1 hX0 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y0_2_11 : ℕ := eval% (layer X0 2 2816 256 2 1 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY0_2_11 : Holds (Y 2) Y0_2_11 := fillY 0 2 2816 256 2 1 hX0 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y0_2_12 : ℕ := eval% (layer X0 2 3072 168 2 1 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY0_2_12 : Holds (Y 2) Y0_2_12 := fillY 0 2 3072 168 2 1 hX0 (by decide +kernel) (by decide +kernel)
def Y0_2 : ℕ := (((Y0_2_0 ||| (Y0_2_1 ||| Y0_2_2)) ||| (Y0_2_3 ||| (Y0_2_4 ||| Y0_2_5))) ||| ((Y0_2_6 ||| (Y0_2_7 ||| Y0_2_8)) ||| ((Y0_2_9 ||| Y0_2_10) ||| (Y0_2_11 ||| Y0_2_12))))
lemma hY0_2 : Holds (Y 2) Y0_2 := (liftOr (liftOr (liftOr hY0_2_0 (liftOr hY0_2_1 hY0_2_2)) (liftOr hY0_2_3 (liftOr hY0_2_4 hY0_2_5))) (liftOr (liftOr hY0_2_6 (liftOr hY0_2_7 hY0_2_8)) (liftOr (liftOr hY0_2_9 hY0_2_10) (liftOr hY0_2_11 hY0_2_12))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y0_0_0 : ℕ := eval% (layer X0 2 0 256 4 0 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY0_0_0 : Holds (Y 0) Y0_0_0 := fillY 0 0 0 256 4 0 hX0 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y0_0_1 : ℕ := eval% (layer X0 2 256 256 4 0 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY0_0_1 : Holds (Y 0) Y0_0_1 := fillY 0 0 256 256 4 0 hX0 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y0_0_2 : ℕ := eval% (layer X0 2 512 256 4 0 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY0_0_2 : Holds (Y 0) Y0_0_2 := fillY 0 0 512 256 4 0 hX0 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y0_0_3 : ℕ := eval% (layer X0 2 768 256 4 0 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY0_0_3 : Holds (Y 0) Y0_0_3 := fillY 0 0 768 256 4 0 hX0 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y0_0_4 : ℕ := eval% (layer X0 2 1024 256 4 0 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY0_0_4 : Holds (Y 0) Y0_0_4 := fillY 0 0 1024 256 4 0 hX0 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y0_0_5 : ℕ := eval% (layer X0 2 1280 256 4 0 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY0_0_5 : Holds (Y 0) Y0_0_5 := fillY 0 0 1280 256 4 0 hX0 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y0_0_6 : ℕ := eval% (layer X0 2 1536 85 4 0 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY0_0_6 : Holds (Y 0) Y0_0_6 := fillY 0 0 1536 85 4 0 hX0 (by decide +kernel) (by decide +kernel)
def Y0_0 : ℕ := ((Y0_0_0 ||| (Y0_0_1 ||| Y0_0_2)) ||| ((Y0_0_3 ||| Y0_0_4) ||| (Y0_0_5 ||| Y0_0_6)))
lemma hY0_0 : Holds (Y 0) Y0_0 := (liftOr (liftOr hY0_0_0 (liftOr hY0_0_1 hY0_0_2)) (liftOr (liftOr hY0_0_3 hY0_0_4) (liftOr hY0_0_5 hY0_0_6)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y0_8_0 : ℕ := eval% (layer X0 2 0 256 4 2 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY0_8_0 : Holds (Y 8) Y0_8_0 := fillY 0 8 0 256 4 2 hX0 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y0_8_1 : ℕ := eval% (layer X0 2 256 256 4 2 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY0_8_1 : Holds (Y 8) Y0_8_1 := fillY 0 8 256 256 4 2 hX0 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y0_8_2 : ℕ := eval% (layer X0 2 512 256 4 2 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY0_8_2 : Holds (Y 8) Y0_8_2 := fillY 0 8 512 256 4 2 hX0 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y0_8_3 : ℕ := eval% (layer X0 2 768 256 4 2 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY0_8_3 : Holds (Y 8) Y0_8_3 := fillY 0 8 768 256 4 2 hX0 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y0_8_4 : ℕ := eval% (layer X0 2 1024 256 4 2 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY0_8_4 : Holds (Y 8) Y0_8_4 := fillY 0 8 1024 256 4 2 hX0 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y0_8_5 : ℕ := eval% (layer X0 2 1280 256 4 2 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY0_8_5 : Holds (Y 8) Y0_8_5 := fillY 0 8 1280 256 4 2 hX0 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y0_8_6 : ℕ := eval% (layer X0 2 1536 84 4 2 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY0_8_6 : Holds (Y 8) Y0_8_6 := fillY 0 8 1536 84 4 2 hX0 (by decide +kernel) (by decide +kernel)
def Y0_8 : ℕ := ((Y0_8_0 ||| (Y0_8_1 ||| Y0_8_2)) ||| ((Y0_8_3 ||| Y0_8_4) ||| (Y0_8_5 ||| Y0_8_6)))
lemma hY0_8 : Holds (Y 8) Y0_8 := (liftOr (liftOr hY0_8_0 (liftOr hY0_8_1 hY0_8_2)) (liftOr (liftOr hY0_8_3 hY0_8_4) (liftOr hY0_8_5 hY0_8_6)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def X1_0 : ℕ := eval% (layer 1 1 0 256 8 1 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hX1_0 : Holds (X 1) X1_0 := fillX 1 0 256 8 1 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def X1_1 : ℕ := eval% (layer 1 1 256 256 8 1 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hX1_1 : Holds (X 1) X1_1 := fillX 1 256 256 8 1 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def X1_2 : ℕ := eval% (layer 1 1 512 256 8 1 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hX1_2 : Holds (X 1) X1_2 := fillX 1 512 256 8 1 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def X1_3 : ℕ := eval% (layer 1 1 768 256 8 1 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hX1_3 : Holds (X 1) X1_3 := fillX 1 768 256 8 1 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def X1_4 : ℕ := eval% (layer 1 1 1024 122 8 1 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hX1_4 : Holds (X 1) X1_4 := fillX 1 1024 122 8 1 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def X1_5 : ℕ := eval% (layer 1 1 0 256 8 7 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hX1_5 : Holds (X 1) X1_5 := fillX 1 0 256 8 7 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def X1_6 : ℕ := eval% (layer 1 1 256 256 8 7 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hX1_6 : Holds (X 1) X1_6 := fillX 1 256 256 8 7 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def X1_7 : ℕ := eval% (layer 1 1 512 256 8 7 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hX1_7 : Holds (X 1) X1_7 := fillX 1 512 256 8 7 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def X1_8 : ℕ := eval% (layer 1 1 768 256 8 7 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hX1_8 : Holds (X 1) X1_8 := fillX 1 768 256 8 7 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def X1_9 : ℕ := eval% (layer 1 1 1024 121 8 7 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hX1_9 : Holds (X 1) X1_9 := fillX 1 1024 121 8 7 (by decide +kernel) (by decide +kernel)
def X1 : ℕ := (((X1_0 ||| X1_1) ||| (X1_2 ||| (X1_3 ||| X1_4))) ||| ((X1_5 ||| X1_6) ||| (X1_7 ||| (X1_8 ||| X1_9))))
lemma hX1 : Holds (X 1) X1 := (liftOr (liftOr (liftOr hX1_0 hX1_1) (liftOr hX1_2 (liftOr hX1_3 hX1_4))) (liftOr (liftOr hX1_5 hX1_6) (liftOr hX1_7 (liftOr hX1_8 hX1_9))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y1_2_0 : ℕ := eval% (layer X1 2 0 256 2 1 1)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY1_2_0 : Holds (Y 3) Y1_2_0 := fillY 1 3 0 256 2 1 hX1 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y1_2_1 : ℕ := eval% (layer X1 2 256 256 2 1 1)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY1_2_1 : Holds (Y 3) Y1_2_1 := fillY 1 3 256 256 2 1 hX1 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y1_2_2 : ℕ := eval% (layer X1 2 512 256 2 1 1)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY1_2_2 : Holds (Y 3) Y1_2_2 := fillY 1 3 512 256 2 1 hX1 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y1_2_3 : ℕ := eval% (layer X1 2 768 256 2 1 1)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY1_2_3 : Holds (Y 3) Y1_2_3 := fillY 1 3 768 256 2 1 hX1 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y1_2_4 : ℕ := eval% (layer X1 2 1024 256 2 1 1)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY1_2_4 : Holds (Y 3) Y1_2_4 := fillY 1 3 1024 256 2 1 hX1 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y1_2_5 : ℕ := eval% (layer X1 2 1280 256 2 1 1)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY1_2_5 : Holds (Y 3) Y1_2_5 := fillY 1 3 1280 256 2 1 hX1 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y1_2_6 : ℕ := eval% (layer X1 2 1536 256 2 1 1)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY1_2_6 : Holds (Y 3) Y1_2_6 := fillY 1 3 1536 256 2 1 hX1 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y1_2_7 : ℕ := eval% (layer X1 2 1792 256 2 1 1)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY1_2_7 : Holds (Y 3) Y1_2_7 := fillY 1 3 1792 256 2 1 hX1 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y1_2_8 : ℕ := eval% (layer X1 2 2048 256 2 1 1)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY1_2_8 : Holds (Y 3) Y1_2_8 := fillY 1 3 2048 256 2 1 hX1 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y1_2_9 : ℕ := eval% (layer X1 2 2304 256 2 1 1)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY1_2_9 : Holds (Y 3) Y1_2_9 := fillY 1 3 2304 256 2 1 hX1 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y1_2_10 : ℕ := eval% (layer X1 2 2560 256 2 1 1)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY1_2_10 : Holds (Y 3) Y1_2_10 := fillY 1 3 2560 256 2 1 hX1 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y1_2_11 : ℕ := eval% (layer X1 2 2816 256 2 1 1)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY1_2_11 : Holds (Y 3) Y1_2_11 := fillY 1 3 2816 256 2 1 hX1 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y1_2_12 : ℕ := eval% (layer X1 2 3072 168 2 1 1)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY1_2_12 : Holds (Y 3) Y1_2_12 := fillY 1 3 3072 168 2 1 hX1 (by decide +kernel) (by decide +kernel)
def Y1_2 : ℕ := (((Y1_2_0 ||| (Y1_2_1 ||| Y1_2_2)) ||| (Y1_2_3 ||| (Y1_2_4 ||| Y1_2_5))) ||| ((Y1_2_6 ||| (Y1_2_7 ||| Y1_2_8)) ||| ((Y1_2_9 ||| Y1_2_10) ||| (Y1_2_11 ||| Y1_2_12))))
lemma hY1_2 : Holds (Y 3) Y1_2 := (liftOr (liftOr (liftOr hY1_2_0 (liftOr hY1_2_1 hY1_2_2)) (liftOr hY1_2_3 (liftOr hY1_2_4 hY1_2_5))) (liftOr (liftOr hY1_2_6 (liftOr hY1_2_7 hY1_2_8)) (liftOr (liftOr hY1_2_9 hY1_2_10) (liftOr hY1_2_11 hY1_2_12))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y1_0_0 : ℕ := eval% (layer X1 2 0 256 4 0 1)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY1_0_0 : Holds (Y 1) Y1_0_0 := fillY 1 1 0 256 4 0 hX1 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y1_0_1 : ℕ := eval% (layer X1 2 256 256 4 0 1)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY1_0_1 : Holds (Y 1) Y1_0_1 := fillY 1 1 256 256 4 0 hX1 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y1_0_2 : ℕ := eval% (layer X1 2 512 256 4 0 1)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY1_0_2 : Holds (Y 1) Y1_0_2 := fillY 1 1 512 256 4 0 hX1 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y1_0_3 : ℕ := eval% (layer X1 2 768 256 4 0 1)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY1_0_3 : Holds (Y 1) Y1_0_3 := fillY 1 1 768 256 4 0 hX1 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y1_0_4 : ℕ := eval% (layer X1 2 1024 256 4 0 1)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY1_0_4 : Holds (Y 1) Y1_0_4 := fillY 1 1 1024 256 4 0 hX1 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y1_0_5 : ℕ := eval% (layer X1 2 1280 256 4 0 1)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY1_0_5 : Holds (Y 1) Y1_0_5 := fillY 1 1 1280 256 4 0 hX1 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y1_0_6 : ℕ := eval% (layer X1 2 1536 85 4 0 1)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY1_0_6 : Holds (Y 1) Y1_0_6 := fillY 1 1 1536 85 4 0 hX1 (by decide +kernel) (by decide +kernel)
def Y1_0 : ℕ := ((Y1_0_0 ||| (Y1_0_1 ||| Y1_0_2)) ||| ((Y1_0_3 ||| Y1_0_4) ||| (Y1_0_5 ||| Y1_0_6)))
lemma hY1_0 : Holds (Y 1) Y1_0 := (liftOr (liftOr hY1_0_0 (liftOr hY1_0_1 hY1_0_2)) (liftOr (liftOr hY1_0_3 hY1_0_4) (liftOr hY1_0_5 hY1_0_6)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y1_8_0 : ℕ := eval% (layer X1 2 0 256 4 2 1)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY1_8_0 : Holds (Y 9) Y1_8_0 := fillY 1 9 0 256 4 2 hX1 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y1_8_1 : ℕ := eval% (layer X1 2 256 256 4 2 1)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY1_8_1 : Holds (Y 9) Y1_8_1 := fillY 1 9 256 256 4 2 hX1 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y1_8_2 : ℕ := eval% (layer X1 2 512 256 4 2 1)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY1_8_2 : Holds (Y 9) Y1_8_2 := fillY 1 9 512 256 4 2 hX1 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y1_8_3 : ℕ := eval% (layer X1 2 768 256 4 2 1)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY1_8_3 : Holds (Y 9) Y1_8_3 := fillY 1 9 768 256 4 2 hX1 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y1_8_4 : ℕ := eval% (layer X1 2 1024 256 4 2 1)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY1_8_4 : Holds (Y 9) Y1_8_4 := fillY 1 9 1024 256 4 2 hX1 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y1_8_5 : ℕ := eval% (layer X1 2 1280 256 4 2 1)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY1_8_5 : Holds (Y 9) Y1_8_5 := fillY 1 9 1280 256 4 2 hX1 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y1_8_6 : ℕ := eval% (layer X1 2 1536 84 4 2 1)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY1_8_6 : Holds (Y 9) Y1_8_6 := fillY 1 9 1536 84 4 2 hX1 (by decide +kernel) (by decide +kernel)
def Y1_8 : ℕ := ((Y1_8_0 ||| (Y1_8_1 ||| Y1_8_2)) ||| ((Y1_8_3 ||| Y1_8_4) ||| (Y1_8_5 ||| Y1_8_6)))
lemma hY1_8 : Holds (Y 9) Y1_8 := (liftOr (liftOr hY1_8_0 (liftOr hY1_8_1 hY1_8_2)) (liftOr (liftOr hY1_8_3 hY1_8_4) (liftOr hY1_8_5 hY1_8_6)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def X9_0 : ℕ := eval% (layer 1 1 0 256 8 3 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hX9_0 : Holds (X 9) X9_0 := fillX 9 0 256 8 3 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def X9_1 : ℕ := eval% (layer 1 1 256 256 8 3 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hX9_1 : Holds (X 9) X9_1 := fillX 9 256 256 8 3 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def X9_2 : ℕ := eval% (layer 1 1 512 256 8 3 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hX9_2 : Holds (X 9) X9_2 := fillX 9 512 256 8 3 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def X9_3 : ℕ := eval% (layer 1 1 768 256 8 3 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hX9_3 : Holds (X 9) X9_3 := fillX 9 768 256 8 3 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def X9_4 : ℕ := eval% (layer 1 1 1024 122 8 3 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hX9_4 : Holds (X 9) X9_4 := fillX 9 1024 122 8 3 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def X9_5 : ℕ := eval% (layer 1 1 0 256 8 5 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hX9_5 : Holds (X 9) X9_5 := fillX 9 0 256 8 5 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def X9_6 : ℕ := eval% (layer 1 1 256 256 8 5 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hX9_6 : Holds (X 9) X9_6 := fillX 9 256 256 8 5 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def X9_7 : ℕ := eval% (layer 1 1 512 256 8 5 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hX9_7 : Holds (X 9) X9_7 := fillX 9 512 256 8 5 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def X9_8 : ℕ := eval% (layer 1 1 768 256 8 5 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hX9_8 : Holds (X 9) X9_8 := fillX 9 768 256 8 5 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def X9_9 : ℕ := eval% (layer 1 1 1024 122 8 5 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hX9_9 : Holds (X 9) X9_9 := fillX 9 1024 122 8 5 (by decide +kernel) (by decide +kernel)
def X9 : ℕ := (((X9_0 ||| X9_1) ||| (X9_2 ||| (X9_3 ||| X9_4))) ||| ((X9_5 ||| X9_6) ||| (X9_7 ||| (X9_8 ||| X9_9))))
lemma hX9 : Holds (X 9) X9 := (liftOr (liftOr (liftOr hX9_0 hX9_1) (liftOr hX9_2 (liftOr hX9_3 hX9_4))) (liftOr (liftOr hX9_5 hX9_6) (liftOr hX9_7 (liftOr hX9_8 hX9_9))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y9_2_0 : ℕ := eval% (layer X9 2 0 256 2 1 9)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY9_2_0 : Holds (Y 11) Y9_2_0 := fillY 9 11 0 256 2 1 hX9 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y9_2_1 : ℕ := eval% (layer X9 2 256 256 2 1 9)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY9_2_1 : Holds (Y 11) Y9_2_1 := fillY 9 11 256 256 2 1 hX9 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y9_2_2 : ℕ := eval% (layer X9 2 512 256 2 1 9)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY9_2_2 : Holds (Y 11) Y9_2_2 := fillY 9 11 512 256 2 1 hX9 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y9_2_3 : ℕ := eval% (layer X9 2 768 256 2 1 9)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY9_2_3 : Holds (Y 11) Y9_2_3 := fillY 9 11 768 256 2 1 hX9 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y9_2_4 : ℕ := eval% (layer X9 2 1024 256 2 1 9)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY9_2_4 : Holds (Y 11) Y9_2_4 := fillY 9 11 1024 256 2 1 hX9 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y9_2_5 : ℕ := eval% (layer X9 2 1280 256 2 1 9)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY9_2_5 : Holds (Y 11) Y9_2_5 := fillY 9 11 1280 256 2 1 hX9 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y9_2_6 : ℕ := eval% (layer X9 2 1536 256 2 1 9)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY9_2_6 : Holds (Y 11) Y9_2_6 := fillY 9 11 1536 256 2 1 hX9 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y9_2_7 : ℕ := eval% (layer X9 2 1792 256 2 1 9)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY9_2_7 : Holds (Y 11) Y9_2_7 := fillY 9 11 1792 256 2 1 hX9 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y9_2_8 : ℕ := eval% (layer X9 2 2048 256 2 1 9)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY9_2_8 : Holds (Y 11) Y9_2_8 := fillY 9 11 2048 256 2 1 hX9 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y9_2_9 : ℕ := eval% (layer X9 2 2304 256 2 1 9)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY9_2_9 : Holds (Y 11) Y9_2_9 := fillY 9 11 2304 256 2 1 hX9 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y9_2_10 : ℕ := eval% (layer X9 2 2560 256 2 1 9)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY9_2_10 : Holds (Y 11) Y9_2_10 := fillY 9 11 2560 256 2 1 hX9 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y9_2_11 : ℕ := eval% (layer X9 2 2816 256 2 1 9)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY9_2_11 : Holds (Y 11) Y9_2_11 := fillY 9 11 2816 256 2 1 hX9 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y9_2_12 : ℕ := eval% (layer X9 2 3072 168 2 1 9)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY9_2_12 : Holds (Y 11) Y9_2_12 := fillY 9 11 3072 168 2 1 hX9 (by decide +kernel) (by decide +kernel)
def Y9_2 : ℕ := (((Y9_2_0 ||| (Y9_2_1 ||| Y9_2_2)) ||| (Y9_2_3 ||| (Y9_2_4 ||| Y9_2_5))) ||| ((Y9_2_6 ||| (Y9_2_7 ||| Y9_2_8)) ||| ((Y9_2_9 ||| Y9_2_10) ||| (Y9_2_11 ||| Y9_2_12))))
lemma hY9_2 : Holds (Y 11) Y9_2 := (liftOr (liftOr (liftOr hY9_2_0 (liftOr hY9_2_1 hY9_2_2)) (liftOr hY9_2_3 (liftOr hY9_2_4 hY9_2_5))) (liftOr (liftOr hY9_2_6 (liftOr hY9_2_7 hY9_2_8)) (liftOr (liftOr hY9_2_9 hY9_2_10) (liftOr hY9_2_11 hY9_2_12))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y9_0_0 : ℕ := eval% (layer X9 2 0 256 4 0 9)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY9_0_0 : Holds (Y 9) Y9_0_0 := fillY 9 9 0 256 4 0 hX9 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y9_0_1 : ℕ := eval% (layer X9 2 256 256 4 0 9)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY9_0_1 : Holds (Y 9) Y9_0_1 := fillY 9 9 256 256 4 0 hX9 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y9_0_2 : ℕ := eval% (layer X9 2 512 256 4 0 9)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY9_0_2 : Holds (Y 9) Y9_0_2 := fillY 9 9 512 256 4 0 hX9 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y9_0_3 : ℕ := eval% (layer X9 2 768 256 4 0 9)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY9_0_3 : Holds (Y 9) Y9_0_3 := fillY 9 9 768 256 4 0 hX9 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y9_0_4 : ℕ := eval% (layer X9 2 1024 256 4 0 9)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY9_0_4 : Holds (Y 9) Y9_0_4 := fillY 9 9 1024 256 4 0 hX9 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y9_0_5 : ℕ := eval% (layer X9 2 1280 256 4 0 9)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY9_0_5 : Holds (Y 9) Y9_0_5 := fillY 9 9 1280 256 4 0 hX9 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y9_0_6 : ℕ := eval% (layer X9 2 1536 85 4 0 9)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY9_0_6 : Holds (Y 9) Y9_0_6 := fillY 9 9 1536 85 4 0 hX9 (by decide +kernel) (by decide +kernel)
def Y9_0 : ℕ := ((Y9_0_0 ||| (Y9_0_1 ||| Y9_0_2)) ||| ((Y9_0_3 ||| Y9_0_4) ||| (Y9_0_5 ||| Y9_0_6)))
lemma hY9_0 : Holds (Y 9) Y9_0 := (liftOr (liftOr hY9_0_0 (liftOr hY9_0_1 hY9_0_2)) (liftOr (liftOr hY9_0_3 hY9_0_4) (liftOr hY9_0_5 hY9_0_6)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y9_8_0 : ℕ := eval% (layer X9 2 0 256 4 2 9)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY9_8_0 : Holds (Y 1) Y9_8_0 := fillY 9 1 0 256 4 2 hX9 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y9_8_1 : ℕ := eval% (layer X9 2 256 256 4 2 9)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY9_8_1 : Holds (Y 1) Y9_8_1 := fillY 9 1 256 256 4 2 hX9 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y9_8_2 : ℕ := eval% (layer X9 2 512 256 4 2 9)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY9_8_2 : Holds (Y 1) Y9_8_2 := fillY 9 1 512 256 4 2 hX9 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y9_8_3 : ℕ := eval% (layer X9 2 768 256 4 2 9)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY9_8_3 : Holds (Y 1) Y9_8_3 := fillY 9 1 768 256 4 2 hX9 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y9_8_4 : ℕ := eval% (layer X9 2 1024 256 4 2 9)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY9_8_4 : Holds (Y 1) Y9_8_4 := fillY 9 1 1024 256 4 2 hX9 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y9_8_5 : ℕ := eval% (layer X9 2 1280 256 4 2 9)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY9_8_5 : Holds (Y 1) Y9_8_5 := fillY 9 1 1280 256 4 2 hX9 (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
def Y9_8_6 : ℕ := eval% (layer X9 2 1536 84 4 2 9)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma hY9_8_6 : Holds (Y 1) Y9_8_6 := fillY 9 1 1536 84 4 2 hX9 (by decide +kernel) (by decide +kernel)
def Y9_8 : ℕ := ((Y9_8_0 ||| (Y9_8_1 ||| Y9_8_2)) ||| ((Y9_8_3 ||| Y9_8_4) ||| (Y9_8_5 ||| Y9_8_6)))
lemma hY9_8 : Holds (Y 1) Y9_8 := (liftOr (liftOr hY9_8_0 (liftOr hY9_8_1 hY9_8_2)) (liftOr (liftOr hY9_8_3 hY9_8_4) (liftOr hY9_8_5 hY9_8_6)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma cov1 : Cover 1 := done (liftOr (fillW 0 1 1 hY0_0 (by decide +kernel)) (liftOr (fillW 1 1 0 hY1_0 (by decide +kernel)) (fillW 1 1 0 hY9_8 (by decide +kernel)))) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma cov2 : Cover 2 := done (liftOr (fillW 2 2 0 hY0_2 (by decide +kernel)) (liftOr (fillW 1 2 1 hY1_0 (by decide +kernel)) (fillW 1 2 1 hY9_8 (by decide +kernel)))) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma cov3 : Cover 3 := done (liftOr (fillW 2 3 1 hY0_2 (by decide +kernel)) (fillW 3 3 0 hY1_2 (by decide +kernel))) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma cov4 : Cover 4 := done (liftOr (fillW 4 4 0 hY4_0 (by decide +kernel)) (fillW 3 4 1 hY1_2 (by decide +kernel))) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma cov6 : Cover 6 := done (fillW 6 6 0 hY4_2 (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma cov9 : Cover 9 := done (liftOr (fillW 8 9 1 hY0_8 (by decide +kernel)) (liftOr (fillW 9 9 0 hY1_8 (by decide +kernel)) (fillW 9 9 0 hY9_0 (by decide +kernel)))) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma cov10 : Cover 10 := done (liftOr (fillW 9 10 1 hY1_8 (by decide +kernel)) (fillW 9 10 1 hY9_0 (by decide +kernel))) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma cov11 : Cover 11 := done (fillW 11 11 0 hY9_2 (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma cov12 : Cover 12 := done (liftOr (fillW 12 12 0 hY4_8 (by decide +kernel)) (fillW 11 12 1 hY9_2 (by decide +kernel))) (by decide +kernel)

theorem allCover (r : ℕ) (hr : Residue r) : Cover r := by
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cov1
  · exact cov2
  · exact cov3
  · exact cov4
  · exact cov6
  · exact cov9
  · exact cov10
  · exact cov11
  · exact cov12
end OMA.R_oeis_a270969_R2.ShiftCheck.Sieve

namespace OMA.R_oeis_a270969_R2.ShiftCheck

/-! Each residue list has one dominant class modulo 5. In an admissible
triple, at least one term belongs to the short exceptional list, since
otherwise 5 divides 2 c. A search tree serves as an upper bound on
membership. Its only required invariant is checked for every listed value. -/


namespace APProof

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
inductive Tree where
  | nil
  | node (pivot : ℕ) (left right : Tree)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
def has (x : ℕ) : Tree → Bool
  | .nil => false
  | .node y l r => if x < y then has x l else if y < x then has x r else true

abbrev Witness := ℕ × ℕ × ℕ × ℕ

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
def value (c : ℕ) (v : Witness) :=
  v.1^4 + v.2.1^2 + 2*v.2.2.1^2 + c*v.2.2.2^2

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
def entry (c r : ℕ) (T : Tree) (W : List Witness) (a b d : ℕ) : Bool :=
  let z := (2*b-2*a)/c+2
  if 8 ≤ z ∧ 2*b = 2*a+c*(z-2) ∧ d+a+2*c = 2*b ∧
      a < 1750000 ∧ b < 3500000 ∧ d < 5250000 ∧
      has a T = true ∧ has b T = true ∧ has d T = true then
    W.any (fun t => value c t == 16*a+r+c*z^2)
  else true

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
def anchor (c r : ℕ) (T : Tree) (W : List Witness) (e t : ℕ) : Bool :=
  if (2*t)%c = (2*e)%c then
    entry c r T W e t (2*t-e-2*c) &&
    entry c r T W t e (2*e-t-2*c) &&
    entry c r T W (2*t-e-2*c) t e
  else true

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
def marked (r k : ℕ) (E : List ℕ) (T : Tree) : Bool :=
  (miss r).all fun x => has x T && (x%5 == k || E.contains x)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
def rows (c r : ℕ) (E : List ℕ) (T : Tree) (W : List Witness) : Bool :=
  E.all fun e => (miss r).all (anchor c r T W e)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
theorem verified (c r k : ℕ) (E : List ℕ) (T : Tree) (W : List Witness)
    (mark : marked r k E T = true) (table : rows c r E T W = true)
    (hc : c=11 ∨ c=12 ∨ c=13) (A B D z : ℕ)
    (hz : 8 ≤ z) (ha : A < 1750000) (hb : B < 3500000) (hd : D < 5250000)
    (hA : A ∈ miss r) (hB : B ∈ miss r) (hD : D ∈ miss r)
    (eq : 2*B = 2*A+c*(z-2)) (ed : D+A+2*c = 2*B) :
    ∃ w x y u : ℕ, w^4 + x^2 + 2*y^2 + c*u^2 = 16*A+r+c*z^2 := by
  have info : ∀ x ∈ miss r, has x T = true ∧ (x%5=k ∨ x ∈ E) := by
    simpa only [marked, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true,
      beq_iff_eq, List.contains_iff_mem] using mark
  obtain ⟨tA, oA⟩ := info A hA
  obtain ⟨tB, oB⟩ := info B hB
  obtain ⟨tD, oD⟩ := info D hD
  have exc : A ∈ E ∨ B ∈ E ∨ D ∈ E := by
    by_contra! h
    have h₁ := oA.resolve_right h.1
    have h₂ := oB.resolve_right h.2.1
    have h₃ := oD.resolve_right h.2.2
    rcases hc with rfl|rfl|rfl <;> omega
  have hq : (2*B)%c=(2*A)%c := by rw [eq, Nat.add_mul_mod_self_left]
  have hz' : c*(z-6) + 4*c = c*(z-2) := by
    rw [mul_comm 4 c, ← mul_add, show z-6+4=z-2 by omega]
  have hp : (2*B)%c=(2*D)%c := by
    rw [show 2*D=2*B+c*(z-6) by omega, Nat.add_mul_mod_self_left]
  have get (e t : ℕ) (he : e ∈ E) (ht : t ∈ miss r) (hf : (2*t)%c = (2*e)%c) :
      (entry c r T W e t (2*t-e-2*c) = true ∧
      entry c r T W t e (2*e-t-2*c) = true) ∧
      entry c r T W (2*t-e-2*c) t e = true := by
    have hx := List.all_eq_true.mp (List.all_eq_true.mp table e he) t ht
    simpa only [anchor,hf,if_true,Bool.and_eq_true] using hx
  have valid : entry c r T W A B D = true := by
    rcases exc with h|h|h
    · have hx := (get A B h hB hq).1.1
      rwa [show 2*B-A-2*c=D by omega] at hx
    · have hx := (get B A h hA hq.symm).1.2
      rwa [show 2*B-A-2*c=D by omega] at hx
    · have hx := (get D B h hB hp).2
      rwa [show 2*B-D-2*c=A by omega] at hx
  have hdiv : (2*B-2*A)/c+2=z := by
    rw [show 2*B-2*A=c*(z-2) by omega, Nat.mul_div_cancel_left _ (by omega : 0<c)]
    omega
  unfold entry at valid
  dsimp only at valid
  rw [hdiv, if_pos ⟨hz,eq,ed,ha,hb,hd,tA,tB,tD⟩] at valid
  obtain ⟨⟨w,x,y,u⟩,_,hv⟩ := List.any_eq_true.mp valid
  exact ⟨w,x,y,u,beq_iff_eq.mp hv⟩



set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
def tree1 : Tree := (.node 44070 (.node 5955 (.node 1300 (.node 500 (.node 385 (.node 325 (.node 10 .nil .nil) (.node 355 .nil .nil)) (.node 420 (.node 415 .nil .nil) .nil)) (.node 670 (.node 585 (.node 535 .nil .nil) .nil) (.node 1125 (.node 785 .nil .nil) .nil))) (.node 3510 (.node 2805 (.node 2535 (.node 1460 .nil .nil) .nil) (.node 3125 (.node 2875 .nil .nil) .nil)) (.node 5555 (.node 5200 (.node 4725 .nil .nil) .nil) (.node 5855 (.node 5780 .nil .nil) .nil)))) (.node 26585 (.node 13130 (.node 9425 (.node 6710 (.node 6180 .nil .nil) .nil) (.node 10990 (.node 9980 .nil .nil) .nil)) (.node 18900 (.node 15995 (.node 14040 .nil .nil) .nil) (.node 23700 (.node 19845 .nil .nil) .nil))) (.node 35990 (.node 29270 (.node 28665 (.node 27040 .nil .nil) .nil) (.node 34510 (.node 30555 .nil .nil) .nil)) (.node 39345 (.node 38290 (.node 37595 .nil .nil) .nil) (.node 42900 (.node 42640 .nil .nil) .nil))))) (.node 149765 (.node 104020 (.node 68595 (.node 65670 (.node 44705 (.node 44315 .nil .nil) (.node 49990 .nil .nil)) (.node 67665 (.node 66580 .nil .nil) .nil)) (.node 79580 (.node 71635 (.node 69290 .nil .nil) .nil) (.node 94420 (.node 87560 .nil .nil) .nil))) (.node 129045 (.node 124155 (.node 119410 (.node 112320 .nil .nil) .nil) (.node 127340 (.node 125795 .nil .nil) .nil)) (.node 143290 (.node 140075 (.node 137190 .nil .nil) .nil) (.node 147745 (.node 146270 .nil .nil) .nil)))) (.node 346015 (.node 212180 (.node 189170 (.node 166730 (.node 158555 .nil .nil) .nil) (.node 203515 (.node 199930 .nil .nil) .nil)) (.node 320470 (.node 305260 (.node 293360 .nil .nil) .nil) (.node 331440 (.node 322465 .nil .nil) .nil))) (.node 920925 (.node 561295 (.node 536515 (.node 527700 .nil .nil) .nil) (.node 762325 (.node 623110 .nil .nil) .nil)) (.node 2711735 (.node 1627750 (.node 1542385 .nil .nil) .nil) (.node 4501530 (.node 3075070 .nil .nil) .nil))))))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
def exc1 : List ℕ := []

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
theorem marked1 : marked 1 0 exc1 tree1 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
def wit1_11 : List Witness := []

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
theorem rows1_11 : rows 11 1 exc1 tree1 wit1_11 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
def wit1_12 : List Witness := []

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
theorem rows1_12 : rows 12 1 exc1 tree1 wit1_12 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
def wit1_13 : List Witness := []

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
theorem rows1_13 : rows 13 1 exc1 tree1 wit1_13 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
def tree2 : Tree := (.node 14454 (.node 3079 (.node 454 (.node 399 (.node 34 .nil .nil) .nil) (.node 2414 (.node 504 .nil .nil) .nil)) (.node 10319 (.node 7094 (.node 6579 .nil .nil) .nil) (.node 14049 .nil .nil))) (.node 52219 (.node 20184 (.node 16969 (.node 15214 .nil .nil) .nil) (.node 46434 (.node 31594 .nil .nil) .nil)) (.node 120449 (.node 86604 (.node 64029 .nil .nil) .nil) (.node 128904 .nil .nil))))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
def exc2 : List ℕ := []

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
theorem marked2 : marked 2 4 exc2 tree2 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
def wit2_11 : List Witness := []

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
theorem rows2_11 : rows 11 2 exc2 tree2 wit2_11 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
def wit2_12 : List Witness := []

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
theorem rows2_12 : rows 12 2 exc2 tree2 wit2_12 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
def wit2_13 : List Witness := []

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
theorem rows2_13 : rows 13 2 exc2 tree2 wit2_13 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
def tree3 : Tree := (.node 6863 (.node 1208 (.node 493 (.node 38 (.node 23 .nil .nil) .nil) (.node 1178 .nil .nil)) (.node 4748 (.node 3198 .nil .nil) (.node 5113 .nil .nil))) (.node 56888 (.node 22693 (.node 18993 (.node 11708 .nil .nil) .nil) (.node 43633 .nil .nil)) (.node 96228 (.node 61113 .nil .nil) (.node 170783 .nil .nil))))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
def exc3 : List ℕ := []

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
theorem marked3 : marked 3 3 exc3 tree3 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
def wit3_11 : List Witness := []

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
theorem rows3_11 : rows 11 3 exc3 tree3 wit3_11 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
def wit3_12 : List Witness := []

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
theorem rows3_12 : rows 12 3 exc3 tree3 wit3_12 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
def wit3_13 : List Witness := []

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
theorem rows3_13 : rows 13 3 exc3 tree3 wit3_13 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
def tree4 : Tree := (.node 36577 (.node 7492 (.node 1412 (.node 467 (.node 277 (.node 37 (.node 27 .nil .nil) (.node 77 .nil .nil)) (.node 377 (.node 327 .nil .nil) .nil)) (.node 786 (.node 777 (.node 487 .nil .nil) (.node 782 .nil .nil)) (.node 1197 (.node 987 .nil .nil) .nil))) (.node 2947 (.node 2027 (.node 1907 (.node 1897 .nil .nil) (.node 1962 .nil .nil)) (.node 2827 (.node 2742 .nil .nil) .nil)) (.node 5572 (.node 5082 (.node 4307 .nil .nil) (.node 5347 .nil .nil)) (.node 7132 (.node 6647 .nil .nil) .nil)))) (.node 16742 (.node 11457 (.node 10222 (.node 8597 (.node 8027 .nil .nil) (.node 9897 .nil .nil)) (.node 11347 (.node 11137 .nil .nil) .nil)) (.node 15547 (.node 12117 (.node 11847 .nil .nil) (.node 13827 .nil .nil)) (.node 16527 (.node 16007 .nil .nil) .nil))) (.node 27767 (.node 24862 (.node 21287 (.node 19837 .nil .nil) (.node 23497 .nil .nil)) (.node 26767 (.node 25067 .nil .nil) .nil)) (.node 29717 (.node 29527 (.node 29477 .nil .nil) .nil) (.node 33032 (.node 31327 .nil .nil) .nil))))) (.node 198267 (.node 66212 (.node 52367 (.node 45642 (.node 39927 (.node 36892 .nil .nil) (.node 42527 .nil .nil)) (.node 51687 (.node 49217 .nil .nil) .nil)) (.node 59162 (.node 56237 (.node 53377 .nil .nil) (.node 57037 .nil .nil)) (.node 61142 (.node 59702 .nil .nil) .nil))) (.node 127997 (.node 116837 (.node 86337 (.node 67402 .nil .nil) (.node 102842 .nil .nil)) (.node 126912 (.node 126727 .nil .nil) .nil)) (.node 177337 (.node 157442 (.node 139587 .nil .nil) (.node 163032 .nil .nil)) (.node 196962 (.node 177807 .nil .nil) .nil)))) (.node 755397 (.node 315737 (.node 235137 (.node 211742 (.node 201252 .nil .nil) (.node 229742 .nil .nil)) (.node 254447 (.node 237197 .nil .nil) .nil)) (.node 501557 (.node 444887 (.node 342237 .nil .nil) (.node 483807 .nil .nil)) (.node 540227 (.node 528467 .nil .nil) .nil))) (.node 1113727 (.node 884877 (.node 810957 (.node 775917 .nil .nil) (.node 852637 .nil .nil)) (.node 958827 (.node 908457 .nil .nil) .nil)) (.node 1578737 (.node 1310547 (.node 1114507 .nil .nil) .nil) (.node 2848057 (.node 2597937 .nil .nil) .nil))))))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
def exc4 : List ℕ := [786]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
theorem marked4 : marked 4 2 exc4 tree4 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
def wit4_11 : List Witness := []

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
theorem rows4_11 : rows 11 4 exc4 tree4 wit4_11 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
def wit4_12 : List Witness := []

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
theorem rows4_12 : rows 12 4 exc4 tree4 wit4_12 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
def wit4_13 : List Witness := []

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
theorem rows4_13 : rows 13 4 exc4 tree4 wit4_13 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
def tree6 : Tree := (.node 150645 (.node 30470 (.node 6420 (.node 2820 (.node 620 (.node 375 (.node 205 (.node 170 (.node 130 (.node 95 .nil .nil) .nil) (.node 180 .nil .nil)) (.node 305 (.node 270 (.node 245 .nil .nil) .nil) (.node 365 .nil .nil))) (.node 505 (.node 470 (.node 445 (.node 405 .nil .nil) .nil) (.node 480 .nil .nil)) (.node 547 (.node 520 .nil .nil) (.node 605 .nil .nil)))) (.node 1105 (.node 895 (.node 825 (.node 795 (.node 779 .nil .nil) .nil) (.node 830 .nil .nil)) (.node 1000 (.node 969 (.node 935 .nil .nil) .nil) (.node 1095 .nil .nil))) (.node 1945 (.node 1845 (.node 1545 (.node 1350 .nil .nil) .nil) (.node 1910 .nil .nil)) (.node 2245 (.node 2050 .nil .nil) (.node 2400 .nil .nil))))) (.node 4275 (.node 3735 (.node 3210 (.node 3000 (.node 2845 (.node 2825 .nil .nil) .nil) (.node 3170 .nil .nil)) (.node 3625 (.node 3395 (.node 3225 .nil .nil) .nil) (.node 3695 .nil .nil))) (.node 4020 (.node 3905 (.node 3795 (.node 3764 .nil .nil) .nil) (.node 3945 .nil .nil)) (.node 4250 (.node 4120 .nil .nil) (.node 4260 .nil .nil)))) (.node 5625 (.node 5024 (.node 4645 (.node 4545 (.node 4445 .nil .nil) .nil) (.node 5000 .nil .nil)) (.node 5485 (.node 5170 (.node 5030 .nil .nil) .nil) (.node 5615 .nil .nil))) (.node 5970 (.node 5900 (.node 5870 (.node 5795 .nil .nil) .nil) (.node 5965 .nil .nil)) (.node 6250 (.node 6045 .nil .nil) (.node 6395 .nil .nil)))))) (.node 14545 (.node 8510 (.node 7495 (.node 6875 (.node 6655 (.node 6470 (.node 6450 .nil .nil) .nil) (.node 6845 .nil .nil)) (.node 7375 (.node 7190 (.node 7045 .nil .nil) .nil) (.node 7475 .nil .nil))) (.node 8280 (.node 7760 (.node 7720 (.node 7650 .nil .nil) .nil) (.node 8000 .nil .nil)) (.node 8425 (.node 8420 .nil .nil) (.node 8455 .nil .nil)))) (.node 12310 (.node 9995 (.node 9400 (.node 9125 (.node 8580 .nil .nil) .nil) (.node 9925 .nil .nil)) (.node 11610 (.node 11215 (.node 10170 .nil .nil) .nil) (.node 11675 .nil .nil))) (.node 13700 (.node 12975 (.node 12920 (.node 12375 .nil .nil) .nil) (.node 13420 .nil .nil)) (.node 13940 (.node 13795 .nil .nil) (.node 14190 .nil .nil))))) (.node 22075 (.node 17570 (.node 16470 (.node 15705 (.node 15520 (.node 14780 .nil .nil) .nil) (.node 15770 .nil .nil)) (.node 17375 (.node 16990 (.node 16860 .nil .nil) .nil) (.node 17525 .nil .nil))) (.node 21314 (.node 19605 (.node 19265 (.node 18875 .nil .nil) .nil) (.node 19790 .nil .nil)) (.node 22065 (.node 21735 .nil .nil) (.node 22070 .nil .nil)))) (.node 26790 (.node 24610 (.node 23455 (.node 23050 (.node 22140 .nil .nil) .nil) (.node 24590 .nil .nil)) (.node 26090 (.node 25785 (.node 25085 .nil .nil) .nil) (.node 26375 .nil .nil))) (.node 28575 (.node 28113 (.node 27195 (.node 26970 .nil .nil) .nil) (.node 28400 .nil .nil)) (.node 30024 (.node 28865 .nil .nil) (.node 30080 .nil .nil))))))) (.node 78250 (.node 48710 (.node 37920 (.node 32800 (.node 31825 (.node 31515 (.node 30645 (.node 30510 .nil .nil) .nil) (.node 31735 .nil .nil)) (.node 32215 (.node 32135 (.node 32005 .nil .nil) .nil) (.node 32260 .nil .nil))) (.node 34750 (.node 33775 (.node 33735 (.node 33110 .nil .nil) .nil) (.node 34360 .nil .nil)) (.node 37025 (.node 36510 .nil .nil) (.node 37625 .nil .nil)))) (.node 43940 (.node 40090 (.node 39155 (.node 38695 (.node 38180 .nil .nil) .nil) (.node 39785 .nil .nil)) (.node 40510 (.node 40340 (.node 40275 .nil .nil) .nil) (.node 40765 .nil .nil))) (.node 46135 (.node 45330 (.node 45085 (.node 44910 .nil .nil) .nil) (.node 45680 .nil .nil)) (.node 47760 (.node 47440 .nil .nil) (.node 48125 .nil .nil))))) (.node 61255 (.node 52330 (.node 49830 (.node 49195 (.node 49190 (.node 49180 .nil .nil) .nil) (.node 49375 .nil .nil)) (.node 51260 (.node 50740 (.node 50135 .nil .nil) .nil) (.node 52155 .nil .nil))) (.node 58070 (.node 55235 (.node 54605 (.node 53990 .nil .nil) .nil) (.node 57055 .nil .nil)) (.node 58304 (.node 58160 .nil .nil) (.node 61010 .nil .nil)))) (.node 71475 (.node 66665 (.node 63540 (.node 62810 (.node 61985 .nil .nil) .nil) (.node 66455 .nil .nil)) (.node 69850 (.node 68885 (.node 67575 .nil .nil) .nil) (.node 70250 .nil .nil))) (.node 74920 (.node 74430 (.node 74140 (.node 73680 .nil .nil) .nil) (.node 74835 .nil .nil)) (.node 75615 (.node 75255 .nil .nil) (.node 77880 .nil .nil)))))) (.node 111480 (.node 96240 (.node 83500 (.node 80385 (.node 79805 (.node 79405 (.node 78950 .nil .nil) .nil) (.node 79990 .nil .nil)) (.node 82655 (.node 81740 (.node 81680 .nil .nil) .nil) (.node 83060 .nil .nil))) (.node 88115 (.node 86490 (.node 85535 (.node 85240 .nil .nil) .nil) (.node 87625 .nil .nil)) (.node 90455 (.node 89675 .nil .nil) (.node 93815 .nil .nil)))) (.node 103790 (.node 98890 (.node 97215 (.node 97135 (.node 96615 .nil .nil) .nil) (.node 98720 .nil .nil)) (.node 102610 (.node 101260 (.node 99165 .nil .nil) .nil) (.node 103040 .nil .nil))) (.node 109045 (.node 107860 (.node 105545 (.node 104300 .nil .nil) .nil) (.node 108865 .nil .nil)) (.node 110800 (.node 109670 .nil .nil) (.node 111175 .nil .nil))))) (.node 129065 (.node 121094 (.node 113205 (.node 112740 (.node 112410 (.node 111840 .nil .nil) .nil) (.node 113125 .nil .nil)) (.node 115935 (.node 115155 (.node 114115 .nil .nil) .nil) (.node 119650 .nil .nil))) (.node 123585 (.node 123030 (.node 123005 (.node 121510 .nil .nil) .nil) (.node 123390 .nil .nil)) (.node 128025 (.node 126315 .nil .nil) (.node 128640 .nil .nil)))) (.node 137395 (.node 133550 (.node 130365 (.node 129690 (.node 129505 .nil .nil) .nil) (.node 131270 .nil .nil)) (.node 135825 (.node 135615 (.node 133760 .nil .nil) .nil) (.node 137190 .nil .nil))) (.node 146145 (.node 141335 (.node 139525 (.node 138100 .nil .nil) .nil) (.node 145965 .nil .nil)) (.node 149630 (.node 146290 .nil .nil) (.node 149785 .nil .nil)))))))) (.node 672725 (.node 302930 (.node 219010 (.node 180740 (.node 156510 (.node 153565 (.node 152465 (.node 152315 (.node 151915 .nil .nil) .nil) (.node 152625 .nil .nil)) (.node 155765 (.node 154545 (.node 154090 .nil .nil) .nil) (.node 156235 .nil .nil))) (.node 170000 (.node 169085 (.node 168390 (.node 157625 .nil .nil) .nil) (.node 169815 .nil .nil)) (.node 178400 (.node 176240 .nil .nil) (.node 178920 .nil .nil)))) (.node 201900 (.node 197055 (.node 192940 (.node 189515 (.node 188670 .nil .nil) .nil) (.node 193565 .nil .nil)) (.node 198665 (.node 197335 (.node 197250 .nil .nil) .nil) (.node 201090 .nil .nil))) (.node 212560 (.node 208500 (.node 205035 (.node 202025 .nil .nil) .nil) (.node 210625 .nil .nil)) (.node 214045 (.node 212720 .nil .nil) (.node 214915 .nil .nil))))) (.node 254994 (.node 236900 (.node 231375 (.node 228135 (.node 227785 (.node 227780 .nil .nil) .nil) (.node 229025 .nil .nil)) (.node 234295 (.node 232920 (.node 232740 .nil .nil) .nil) (.node 236815 .nil .nil))) (.node 244805 (.node 243835 (.node 243270 (.node 242345 .nil .nil) .nil) (.node 244050 .nil .nil)) (.node 245635 (.node 245005 .nil .nil) (.node 248910 .nil .nil)))) (.node 283700 (.node 272845 (.node 260300 (.node 258675 (.node 255295 .nil .nil) .nil) (.node 265825 .nil .nil)) (.node 277600 (.node 274175 (.node 274000 .nil .nil) .nil) (.node 282385 .nil .nil))) (.node 290505 (.node 288740 (.node 285975 (.node 284545 .nil .nil) .nil) (.node 289860 .nil .nil)) (.node 298065 (.node 290525 .nil .nil) (.node 301510 .nil .nil)))))) (.node 479350 (.node 359645 (.node 330755 (.node 312205 (.node 309525 (.node 308775 (.node 308400 .nil .nil) .nil) (.node 310750 .nil .nil)) (.node 314640 (.node 313600 (.node 312380 .nil .nil) .nil) (.node 317315 .nil .nil))) (.node 348360 (.node 341885 (.node 341205 (.node 333670 .nil .nil) .nil) (.node 346490 .nil .nil)) (.node 354425 (.node 352995 .nil .nil) (.node 354615 .nil .nil)))) (.node 426690 (.node 379250 (.node 365580 (.node 360865 (.node 360380 .nil .nil) .nil) (.node 373400 .nil .nil)) (.node 397760 (.node 387490 (.node 385470 .nil .nil) .nil) (.node 411615 .nil .nil))) (.node 456260 (.node 447805 (.node 434005 (.node 430210 .nil .nil) .nil) (.node 448215 .nil .nil)) (.node 472250 (.node 466530 .nil .nil) (.node 474095 .nil .nil))))) (.node 582940 (.node 522170 (.node 495795 (.node 484205 (.node 483745 (.node 480810 .nil .nil) .nil) (.node 489210 .nil .nil)) (.node 507170 (.node 503270 (.node 497550 .nil .nil) .nil) (.node 516710 .nil .nil))) (.node 564940 (.node 540320 (.node 532050 (.node 522740 .nil .nil) .nil) (.node 554020 .nil .nil)) (.node 572625 (.node 568595 .nil .nil) (.node 577170 .nil .nil)))) (.node 649270 (.node 613390 (.node 601405 (.node 590120 (.node 586135 .nil .nil) .nil) (.node 610245 .nil .nil)) (.node 624740 (.node 618175 (.node 616045 .nil .nil) .nil) (.node 644690 .nil .nil))) (.node 659985 (.node 656760 (.node 654830 (.node 653875 .nil .nil) .nil) (.node 659335 .nil .nil)) (.node 666730 (.node 665510 .nil .nil) (.node 672705 .nil .nil))))))) (.node 1688595 (.node 989990 (.node 803465 (.node 754025 (.node 716470 (.node 698955 (.node 682680 (.node 677025 .nil .nil) .nil) (.node 714650 .nil .nil)) (.node 738170 (.node 733030 (.node 728635 .nil .nil) .nil) (.node 750420 .nil .nil))) (.node 775620 (.node 774430 (.node 761240 (.node 760835 .nil .nil) .nil) (.node 775080 .nil .nil)) (.node 789255 (.node 786645 .nil .nil) (.node 789835 .nil .nil)))) (.node 915260 (.node 846255 (.node 827100 (.node 819740 (.node 819545 .nil .nil) .nil) (.node 834055 .nil .nil)) (.node 904825 (.node 886745 (.node 886730 .nil .nil) .nil) (.node 908095 .nil .nil))) (.node 958735 (.node 949670 (.node 941765 (.node 940055 .nil .nil) .nil) (.node 953525 .nil .nil)) (.node 968470 (.node 961370 .nil .nil) (.node 970360 .nil .nil))))) (.node 1270775 (.node 1172625 (.node 1076970 (.node 1046655 (.node 1042495 (.node 993005 .nil .nil) .nil) (.node 1048345 .nil .nil)) (.node 1114205 (.node 1092365 (.node 1082625 .nil .nil) .nil) (.node 1127755 .nil .nil))) (.node 1264595 (.node 1237230 (.node 1223710 (.node 1202510 .nil .nil) .nil) (.node 1245795 .nil .nil)) (.node 1267890 (.node 1264855 .nil .nil) (.node 1270400 .nil .nil)))) (.node 1453940 (.node 1349830 (.node 1327275 (.node 1298330 (.node 1282930 .nil .nil) .nil) (.node 1337935 .nil .nil)) (.node 1404585 (.node 1400645 (.node 1385385 .nil .nil) .nil) (.node 1445380 .nil .nil))) (.node 1563405 (.node 1523520 (.node 1478385 (.node 1475395 .nil .nil) .nil) (.node 1535255 .nil .nil)) (.node 1624630 (.node 1621400 .nil .nil) (.node 1674485 .nil .nil)))))) (.node 2464370 (.node 2071830 (.node 1926685 (.node 1814755 (.node 1772525 (.node 1728325 (.node 1705880 .nil .nil) .nil) (.node 1790965 .nil .nil)) (.node 1894515 (.node 1887800 (.node 1860710 .nil .nil) .nil) (.node 1899255 .nil .nil))) (.node 2016390 (.node 2006570 (.node 1973495 (.node 1959400 .nil .nil) .nil) (.node 2011335 .nil .nil)) (.node 2038420 (.node 2017555 .nil .nil) (.node 2044615 .nil .nil)))) (.node 2262950 (.node 2112395 (.node 2103170 (.node 2088535 (.node 2084830 .nil .nil) .nil) (.node 2112150 .nil .nil)) (.node 2260400 (.node 2242780 (.node 2156025 .nil .nil) .nil) (.node 2262665 .nil .nil))) (.node 2379735 (.node 2338005 (.node 2312805 (.node 2312610 .nil .nil) .nil) (.node 2354580 .nil .nil)) (.node 2398030 (.node 2395205 .nil .nil) (.node 2440215 .nil .nil))))) (.node 3539205 (.node 2853135 (.node 2635380 (.node 2539640 (.node 2522995 (.node 2507720 .nil .nil) .nil) (.node 2551875 .nil .nil)) (.node 2672115 (.node 2661835 (.node 2647490 .nil .nil) .nil) (.node 2768505 .nil .nil))) (.node 3212340 (.node 3060175 (.node 3041630 (.node 2868605 .nil .nil) .nil) (.node 3112940 .nil .nil)) (.node 3376055 (.node 3336210 .nil .nil) (.node 3439580 .nil .nil)))) (.node 4031845 (.node 3868365 (.node 3850055 (.node 3838615 (.node 3774805 .nil .nil) .nil) (.node 3866875 .nil .nil)) (.node 4000140 (.node 3935385 .nil .nil) (.node 4028750 .nil .nil))) (.node 4987435 (.node 4550410 (.node 4313360 (.node 4064015 .nil .nil) .nil) (.node 4962035 .nil .nil)) (.node 5106970 (.node 5017910 .nil .nil) (.node 5219330 .nil .nil)))))))))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
def exc6 : List ℕ := [547, 779, 969, 3764, 5024, 21314, 28113, 30024, 58304, 121094, 254994]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
theorem marked6 : marked 6 0 exc6 tree6 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
def wit6_11 : List Witness := []

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
theorem rows6_11 : rows 11 6 exc6 tree6 wit6_11 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
def wit6_12 : List Witness := []

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
theorem rows6_12 : rows 12 6 exc6 tree6 wit6_12 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
def wit6_13 : List Witness := [(0, 149, 4, 375), (0, 432, 71, 1582), (3, 249, 202, 1604), (0, 259, 64, 2415), (0, 285, 248, 7375), (4, 577, 232, 16475)]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
theorem rows6_13 : rows 13 6 exc6 tree6 wit6_13 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
def tree9 : Tree := (.node 64142 (.node 12517 (.node 5102 (.node 602 (.node 182 (.node 97 (.node 62 .nil .nil) (.node 122 .nil .nil)) (.node 322 (.node 197 .nil .nil) .nil)) (.node 3242 (.node 2877 (.node 1077 .nil .nil) .nil) (.node 4292 (.node 4262 .nil .nil) .nil))) (.node 8942 (.node 8617 (.node 7902 (.node 6042 .nil .nil) .nil) (.node 8837 (.node 8807 .nil .nil) .nil)) (.node 9397 (.node 9282 (.node 9017 .nil .nil) .nil) (.node 10602 (.node 10067 .nil .nil) .nil)))) (.node 29977 (.node 19942 (.node 16107 (.node 15457 (.node 13002 .nil .nil) .nil) (.node 18187 (.node 16162 .nil .nil) .nil)) (.node 24242 (.node 23462 (.node 23072 .nil .nil) .nil) (.node 28967 (.node 27462 .nil .nil) .nil))) (.node 41462 (.node 38662 (.node 34742 (.node 34272 .nil .nil) .nil) (.node 41377 (.node 41117 .nil .nil) .nil)) (.node 48037 (.node 47747 (.node 44162 .nil .nil) .nil) (.node 54977 (.node 52682 .nil .nil) .nil))))) (.node 296567 (.node 127372 (.node 82937 (.node 75517 (.node 65962 (.node 65897 .nil .nil) (.node 73877 .nil .nil)) (.node 82582 (.node 79092 .nil .nil) .nil)) (.node 107107 (.node 85982 (.node 82977 .nil .nil) .nil) (.node 125807 (.node 107677 .nil .nil) .nil))) (.node 167882 (.node 147082 (.node 135057 (.node 127907 .nil .nil) .nil) (.node 163247 (.node 155777 .nil .nil) .nil)) (.node 190617 (.node 178087 (.node 173937 .nil .nil) .nil) (.node 287897 (.node 232232 .nil .nil) .nil)))) (.node 583607 (.node 360087 (.node 339272 (.node 337777 (.node 297492 .nil .nil) .nil) (.node 354777 (.node 349667 .nil .nil) .nil)) (.node 426432 (.node 419677 (.node 381667 .nil .nil) .nil) (.node 476567 (.node 460367 .nil .nil) .nil))) (.node 1038542 (.node 827877 (.node 735507 (.node 682272 .nil .nil) .nil) (.node 965667 (.node 898787 .nil .nil) .nil)) (.node 1701232 (.node 1188642 (.node 1066747 .nil .nil) .nil) (.node 2711572 (.node 2429882 .nil .nil) .nil))))))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
def exc9 : List ℕ := []

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
theorem marked9 : marked 9 2 exc9 tree9 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
def wit9_11 : List Witness := []

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
theorem rows9_11 : rows 11 9 exc9 tree9 wit9_11 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
def wit9_12 : List Witness := []

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
theorem rows9_12 : rows 12 9 exc9 tree9 wit9_12 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
def wit9_13 : List Witness := []

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
theorem rows9_13 : rows 13 9 exc9 tree9 wit9_13 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
def tree10 : Tree := (.node 192826 (.node 30411 (.node 7841 (.node 2181 (.node 856 (.node 405 (.node 166 (.node 101 (.node 21 (.node 16 (.node 11 .nil .nil) .nil) (.node 88 (.node 36 .nil .nil) .nil)) (.node 136 (.node 127 (.node 106 .nil .nil) .nil) (.node 161 .nil .nil))) (.node 241 (.node 231 (.node 221 (.node 171 .nil .nil) .nil) (.node 236 .nil .nil)) (.node 346 (.node 341 (.node 296 .nil .nil) .nil) (.node 361 .nil .nil)))) (.node 671 (.node 566 (.node 521 (.node 491 (.node 416 .nil .nil) .nil) (.node 550 .nil .nil)) (.node 641 (.node 621 (.node 591 .nil .nil) .nil) (.node 661 .nil .nil))) (.node 751 (.node 716 (.node 696 (.node 691 .nil .nil) .nil) (.node 731 .nil .nil)) (.node 816 (.node 796 (.node 766 .nil .nil) .nil) (.node 836 .nil .nil))))) (.node 1486 (.node 1141 (.node 1011 (.node 946 (.node 886 (.node 871 .nil .nil) .nil) (.node 956 .nil .nil)) (.node 1081 (.node 1046 (.node 1021 .nil .nil) .nil) (.node 1106 .nil .nil))) (.node 1328 (.node 1261 (.node 1221 (.node 1186 .nil .nil) .nil) (.node 1271 .nil .nil)) (.node 1371 (.node 1361 (.node 1330 .nil .nil) .nil) (.node 1396 .nil .nil)))) (.node 1871 (.node 1746 (.node 1596 (.node 1571 (.node 1516 .nil .nil) .nil) (.node 1641 .nil .nil)) (.node 1831 (.node 1826 (.node 1796 .nil .nil) .nil) (.node 1856 .nil .nil))) (.node 1991 (.node 1946 (.node 1921 (.node 1886 .nil .nil) .nil) (.node 1976 .nil .nil)) (.node 2121 (.node 2096 (.node 2016 .nil .nil) .nil) (.node 2171 .nil .nil)))))) (.node 4266 (.node 2796 (.node 2546 (.node 2346 (.node 2266 (.node 2221 (.node 2196 .nil .nil) .nil) (.node 2281 .nil .nil)) (.node 2481 (.node 2446 (.node 2406 .nil .nil) .nil) (.node 2521 .nil .nil))) (.node 2596 (.node 2566 (.node 2556 (.node 2551 .nil .nil) .nil) (.node 2571 .nil .nil)) (.node 2701 (.node 2696 (.node 2621 .nil .nil) .nil) (.node 2766 .nil .nil)))) (.node 3096 (.node 2971 (.node 2916 (.node 2896 (.node 2846 .nil .nil) .nil) (.node 2966 .nil .nil)) (.node 3016 (.node 3011 (.node 2996 .nil .nil) .nil) (.node 3026 .nil .nil))) (.node 3356 (.node 3146 (.node 3136 (.node 3121 .nil .nil) .nil) (.node 3160 .nil .nil)) (.node 4006 (.node 3646 (.node 3466 .nil .nil) .nil) (.node 4136 .nil .nil))))) (.node 5886 (.node 5141 (.node 4616 (.node 4581 (.node 4521 (.node 4331 .nil .nil) .nil) (.node 4591 .nil .nil)) (.node 4981 (.node 4871 (.node 4801 .nil .nil) .nil) (.node 5071 .nil .nil))) (.node 5555 (.node 5431 (.node 5306 (.node 5301 .nil .nil) .nil) (.node 5491 .nil .nil)) (.node 5711 (.node 5631 (.node 5606 .nil .nil) .nil) (.node 5821 .nil .nil)))) (.node 7191 (.node 6446 (.node 6261 (.node 5971 (.node 5891 .nil .nil) .nil) (.node 6341 .nil .nil)) (.node 6761 (.node 6731 (.node 6541 .nil .nil) .nil) (.node 7156 .nil .nil))) (.node 7391 (.node 7321 (.node 7251 (.node 7231 .nil .nil) .nil) (.node 7386 .nil .nil)) (.node 7696 (.node 7641 (.node 7581 .nil .nil) .nil) (.node 7706 .nil .nil))))))) (.node 15861 (.node 11470 (.node 9830 (.node 9011 (.node 8616 (.node 8350 (.node 8301 (.node 8096 .nil .nil) .nil) (.node 8571 (.node 8361 .nil .nil) .nil)) (.node 8816 (.node 8731 (.node 8636 .nil .nil) .nil) (.node 8981 .nil .nil))) (.node 9631 (.node 9326 (.node 9116 (.node 9076 .nil .nil) .nil) (.node 9391 .nil .nil)) (.node 9761 (.node 9741 (.node 9656 .nil .nil) .nil) (.node 9766 .nil .nil)))) (.node 10636 (.node 10176 (.node 10106 (.node 10031 (.node 9981 .nil .nil) .nil) (.node 10116 .nil .nil)) (.node 10366 (.node 10321 (.node 10181 .nil .nil) .nil) (.node 10501 .nil .nil))) (.node 11021 (.node 10966 (.node 10916 (.node 10891 .nil .nil) .nil) (.node 10986 .nil .nil)) (.node 11156 (.node 11141 (.node 11136 .nil .nil) .nil) (.node 11281 .nil .nil))))) (.node 13691 (.node 12886 (.node 12066 (.node 11856 (.node 11836 (.node 11631 .nil .nil) .nil) (.node 11981 .nil .nil)) (.node 12601 (.node 12386 (.node 12106 .nil .nil) .nil) (.node 12641 .nil .nil))) (.node 13366 (.node 13121 (.node 13041 (.node 12906 .nil .nil) .nil) (.node 13351 .nil .nil)) (.node 13511 (.node 13446 (.node 13411 .nil .nil) .nil) (.node 13516 .nil .nil)))) (.node 15266 (.node 14141 (.node 13901 (.node 13851 (.node 13766 .nil .nil) .nil) (.node 13946 .nil .nil)) (.node 14941 (.node 14816 (.node 14636 .nil .nil) .nil) (.node 15241 .nil .nil))) (.node 15636 (.node 15396 (.node 15381 (.node 15316 .nil .nil) .nil) (.node 15536 .nil .nil)) (.node 15826 (.node 15701 (.node 15641 .nil .nil) .nil) (.node 15851 .nil .nil)))))) (.node 21356 (.node 19071 (.node 17501 (.node 17006 (.node 16152 (.node 16141 (.node 15866 .nil .nil) .nil) (.node 16941 .nil .nil)) (.node 17261 (.node 17251 (.node 17071 .nil .nil) .nil) (.node 17346 .nil .nil))) (.node 17961 (.node 17916 (.node 17656 (.node 17611 .nil .nil) .nil) (.node 17926 .nil .nil)) (.node 18951 (.node 18761 (.node 18076 .nil .nil) .nil) (.node 19036 .nil .nil)))) (.node 20251 (.node 19631 (.node 19541 (.node 19216 (.node 19081 .nil .nil) .nil) (.node 19561 .nil .nil)) (.node 19886 (.node 19856 (.node 19731 .nil .nil) .nil) (.node 19946 .nil .nil))) (.node 20936 (.node 20696 (.node 20511 (.node 20376 .nil .nil) .nil) (.node 20821 .nil .nil)) (.node 21166 (.node 21101 (.node 21091 .nil .nil) .nil) (.node 21251 .nil .nil))))) (.node 26231 (.node 22676 (.node 21886 (.node 21636 (.node 21571 (.node 21491 .nil .nil) .nil) (.node 21746 .nil .nil)) (.node 22466 (.node 22341 (.node 22011 .nil .nil) .nil) (.node 22531 .nil .nil))) (.node 23516 (.node 23001 (.node 22991 (.node 22886 .nil .nil) .nil) (.node 23351 .nil .nil)) (.node 24481 (.node 23761 (.node 23606 .nil .nil) .nil) (.node 25281 .nil .nil)))) (.node 27946 (.node 27471 (.node 26881 (.node 26756 (.node 26501 .nil .nil) .nil) (.node 27141 .nil .nil)) (.node 27866 (.node 27726 (.node 27496 .nil .nil) .nil) (.node 27931 .nil .nil))) (.node 28636 (.node 28506 (.node 28381 (.node 28376 .nil .nil) .nil) (.node 28511 .nil .nil)) (.node 29571 (.node 28836 (.node 28776 .nil .nil) .nil) (.node 30041 .nil .nil)))))))) (.node 81886 (.node 56001 (.node 43326 (.node 36886 (.node 33191 (.node 32276 (.node 31756 (.node 30846 (.node 30636 .nil .nil) .nil) (.node 31961 (.node 31761 .nil .nil) .nil)) (.node 33071 (.node 32791 (.node 32731 .nil .nil) .nil) (.node 33121 .nil .nil))) (.node 35136 (.node 34821 (.node 34586 (.node 34181 .nil .nil) .nil) (.node 34896 .nil .nil)) (.node 36376 (.node 36196 (.node 36131 .nil .nil) .nil) (.node 36441 .nil .nil)))) (.node 40121 (.node 39136 (.node 38126 (.node 38066 (.node 37151 .nil .nil) .nil) (.node 39106 .nil .nil)) (.node 39881 (.node 39591 (.node 39421 .nil .nil) .nil) (.node 40011 .nil .nil))) (.node 41376 (.node 40561 (.node 40261 (.node 40126 .nil .nil) .nil) (.node 41236 .nil .nil)) (.node 42061 (.node 41871 (.node 41496 .nil .nil) .nil) (.node 42746 .nil .nil))))) (.node 50276 (.node 47596 (.node 46271 (.node 44621 (.node 44236 (.node 43591 .nil .nil) .nil) (.node 45321 .nil .nil)) (.node 46871 (.node 46726 (.node 46661 .nil .nil) .nil) (.node 47331 .nil .nil))) (.node 49661 (.node 49111 (.node 48786 (.node 47876 .nil .nil) .nil) (.node 49536 .nil .nil)) (.node 49851 (.node 49761 (.node 49691 .nil .nil) .nil) (.node 50111 .nil .nil)))) (.node 53206 (.node 51386 (.node 51211 (.node 51131 (.node 50476 .nil .nil) .nil) (.node 51321 .nil .nil)) (.node 52751 (.node 51776 (.node 51516 .nil .nil) .nil) (.node 52886 .nil .nil))) (.node 55416 (.node 54711 (.node 54691 (.node 53401 .nil .nil) .nil) (.node 55026 .nil .nil)) (.node 55871 (.node 55811 (.node 55481 .nil .nil) .nil) (.node 55941 .nil .nil)))))) (.node 70916 (.node 64761 (.node 60811 (.node 57511 (.node 57301 (.node 57261 (.node 56136 .nil .nil) .nil) (.node 57306 .nil .nil)) (.node 58936 (.node 57816 (.node 57626 .nil .nil) .nil) (.node 59126 .nil .nil))) (.node 61981 (.node 61246 (.node 61071 (.node 60816 .nil .nil) .nil) (.node 61396 .nil .nil)) (.node 64126 (.node 62761 (.node 62181 .nil .nil) .nil) (.node 64581 .nil .nil)))) (.node 67966 (.node 66341 (.node 65496 (.node 65446 (.node 64886 .nil .nil) .nil) (.node 66231 .nil .nil)) (.node 66856 (.node 66726 (.node 66576 .nil .nil) .nil) (.node 67766 .nil .nil))) (.node 69331 (.node 68681 (.node 68226 (.node 68211 .nil .nil) .nil) (.node 68871 .nil .nil)) (.node 70626 (.node 70251 (.node 70111 .nil .nil) .nil) (.node 70856 .nil .nil))))) (.node 76236 (.node 73751 (.node 71976 (.node 71866 (.node 71446 (.node 71036 .nil .nil) .nil) (.node 71926 .nil .nil)) (.node 72256 (.node 72186 (.node 72121 .nil .nil) .nil) (.node 73491 .nil .nil))) (.node 74591 (.node 74266 (.node 74136 (.node 73826 .nil .nil) .nil) (.node 74531 .nil .nil)) (.node 76151 (.node 75541 (.node 75071 .nil .nil) .nil) (.node 76191 .nil .nil)))) (.node 78516 (.node 76806 (.node 76521 (.node 76411 (.node 76376 .nil .nil) .nil) (.node 76786 .nil .nil)) (.node 78231 (.node 78011 (.node 77066 .nil .nil) .nil) (.node 78336 .nil .nil))) (.node 80116 (.node 78761 (.node 78751 (.node 78571 .nil .nil) .nil) (.node 79661 .nil .nil)) (.node 81291 (.node 80961 (.node 80641 .nil .nil) .nil) (.node 81806 .nil .nil))))))) (.node 128416 (.node 97101 (.node 90261 (.node 86816 (.node 85256 (.node 82321 (.node 82261 (.node 82071 .nil .nil) .nil) (.node 84476 (.node 83761 .nil .nil) .nil)) (.node 86011 (.node 85866 (.node 85466 .nil .nil) .nil) (.node 86386 .nil .nil))) (.node 89071 (.node 87636 (.node 87396 (.node 86876 .nil .nil) .nil) (.node 88501 .nil .nil)) (.node 89636 (.node 89526 (.node 89476 .nil .nil) .nil) (.node 89821 .nil .nil)))) (.node 92326 (.node 91186 (.node 90626 (.node 90551 (.node 90391 .nil .nil) .nil) (.node 91181 .nil .nil)) (.node 91986 (.node 91756 (.node 91441 .nil .nil) .nil) (.node 92011 .nil .nil))) (.node 94836 (.node 93196 (.node 92401 (.node 92341 .nil .nil) .nil) (.node 93566 .nil .nil)) (.node 96301 (.node 95461 (.node 95001 .nil .nil) .nil) (.node 96886 .nil .nil))))) (.node 111191 (.node 105241 (.node 100851 (.node 99805 (.node 98906 (.node 98336 .nil .nil) .nil) (.node 100386 .nil .nil)) (.node 103511 (.node 103056 (.node 102801 .nil .nil) .nil) (.node 105136 .nil .nil))) (.node 109451 (.node 108511 (.node 106636 (.node 106166 .nil .nil) .nil) (.node 109366 .nil .nil)) (.node 110226 (.node 110081 (.node 109951 .nil .nil) .nil) (.node 110931 .nil .nil)))) (.node 116401 (.node 113851 (.node 113206 (.node 112576 (.node 111871 .nil .nil) .nil) (.node 113516 .nil .nil)) (.node 114761 (.node 114261 (.node 114141 .nil .nil) .nil) (.node 116251 .nil .nil))) (.node 123601 (.node 118466 (.node 118076 (.node 117036 .nil .nil) .nil) (.node 121516 .nil .nil)) (.node 125941 (.node 125506 (.node 123626 .nil .nil) .nil) (.node 127766 .nil .nil)))))) (.node 158446 (.node 144336 (.node 136341 (.node 135106 (.node 132701 (.node 130751 (.node 128531 .nil .nil) .nil) (.node 134136 .nil .nil)) (.node 135971 (.node 135461 (.node 135321 .nil .nil) .nil) (.node 136016 .nil .nil))) (.node 142126 (.node 140116 (.node 137801 (.node 137351 .nil .nil) .nil) (.node 141851 .nil .nil)) (.node 143441 (.node 142516 (.node 142146 .nil .nil) .nil) (.node 143751 .nil .nil)))) (.node 150376 (.node 146481 (.node 145056 (.node 144986 (.node 144601 .nil .nil) .nil) (.node 145376 .nil .nil)) (.node 148301 (.node 147956 (.node 147781 .nil .nil) .nil) (.node 149176 .nil .nil))) (.node 154801 (.node 152791 (.node 151486 (.node 150891 .nil .nil) .nil) (.node 153436 .nil .nil)) (.node 155861 (.node 155376 (.node 155126 .nil .nil) .nil) (.node 157321 .nil .nil))))) (.node 175541 (.node 167106 (.node 163771 (.node 162276 (.node 159031 (.node 158511 .nil .nil) .nil) (.node 162731 .nil .nil)) (.node 166826 (.node 164896 (.node 164051 .nil .nil) .nil) (.node 167066 .nil .nil))) (.node 170876 (.node 167951 (.node 167726 (.node 167411 .nil .nil) .nil) (.node 168906 .nil .nil)) (.node 174236 (.node 173981 (.node 172511 .nil .nil) .nil) (.node 175251 .nil .nil)))) (.node 186136 (.node 180606 (.node 176381 (.node 176231 (.node 175731 .nil .nil) .nil) (.node 179631 .nil .nil)) (.node 183406 (.node 181456 (.node 181276 .nil .nil) .nil) (.node 183551 .nil .nil))) (.node 189251 (.node 188816 (.node 187366 (.node 186996 .nil .nil) .nil) (.node 189076 .nil .nil)) (.node 191851 (.node 190851 (.node 190556 .nil .nil) .nil) (.node 192726 .nil .nil))))))))) (.node 797131 (.node 394656 (.node 254386 (.node 220456 (.node 207126 (.node 199916 (.node 196746 (.node 195751 (.node 193351 (.node 193076 .nil .nil) .nil) (.node 196401 (.node 196081 .nil .nil) .nil)) (.node 198251 (.node 197801 (.node 197071 .nil .nil) .nil) (.node 198616 .nil .nil))) (.node 202386 (.node 202271 (.node 200681 (.node 200126 .nil .nil) .nil) (.node 202316 .nil .nil)) (.node 205571 (.node 203816 (.node 203551 .nil .nil) .nil) (.node 207026 .nil .nil)))) (.node 211756 (.node 209401 (.node 208101 (.node 207906 (.node 207451 .nil .nil) .nil) (.node 208121 .nil .nil)) (.node 210511 (.node 209746 (.node 209471 .nil .nil) .nil) (.node 211616 .nil .nil))) (.node 215446 (.node 212876 (.node 212161 (.node 211941 .nil .nil) .nil) (.node 214946 .nil .nil)) (.node 218831 (.node 216446 (.node 215641 .nil .nil) .nil) (.node 219181 .nil .nil))))) (.node 236071 (.node 227931 (.node 226001 (.node 222406 (.node 222056 (.node 221761 .nil .nil) .nil) (.node 223181 .nil .nil)) (.node 226951 (.node 226431 (.node 226106 .nil .nil) .nil) (.node 227321 .nil .nil))) (.node 231011 (.node 230661 (.node 230591 (.node 228771 .nil .nil) .nil) (.node 230821 .nil .nil)) (.node 234151 (.node 234121 (.node 232861 .nil .nil) .nil) (.node 234751 .nil .nil)))) (.node 242896 (.node 238871 (.node 237481 (.node 236376 (.node 236151 .nil .nil) .nil) (.node 237696 .nil .nil)) (.node 240036 (.node 240001 (.node 239496 .nil .nil) .nil) (.node 242356 .nil .nil))) (.node 248226 (.node 244961 (.node 244726 (.node 244501 .nil .nil) .nil) (.node 247756 .nil .nil)) (.node 253341 (.node 250941 (.node 249311 .nil .nil) .nil) (.node 254351 .nil .nil)))))) (.node 322651 (.node 284276 (.node 266991 (.node 263481 (.node 262476 (.node 260881 (.node 257501 .nil .nil) .nil) (.node 262721 .nil .nil)) (.node 265961 (.node 265106 (.node 264476 .nil .nil) .nil) (.node 266926 .nil .nil))) (.node 275526 (.node 274756 (.node 274746 (.node 273526 .nil .nil) .nil) (.node 275011 .nil .nil)) (.node 280726 (.node 277976 (.node 275881 .nil .nil) .nil) (.node 281166 .nil .nil)))) (.node 307071 (.node 296616 (.node 289446 (.node 286556 (.node 284301 .nil .nil) .nil) (.node 293941 .nil .nil)) (.node 300756 (.node 299361 (.node 298001 .nil .nil) .nil) (.node 306121 .nil .nil))) (.node 317431 (.node 315691 (.node 309746 (.node 307766 .nil .nil) .nil) (.node 316761 .nil .nil)) (.node 318341 (.node 318296 (.node 317776 .nil .nil) .nil) (.node 319316 .nil .nil))))) (.node 361976 (.node 336706 (.node 327396 (.node 325576 (.node 324601 (.node 323376 .nil .nil) .nil) (.node 326421 .nil .nil)) (.node 331876 (.node 328761 (.node 327886 .nil .nil) .nil) (.node 334221 .nil .nil))) (.node 345076 (.node 343321 (.node 339811 (.node 338881 .nil .nil) .nil) (.node 344126 .nil .nil)) (.node 356626 (.node 350191 (.node 345851 .nil .nil) .nil) (.node 358726 .nil .nil)))) (.node 376386 (.node 367696 (.node 364446 (.node 362771 (.node 362151 .nil .nil) .nil) (.node 364661 .nil .nil)) (.node 370066 (.node 368716 (.node 367966 .nil .nil) .nil) (.node 373981 .nil .nil))) (.node 386626 (.node 385036 (.node 381656 (.node 378521 .nil .nil) .nil) (.node 385291 .nil .nil)) (.node 393176 (.node 390466 (.node 390121 .nil .nil) .nil) (.node 393221 .nil .nil))))))) (.node 529631 (.node 462576 (.node 426116 (.node 408496 (.node 400516 (.node 396246 (.node 395321 (.node 394801 .nil .nil) .nil) (.node 397921 (.node 397121 .nil .nil) .nil)) (.node 406401 (.node 403836 (.node 403486 .nil .nil) .nil) (.node 407476 .nil .nil))) (.node 413566 (.node 411946 (.node 411571 (.node 408946 .nil .nil) .nil) (.node 412936 .nil .nil)) (.node 422991 (.node 420136 (.node 415796 .nil .nil) .nil) (.node 424246 .nil .nil)))) (.node 435606 (.node 430466 (.node 429036 (.node 426891 (.node 426761 .nil .nil) .nil) (.node 429886 .nil .nil)) (.node 431851 (.node 431316 (.node 430726 .nil .nil) .nil) (.node 432046 .nil .nil))) (.node 452196 (.node 443216 (.node 441601 (.node 440831 .nil .nil) .nil) (.node 449091 .nil .nil)) (.node 459321 (.node 456421 (.node 456161 .nil .nil) .nil) (.node 461276 .nil .nil))))) (.node 503526 (.node 486111 (.node 471496 (.node 469096 (.node 468361 (.node 466281 .nil .nil) .nil) (.node 470071 .nil .nil)) (.node 483331 (.node 477446 (.node 476226 .nil .nil) .nil) (.node 484046 .nil .nil))) (.node 494041 (.node 488886 (.node 488191 (.node 486321 .nil .nil) .nil) (.node 493926 .nil .nil)) (.node 499691 (.node 499321 (.node 498021 .nil .nil) .nil) (.node 500011 .nil .nil)))) (.node 515896 (.node 512971 (.node 507966 (.node 507756 (.node 503871 .nil .nil) .nil) (.node 510696 .nil .nil)) (.node 515356 (.node 514901 (.node 513946 .nil .nil) .nil) (.node 515766 .nil .nil))) (.node 525696 (.node 520946 (.node 519536 (.node 519126 .nil .nil) .nil) (.node 522071 .nil .nil)) (.node 527391 (.node 526021 (.node 525916 .nil .nil) .nil) (.node 528986 .nil .nil)))))) (.node 651986 (.node 560696 (.node 545276 (.node 538321 (.node 535071 (.node 531996 (.node 531821 .nil .nil) .nil) (.node 536381 .nil .nil)) (.node 542611 (.node 542461 (.node 539016 .nil .nil) .nil) (.node 543386 .nil .nil))) (.node 551561 (.node 549056 (.node 547161 (.node 546446 .nil .nil) .nil) (.node 550246 .nil .nil)) (.node 559871 (.node 559446 (.node 556896 .nil .nil) .nil) (.node 560291 .nil .nil)))) (.node 599161 (.node 577436 (.node 567571 (.node 564316 (.node 563461 .nil .nil) .nil) (.node 576676 .nil .nil)) (.node 588696 (.node 586471 (.node 582636 .nil .nil) .nil) (.node 592381 .nil .nil))) (.node 633611 (.node 617731 (.node 614501 (.node 599666 .nil .nil) .nil) (.node 622446 .nil .nil)) (.node 649511 (.node 640026 (.node 633791 .nil .nil) .nil) (.node 651391 .nil .nil))))) (.node 733631 (.node 702496 (.node 686746 (.node 681946 (.node 679111 (.node 672461 .nil .nil) .nil) (.node 682606 .nil .nil)) (.node 693816 (.node 693651 (.node 687931 .nil .nil) .nil) (.node 699941 .nil .nil))) (.node 723551 (.node 713416 (.node 712946 (.node 711136 .nil .nil) .nil) (.node 714066 .nil .nil)) (.node 730721 (.node 726996 (.node 726331 .nil .nil) .nil) (.node 731026 .nil .nil)))) (.node 767756 (.node 749356 (.node 745261 (.node 745056 (.node 735321 .nil .nil) .nil) (.node 747946 .nil .nil)) (.node 766721 (.node 764116 (.node 750691 .nil .nil) .nil) (.node 767556 .nil .nil))) (.node 783941 (.node 776851 (.node 774841 (.node 770991 .nil .nil) .nil) (.node 779526 .nil .nil)) (.node 794371 (.node 789351 (.node 785301 .nil .nil) .nil) (.node 794436 .nil .nil)))))))) (.node 1698231 (.node 1097536 (.node 939481 (.node 857471 (.node 820826 (.node 806231 (.node 799796 (.node 799341 (.node 798956 .nil .nil) .nil) (.node 803616 (.node 801636 .nil .nil) .nil)) (.node 812816 (.node 808786 (.node 808461 .nil .nil) .nil) (.node 814571 .nil .nil))) (.node 833401 (.node 828916 (.node 823456 (.node 821396 .nil .nil) .nil) (.node 830281 .nil .nil)) (.node 848341 (.node 840816 (.node 838716 .nil .nil) .nil) (.node 855196 .nil .nil)))) (.node 881521 (.node 873316 (.node 863566 (.node 863431 (.node 859071 .nil .nil) .nil) (.node 864406 .nil .nil)) (.node 878581 (.node 874481 (.node 873526 .nil .nil) .nil) (.node 880221 .nil .nil))) (.node 914841 (.node 899896 (.node 895216 (.node 886511 .nil .nil) .nil) (.node 913091 .nil .nil)) (.node 931816 (.node 928806 (.node 916086 .nil .nil) .nil) (.node 936611 .nil .nil))))) (.node 1002656 (.node 966781 (.node 959446 (.node 948191 (.node 943086 (.node 939571 .nil .nil) .nil) (.node 957491 .nil .nil)) (.node 965826 (.node 960151 (.node 959571 .nil .nil) .nil) (.node 965871 .nil .nil))) (.node 979671 (.node 970246 (.node 969126 (.node 968946 .nil .nil) .nil) (.node 979131 .nil .nil)) (.node 993626 (.node 989796 (.node 982321 .nil .nil) .nil) (.node 999476 .nil .nil)))) (.node 1063246 (.node 1035031 (.node 1010466 (.node 1005246 (.node 1003186 .nil .nil) .nil) (.node 1028096 .nil .nil)) (.node 1049026 (.node 1040771 (.node 1040626 .nil .nil) .nil) (.node 1049221 .nil .nil))) (.node 1087216 (.node 1074226 (.node 1072621 (.node 1071951 .nil .nil) .nil) (.node 1076716 .nil .nil)) (.node 1094251 (.node 1092811 (.node 1091796 .nil .nil) .nil) (.node 1096981 .nil .nil)))))) (.node 1361011 (.node 1242321 (.node 1151821 (.node 1136321 (.node 1115636 (.node 1112901 (.node 1112271 .nil .nil) .nil) (.node 1118071 .nil .nil)) (.node 1141696 (.node 1139556 (.node 1136566 .nil .nil) .nil) (.node 1147481 .nil .nil))) (.node 1177571 (.node 1171976 (.node 1171446 (.node 1153221 .nil .nil) .nil) (.node 1174481 .nil .nil)) (.node 1210906 (.node 1181806 (.node 1178356 .nil .nil) .nil) (.node 1228216 .nil .nil)))) (.node 1295746 (.node 1252381 (.node 1243316 (.node 1243036 (.node 1242576 .nil .nil) .nil) (.node 1250136 .nil .nil)) (.node 1280296 (.node 1259236 (.node 1257526 .nil .nil) .nil) (.node 1281696 .nil .nil))) (.node 1320921 (.node 1311321 (.node 1304216 (.node 1296136 .nil .nil) .nil) (.node 1320386 .nil .nil)) (.node 1351776 (.node 1344241 (.node 1336521 .nil .nil) .nil) (.node 1359056 .nil .nil))))) (.node 1534511 (.node 1488731 (.node 1400221 (.node 1366096 (.node 1363316 (.node 1362481 .nil .nil) .nil) (.node 1379401 .nil .nil)) (.node 1459696 (.node 1426491 (.node 1414571 .nil .nil) .nil) (.node 1471966 .nil .nil))) (.node 1512911 (.node 1500566 (.node 1489921 (.node 1489151 .nil .nil) .nil) (.node 1503101 .nil .nil)) (.node 1529681 (.node 1524176 (.node 1520991 .nil .nil) .nil) (.node 1532821 .nil .nil)))) (.node 1612426 (.node 1566316 (.node 1547816 (.node 1542176 (.node 1536071 .nil .nil) .nil) (.node 1562606 .nil .nil)) (.node 1595136 (.node 1585391 (.node 1570391 .nil .nil) .nil) (.node 1603351 .nil .nil))) (.node 1677756 (.node 1657946 (.node 1629781 (.node 1613081 .nil .nil) .nil) (.node 1670601 .nil .nil)) (.node 1683426 (.node 1683296 (.node 1677876 .nil .nil) .nil) (.node 1687956 .nil .nil))))))) (.node 2818441 (.node 2230476 (.node 1968971 (.node 1812436 (.node 1784696 (.node 1765831 (.node 1749841 (.node 1700296 .nil .nil) .nil) (.node 1783526 .nil .nil)) (.node 1801216 (.node 1788966 (.node 1787411 .nil .nil) .nil) (.node 1805236 .nil .nil))) (.node 1888026 (.node 1856196 (.node 1827251 (.node 1813426 .nil .nil) .nil) (.node 1887511 .nil .nil)) (.node 1943731 (.node 1901176 (.node 1900506 .nil .nil) .nil) (.node 1946221 .nil .nil)))) (.node 2080511 (.node 2012631 (.node 1981696 (.node 1981241 (.node 1972296 .nil .nil) .nil) (.node 2008086 .nil .nil)) (.node 2052931 (.node 2038636 (.node 2023426 .nil .nil) .nil) (.node 2053146 .nil .nil))) (.node 2166181 (.node 2144796 (.node 2106901 (.node 2101571 .nil .nil) .nil) (.node 2159671 .nil .nil)) (.node 2179146 (.node 2169611 (.node 2167806 .nil .nil) .nil) (.node 2180506 .nil .nil))))) (.node 2516671 (.node 2412596 (.node 2345466 (.node 2291026 (.node 2252676 (.node 2234931 .nil .nil) .nil) (.node 2319321 .nil .nil)) (.node 2402831 (.node 2360256 (.node 2355901 .nil .nil) .nil) (.node 2409136 .nil .nil))) (.node 2441476 (.node 2433651 (.node 2426231 (.node 2413876 .nil .nil) .nil) (.node 2441306 .nil .nil)) (.node 2468351 (.node 2459186 (.node 2451061 .nil .nil) .nil) (.node 2474161 .nil .nil)))) (.node 2578136 (.node 2541731 (.node 2529581 (.node 2523321 (.node 2523226 .nil .nil) .nil) (.node 2537506 .nil .nil)) (.node 2549161 (.node 2544051 (.node 2542386 .nil .nil) .nil) (.node 2551026 .nil .nil))) (.node 2693631 (.node 2663671 (.node 2654186 (.node 2629371 .nil .nil) .nil) (.node 2691886 .nil .nil)) (.node 2752986 (.node 2746671 (.node 2740441 .nil .nil) .nil) (.node 2768711 .nil .nil)))))) (.node 3810421 (.node 3239526 (.node 3063686 (.node 2962416 (.node 2940251 (.node 2931926 (.node 2872456 .nil .nil) .nil) (.node 2953316 .nil .nil)) (.node 3042886 (.node 3006091 (.node 2996801 .nil .nil) .nil) (.node 3045171 .nil .nil))) (.node 3146041 (.node 3119196 (.node 3091651 (.node 3076551 .nil .nil) .nil) (.node 3142206 .nil .nil)) (.node 3215136 (.node 3182976 (.node 3163526 .nil .nil) .nil) (.node 3221196 .nil .nil)))) (.node 3541201 (.node 3411106 (.node 3352156 (.node 3295296 (.node 3257271 .nil .nil) .nil) (.node 3409046 .nil .nil)) (.node 3466686 (.node 3442001 (.node 3421526 .nil .nil) .nil) (.node 3524601 .nil .nil))) (.node 3727201 (.node 3644801 (.node 3636916 (.node 3572176 .nil .nil) .nil) (.node 3672931 .nil .nil)) (.node 3795196 (.node 3766221 (.node 3745291 .nil .nil) .nil) (.node 3803726 .nil .nil))))) (.node 4371371 (.node 4059481 (.node 4019381 (.node 3963951 (.node 3879126 (.node 3835901 .nil .nil) .nil) (.node 3980231 .nil .nil)) (.node 4034411 (.node 4027981 (.node 4027631 .nil .nil) .nil) (.node 4050776 .nil .nil))) (.node 4168401 (.node 4100386 (.node 4086996 (.node 4065491 .nil .nil) .nil) (.node 4100501 .nil .nil)) (.node 4290821 (.node 4241481 (.node 4186836 .nil .nil) .nil) (.node 4307456 .nil .nil)))) (.node 4996001 (.node 4622271 (.node 4587351 (.node 4461321 (.node 4425756 .nil .nil) .nil) (.node 4599976 .nil .nil)) (.node 4905911 (.node 4887261 (.node 4660036 .nil .nil) .nil) (.node 4949871 .nil .nil))) (.node 5026356 (.node 5022021 (.node 5010646 (.node 4999126 .nil .nil) .nil) (.node 5022391 .nil .nil)) (.node 5191456 (.node 5157221 (.node 5134601 .nil .nil) .nil) (.node 5231176 .nil .nil))))))))))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
def exc10 : List ℕ := [88, 127, 405, 550, 1328, 1330, 3160, 5555, 8350, 9830, 11470, 16152, 99805]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
theorem marked10 : marked 10 1 exc10 tree10 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
def wit10_11 : List Witness := [(1, 154, 85, 2005), (1, 590, 221, 2837)]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
theorem rows10_11 : rows 11 10 exc10 tree10 wit10_11 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
def wit10_12 : List Witness := [(1, 43, 0, 8), (1, 27, 8, 90), (0, 258, 49, 866), (1, 211, 76, 2110), (1, 221, 56, 2120), (1, 487, 334, 4204)]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
theorem rows10_12 : rows 12 10 exc10 tree10 wit10_12 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
def wit10_13 : List Witness := [(1, 84, 12, 79), (0, 53, 24, 187), (0, 41, 114, 325), (0, 250, 45, 354), (0, 250, 123, 550), (0, 170, 183, 570), (0, 119, 10, 597), (0, 259, 50, 647), (0, 170, 77, 750), (0, 350, 27, 750), (0, 401, 114, 2045), (0, 198, 19, 2258), (1, 292, 62, 3325), (0, 573, 236, 5363), (1, 438, 68, 6915), (0, 469, 64, 8525), (3, 476, 58, 10491), (12, 495, 344, 12265), (1, 513, 122, 12540), (26, 563, 108, 23605), (27, 550, 16, 26955), (0, 621, 416, 27805), (0, 2394, 491, 38650)]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
theorem rows10_13 : rows 13 10 exc10 tree10 wit10_13 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
def tree11 : Tree := (.node 157110 (.node 34195 (.node 7770 (.node 3015 (.node 850 (.node 350 (.node 215 (.node 135 (.node 70 (.node 40 .nil .nil) (.node 75 .nil .nil)) (.node 195 (.node 149 .nil .nil) .nil)) (.node 265 (.node 250 (.node 225 .nil .nil) .nil) (.node 340 (.node 320 .nil .nil) .nil))) (.node 570 (.node 515 (.node 420 (.node 390 .nil .nil) (.node 499 .nil .nil)) (.node 565 (.node 525 .nil .nil) .nil)) (.node 600 (.node 590 (.node 575 .nil .nil) .nil) (.node 814 (.node 700 .nil .nil) .nil)))) (.node 2159 (.node 1565 (.node 1330 (.node 1215 (.node 1195 .nil .nil) (.node 1280 .nil .nil)) (.node 1475 (.node 1440 .nil .nil) .nil)) (.node 1995 (.node 1930 (.node 1605 .nil .nil) .nil) (.node 2100 (.node 2065 .nil .nil) .nil))) (.node 2665 (.node 2345 (.node 2315 (.node 2215 .nil .nil) .nil) (.node 2580 (.node 2406 .nil .nil) .nil)) (.node 2870 (.node 2840 (.node 2805 .nil .nil) .nil) (.node 2990 (.node 2970 .nil .nil) .nil))))) (.node 5045 (.node 4165 (.node 3595 (.node 3290 (.node 3100 (.node 3070 .nil .nil) (.node 3115 .nil .nil)) (.node 3450 (.node 3365 .nil .nil) .nil)) (.node 3840 (.node 3730 (.node 3695 .nil .nil) .nil) (.node 4070 (.node 3915 .nil .nil) .nil))) (.node 4620 (.node 4530 (.node 4415 (.node 4340 .nil .nil) (.node 4490 .nil .nil)) (.node 4555 (.node 4540 .nil .nil) .nil)) (.node 4865 (.node 4695 (.node 4690 .nil .nil) .nil) (.node 5025 (.node 4935 .nil .nil) .nil)))) (.node 6480 (.node 5715 (.node 5312 (.node 5190 (.node 5115 .nil .nil) (.node 5240 .nil .nil)) (.node 5560 (.node 5500 .nil .nil) .nil)) (.node 6265 (.node 6135 (.node 6090 .nil .nil) .nil) (.node 6340 (.node 6320 .nil .nil) .nil))) (.node 6895 (.node 6720 (.node 6615 (.node 6505 .nil .nil) .nil) (.node 6865 (.node 6830 .nil .nil) .nil)) (.node 7310 (.node 7220 (.node 7125 .nil .nil) .nil) (.node 7755 (.node 7670 .nil .nil) .nil)))))) (.node 20190 (.node 13065 (.node 9765 (.node 8715 (.node 8190 (.node 7890 (.node 7840 .nil .nil) (.node 7945 .nil .nil)) (.node 8455 (.node 8260 .nil .nil) .nil)) (.node 9395 (.node 9170 (.node 9060 .nil .nil) .nil) (.node 9695 (.node 9590 .nil .nil) .nil))) (.node 11590 (.node 10320 (.node 9945 (.node 9790 .nil .nil) (.node 10024 .nil .nil)) (.node 11030 (.node 10625 .nil .nil) .nil)) (.node 12070 (.node 11795 (.node 11615 .nil .nil) .nil) (.node 12980 (.node 12910 .nil .nil) .nil)))) (.node 14945 (.node 14184 (.node 13895 (.node 13445 (.node 13400 .nil .nil) (.node 13845 .nil .nil)) (.node 13995 (.node 13970 .nil .nil) .nil)) (.node 14639 (.node 14490 (.node 14215 .nil .nil) .nil) (.node 14825 (.node 14740 .nil .nil) .nil))) (.node 16935 (.node 15535 (.node 15090 (.node 15025 .nil .nil) .nil) (.node 16630 (.node 16515 .nil .nil) .nil)) (.node 18240 (.node 17935 (.node 17870 .nil .nil) .nil) (.node 19350 (.node 18335 .nil .nil) .nil))))) (.node 26945 (.node 23235 (.node 22540 (.node 21315 (.node 21120 (.node 20515 .nil .nil) (.node 21305 .nil .nil)) (.node 22010 (.node 21820 .nil .nil) .nil)) (.node 22990 (.node 22820 (.node 22645 .nil .nil) .nil) (.node 23105 (.node 23070 .nil .nil) .nil))) (.node 25260 (.node 23915 (.node 23850 (.node 23445 .nil .nil) .nil) (.node 25160 (.node 24400 .nil .nil) .nil)) (.node 26240 (.node 26070 (.node 25345 .nil .nil) .nil) (.node 26700 (.node 26320 .nil .nil) .nil)))) (.node 31820 (.node 29245 (.node 27760 (.node 27435 (.node 26955 .nil .nil) (.node 27475 .nil .nil)) (.node 28180 (.node 28075 .nil .nil) .nil)) (.node 29695 (.node 29475 (.node 29360 .nil .nil) .nil) (.node 31520 (.node 31195 .nil .nil) .nil))) (.node 33210 (.node 32635 (.node 32405 (.node 32150 .nil .nil) .nil) (.node 33000 (.node 32820 .nil .nil) .nil)) (.node 33455 (.node 33445 (.node 33430 .nil .nil) .nil) (.node 33915 (.node 33740 .nil .nil) .nil))))))) (.node 90085 (.node 51980 (.node 44025 (.node 38940 (.node 35810 (.node 35235 (.node 35180 (.node 34435 .nil .nil) (.node 35225 .nil .nil)) (.node 35300 (.node 35244 .nil .nil) .nil)) (.node 37575 (.node 36220 (.node 36015 .nil .nil) .nil) (.node 38605 (.node 38330 .nil .nil) .nil))) (.node 42100 (.node 41160 (.node 40570 (.node 39325 .nil .nil) (.node 40705 .nil .nil)) (.node 41510 (.node 41280 .nil .nil) .nil)) (.node 43200 (.node 42840 (.node 42555 .nil .nil) .nil) (.node 43510 (.node 43350 .nil .nil) .nil)))) (.node 47145 (.node 45600 (.node 45115 (.node 44235 (.node 44060 .nil .nil) (.node 45100 .nil .nil)) (.node 45285 (.node 45205 .nil .nil) .nil)) (.node 46795 (.node 46775 (.node 46160 .nil .nil) .nil) (.node 47045 (.node 47010 .nil .nil) .nil))) (.node 48615 (.node 47625 (.node 47550 (.node 47385 .nil .nil) .nil) (.node 48480 (.node 48095 .nil .nil) .nil)) (.node 50415 (.node 50240 (.node 49660 .nil .nil) .nil) (.node 51735 (.node 51655 .nil .nil) .nil))))) (.node 75805 (.node 63110 (.node 57195 (.node 53165 (.node 52430 (.node 52086 .nil .nil) (.node 52460 .nil .nil)) (.node 56230 (.node 55310 .nil .nil) .nil)) (.node 59205 (.node 59100 (.node 58235 .nil .nil) .nil) (.node 62525 (.node 62395 .nil .nil) .nil))) (.node 70650 (.node 67160 (.node 64930 (.node 64685 .nil .nil) .nil) (.node 69250 (.node 67865 .nil .nil) .nil)) (.node 74080 (.node 70830 (.node 70660 .nil .nil) .nil) (.node 75635 (.node 75185 .nil .nil) .nil)))) (.node 81905 (.node 78510 (.node 76950 (.node 76455 (.node 76305 .nil .nil) (.node 76610 .nil .nil)) (.node 78175 (.node 77670 .nil .nil) .nil)) (.node 79275 (.node 79035 (.node 78955 .nil .nil) .nil) (.node 81555 (.node 80320 .nil .nil) .nil))) (.node 87680 (.node 85380 (.node 82910 (.node 82285 .nil .nil) .nil) (.node 87075 (.node 86770 .nil .nil) .nil)) (.node 89480 (.node 88080 (.node 88020 .nil .nil) .nil) (.node 90020 (.node 89570 .nil .nil) .nil)))))) (.node 122465 (.node 106060 (.node 99010 (.node 95255 (.node 94310 (.node 90260 (.node 90135 .nil .nil) (.node 93970 .nil .nil)) (.node 95025 (.node 94985 .nil .nil) .nil)) (.node 96635 (.node 95335 (.node 95325 .nil .nil) .nil) (.node 98470 (.node 97155 .nil .nil) .nil))) (.node 103605 (.node 101535 (.node 100810 (.node 100420 .nil .nil) (.node 100855 .nil .nil)) (.node 102805 (.node 101785 .nil .nil) .nil)) (.node 104970 (.node 104785 (.node 103720 .nil .nil) .nil) (.node 105776 (.node 105215 .nil .nil) .nil)))) (.node 115110 (.node 111385 (.node 109520 (.node 107895 (.node 107765 .nil .nil) (.node 108815 .nil .nil)) (.node 110735 (.node 110560 .nil .nil) .nil)) (.node 112650 (.node 112320 (.node 112185 .nil .nil) .nil) (.node 114935 (.node 112820 .nil .nil) .nil))) (.node 119905 (.node 118435 (.node 117720 (.node 116865 .nil .nil) .nil) (.node 119595 (.node 118620 .nil .nil) .nil)) (.node 120945 (.node 120885 (.node 120635 .nil .nil) .nil) (.node 122180 (.node 121415 .nil .nil) .nil))))) (.node 140660 (.node 132270 (.node 129995 (.node 127890 (.node 124455 (.node 123150 .nil .nil) (.node 126845 .nil .nil)) (.node 129600 (.node 128550 .nil .nil) .nil)) (.node 130905 (.node 130710 (.node 130385 .nil .nil) .nil) (.node 131605 (.node 130970 .nil .nil) .nil))) (.node 137695 (.node 135195 (.node 134360 (.node 133810 .nil .nil) .nil) (.node 137535 (.node 135305 .nil .nil) .nil)) (.node 138835 (.node 138430 (.node 138215 .nil .nil) .nil) (.node 140460 (.node 140205 .nil .nil) .nil)))) (.node 152810 (.node 148070 (.node 145385 (.node 143060 (.node 141370 .nil .nil) (.node 143285 .nil .nil)) (.node 147910 (.node 147845 .nil .nil) .nil)) (.node 151016 (.node 150990 (.node 150470 .nil .nil) .nil) (.node 152105 (.node 152095 .nil .nil) .nil))) (.node 154845 (.node 154250 (.node 153490 (.node 152945 .nil .nil) .nil) (.node 154635 (.node 154350 .nil .nil) .nil)) (.node 155820 (.node 155185 (.node 154965 .nil .nil) .nil) (.node 157095 (.node 156585 .nil .nil) .nil)))))))) (.node 679440 (.node 363600 (.node 255560 (.node 200650 (.node 175665 (.node 169320 (.node 163715 (.node 158860 (.node 158465 .nil .nil) (.node 159115 .nil .nil)) (.node 166525 (.node 165290 .nil .nil) .nil)) (.node 173220 (.node 171320 (.node 170280 .nil .nil) .nil) (.node 175525 (.node 174845 .nil .nil) .nil))) (.node 185485 (.node 181670 (.node 180480 (.node 177475 .nil .nil) (.node 181260 .nil .nil)) (.node 184575 (.node 182955 .nil .nil) .nil)) (.node 193965 (.node 186304 (.node 186195 .nil .nil) .nil) (.node 199450 (.node 194655 .nil .nil) .nil)))) (.node 231055 (.node 217810 (.node 211875 (.node 206760 (.node 200655 .nil .nil) (.node 207345 .nil .nil)) (.node 217660 (.node 214570 .nil .nil) .nil)) (.node 224685 (.node 224550 (.node 221305 .nil .nil) .nil) (.node 227115 (.node 225545 .nil .nil) .nil))) (.node 243095 (.node 233715 (.node 233225 (.node 231700 .nil .nil) .nil) (.node 242430 (.node 240690 .nil .nil) .nil)) (.node 247330 (.node 244050 (.node 243445 .nil .nil) .nil) (.node 251720 (.node 249695 .nil .nil) .nil))))) (.node 309720 (.node 277010 (.node 267445 (.node 262920 (.node 259195 (.node 255705 .nil .nil) (.node 259670 .nil .nil)) (.node 267015 (.node 263500 .nil .nil) .nil)) (.node 273825 (.node 273014 (.node 270515 .nil .nil) .nil) (.node 276505 (.node 274555 .nil .nil) .nil))) (.node 296635 (.node 290380 (.node 282155 (.node 280530 .nil .nil) (.node 284930 .nil .nil)) (.node 292095 (.node 291405 .nil .nil) .nil)) (.node 300600 (.node 298865 (.node 297435 .nil .nil) .nil) (.node 307445 (.node 301580 .nil .nil) .nil)))) (.node 338695 (.node 322070 (.node 321095 (.node 319030 (.node 312615 .nil .nil) (.node 319405 .nil .nil)) (.node 321355 (.node 321290 .nil .nil) .nil)) (.node 329545 (.node 328895 (.node 326490 .nil .nil) .nil) (.node 333300 (.node 329790 .nil .nil) .nil))) (.node 349965 (.node 343385 (.node 340675 (.node 339295 .nil .nil) .nil) (.node 346185 (.node 343910 .nil .nil) .nil)) (.node 354620 (.node 354555 (.node 351435 .nil .nil) .nil) (.node 357580 (.node 356845 .nil .nil) .nil)))))) (.node 493330 (.node 393945 (.node 377060 (.node 372890 (.node 368870 (.node 364160 (.node 364125 .nil .nil) (.node 367355 .nil .nil)) (.node 372165 (.node 371265 .nil .nil) .nil)) (.node 376040 (.node 373410 (.node 373080 .nil .nil) .nil) (.node 376945 (.node 376350 .nil .nil) .nil))) (.node 386615 (.node 383805 (.node 382290 (.node 378945 .nil .nil) (.node 382520 .nil .nil)) (.node 385660 (.node 384145 .nil .nil) .nil)) (.node 387720 (.node 387070 (.node 386860 .nil .nil) .nil) (.node 389995 (.node 389535 .nil .nil) .nil)))) (.node 433785 (.node 419475 (.node 403955 (.node 399205 (.node 394610 .nil .nil) (.node 399810 .nil .nil)) (.node 417955 (.node 416820 .nil .nil) .nil)) (.node 421195 (.node 420870 (.node 420205 .nil .nil) .nil) (.node 424885 (.node 424770 .nil .nil) .nil))) (.node 458145 (.node 444345 (.node 438160 (.node 434895 .nil .nil) .nil) (.node 453805 (.node 444580 .nil .nil) .nil)) (.node 461090 (.node 460740 (.node 459150 .nil .nil) .nil) (.node 492345 (.node 466240 .nil .nil) .nil))))) (.node 579990 (.node 519280 (.node 505420 (.node 500815 (.node 497125 (.node 496270 .nil .nil) (.node 499760 .nil .nil)) (.node 504450 (.node 502950 .nil .nil) .nil)) (.node 513610 (.node 510245 (.node 509385 .nil .nil) .nil) (.node 518320 (.node 514935 .nil .nil) .nil))) (.node 538790 (.node 535115 (.node 527000 (.node 521945 .nil .nil) .nil) (.node 537935 (.node 536830 .nil .nil) .nil)) (.node 566195 (.node 552740 (.node 548235 .nil .nil) .nil) (.node 576410 (.node 572695 .nil .nil) .nil)))) (.node 627685 (.node 609225 (.node 588840 (.node 582720 (.node 582080 .nil .nil) (.node 584650 .nil .nil)) (.node 596685 (.node 593430 .nil .nil) .nil)) (.node 618520 (.node 618205 (.node 613020 .nil .nil) .nil) (.node 627160 (.node 622115 .nil .nil) .nil))) (.node 646715 (.node 644100 (.node 638955 (.node 632065 .nil .nil) .nil) (.node 646560 (.node 645430 .nil .nil) .nil)) (.node 663200 (.node 659210 (.node 655570 .nil .nil) .nil) (.node 674240 (.node 673430 .nil .nil) .nil))))))) (.node 1616090 (.node 1014825 (.node 862200 (.node 785715 (.node 727540 (.node 691515 (.node 685335 (.node 679825 .nil .nil) (.node 685650 .nil .nil)) (.node 706935 (.node 702960 .nil .nil) .nil)) (.node 756070 (.node 747150 (.node 740215 .nil .nil) .nil) (.node 784740 (.node 771245 .nil .nil) .nil))) (.node 830675 (.node 808320 (.node 799365 (.node 789240 .nil .nil) (.node 800390 .nil .nil)) (.node 824830 (.node 811195 .nil .nil) .nil)) (.node 849655 (.node 848430 (.node 838915 .nil .nil) .nil) (.node 856025 (.node 850215 .nil .nil) .nil)))) (.node 981475 (.node 926490 (.node 883475 (.node 871695 (.node 863275 .nil .nil) (.node 871955 .nil .nil)) (.node 920960 (.node 906080 .nil .nil) .nil)) (.node 949865 (.node 932430 (.node 931750 .nil .nil) .nil) (.node 979545 (.node 969990 .nil .nil) .nil))) (.node 995455 (.node 992010 (.node 991865 (.node 990450 .nil .nil) .nil) (.node 993570 (.node 993285 .nil .nil) .nil)) (.node 1011320 (.node 1004335 (.node 1002015 .nil .nil) .nil) (.node 1014695 (.node 1013200 .nil .nil) .nil))))) (.node 1274730 (.node 1185640 (.node 1060645 (.node 1043370 (.node 1020950 (.node 1016840 .nil .nil) (.node 1029420 .nil .nil)) (.node 1051675 (.node 1043490 .nil .nil) .nil)) (.node 1137150 (.node 1099615 (.node 1097350 .nil .nil) .nil) (.node 1154915 (.node 1147400 .nil .nil) .nil))) (.node 1213165 (.node 1200850 (.node 1198315 (.node 1185900 .nil .nil) .nil) (.node 1209970 (.node 1206600 .nil .nil) .nil)) (.node 1235205 (.node 1230495 (.node 1229990 .nil .nil) .nil) (.node 1247715 (.node 1241415 .nil .nil) .nil)))) (.node 1467080 (.node 1394945 (.node 1334900 (.node 1315320 (.node 1311480 .nil .nil) (.node 1327865 .nil .nil)) (.node 1381515 (.node 1336120 .nil .nil) .nil)) (.node 1424715 (.node 1422225 (.node 1398390 .nil .nil) .nil) (.node 1452990 (.node 1427720 .nil .nil) .nil))) (.node 1514830 (.node 1482775 (.node 1472310 (.node 1469690 .nil .nil) .nil) (.node 1509405 (.node 1505765 .nil .nil) .nil)) (.node 1547105 (.node 1528560 (.node 1527280 .nil .nil) .nil) (.node 1606015 (.node 1567950 .nil .nil) .nil)))))) (.node 2502330 (.node 2084330 (.node 1813800 (.node 1725855 (.node 1679215 (.node 1622395 (.node 1620880 .nil .nil) (.node 1658145 .nil .nil)) (.node 1708805 (.node 1684675 .nil .nil) .nil)) (.node 1791915 (.node 1788470 (.node 1732355 .nil .nil) .nil) (.node 1812760 (.node 1803745 .nil .nil) .nil))) (.node 1891150 (.node 1866125 (.node 1848580 (.node 1816990 .nil .nil) (.node 1853670 .nil .nil)) (.node 1870615 (.node 1866580 .nil .nil) .nil)) (.node 2030575 (.node 2003535 (.node 1956345 .nil .nil) .nil) (.node 2082640 (.node 2054450 .nil .nil) .nil)))) (.node 2317245 (.node 2222325 (.node 2184300 (.node 2100580 (.node 2090375 .nil .nil) (.node 2172280 .nil .nil)) (.node 2195610 (.node 2188870 .nil .nil) .nil)) (.node 2277840 (.node 2267845 (.node 2224925 .nil .nil) .nil) (.node 2305200 (.node 2277900 .nil .nil) .nil))) (.node 2423500 (.node 2346090 (.node 2333085 (.node 2331525 .nil .nil) .nil) (.node 2410830 (.node 2353850 .nil .nil) .nil)) (.node 2481435 (.node 2446900 (.node 2439425 .nil .nil) .nil) (.node 2496710 (.node 2491625 .nil .nil) .nil))))) (.node 3779950 (.node 3038275 (.node 2708545 (.node 2551570 (.node 2511900 (.node 2503580 .nil .nil) (.node 2516990 .nil .nil)) (.node 2687340 (.node 2557335 .nil .nil) .nil)) (.node 2913600 (.node 2862335 (.node 2840350 .nil .nil) .nil) (.node 3002005 (.node 2996930 .nil .nil) .nil))) (.node 3460190 (.node 3339240 (.node 3284430 (.node 3224970 .nil .nil) .nil) (.node 3450110 (.node 3361125 .nil .nil) .nil)) (.node 3715470 (.node 3665375 (.node 3574650 .nil .nil) .nil) (.node 3750495 (.node 3736910 .nil .nil) .nil)))) (.node 4312660 (.node 4018975 (.node 3974390 (.node 3907015 (.node 3806250 .nil .nil) (.node 3935335 .nil .nil)) (.node 4002340 (.node 3974810 .nil .nil) .nil)) (.node 4198070 (.node 4095700 (.node 4089385 .nil .nil) .nil) (.node 4307200 (.node 4255550 .nil .nil) .nil))) (.node 4445000 (.node 4376605 (.node 4362210 (.node 4347050 .nil .nil) .nil) (.node 4442335 (.node 4416530 .nil .nil) .nil)) (.node 4926780 (.node 4815760 (.node 4450525 .nil .nil) .nil) (.node 5210375 (.node 5178480 .nil .nil) .nil)))))))))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
def exc11 : List ℕ := [149, 499, 814, 2159, 2406, 5312, 10024, 14184, 14639, 35244, 52086, 105776, 151016, 186304, 273014]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
theorem marked11 : marked 11 0 exc11 tree11 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
def wit11_11 : List Witness := [(0, 202, 56, 389), (1, 403, 213, 8793)]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
theorem rows11_11 : rows 11 11 exc11 tree11 wit11_11 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
def wit11_12 : List Witness := [(0, 35, 33, 345)]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
theorem rows11_12 : rows 12 11 exc11 tree11 wit11_12 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
def wit11_13 : List Witness := [(0, 403, 91, 262), (1, 398, 65, 606), (1, 154, 93, 634), (0, 386, 125, 763), (0, 581, 31, 1080), (1, 258, 245, 3434), (0, 326, 89, 4195), (2, 372, 47, 5185), (2, 512, 123, 10745), (3, 523, 168, 14125)]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
theorem rows11_13 : rows 13 11 exc11 tree11 wit11_13 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
def tree12 : Tree := (.node 28339 (.node 9734 (.node 2589 (.node 1094 (.node 389 (.node 289 (.node 108 .nil .nil) (.node 309 .nil .nil)) (.node 569 (.node 554 .nil .nil) (.node 694 .nil .nil))) (.node 1844 (.node 1224 (.node 1109 .nil .nil) (.node 1403 .nil .nil)) (.node 2559 (.node 2544 .nil .nil) (.node 2579 .nil .nil)))) (.node 6704 (.node 4308 (.node 3299 (.node 3034 .nil .nil) (.node 4254 .nil .nil)) (.node 5759 (.node 5119 .nil .nil) (.node 5829 .nil .nil))) (.node 8594 (.node 7094 (.node 6809 .nil .nil) (.node 7184 .nil .nil)) (.node 8809 (.node 8759 .nil .nil) (.node 9214 .nil .nil))))) (.node 14869 (.node 11744 (.node 10319 (.node 9859 (.node 9839 .nil .nil) (.node 10064 .nil .nil)) (.node 10589 (.node 10344 .nil .nil) (.node 11439 .nil .nil))) (.node 12719 (.node 12339 (.node 11889 .nil .nil) (.node 12589 .nil .nil)) (.node 14409 (.node 14219 .nil .nil) (.node 14754 .nil .nil)))) (.node 21499 (.node 19304 (.node 18054 (.node 17089 .nil .nil) (.node 18894 .nil .nil)) (.node 20589 (.node 19834 .nil .nil) (.node 21089 .nil .nil))) (.node 23969 (.node 22604 (.node 21779 .nil .nil) (.node 23839 .nil .nil)) (.node 25049 (.node 24389 .nil .nil) (.node 27359 .nil .nil)))))) (.node 177949 (.node 56849 (.node 40869 (.node 35149 (.node 28899 (.node 28399 .nil .nil) (.node 32544 .nil .nil)) (.node 38984 (.node 38589 .nil .nil) (.node 40304 .nil .nil))) (.node 43209 (.node 42704 (.node 41709 .nil .nil) (.node 43139 .nil .nil)) (.node 48144 (.node 45804 .nil .nil) (.node 52564 .nil .nil)))) (.node 79609 (.node 65649 (.node 61024 (.node 60589 .nil .nil) (.node 64089 .nil .nil)) (.node 71559 (.node 70639 .nil .nil) (.node 73369 .nil .nil))) (.node 102959 (.node 91394 (.node 84479 .nil .nil) (.node 101379 .nil .nil)) (.node 148184 (.node 120249 .nil .nil) (.node 154964 .nil .nil))))) (.node 520914 (.node 304459 (.node 208629 (.node 193679 (.node 183949 .nil .nil) (.node 197969 .nil .nil)) (.node 235299 (.node 212529 .nil .nil) (.node 237844 .nil .nil))) (.node 361259 (.node 310699 (.node 308229 .nil .nil) (.node 350219 .nil .nil)) (.node 382199 (.node 375049 .nil .nil) (.node 503079 .nil .nil)))) (.node 902459 (.node 638949 (.node 540669 (.node 528939 .nil .nil) (.node 623399 .nil .nil)) (.node 728649 (.node 646019 .nil .nil) (.node 796819 .nil .nil))) (.node 1728529 (.node 1222959 (.node 1011379 .nil .nil) (.node 1267934 .nil .nil)) (.node 1937974 (.node 1854884 .nil .nil) .nil))))))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
def exc12 : List ℕ := [108, 1403, 4308]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
theorem marked12 : marked 12 4 exc12 tree12 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
def wit12_11 : List Witness := []

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
theorem rows12_11 : rows 11 12 exc12 tree12 wit12_11 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
def wit12_12 : List Witness := []

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
theorem rows12_12 : rows 12 12 exc12 tree12 wit12_12 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
def wit12_13 : List Witness := []

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
theorem rows12_13 : rows 13 12 exc12 tree12 wit12_13 = true := by decide +kernel

end APProof

open APProof in
set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
theorem ap : AP := by
  intro c r A B D z hc hr hz ha hb hd hA hB hD eq ed
  unfold Residue at hr

  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl

  · rcases hc with rfl|rfl|rfl

    · exact verified 11 1 0 _ _ _ marked1 rows1_11 (by decide) A B D z hz ha hb hd hA hB hD eq ed

    · exact verified 12 1 0 _ _ _ marked1 rows1_12 (by decide) A B D z hz ha hb hd hA hB hD eq ed

    · exact verified 13 1 0 _ _ _ marked1 rows1_13 (by decide) A B D z hz ha hb hd hA hB hD eq ed

  · rcases hc with rfl|rfl|rfl

    · exact verified 11 2 4 _ _ _ marked2 rows2_11 (by decide) A B D z hz ha hb hd hA hB hD eq ed

    · exact verified 12 2 4 _ _ _ marked2 rows2_12 (by decide) A B D z hz ha hb hd hA hB hD eq ed

    · exact verified 13 2 4 _ _ _ marked2 rows2_13 (by decide) A B D z hz ha hb hd hA hB hD eq ed

  · rcases hc with rfl|rfl|rfl

    · exact verified 11 3 3 _ _ _ marked3 rows3_11 (by decide) A B D z hz ha hb hd hA hB hD eq ed

    · exact verified 12 3 3 _ _ _ marked3 rows3_12 (by decide) A B D z hz ha hb hd hA hB hD eq ed

    · exact verified 13 3 3 _ _ _ marked3 rows3_13 (by decide) A B D z hz ha hb hd hA hB hD eq ed

  · rcases hc with rfl|rfl|rfl

    · exact verified 11 4 2 _ _ _ marked4 rows4_11 (by decide) A B D z hz ha hb hd hA hB hD eq ed

    · exact verified 12 4 2 _ _ _ marked4 rows4_12 (by decide) A B D z hz ha hb hd hA hB hD eq ed

    · exact verified 13 4 2 _ _ _ marked4 rows4_13 (by decide) A B D z hz ha hb hd hA hB hD eq ed

  · rcases hc with rfl|rfl|rfl

    · exact verified 11 6 0 _ _ _ marked6 rows6_11 (by decide) A B D z hz ha hb hd hA hB hD eq ed

    · exact verified 12 6 0 _ _ _ marked6 rows6_12 (by decide) A B D z hz ha hb hd hA hB hD eq ed

    · exact verified 13 6 0 _ _ _ marked6 rows6_13 (by decide) A B D z hz ha hb hd hA hB hD eq ed

  · rcases hc with rfl|rfl|rfl

    · exact verified 11 9 2 _ _ _ marked9 rows9_11 (by decide) A B D z hz ha hb hd hA hB hD eq ed

    · exact verified 12 9 2 _ _ _ marked9 rows9_12 (by decide) A B D z hz ha hb hd hA hB hD eq ed

    · exact verified 13 9 2 _ _ _ marked9 rows9_13 (by decide) A B D z hz ha hb hd hA hB hD eq ed

  · rcases hc with rfl|rfl|rfl

    · exact verified 11 10 1 _ _ _ marked10 rows10_11 (by decide) A B D z hz ha hb hd hA hB hD eq ed

    · exact verified 12 10 1 _ _ _ marked10 rows10_12 (by decide) A B D z hz ha hb hd hA hB hD eq ed

    · exact verified 13 10 1 _ _ _ marked10 rows10_13 (by decide) A B D z hz ha hb hd hA hB hD eq ed

  · rcases hc with rfl|rfl|rfl

    · exact verified 11 11 0 _ _ _ marked11 rows11_11 (by decide) A B D z hz ha hb hd hA hB hD eq ed

    · exact verified 12 11 0 _ _ _ marked11 rows11_12 (by decide) A B D z hz ha hb hd hA hB hD eq ed

    · exact verified 13 11 0 _ _ _ marked11 rows11_13 (by decide) A B D z hz ha hb hd hA hB hD eq ed

  · rcases hc with rfl|rfl|rfl

    · exact verified 11 12 4 _ _ _ marked12 rows12_11 (by decide) A B D z hz ha hb hd hA hB hD eq ed

    · exact verified 12 12 4 _ _ _ marked12 rows12_12 (by decide) A B D z hz ha hb hd hA hB hD eq ed

    · exact verified 13 12 4 _ _ _ marked12 rows12_13 (by decide) A B D z hz ha hb hd hA hB hD eq ed


end OMA.R_oeis_a270969_R2.ShiftCheck

namespace OMA.R_oeis_a270969_R2.ShiftCheck.BaseSmall
lemma unpack {w n : ℕ} {qs : List ℕ}
    (h : (qs.foldr (fun q v => (w <<< q) ||| v) (0 : ℕ)).testBit n = true) :
    ∃ q ∈ qs, ∃ p, p+q=n ∧ w.testBit p = true := by
  induction qs with
  | nil => simp at h
  | cons q qs ih =>
    simp only [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨hle, ht⟩ | ht
    · exact ⟨q, by simp, n-q, by omega, ht⟩
    · obtain ⟨r, hr, hpr⟩ := ih ht
      exact ⟨r, List.mem_cons_of_mem _ hr, hpr⟩

lemma bit_one {p : ℕ} (h : (1:ℕ).testBit p = true) : p = 0 := by
  cases p with
  | zero => rfl
  | succ p =>
    have lt : 1 < 2^(p+1) := Nat.one_lt_two_pow (by omega)
    rw [Nat.testBit_lt_two_pow lt] at h
    contradiction


/-- Every set bit in one layer gives both a shift and a predecessor bit. -/
lemma layer {v n k : ℕ} {f : ℕ → ℕ}
    (h : (((List.range k).map f).foldr
      (fun q u => (v <<< q) ||| u) (0 : ℕ)).testBit n = true) :
    ∃ i p : ℕ, p + f i = n ∧ v.testBit p = true := by
  obtain ⟨q, hq, p, eq, bit⟩ := unpack h
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hq
  exact ⟨i, p, eq, bit⟩

lemma certify (a b c M W Z Y X : ℕ)
    (cov :
      let u := ((List.range W).map (fun i => i^4)).foldr
        (fun q v => ((1:ℕ) <<< q) ||| v) (0 : ℕ)
      let r := ((List.range Z).map (fun i => c*i^2)).foldr
        (fun q v => (u <<< q) ||| v) (0 : ℕ)
      let s := ((List.range Y).map (fun i => b*i^2)).foldr
        (fun q v => (r <<< q) ||| v) (0 : ℕ)
      let t := ((List.range X).map (fun i => a*i^2)).foldr
        (fun q v => (s <<< q) ||| v) (0 : ℕ)
      t &&& (2^(M+1)-1) = 2^(M+1)-1)
    (n : ℕ) (hn : n ≤ M) :
    ∃ w x y z : ℕ, w^4 + a*x^2 + b*y^2 + c*z^2 = n := by
  dsimp only at cov
  have bit := congrArg (fun v : ℕ => v.testBit n) cov
  have lt : n < M+1 := by omega
  simp only [Nat.testBit_and, Nat.testBit_two_pow_sub_one, lt, decide_true,
    Bool.and_true] at bit
  obtain ⟨x, p, hx, bx⟩ := layer bit
  obtain ⟨y, q, hy, by'⟩ := layer bx
  obtain ⟨z, r, hz, bz⟩ := layer by'
  obtain ⟨w, j, hw, bw⟩ := layer bz
  have hj := bit_one bw
  exact ⟨w, x, y, z, by omega⟩


end OMA.R_oeis_a270969_R2.ShiftCheck.BaseSmall

namespace OMA.R_oeis_a270969_R2.ShiftCheck

def Triple : Prop := ∀ c a b d z : ℕ, (c = 11 ∨ c = 12 ∨ c = 13) →
    8 ≤ z → a < 28000000 → b < 56000000 → d < 84000000 →
    (a%16 = 1 ∨ a%16 = 2 ∨ a%16 = 3 ∨ a%16 = 4 ∨ a%16 = 6 ∨
      a%16 = 9 ∨ a%16 = 10 ∨ a%16 = 11 ∨ a%16 = 12) →
    a%16 = b%16 → a%16 = d%16 → b = a + 8*c*(z-2) → d + a + 32*c = 2*b →
    ∃ w x y u : ℕ, w^4 + x^2 + 2*y^2 + c*u^2 = a + c*z^2

private def Allowed16 (r : ℕ) : Prop :=
  r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=6 ∨ r=9 ∨ r=10 ∨ r=11 ∨ r=12

private instance (r : ℕ) : Decidable (Allowed16 r) := by
  unfold Allowed16
  infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem pick16 : ∀ c : Fin 14, (11 ≤ c.val) → ∀ r : Fin 16, ∃ j : Fin 3,
    2 ∣ c.val*j.val ∧ Allowed16 ((r.val + 64 - c.val*j.val^2)%16) := by
  decide +kernel

private theorem selectZ (c n j : ℕ) (hc : 11 ≤ c) (hc' : c ≤ 13)
    (hj : j ≤ 2) (hn : 2000 < n) :
    ∃ z : ℕ, 8 ≤ z ∧ z%4=j ∧ c*z^2 ≤ n ∧ n < c*(z+4)^2 := by
  have hex : ∃ i : ℕ, n < c*(4*i+j)^2 := by
    refine ⟨n+1,?_⟩
    have hm := Nat.mul_le_mul (show 1 ≤ c by omega)
      (Nat.pow_le_pow_left (show n+1 ≤ 4*(n+1)+j by omega) 2)
    nlinarith
  let k := Nat.find hex
  have hmax : n < c*(4*k+j)^2 := Nat.find_spec hex
  have hk : 3 ≤ k := by
    by_contra! h
    have hm := Nat.mul_le_mul hc' (Nat.pow_le_pow_left (show 4*k+j ≤ 10 by omega) 2)
    omega
  refine ⟨4*(k-1)+j, by omega, by omega, ?_, ?_⟩
  · exact Nat.le_of_not_gt (Nat.find_min hex (show k-1 < k by omega))
  · rwa [show 4*(k-1)+j+4=4*k+j by omega]

private theorem selected_mod (c n z j a : ℕ) (hc : c ≤ 13) (hj : j ≤ 2)
    (hz : z%4=j) (hpar : 2 ∣ c*j) (ha : a+c*z^2=n) :
    a%16 = (n%16 + 64 - c*j^2)%16 ∧ 2 ∣ c*z := by
  have hjc := Nat.mul_le_mul hc (Nat.pow_le_pow_left hj 2)
  let k := z/4
  have he : z = 4*k+j := by unfold k; omega
  obtain ⟨r,hr⟩ := hpar
  have hp : c*z^2 = c*j^2 + 16*(c*k^2+r*k) := by
    rw [he]
    calc
      _ = c*j^2 + 16*(c*k^2)+8*(c*j)*k := by ring
      _ = _ := by rw [hr]; ring
  have ht : c*z = 4*(c*k) + 2*r := by rw [he, ← hr]; ring
  omega

private theorem bounded_remainders (c n z a : ℕ) (hc : 11 ≤ c) (hc' : c ≤ 13)
    (hn : n < 982^4) (hz : 8 ≤ z) (ha : a+c*z^2=n) (hm : n < c*(z+4)^2)
    (hpar : 2 ∣ c*z) :
    ∃ b d : ℕ, a < 28000000 ∧ b < 56000000 ∧ d < 84000000 ∧
      a%16 = b%16 ∧ a%16 = d%16 ∧ b = a + 8*c*(z-2) ∧ d + a + 32*c = 2*b := by
  have hcz : c*z < 3499000 := by
    by_contra! h
    have hsq := Nat.pow_le_pow_left h 2
    have h₁ := Nat.mul_le_mul_left c (show c*z^2 ≤ 982^4 by omega)
    have h₂ := Nat.mul_le_mul_right (982^4) hc'
    nlinarith only [hsq,h₁,h₂]
  have ha' : a < 28000000 := by nlinarith only [hcz,ha,hm,hc']
  have e₂ : c*(z-2)+2*c=c*z := by
    rw [mul_comm 2 c, ← mul_add, Nat.sub_add_cancel (by omega)]
  have e₄ : c*(z-4)+4*c=c*z := by
    rw [mul_comm 4 c, ← mul_add, Nat.sub_add_cancel (by omega)]
  refine ⟨a+8*c*(z-2),a+16*c*(z-4),ha',?_⟩
  rw [mul_assoc 8 c (z-2),mul_assoc 16 c (z-4)]
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem first2000 (c n : ℕ) (hc : c=11 ∨ c=12 ∨ c=13) (hn : n ≤ 2000) :
    ∃ w x y z : ℕ, w^4 + x^2 + 2*y^2 + c*z^2 = n := by
  rcases hc with rfl|rfl|rfl
  · simpa only [one_mul] using BaseSmall.certify 1 2 11 2000 7 14 32 45 (by decide +kernel) n hn
  · simpa only [one_mul] using BaseSmall.certify 1 2 12 2000 7 14 32 45 (by decide +kernel) n hn
  · simpa only [one_mul] using BaseSmall.certify 1 2 13 2000 7 14 32 45 (by decide +kernel) n hn

theorem smallAll (h : Triple) (c n : ℕ) (hc : c=11 ∨ c=12 ∨ c=13) (hn:n < 982^4) :
    ∃ w x y u : ℕ, w^4 + x^2 + 2*y^2 + c*u^2 = n := by
  by_cases hsmall : n ≤ 2000
  · exact first2000 c n hc hsmall
  have hc₁ : 11 ≤ c := by omega
  have hc₂ : c ≤ 13 := by omega
  obtain ⟨j,hpar,hr⟩ := pick16 ⟨c,by omega⟩ hc₁ ⟨n%16, by omega⟩
  have hj : j.val ≤ 2 := by omega
  obtain ⟨z,hz,hmod,hlo,hhi⟩ := selectZ c n j.val hc₁ hc₂ hj (by omega)
  let a := n-c*z^2
  have ha : a+c*z^2=n := Nat.sub_add_cancel hlo
  obtain ⟨hres,heven⟩ := selected_mod c n z j.val a hc₂ hj hmod hpar ha
  obtain ⟨b,d,ha',hb,hd,hab,had,eb,ed⟩ := bounded_remainders c n z a hc₁ hc₂ hn hz ha hhi heven
  have hg : Allowed16 (a%16) := by rw [hres]; exact hr
  rw [← ha]
  exact h c a b d z hc hz ha' hb hd hg hab had eb ed


end OMA.R_oeis_a270969_R2.ShiftCheck

namespace OMA.R_oeis_a270969_R2.ShiftCheck

theorem triple_of_cover (cover : ∀ r : ℕ, Residue r → Sieve.Cover r) (hap : AP) : Triple := by
  intro c a b d z hc hz ha hb hd hr hab had he hf
  have hcA := cover _ hr (a/16) (by omega)
  have hcB := cover _ hr (b/16) (by omega)
  have hcD := cover _ hr (d/16) (by omega)
  rcases hcA with ⟨w, x, y, h⟩ | hA
  · exact ⟨w, x, y, z, by omega⟩
  rcases hcB with ⟨w, x, y, h⟩ | hB
  · refine ⟨w, x, y, z-4, ?_⟩
    have hq : w^4 + x^2 + 2*y^2 = b := by omega
    rw [hq, he]
    obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le (show 8 ≤ z from hz)
    rw [hu, show 8+u-2 = 6+u by omega, show 8+u-4 = 4+u by omega]
    ring
  rcases hcD with ⟨w, x, y, h⟩ | hD
  · refine ⟨w, x, y, z-8, ?_⟩
    have hq : w^4 + x^2 + 2*y^2 = d := by omega
    rw [hq]
    obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le (show 8 ≤ z from hz)
    rw [hu, show 8+u-2 = 6+u by omega] at he
    rw [hu, show 8+u-8 = u by omega]
    nlinarith [hf, he]
  have hmul : 8*c*(z-2) = 8*(c*(z-2)) := Nat.mul_assoc _ _ _
  have H := hap c (a%16) (a/16) (b/16) (d/16) z hc hr hz (by omega) (by omega)
    (by omega) hA hB hD (by omega) (by omega)
  rw [show 16*(a/16) + a%16 = a by omega] at H
  exact H

theorem h3_of_all (ha : AP) (hcover : ∀ r : ℕ, Residue r → Sieve.Cover r) : H3 := by
  apply h3_iff.mpr
  intro c hc n hn _
  exact smallAll (triple_of_cover hcover ha) c n hc hn

end OMA.R_oeis_a270969_R2.ShiftCheck

namespace OMA.R_oeis_a270969_R2

theorem proveH3 : H3 := ShiftCheck.h3_of_all ShiftCheck.ap ShiftCheck.Sieve.allCover

end OMA.R_oeis_a270969_R2

theorem OMA.solutionH3 : OMA.R_oeis_a270969_R2.H3 := OMA.R_oeis_a270969_R2.proveH3
end

section
-- Step oeis-a270969.R2.H4 of the weighted conjecture in OEIS A270969
-- Credit: @YhuiYin

namespace A270969H4Data

structure Gram where
  a : ℤ
  b : ℤ
  c : ℤ
  u : ℤ
  v : ℤ
  w : ℤ

namespace Gram
abbrev Pt := ℤ × ℤ × ℤ
def ev (g : Gram) (X : Pt) : ℤ :=
  g.a*X.1^2 + g.b*X.2.1^2 + g.c*X.2.2^2 +
    2*g.u*X.1*X.2.1 + 2*g.v*X.1*X.2.2 + 2*g.w*X.2.1*X.2.2
def det (g : Gram) := g.a*g.b*g.c + 2*g.u*g.v*g.w - g.a*g.w^2 - g.b*g.v^2 - g.c*g.u^2
def cost (g : Gram) := 3*g.a + 2*g.b + g.c
def pos (g : Gram) := ∀ X : Pt, g.ev X ≤ 0 → X = 0

structure Has (m n r D : ℤ) (g : Gram) : Prop where
  pos : g.pos
  det : g.det = D
  pair : ∃ X Y : Pt, g.ev X = m ∧ g.ev Y = n ∧ g.ev (X+Y) = m+n+2*r

variable {m n r D : ℤ} {g : Gram}

theorem pos_of_minors (ha : 0 < g.a) (hb : 0 < g.a*g.b-g.u^2) (hd : 0 < g.det) :
    g.pos := by
  rintro ⟨x,y,z⟩ h
  let B := g.a*g.b-g.u^2
  have hB : 0 < B := hb
  have e : g.a*B * g.ev (x,y,z) =
      B * (g.a*x+g.u*y+g.v*z)^2 +
      (B*y+(g.a*g.w-g.u*g.v)*z)^2 + g.a*g.det*z^2 := by
    simp only [ev,B,det]
    ring
  have hle := mul_nonpos_of_nonneg_of_nonpos (mul_pos ha hB).le h
  rw [e] at hle
  have h₁ := mul_nonneg hB.le (sq_nonneg (g.a*x+g.u*y+g.v*z))
  have h₂ := sq_nonneg (B*y+(g.a*g.w-g.u*g.v)*z)
  have hz : z = 0 := by
    by_contra hne
    have ht := mul_pos (mul_pos ha hd) (sq_pos_of_ne_zero hne)
    linarith only [h₁,h₂,ht,hle]
  subst z
  simp only [mul_zero,add_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true] at hle
  have hy : y = 0 := by
    by_contra hne
    have ht := sq_pos_of_ne_zero (mul_ne_zero hB.ne' hne)
    linarith only [mul_nonneg hB.le (sq_nonneg (g.a*x+g.u*y)),ht,hle]
  subst y
  have hx : x = 0 := by
    by_contra hne
    have ht := mul_pos ha (sq_pos_of_ne_zero hne)
    simp [ev] at h
    linarith only [ht,h]
  subst x
  rfl

theorem initial {a b c u v w : ℤ} (ha : 0<a) (hb : 0<a*b-u^2)
    (hd : a*b*c+2*u*v*w-a*w^2-b*v^2-c*u^2 = D) (hD : 0<D) :
    Has a b u D ⟨a,b,c,u,v,w⟩ := by
  refine ⟨pos_of_minors ha hb (by dsimp [Gram.det]; omega), hd, (1,0,0), (0,1,0), ?_⟩
  simp [ev]

theorem Has.positive (h : Has m n r D g) : 0<g.a ∧ 0<g.b ∧ 0<g.c := by
  have h₁ := mt (h.pos (1,0,0)) (by decide)
  have h₂ := mt (h.pos (0,1,0)) (by decide)
  have h₃ := mt (h.pos (0,0,1)) (by decide)
  simp [ev] at h₁ h₂ h₃
  exact ⟨h₁,h₂,h₃⟩

theorem Has.move (h : Has m n r D g) (g' : Gram) (f i : Pt → Pt)
    (hf : ∀ x, g'.ev x = g.ev (f x))
    (hd : g'.det = g.det)
    (h₁ : ∀ x, f x = 0 → x = 0)
    (h₂ : ∀ x, f (i x) = x)
    (h₃ : ∀ x y, f (i x + i y) = x+y) : Has m n r D g' := by
  refine ⟨fun x hx => h₁ x (h.pos _ (by rwa [← hf])),hd.trans h.det,?_⟩
  obtain ⟨x,y,hx,hy,hxy⟩ := h.pair
  refine ⟨i x,i y,?_⟩
  rw [hf,hf,hf,h₂,h₂,h₃,hx,hy,hxy]; simp

theorem Has.swap₁₂ (h : Has m n r D g) :
    Has m n r D ⟨g.b,g.a,g.c,g.u,g.w,g.v⟩ := by
  apply h.move _ (fun x => (x.2.1,x.1,x.2.2)) (fun x => (x.2.1,x.1,x.2.2))
  · intro x; dsimp [ev]; ring
  · dsimp [Gram.det]; ring
  · rintro ⟨x,y,z⟩ h'; simp at h' ⊢; exact ⟨h'.2.1,h'.1,h'.2.2⟩
  · intro x; rfl
  · intro x y; rfl

theorem Has.swap₂₃ (h : Has m n r D g) :
    Has m n r D ⟨g.a,g.c,g.b,g.v,g.u,g.w⟩ := by
  apply h.move _ (fun x => (x.1,x.2.2,x.2.1)) (fun x => (x.1,x.2.2,x.2.1))
  · intro x; dsimp [ev]; ring
  · dsimp [Gram.det]; ring
  · rintro ⟨x,y,z⟩ h'; simp at h' ⊢; exact ⟨h'.1,h'.2.2,h'.2.1⟩
  · intro x; rfl
  · intro x y; rfl

def add₂ (g : Gram) (k : ℤ) : Gram :=
  ⟨g.a,g.b+2*k*g.u+k^2*g.a,g.c,g.u+k*g.a,g.v,g.w+k*g.v⟩

def add₃ (g : Gram) (k l : ℤ) : Gram :=
  ⟨g.a,g.b,g.c+2*k*g.v+2*l*g.w+k^2*g.a+l^2*g.b+2*k*l*g.u,
    g.u,g.v+k*g.a+l*g.u,g.w+k*g.u+l*g.b⟩

theorem Has.shift₂ (h : Has m n r D g) (k : ℤ) :
    Has m n r D (g.add₂ k) := by
  apply h.move _ (fun x => (x.1+k*x.2.1,x.2.1,x.2.2)) (fun x => (x.1-k*x.2.1,x.2.1,x.2.2))
  · intro x; dsimp [ev,add₂]; ring
  · dsimp [Gram.det,add₂]; ring
  · rintro ⟨x,y,z⟩ h'; simp at h' ⊢
    obtain ⟨h₁,rfl,rfl⟩ := h'; simp_all
  · rintro ⟨x,y,z⟩; simp
  · rintro ⟨x,y,z⟩ ⟨a,b,c⟩; simp; ring

theorem Has.shift₃ (h : Has m n r D g) (k l : ℤ) :
    Has m n r D (g.add₃ k l) := by
  apply h.move _ (fun x => (x.1+k*x.2.2,x.2.1+l*x.2.2,x.2.2))
    (fun x => (x.1-k*x.2.2,x.2.1-l*x.2.2,x.2.2))
  · intro x; dsimp [ev,add₃]; ring
  · dsimp [Gram.det,add₃]; ring
  · rintro ⟨x,y,z⟩ h'; simp at h' ⊢
    obtain ⟨h₁,h₂,rfl⟩ := h'; simp_all
  · rintro ⟨x,y,z⟩; simp
  · rintro ⟨x,y,z⟩ ⟨a,b,c⟩; simp; constructor <;> ring


theorem nearest (x M : ℤ) (hp : 0 < M) :
    ∃ k : ℤ, -M ≤ 2*(x+k*M) ∧ 2*(x+k*M) ≤ M := by
  have h₁ := Int.emod_lt_of_pos x hp
  have h₂ := Int.emod_nonneg x hp.ne'
  have h₃ := Int.emod_add_ediv_mul x M
  by_cases h : 2*(x%M) ≤ M
  · refine ⟨-(x/M),?_⟩
    rw [neg_mul]
    omega
  · refine ⟨-(x/M)-1,?_⟩
    rw [sub_mul,neg_mul,one_mul]
    omega

theorem sqBound {x A : ℤ} (h : -A ≤ 2*x ∧ 2*x ≤ A) :
    4*x^2 ≤ A^2 := by
  linarith only [mul_nonneg (show 0 ≤ A+2*x by omega) (show 0 ≤ A-2*x by omega)]

theorem minimize (h : Has m n r D g) :
    ∃ q : Gram, Has m n r D q ∧ ∀ t : Gram, Has m n r D t → q.cost ≤ t.cost := by
  classical
  let P (k : ℕ) := ∃ t : Gram, Has m n r D t ∧ t.cost.toNat = k
  have ex : ∃ k : ℕ, P k := ⟨_,g,h,rfl⟩
  obtain ⟨q,hq,e⟩ := Nat.find_spec ex
  refine ⟨q,hq,?_⟩
  intro t ht
  have hle := Nat.find_min' ex (m:=t.cost.toNat) ⟨t,ht,rfl⟩
  rw [← e] at hle
  obtain ⟨ha,hb,hc⟩ := ht.positive
  unfold cost at hle ⊢
  omega

structure Reduced (q : Gram) (D : ℤ) : Prop where
  a : 0 < q.a
  ab : q.a ≤ q.b
  bc : q.b ≤ q.c
  u : -q.a ≤ 2*q.u ∧ 2*q.u ≤ q.a
  v : -q.a ≤ 2*q.v ∧ 2*q.v ≤ q.a
  w : -q.b ≤ 2*q.w ∧ 2*q.w ≤ q.b
  bound : 3*q.a*q.b*q.c ≤ 8*D

theorem reduce (h : Has m n r D g) :
    ∃ q : Gram, Has m n r D q ∧ Reduced q D := by
  obtain ⟨q,hq,low⟩ := minimize h
  obtain ⟨ha,hb,hc⟩ := hq.positive
  have hab : q.a ≤ q.b := by
    have H := low _ hq.swap₁₂
    dsimp [cost] at H
    omega
  have hbc : q.b ≤ q.c := by
    have H := low _ hq.swap₂₃
    dsimp [cost] at H
    omega
  have hu : -q.a ≤ 2*q.u ∧ 2*q.u ≤ q.a := by
    have X := low _ (hq.shift₂ 1)
    have Y := low _ (hq.shift₂ (-1))
    norm_num [cost,add₂] at X Y
    omega
  have hv : -q.a ≤ 2*q.v ∧ 2*q.v ≤ q.a := by
    have X := low _ (hq.shift₃ 1 0)
    have Y := low _ (hq.shift₃ (-1) 0)
    norm_num [cost,add₃] at X Y
    omega
  have hw : -q.b ≤ 2*q.w ∧ 2*q.w ≤ q.b := by
    have X := low _ (hq.shift₃ 0 1)
    have Y := low _ (hq.shift₃ 0 (-1))
    norm_num [cost,add₃] at X Y
    omega
  refine ⟨q,hq,ha,hab,hbc,hu,hv,hw,?_⟩
  let B := q.a*q.b-q.u^2
  have ha₂ : q.a^2 ≤ q.a*q.b := by rw [sq]; exact mul_le_mul_of_nonneg_left hab ha.le
  have hB₃ : 3*q.a*q.b ≤ 4*B := by dsimp [B]; linarith only [sqBound hu,ha₂]
  have hB : 0<B := by linarith only [hB₃, mul_pos ha hb]
  obtain ⟨l,hl⟩ := nearest (q.a*q.w-q.u*q.v) B hB
  obtain ⟨k,hk⟩ := nearest (q.v+l*q.u) q.a ha
  let t := q.add₃ k l
  have htc : q.c ≤ t.c := by
    have X := low _ (hq.shift₃ k l)
    dsimp [t,cost,add₃] at X ⊢
    omega
  have hV : 4*t.v^2 ≤ q.a^2 := by
    rw [show t.v = q.v+l*q.u+k*q.a by dsimp [t,add₃]; ring]
    exact sqBound hk
  have hW : 4*(q.a*t.w-q.u*t.v)^2 ≤ B^2 := by
    rw [show q.a*t.w-q.u*t.v = q.a*q.w-q.u*q.v+l*B by dsimp [t,add₃,B]; ring]
    exact sqBound hl
  have eq : q.a*D = B*(q.a*t.c-t.v^2)-(q.a*t.w-q.u*t.v)^2 := by
    rw [← (hq.shift₃ k l).det]
    dsimp [Gram.det,B,t,add₃]
    ring
  have hAC : q.a*q.b ≤ q.a*q.c := mul_le_mul_of_nonneg_left hbc ha.le
  have hBA : B ≤ q.a*q.c := by unfold B; linarith only [hAC,sq_nonneg q.u]
  have h2 : B*q.c ≤ 2*D := by
    apply le_of_mul_le_mul_left _ ha
    linarith only [eq, hW, mul_le_mul_of_nonneg_left hV hB.le,
      mul_le_mul_of_nonneg_left (ha₂.trans hAC) hB.le,
      mul_le_mul_of_nonneg_left hBA hB.le,
      mul_le_mul_of_nonneg_left htc (mul_pos ha hB).le]
  linarith only [h2,mul_le_mul_of_nonneg_right hB₃ hc.le]



theorem pair_minor (h : Has m n r D g) :
    ∃ x y z X Y Z : ℤ, g.ev (x,y,z) = m ∧ g.ev (X,Y,Z) = n ∧
      g.a*x*X+g.b*y*Y+g.c*z*Z+g.u*(x*Y+y*X)+g.v*(x*Z+z*X)+g.w*(y*Z+z*Y) = r := by
  obtain ⟨⟨x,y,z⟩,⟨X,Y,Z⟩,hm,hn,hr⟩ := h.pair
  refine ⟨x,y,z,X,Y,Z,hm,hn,?_⟩
  simp only [ev,Prod.fst_add,Prod.snd_add] at hm hn hr
  linarith only [hr,hm,hn]

theorem reduced3 (hq : Has m n r 3 g) (hr : Reduced g 3) :
    g = ⟨1,1,3,0,0,0⟩ ∨ g = ⟨1,2,2,0,0,1⟩ ∨ g = ⟨1,2,2,0,0,-1⟩ := by
  have hdet := hq.det
  rcases g with ⟨a,b,c,u,v,w⟩
  rcases hr with ⟨ha,hab,hbc,hu,hv,hw,h⟩
  simp only [det] at *
  have hb : b ≤ 2 := by
    by_contra! hn
    have h₁ := mul_le_mul_of_nonneg_right (show (3:ℤ)*1 ≤ 3*a by omega)
      (show 0 ≤ b by omega)
    have h₂ := mul_le_mul_of_nonneg_right (show 9 ≤ 3*a*b by omega) (show 0 ≤ c by omega)
    omega
  have ea : a = 1 := by
    by_contra hn
    have ea : a = 2 := by omega
    have eb : b = 2 := by omega
    subst a b
    have ec : c = 2 := by omega
    subst c
    have : 2*(4+u*v*w-w^2-v^2-u^2)=3 := by linarith only [hdet]
    omega
  subst a
  have eu : u = 0 := by omega
  have ev : v = 0 := by omega
  subst u v
  rcases (show b=1 ∨ b=2 by omega) with rfl | rfl
  · have ew : w = 0 := by omega
    subst w
    have ec : c = 3 := by norm_num at hdet; omega
    subst c
    exact .inl rfl
  · rcases (show w=1 ∨ w=0 ∨ w= -1 by omega) with rfl | rfl | rfl
    · have ec : c = 2 := by norm_num at hdet; omega
      subst c
      exact .inr (.inl rfl)
    · norm_num at hdet
      omega
    · have ec : c = 2 := by norm_num at hdet; omega
      subst c
      exact .inr (.inr rfl)

theorem nonsq3 (t : ℤ) : t^2%3 ≠ 2 := by
  rw [pow_two,Int.mul_emod]
  rcases (show t%3=0 ∨ t%3=1 ∨ t%3=2 by omega) with h|h|h <;> rw [h] <;> decide

theorem exclude3 {s : ℤ} (hs : s=1 ∨ s= -1)
    (h : Has m n r 3 ⟨1,2,2,0,0,s⟩) (hm : (m*n-r^2)%3 = 1) : False := by
  obtain ⟨x,y,z,X,Y,Z,hx,hy,he⟩ := pair_minor h
  let S := (x*Y-y*X)-s*(x*Z-z*X)
  let T := (x*Y-y*X)^2+(x*Z-z*X)^2+(y*Z-z*Y)^2
  have e : m*n-r^2+S^2 = 3*T := by
    rw [← hx,← hy,← he]
    rcases hs with rfl | rfl <;> dsimp [ev,S,T] <;> ring
  have ht := nonsq3 S
  omega

end Gram

theorem det3_cover (a b c u v w : ℤ) (ha : 0 < a) (hB : 0 < a*b-u^2)
    (hd : a*b*c + 2*u*v*w - a*w^2 - b*v^2 - c*u^2 = 3)
    (hmod : (a*b-u^2)%3 = 1) : ∃ x y z : ℤ, x^2 + y^2 + 3*z^2 = a := by
  obtain ⟨g,hg,hr⟩ := Gram.reduce (Gram.initial ha hB hd (by decide))
  rcases Gram.reduced3 hg hr with rfl | rfl | rfl
  · obtain ⟨⟨x,y,z⟩,_,hx,_⟩ := hg.pair
    exact ⟨x,y,z,by simpa [Gram.ev] using hx⟩
  · exact (Gram.exclude3 (.inl rfl) hg hmod).elim
  · exact (Gram.exclude3 (.inr rfl) hg hmod).elim

end A270969H4Data

/-! A uniform auxiliary-prime construction for the integral lattice of
determinant three. Only the residue 8 n² - 1 modulo 24 n is needed. -/

namespace A270969H4Data

theorem aux_prime_three {n : ℕ} (hn : 0 < n) (h3 : ¬ 3 ∣ n) :
    ∃ q : ℕ, n < q ∧ q.Prime ∧ 8*n ∣ q+1 ∧ q%3=1 := by
  have h8n : 1 ≤ 8*n*n := by
    have : 0 < 8*n*n := by positivity
    omega
  have hc : (8*n*n-1).Coprime (8*n) :=
    Nat.Coprime.of_dvd_right (dvd_mul_right (8*n) n)
      ((Nat.coprime_self_sub_left h8n).mpr (by simp))
  have hu : (8*n*n-1)%3=1 := by
    have he : (8*n*n)%3=2 := by
      rw [Nat.mul_mod, Nat.mul_mod 8 n]
      rcases (show n%3=1 ∨ n%3=2 by omega) with h|h <;> rw [h]
    omega
  have hc3 : (8*n*n-1).Coprime 3 :=
    (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)).symm
  obtain ⟨q,hq,hprime,he⟩ := Nat.forall_exists_prime_gt_and_modEq n
    (q:=8*n*3) (by positivity) (hc.mul_right hc3)
  refine ⟨q,hq,hprime,?_,?_⟩
  · have hd := (he.add_right 1).dvd_iff (dvd_mul_right (8*n) 3)
    exact hd.mpr (by rw [Nat.sub_add_cancel h8n]; exact dvd_mul_right _ _)
  · exact Eq.trans (he.of_dvd (dvd_mul_left 3 (8*n))) hu

/-- Every divisor of q+1 is a quadratic residue at a prime q ≡ 7 (mod 8).
For an odd prime divisor, the reciprocity sign cancels the character of -1. -/
theorem square_of_dvd_succ {q : ℕ} [Fact q.Prime] (hq : q%8=7)
    (n : ℕ) (hd : n ∣ q+1) : IsSquare (n : ZMod q) := by
  induction n using Nat.recOnMul with
  | zero => simp
  | one => simp
  | mul a b ha hb =>
    rw [Nat.cast_mul]
    exact (ha ((dvd_mul_right a b).trans hd)).mul (hb ((dvd_mul_left b a).trans hd))
  | prime p hp =>
    have : Fact p.Prime := ⟨hp⟩
    have hnq : q ≠ 2 := by omega
    rcases hp.eq_two_or_odd with rfl|hp2
    · rw [Nat.cast_ofNat]
      exact (ZMod.exists_sq_eq_two_iff hnq).mpr (.inr hq)
    have hm : (q : ZMod p) = -1 := by
      have e := (ZMod.natCast_eq_zero_iff (q+1) p).mpr hd
      rw [Nat.cast_add, Nat.cast_one] at e
      exact eq_neg_of_add_eq_zero_left e
    rcases (show p%4=1 ∨ p%4=3 by omega) with h4|h4
    · rw [← ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one h4 hnq, hm]
      exact ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
    · have hne : q ≠ p := by
        intro h
        subst q
        rw [ZMod.natCast_self] at hm
        exact one_ne_zero (neg_eq_zero.mp hm.symm)
      rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three
        (show q%4=3 by omega) h4 hne, hm, ZMod.exists_sq_eq_neg_one_iff]
      omega

theorem square_neg_three {q : ℕ} [Fact q.Prime] (hq : q%8=7) (hq3 : q%3=1) :
    IsSquare (-3 : ZMod q) := by
  have h : legendreSym q (-3) = 1 := by
    rw [jacobiSym.legendreSym.to_jacobiSym,
      jacobiSym.mod_right (-3) (Nat.odd_iff.mpr (by omega : q%2=1))]
    have he : q % (4*(-3:ℤ).natAbs) = 7 := by norm_num; omega
    rw [he]
    norm_num
  have hk : IsSquare (((-3 : ℤ) : ZMod q)) := by
    by_contra hbad
    have hne := (legendreSym.eq_neg_one_iff q).mpr hbad
    omega
  simpa using hk

theorem det_three_data {n : ℕ} (hn : 0 < n) (h3 : ¬ 3 ∣ n) :
    ∃ b c h : ℤ, 0 < (n:ℤ)*b-1 ∧
      (n:ℤ)*b*c - (n:ℤ)*h^2 - c = 3 ∧ ((n:ℤ)*b-1)%3 = 1 := by
  obtain ⟨q, hqn, hp, hd, hq3⟩ := aux_prime_three hn h3
  have : Fact q.Prime := ⟨hp⟩
  have hq8 : q%8=7 := by have := (dvd_mul_right 8 n).trans hd; omega
  have hdn : n ∣ q+1 := (dvd_mul_left n 8).trans hd
  have hs := (square_neg_three hq8 hq3).div (square_of_dvd_succ hq8 n hdn)
  obtain ⟨t, ht⟩ := hs
  have hnq : (n:ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => (Nat.not_le.mpr hqn) (Nat.le_of_dvd hn h)
  have hdiv : q ∣ 3+n*t.val^2 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
      ZMod.natCast_zmod_val, Nat.cast_ofNat, pow_two, ← ht]
    field_simp
    ring
  obtain ⟨b, hb⟩ := hdn
  obtain ⟨c, hc⟩ := hdiv
  have hb' : (q:ℤ)+1 = (n:ℤ)*b := by exact_mod_cast hb
  have hc' : 3+(n:ℤ)*(t.val:ℤ)^2 = (q:ℤ)*c := by exact_mod_cast hc
  refine ⟨b, c, t.val, by omega, ?_, by omega⟩
  rw [← hb']
  linarith


end A270969H4Data

/-! Transfer from x²+y²+3z² at 10m to the two ternaries of determinant 30.
Only 125 residue triples at 5 are needed. -/

namespace A270969H4Data

def H4Rep (m : ℤ) : Prop :=
  (∃ x y z : ℤ, 2*x^2 + 3*y^2 + 5*z^2 = m) ∨
  (∃ u v t : ℤ, u^2 + v^2 + 30*t^2 = m)

private lemma even_sq (x : ℤ) : x^2 % 2 = x % 2 := by
  rw [pow_two, Int.mul_emod]
  rcases (show x%2=0 ∨ x%2=1 by omega) with e|e <;> rw [e] <;> decide

private theorem to_F (m x y z : ℤ) (he : x^2+y^2+3*z^2 = 10*m)
    (hz : z%2=0) (hxy : x%2=y%2) (h : 5 ∣ x+y) (k : 5 ∣ x+z) : H4Rep m := by
  obtain ⟨a, ha⟩ : (10:ℤ) ∣ x-y-3*z := by omega
  obtain ⟨b, hb⟩ : (10:ℤ) ∣ x-y+2*z := by omega
  obtain ⟨c, hc⟩ : (10:ℤ) ∣ x+y := by omega
  left
  refine ⟨a,b,c,?_⟩
  have hmul : 100*(2*a^2+3*b^2+5*c^2)=100*m := by
    calc
      _ = 2*(10*a)^2+3*(10*b)^2+5*(10*c)^2 := by ring
      _ = 10*(x^2+y^2+3*z^2) := by rw [←ha,←hb,←hc]; ring
      _ = 100*m := by rw [he]; ring
  omega

private theorem to_G (m x y z : ℤ) (he : x^2+y^2+3*z^2 = 10*m)
    (hz : z%2=0) (hxy : x%2=y%2) (h : 5 ∣ x-3*y) (k : 5 ∣ z) : H4Rep m := by
  obtain ⟨a, ha⟩ : (10:ℤ) ∣ x-3*y := by omega
  obtain ⟨b, hb⟩ : (10:ℤ) ∣ 3*x+y := by omega
  obtain ⟨c, hc⟩ : (10:ℤ) ∣ z := by omega
  right
  refine ⟨a,b,c,?_⟩
  have hmul : 100*(a^2+b^2+30*c^2)=100*m := by
    calc
      _ = (10*a)^2+(10*b)^2+30*(10*c)^2 := by ring
      _ = 10*(x^2+y^2+3*z^2) := by rw [←ha,←hb,←hc]; ring
      _ = 100*m := by rw [he]; ring
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem choices5 : ∀ a b c : Fin 5,
    (((a.val:ℤ)^2+(b.val:ℤ)^2+3*(c.val:ℤ)^2)%5 = 0) →
    ((5:ℤ) ∣ (a.val:ℤ)+b.val ∨ 5 ∣ (a.val:ℤ)-b.val) ∧
      (5 ∣ (a.val:ℤ)+c.val ∨ 5 ∣ (a.val:ℤ)-c.val) ∨
    (5 ∣ (c.val:ℤ) ∧ (5 ∣ (a.val:ℤ)-3*b.val ∨ 5 ∣ (a.val:ℤ)+3*b.val)) := by
  decide +kernel

private theorem choices (x y z : ℤ) (he : (x^2+y^2+3*z^2)%5=0) :
    ((5 ∣ x+y ∨ 5 ∣ x-y) ∧ (5 ∣ x+z ∨ 5 ∣ x-z)) ∨
    (5 ∣ z ∧ (5 ∣ x-3*y ∨ 5 ∣ x+3*y)) := by
  let a : Fin 5 := ⟨(x%5).toNat, by omega⟩
  let b : Fin 5 := ⟨(y%5).toNat, by omega⟩
  let c : Fin 5 := ⟨(z%5).toNat, by omega⟩
  have ha : (a.val:ℤ) = x%5 := by dsimp [a]; omega
  have hb : (b.val:ℤ) = y%5 := by dsimp [b]; omega
  have hc : (c.val:ℤ) = z%5 := by dsimp [c]; omega
  have h := choices5 a b c
  rw [ha,hb,hc] at h
  have e := (((Int.mod_modEq x 5).pow 2).add ((Int.mod_modEq y 5).pow 2)).add
    (((Int.mod_modEq z 5).pow 2).mul_left 3)
  have s := h (by rw [e.eq]; exact he)
  clear h ha hb hc he e
  omega

private theorem transfer_even (m x y z : ℤ) (he : x^2+y^2+3*z^2 = 10*m)
    (hz : z%2=0) : H4Rep m := by
  have hx := even_sq x
  have hy := even_sq y
  have hzz := even_sq z
  have hxy : x%2=y%2 := by omega
  rcases choices x y z (by omega) with ⟨h|h,k|k⟩ | ⟨k,h|h⟩
  · exact to_F m x y z he hz hxy h k
  · exact to_F m x y (-z) (by rw [neg_sq]; exact he) (by omega) hxy h (by omega)
  · exact to_F m x (-y) z (by rw [neg_sq]; exact he) hz (by omega) (by omega) k
  · exact to_F m x (-y) (-z) (by simp only [neg_sq]; exact he)
      (by omega) (by omega) (by omega) (by omega)
  · exact to_G m x y z he hz hxy h k
  · exact to_G m x (-y) z (by rw [neg_sq]; exact he) hz (by omega) (by omega) k

private theorem transfer_aligned (m x y z : ℤ) (he : x^2+y^2+3*z^2 = 10*m)
    (hxz : x%4=z%4) : H4Rep m := by
  obtain ⟨a, ha⟩ : (2:ℤ) ∣ x+3*z := by omega
  obtain ⟨b, hb⟩ : (2:ℤ) ∣ x-z := by omega
  apply transfer_even m a y b _ (by omega)
  have hmul : 4*(a^2+y^2+3*b^2)=4*(10*m) := by
    calc
      _ = (2*a)^2+4*y^2+3*(2*b)^2 := by ring
      _ = 4*(x^2+y^2+3*z^2) := by rw [←ha,←hb]; ring
      _ = _ := by rw [he]
  omega

private theorem transfer_odd (m x y z : ℤ) (he : x^2+y^2+3*z^2 = 10*m)
    (hx : x%2=1) (hz : z%2=1) : H4Rep m := by
  by_cases h : x%4=z%4
  · exact transfer_aligned m x y z he h
  · exact transfer_aligned m (-x) y z (by rw [neg_sq]; exact he) (by omega)

theorem transfer_three_to_thirty (m x y z : ℤ) (he : x^2+y^2+3*z^2 = 10*m) :
    H4Rep m := by
  by_cases hz : z%2=0
  · exact transfer_even m x y z he hz
  have hx := even_sq x
  have hy := even_sq y
  have hzz := even_sq z
  by_cases h : x%2=1
  · exact transfer_odd m x y z he h (by omega)
  · exact transfer_odd m y x z (by rw [add_comm (y^2)]; exact he) (by omega) (by omega)


end A270969H4Data

namespace A270969H4Data

/-- Regularity of x²+y²+3z² away from multiples of three, proved without
invoking a local-global theorem. -/
theorem regular_three {n : ℕ} (hn : 0 < n) (h3 : ¬ 3 ∣ n) :
    ∃ x y z : ℤ, x^2+y^2+3*z^2=(n:ℤ) := by
  obtain ⟨b,c,h,hb,hd,hm⟩ := det_three_data hn h3
  apply det3_cover n b c 1 0 h (by omega)
  · simpa using hb
  · simpa using hd
  · simpa using hm

theorem H4_proof : ∀ m : ℕ, 0 < m → ¬ 3 ∣ m →
    (∃ x y z : ℤ, 2*x^2 + 3*y^2 + 5*z^2 = (m:ℤ)) ∨
    (∃ u v t : ℤ, u^2 + v^2 + 30*t^2 = (m:ℤ)) := by
  intro m hm h3
  obtain ⟨x,y,z,he⟩ := regular_three (n:=10*m) (by omega) (by omega)
  exact transfer_three_to_thirty m x y z (by simpa using he)


end A270969H4Data

theorem OMA.solutionH4 : OMA.R_oeis_a270969_R2.H4 := A270969H4Data.H4_proof
end

theorem OMA.solution : type_of% @OMA.S_oeis_a270969.main :=
  OMA.R_oeis_a270969_R2.main OMA.solutionH1 OMA.solutionH2 OMA.solutionH3 OMA.solutionH4
