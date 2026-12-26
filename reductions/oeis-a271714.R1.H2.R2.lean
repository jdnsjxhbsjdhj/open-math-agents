import OMAReductions.R_oeis_a271714_R1
import Mathlib

-- Reduction oeis-a271714.R1.H2.R2 of step oeis-a271714.R1.H2
-- Credit: @Genbox
-- Use the 5-12-13 triangle when 2w+x = y+3z. This slice is exactly a
-- ternary form in a cone. In particular it cannot cover n = 1 mod 8.
-- On other slices, factor the difference of two squares and diagonalize
-- the norm in the two pairs of variables.

namespace OMA.R_oeis_a271714_R1_H2_R2

private lemma quad_back (n : ℕ) (a b u v : ℤ)
    (hw : 0 < 2*a+u) (hx : 0 ≤ a-2*u) (hy : 0 ≤ b+3*v) (hz : 0 ≤ 3*b-v)
    (hu : 5 ∣ 2*a+u) (hv : 10 ∣ 3*b-v)
    (hn : 10*(n:ℤ) = 2*a^2 + b^2 + 2*u^2 + v^2)
    (hs : IsSquare ((5*a)^2 + (12*b)^2)) :
    ∃ w x y z : ℕ, 0 < w ∧ n = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) := by
  obtain ⟨w, ew⟩ := hu
  obtain ⟨z, ez⟩ := hv
  obtain ⟨r, hr⟩ := hs
  have hw' : 0 ≤ w := by omega
  have hx' : 0 ≤ a-2*w := by omega
  have hy' : 0 ≤ b-3*z := by omega
  have hz' : 0 ≤ z := by omega
  refine ⟨w.toNat, (a-2*w).toNat, (b-3*z).toNat, z.toNat, by omega, ?_, r.natAbs, ?_⟩
  · apply Int.ofNat_inj.mp
    simp only [Nat.cast_add, Nat.cast_pow, Int.toNat_of_nonneg hw', Int.toNat_of_nonneg hx',
      Int.toNat_of_nonneg hy', Int.toNat_of_nonneg hz']
    rw [show u = 5*w-2*a by omega, show v = 3*b-10*z by omega] at hn
    linarith only [hn]
  · apply Int.ofNat_inj.mp
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow,
      Int.toNat_of_nonneg hw', Int.toNat_of_nonneg hx', Int.toNat_of_nonneg hy',
      Int.toNat_of_nonneg hz', Int.natCast_natAbs, ← sq, sq_abs]
    linarith only [hr]


private lemma quad_five (N X Y Z : ℕ) (h : 5*N = X^2+Y^2+Z^2) :
    ∃ s t u : ℕ, N = s^2+t^2+5*u^2 := by
  have inv (x y z : ℤ) (hn : 5 * (N:ℤ) = x^2+y^2+z^2)
      (hz : (z : ZMod 5) = 0) (hd : (x : ZMod 5) + 2*y = 0) :
      ∃ s t u : ℕ, N = s^2+t^2+5*u^2 := by
    have hs : (5:ℤ) ∣ x+2*y := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
      push_cast
      exact hd
    have ht : (5:ℤ) ∣ 2*x-y := by omega
    obtain ⟨s, es⟩ := hs
    obtain ⟨t, et⟩ := ht
    obtain ⟨u, eu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp hz
    refine ⟨s.natAbs, t.natAbs, u.natAbs, ?_⟩
    apply Int.ofNat_inj.mp
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Int.natCast_natAbs, sq_abs]
    rw [eu] at hn
    norm_num at hn
    linarith only [hn, congrArg (fun a : ℤ => a^2) es, congrArg (fun a : ℤ => a^2) et]
  have choose (x y z : ℤ) (hn : 5 * (N:ℤ) = x^2+y^2+z^2)
      (hz : (z : ZMod 5) = 0) :
      ∃ s t u : ℕ, N = s^2+t^2+5*u^2 := by
    have zero := congrArg (fun a : ℤ => (a : ZMod 5)) hn
    simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_add, Int.cast_pow,
      show (5 : ZMod 5) = 0 by decide, zero_mul, hz, zero_pow (by decide : 2 ≠ 0), add_zero] at zero
    have signs : ∀ a b : ZMod 5, a^2 + b^2 = 0 → a+2*b = 0 ∨ a+2*(-b) = 0 := by decide
    rcases signs _ _ zero.symm with hp | hm
    · exact inv x y z hn hz hp
    · exact inv x (-y) z (by simpa only [neg_sq] using hn) hz (by simpa only [Int.cast_neg] using hm)
  have hn : 5 * (N:ℤ) = (X:ℤ)^2+(Y:ℤ)^2+(Z:ℤ)^2 := by exact_mod_cast h
  have zero := congrArg (fun a : ℤ => (a : ZMod 5)) hn
  simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_add, Int.cast_pow,
    show (5 : ZMod 5) = 0 by decide, zero_mul] at zero
  have test : ∀ a b c : ZMod 5, a^2+b^2+c^2 = 0 → a = 0 ∨ b = 0 ∨ c = 0 := by decide
  rcases test _ _ _ zero.symm with hx | hy | hz
  · exact choose Y Z X (by linarith only [hn]) hx
  · exact choose Z X Y (by linarith only [hn]) hy
  · exact choose X Y Z hn hz


private lemma quad_ordered (s t u : ℕ) (ht : t ≤ s) (hu : u ≤ s)
    (hp : 0 < s^2+t^2+5*u^2) :
    ∃ w x y z : ℕ, 0 < w ∧ 3*(s^2+t^2+5*u^2) = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) := by
  by_cases hw : u < s + t
  · refine ⟨s+t-u, s-t+2*u, t+3*u, s-u, by omega, ?_, 13*(3*s+t), ?_⟩
    · zify [ht, hu, hw.le]
      ring
    · zify [ht, hu, hw.le]
      ring
  · have hs : s = u := by omega
    have hz : t = 0 := by omega
    have pos : 0 < u := by
      by_contra hn
      simp [hs, hz, show u = 0 by omega] at hp
    subst s t
    exact ⟨3*u, 3*u, 0, 0, by omega, by ring, 45*u, by ring⟩

private lemma quad_turn (r u : ℕ) (h : r < u)
    (hc : r % 3 = u % 3 ∨ r % 3 = (2*u) % 3) :
    ∃ a b : ℕ, u ≤ a ∧ b ≤ u ∧ r^2+5*u^2 = a^2+5*b^2 := by
  obtain ⟨b, hb, eq⟩ : ∃ b : ℕ, b ≤ u ∧ (r+2*u = 3*b ∨ r+3*b = 2*u) := by
    rcases hc with h₁ | h₂
    · exact ⟨(r+2*u)/3, by omega, Or.inl (by omega)⟩
    · exact ⟨(2*u-r)/3, by omega, Or.inr (by omega)⟩
  refine ⟨3*u-2*b, b, by omega, hb, ?_⟩
  zify [show 2*b ≤ 3*u by omega]
  rcases eq with h₁ | h₂
  · rw [show (r : ℤ) = 3*b-2*u by omega]
    ring
  · rw [show (r : ℤ) = 2*u-3*b by omega]
    ring

private lemma quad_choose (s t u : ℕ) (hm : (s^2+t^2+5*u^2)%3 ≠ 2) :
    (s % 3 = u % 3 ∨ s % 3 = (2*u) % 3) ∨ (t % 3 = u % 3 ∨ t % 3 = (2*u) % 3) := by
  have sq3 (r : ℕ) : r^2 % 3 = if r % 3 = 0 then 0 else 1 := by
    rw [Nat.pow_mod]
    have : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 := by omega
    rcases this with e | e | e <;> rw [e] <;> decide
  by_contra bad
  apply hm
  rw [Nat.add_mod, Nat.add_mod (s^2), Nat.mul_mod, sq3 s, sq3 t, sq3 u]
  rw [← Nat.mul_mod_mod 2 u 3] at bad
  have res : u % 3 = 0 ∨ u % 3 = 1 ∨ u % 3 = 2 := by omega
  rcases res with e | e | e <;> rw [e] at bad ⊢ <;> split_ifs <;> omega

private lemma quad_three (s t u : ℕ) (hp : 0 < s^2+t^2+5*u^2) (hm : (s^2+t^2+5*u^2)%3 ≠ 2) :
    ∃ w x y z : ℕ, 0 < w ∧ 3*(s^2+t^2+5*u^2) = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) := by
  by_cases hu : u ≤ max s t
  · rcases le_total t s with h | h
    · exact quad_ordered s t u h (by omega) hp
    · rw [add_comm (s^2)] at hp ⊢
      exact quad_ordered t s u h (by omega) hp
  rcases quad_choose s t u hm with h | h
  · obtain ⟨a, b, ha, hb, he⟩ := quad_turn s u (by omega) h
    rw [show s^2+t^2+5*u^2 = a^2+t^2+5*b^2 by omega] at hp ⊢
    exact quad_ordered a t b (by omega) (by omega) hp
  · obtain ⟨a, b, ha, hb, he⟩ := quad_turn t u (by omega) h
    rw [show s^2+t^2+5*u^2 = a^2+s^2+5*b^2 by omega] at hp ⊢
    exact quad_ordered a s b (by omega) (by omega) hp

private lemma quad_cone (n A B C : ℕ) (h : 2*n = A^2+6*B^2+5*C^2)
    (hw : 0 < B+C) (hl : 2*B ≤ A+C) (hr : C ≤ A+2*B) :
    ∃ w x y z : ℕ, 0 < w ∧ n = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) := by
  have par (r : ℕ) : r^2 % 2 = r % 2 := by
    have e : (r%2)^2 % 2 = r^2 % 2 := (Nat.mod_modEq r 2).pow 2
    rw [← e]
    rcases Nat.mod_two_eq_zero_or_one r with h0 | h1
    · rw [h0]; decide
    · rw [h1]; decide
  have ha := par A
  have hc := par C
  let x := (A+C-2*B)/2
  let y := (A+2*B-C)/2
  have ex : 2*x + 2*B = A+C := by unfold x; omega
  have ey : 2*y + C = A+2*B := by unfold y; omega
  refine ⟨B+C, x, y, C, hw, ?_, 13*(2*(B+C)+x), ?_⟩
  · zify at h ex ey ⊢
    have sx := congrArg (fun t : ℤ => t^2)
      (show 2*(x:ℤ) = A+(C:ℤ)-2*B by omega)
    have sy := congrArg (fun t : ℤ => t^2)
      (show 2*(y:ℤ) = A+2*(B:ℤ)-C by omega)
    linarith only [h, sx, sy]
  · rw [show 10*(B+C)+5*x = 5*(2*(B+C)+x) by omega,
      show 12*y+36*C = 12*(2*(B+C)+x) by omega]
    ring

private lemma quad_obstruction (n A B C : ℕ) (h : 2*n = A^2+6*B^2+5*C^2) :
    n%8 ≠ 1 := by
  have sq16 (r : ℕ) : r^2%16 = 0 ∨ r^2%16 = 1 ∨ r^2%16 = 4 ∨ r^2%16 = 9 := by
    have test : ∀ i : Fin 16, i.val^2%16 = 0 ∨ i.val^2%16 = 1 ∨ i.val^2%16 = 4 ∨
        i.val^2%16 = 9 := by decide
    have e : (r%16)^2 % 16 = r^2 % 16 := (Nat.mod_modEq r 16).pow 2
    rw [← e]
    exact test ⟨_, Nat.mod_lt r (by decide)⟩
  have ha := sq16 A
  have hb := sq16 B
  have hc := sq16 C
  omega


private lemma quad_reverse (n w x y z : ℕ) (hw : 0 < w)
    (hn : n = w^2+x^2+y^2+z^2) (he : 2*w+x=y+3*z) :
    ∃ A B C : ℕ, 2*n = A^2+6*B^2+5*C^2 ∧ 0 < B+C ∧ 2*B ≤ A+C ∧ C ≤ A+2*B := by
  subst n
  rcases le_total z w with h | h
  · refine ⟨x+y, w-z, z, ?_, by omega, by omega, by omega⟩
    zify [h] at he ⊢
    linear_combination (x-y-2*w+3*z) * he
  · refine ⟨x+y, z-w, z, ?_, by omega, by omega, by omega⟩
    zify [h] at he ⊢
    linear_combination (x-y-2*w+3*z) * he


-- The low four five-bit fields encode w,x,y,z. The high ten bits encode the square root.
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma quad_seed (n : ℕ) (hp : 0 < n)
    (h : n ≤ 300 ∨ n = 421 ∨ n = 554 ∨ n = 599 ∨ n = 1541) :
    ∃ w x y z : ℕ, 0 < w ∧ n = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) := by
  rcases h with hn | rfl | rfl | rfl | rfl
  · have check (table : ℕ) (ok : (List.range 300).all (fun i =>
        let u := table >>> (30*i)
        let w := u % 32
        let x := (u >>> 5) % 32
        let y := (u >>> 10) % 32
        let z := (u >>> 15) % 32
        let k := (u >>> 20) % 1024
        decide (0 < w ∧ i+1 = w^2+x^2+y^2+z^2 ∧
          (10*w+5*x)^2+(12*y+36*z)^2 = k*k)) = true) :
        ∃ w x y z : ℕ, 0 < w ∧ n = w^2+x^2+y^2+z^2 ∧
          IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) := by
      obtain ⟨hw, he, hk⟩ := of_decide_eq_true
        (List.all_eq_true.mp ok (n-1) (List.mem_range.mpr (by omega)))
      rw [Nat.sub_add_cancel hp] at he
      exact ⟨_, _, _, _, hw, he, _, hk⟩
    exact check 0x2d80e508dd1a1e13744b688c1121e22a80072911299e32740b688ea302019ca041126580ca117c0088553240244e08c42265798a16a4ee29104221c34e8c433911381e34448969082002054104e220d00b54399603188961120124808710fa1ad81995e618866012011e00081265798236a50b48994581823304243931235213dcc178994499823a84c510c1195e2478e171087001e61900080866086013742e2985a0020128000040c3125a12a40d48896029833404a6089d02d6325827708c1209e22d80e311a9589611d0077049c0314154cad385a942ce34446c2a073001e4410886109d189e14c48d388b6038853a8c0708c30b1233e86b508920218520800718d00b4c56a528488d0211c13042b494a9034e315400784fa2218125004620a90a9614e48e1851e311852584470931234a36514350d392382219804708c3199a11d024704b6121812700c409532b4246a562488c22018723000621312a92134067608ea21983308465208f02d211d041705945810416800708dd12ce53048268c50001c13042b29cfa295811bc0369082001874e1004211130d6530c2c1989c030c3478c4518ea28d8354cca384fa309813e8885089c0a5413e86b311944980834084608b6195814c4aa38892109852700c210a911d6123c0b38864015822d848508dd2156312c0068466011833a8865113131d216a5622908202901248083209618583274284919450c8619000611312a8a318406584c1209644e4ab1848f02ca33e8a550874105823a8c0511392ac22270294084a0098154ce7385314052123c0b19046001813e8c25089d189632a42a2909c119412080a308a9205614c4c73885f0016425844510c3199231900550cea2180954d2138475024e154d043847401d041e0004215339ca21f40a2844b001622d882508fa295031040058461019222080a1109c18d414c5013889c2014154ce718c8209d011d04150c7d02862340844108f115214e4c818553410a227046408b619503340a1411393202211800508dd288e52a48148868020c154d2118c7502463124044855341024340840208f189211840638cb6209033e8c231131404252082730861101221980431875098e12706340882111014e4e5184a9190e30dc00484fa308851a00801139394224e50218468020431f4272845b01ca1154003953940822270462109d188672082711049010e20f00040866084871d42628832001011400002068094c116c071889c200c32084430875180e11040038c7410486128023104b088e10cc023844e01881118003106108ca40b4003844600007270802108f188a31f44428468108c1138061085b090a11d44328849010640c80030868094431d46028828000c11f461284410146112c222887d110620f0002105b104a1104050882d000a21a0422084e08c8108c0028432000831a0420107d184620cc0218c34010410d0040084e08c03138231081e000810a0000104108861094011882300062138401082700c21064001841e000030780010834084410d0210081a0080105000008270802103c000840a00001 (by decide +kernel)
  · exact ⟨6, 5, 6, 18, by decide, by decide, 725, by decide⟩
  · exact ⟨2, 3, 21, 10, by decide, by decide, 613, by decide⟩
  · exact ⟨5, 18, 13, 9, by decide, by decide, 500, by decide⟩
  · exact ⟨2, 31, 24, 0, by decide, by decide, 337, by decide⟩

/-- A three-square certificate for 5N suffices for 3N in two classes modulo 9. -/
def H1 : Prop :=
  ∀ N : ℕ, 0 < N → N%3 ≠ 2 → (∃ X Y Z : ℕ, 5*N = X^2+Y^2+Z^2) →
    ∃ w x y z : ℕ, 0 < w ∧ 3*N = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2)

theorem H1_holds : H1 := by
  rintro N hp hm ⟨X,Y,Z,h⟩
  obtain ⟨s,t,u,e⟩ := quad_five N X Y Z h
  subst N
  exact quad_three s t u hp hm

/-- The nonnegative part of the 5-12-13 slice. -/
def H2 : Prop :=
  ∀ n : ℕ, (∃ A B C : ℕ, 2*n = A^2+6*B^2+5*C^2 ∧ 0 < B+C ∧
      2*B ≤ A+C ∧ C ≤ A+2*B) →
    ∃ w x y z : ℕ, 0 < w ∧ n = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2)

theorem H2_holds : H2 := by
  rintro n ⟨A,B,C,h,hw,hl,hr⟩
  exact quad_cone n A B C h hw hl hr

/-- For fixed a,b, the remaining norm equation is binary. The divisor c
is the hypotenuse minus 5a, so there is no square test left. -/
theorem residual_iff (n : ℕ) (ht : ¬ ∃ s t : ℕ, n = s^2+t^2)
    (hc : ¬ ∃ A B C : ℕ, 2*n = A^2+6*B^2+5*C^2 ∧ 0 < B+C ∧
      2*B ≤ A+C ∧ C ≤ A+2*B) :
    (∃ w x y z : ℕ, 0 < w ∧ n = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2)) ↔
    (∃ a b c u v : ℤ, 0 < a ∧ 0 < b ∧ a ≠ b ∧ 0 < c ∧
      c * (c+10*a) = 144*b^2 ∧ 0 < 2*a+u ∧ 0 ≤ a-2*u ∧
      0 ≤ b+3*v ∧ 0 ≤ 3*b-v ∧ 5 ∣ 2*a+u ∧ 10 ∣ 3*b-v ∧
      10*(n:ℤ) = 2*a^2 + b^2 + 2*u^2 + v^2) := by
  constructor
  · rintro ⟨w,x,y,z,hw,hn,r,hr⟩
    have hb : 0 < y+3*z := by
      by_contra h
      rw [show y = 0 by omega, show z = 0 by omega] at hn
      exact ht ⟨w,x,by simpa using hn⟩
    have ne : 2*w+x ≠ y+3*z := fun e => hc (quad_reverse n w x y z hw hn e)
    have big : 10*w+5*x < r := by
      by_contra! h
      have hh := Nat.mul_self_le_mul_self h
      have pos : 0 < (12*y+36*z)^2 := pow_pos (by omega) _
      nlinarith only [hh, hr, pos]
    zify at hn hr hw hb ne big
    refine ⟨2*w+x, y+3*z, (r:ℤ)-(10*w+5*x), (w:ℤ)-2*x, 3*(y:ℤ)-z,
      by omega, hb, ne, by omega, ?_, by omega, by omega, by omega, by omega,
      ⟨w, by ring⟩, ⟨z, by ring⟩, ?_⟩
    · linarith only [hr]
    · linarith only [hn]
  · rintro ⟨a,b,c,u,v,_,_,_,_,he,hw,hx,hy,hz,hu,hv,hn⟩
    exact quad_back n a b u v hw hx hy hz hu hv hn ⟨c+5*a, by linarith only [he]⟩

/-- Away from the local obstruction, only failures of the cone test matter. -/
def H3 : Prop :=
  ∀ n : ℕ, 300 < n → ¬ 4 ∣ n →
    (¬ ∃ s t : ℕ, n = s^2+t^2) →
    (¬ ∃ N : ℕ, n = 3*N ∧ N%3 ≠ 2 ∧ ∃ X Y Z : ℕ, 5*N = X^2+Y^2+Z^2) →
    n%8 ≠ 1 → n ≠ 421 → n ≠ 554 → n ≠ 599 → n ≠ 1541 →
    (¬ ∃ A B C : ℕ, 2*n = A^2+6*B^2+5*C^2 ∧ 0 < B+C ∧
      2*B ≤ A+C ∧ C ≤ A+2*B) →
    ∃ a b c u v : ℤ, 0 < a ∧ 0 < b ∧ a ≠ b ∧ 0 < c ∧
      c * (c+10*a) = 144*b^2 ∧ 0 < 2*a+u ∧ 0 ≤ a-2*u ∧
      0 ≤ b+3*v ∧ 0 ≤ 3*b-v ∧ 5 ∣ 2*a+u ∧ 10 ∣ 3*b-v ∧
      10*(n:ℤ) = 2*a^2 + b^2 + 2*u^2 + v^2

/-- In this class the modulus alone rules out the 5-12-13 slice. -/
def H4 : Prop :=
  ∀ n : ℕ, 300 < n → ¬ 4 ∣ n →
    (¬ ∃ s t : ℕ, n = s^2+t^2) →
    (¬ ∃ N : ℕ, n = 3*N ∧ N%3 ≠ 2 ∧ ∃ X Y Z : ℕ, 5*N = X^2+Y^2+Z^2) →
    n%8 = 1 →
    ∃ a b c u v : ℤ, 0 < a ∧ 0 < b ∧ a ≠ b ∧ 0 < c ∧
      c * (c+10*a) = 144*b^2 ∧ 0 < 2*a+u ∧ 0 ≤ a-2*u ∧
      0 ≤ b+3*v ∧ 0 ≤ 3*b-v ∧ 5 ∣ 2*a+u ∧ 10 ∣ 3*b-v ∧
      10*(n:ℤ) = 2*a^2 + b^2 + 2*u^2 + v^2

theorem obstruction (n : ℕ) (hm : n%8 = 1) :
    ¬ ∃ A B C : ℕ, 2*n = A^2+6*B^2+5*C^2 ∧ 0 < B+C ∧
      2*B ≤ A+C ∧ C ≤ A+2*B := by
  rintro ⟨A,B,C,h,_⟩
  exact quad_obstruction n A B C h hm

-- Neither open hypothesis asks for a stronger conjecture.
theorem necessary (h : OMA.R_oeis_a271714_R1.H2) : H3 ∧ H4 := by
  constructor
  · intro n hn _ ht _ _ _ _ _ _ hc
    exact (residual_iff n ht hc).mp (h n hn (by omega))
  · intro n hn _ ht _ hm
    exact (residual_iff n ht (obstruction n hm)).mp (h n hn (by omega))

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a271714_R1.H2 := by
  intro three cone away blocked
  have all : ∀ n : ℕ, 0 < n → ∃ w x y z : ℕ, 0 < w ∧ n = w^2+x^2+y^2+z^2 ∧
      IsSquare ((10*w+5*x)^2+(12*y+36*z)^2) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hp
      by_cases small : n ≤ 300 ∨ n = 421 ∨ n = 554 ∨ n = 599 ∨ n = 1541
      · exact quad_seed n hp small
      by_cases h4 : 4 ∣ n
      · obtain ⟨m,he⟩ := h4
        obtain ⟨w,x,y,z,hw,hn,r,hr⟩ := ih m (by omega) (by omega)
        refine ⟨2*w,2*x,2*y,2*z,by omega,?_,2*r,?_⟩
        · rw [he, hn]
          ring
        · linear_combination 4 * hr
      by_cases ht : ∃ s t : ℕ, n = s^2+t^2
      · obtain ⟨s,t,he⟩ := ht
        by_cases hs : 0 < s
        · exact ⟨s,t,0,0,hs,by simpa using he,10*s+5*t,by ring⟩
        have htt : 0 < t := by
          by_contra ht0
          simp [show s = 0 by omega, show t = 0 by omega] at he
          omega
        exact ⟨t,s,0,0,htt,by simpa [add_comm] using he,10*t+5*s,by ring⟩
      by_cases hN : ∃ N : ℕ, n = 3*N ∧ N%3 ≠ 2 ∧ ∃ X Y Z : ℕ, 5*N = X^2+Y^2+Z^2
      · obtain ⟨N,he,hm,wit⟩ := hN
        subst n
        exact three N (by omega) hm wit
      by_cases hm : n%8 = 1
      · exact (residual_iff n ht (obstruction n hm)).mpr (blocked n (by omega) h4 ht hN hm)
      by_cases hc : ∃ A B C : ℕ, 2*n = A^2+6*B^2+5*C^2 ∧ 0 < B+C ∧
      2*B ≤ A+C ∧ C ≤ A+2*B
      · exact cone n hc
      exact (residual_iff n ht hc).mpr
        (away n (by omega) h4 ht hN hm (by omega) (by omega) (by omega) (by omega) hc)
  exact fun n _ hp => all n hp

theorem characterization : OMA.R_oeis_a271714_R1.H2 ↔ H3 ∧ H4 :=
  ⟨necessary, fun h => main H1_holds H2_holds h.1 h.2⟩

end OMA.R_oeis_a271714_R1_H2_R2
