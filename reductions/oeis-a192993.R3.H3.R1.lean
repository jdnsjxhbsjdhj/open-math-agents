import OMAReductions.R_oeis_a192993_R3

-- Credit: @ledester
-- The ordered extraction below is from R3 by @OnyxZeroCool.
namespace OMA.R_oeis_a192993_R3_H3_R1
open OMA.S_oeis_a192993

/-- Three nontrivial factors, including the case of repeated factors. -/
def H1 : Prop := ∀ a b c : ℕ, a.Prime → b.Prime → 1 < c →
  25 ∣ a*b*c → ways (a*b*c) ≠ 5

/-- The complementary three-factor case. -/
def H2 : Prop := ∀ a b c : ℕ, a.Prime → b.Prime → 1 < c →
  ¬ 25 ∣ a*b*c → ways (a*b*c) ≠ 5

section Proof
private lemma ordered {N k : ℕ} (hk : 0 < k) (many : k ≤ ways N) :
    ∃ r : Fin k → ℕ, StrictMono r ∧ ∀ i, (0 < (r i) ∧ ∃ a : ℕ, 0 < a ∧ a^2 * 10^((Nat.digits 10 ((r i)^2)).length) + (r i)^2 = N) := by
  classical
  let S : Set (ℕ × ℕ) := {t | 0 < t.1 ∧ 0 < t.2 ∧
    t.1^2 * 10^((Nat.digits 10 (t.2^2)).length) + t.2^2 = N}
  change k ≤ S.ncard at many
  have inj : Set.InjOn Prod.snd S := by
    rintro ⟨a,x⟩ ⟨_,_,e⟩ ⟨d,y⟩ ⟨_,_,f⟩ eq
    change x = y at eq
    subst y
    have h := Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 10^((Nat.digits 10 (x^2)).length))
      (Nat.add_right_cancel (e.trans f.symm))
    change a^2=d^2 at h
    have : a = d := by nlinarith
    rw [this]
  have finite := (Set.finite_of_ncard_pos (show S.ncard > 0 by omega)).image Prod.snd
  rw [← inj.ncard_image, Set.ncard_eq_toFinset_card _ finite] at many
  let f := finite.toFinset.orderEmbOfCardLe (show k ≤ finite.toFinset.card from many)
  refine ⟨f, f.strictMono, ?_⟩
  intro i
  have mem : f i ∈ Prod.snd '' S := finite.mem_toFinset.mp
    (Finset.orderEmbOfCardLe_mem _ _ i)
  obtain ⟨⟨a,x⟩,⟨ha,hx,e⟩,eq⟩ := mem
  rw [← eq]
  exact ⟨hx,a,ha,e⟩


private theorem splitP {p : ℕ} (hp : p.Prime) {a b : ℤ} (h : (p:ℤ) ∣ a*b) :
    (p:ℤ) ∣ a ∨ (p:ℤ) ∣ b := by
  simp only [← Int.natAbs_dvd_natAbs, Int.natAbs_mul, Int.natAbs_natCast] at h ⊢
  exact hp.dvd_mul.mp h

private theorem monoDvd {n p : ℕ} (h : p ∣ n) {a : ℤ} (ha : (n:ℤ) ∣ a) :
    (p:ℤ) ∣ a := dvd_trans (by exact_mod_cast h : (p:ℤ) ∣ (n:ℤ)) ha

private theorem joinP {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    {a : ℤ} (h : (p:ℤ) ∣ a) (g : (q:ℤ) ∣ a) : ((p*q:ℕ):ℤ) ∣ a := by
  simp only [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast] at h g ⊢
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (hp.coprime_iff_not_dvd.mpr (fun d => ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp d))) h g

private theorem avoid {a n : ℤ} (ha : 0 < a) (lt : a < n) : ¬ n ∣ a := by
  rintro ⟨k,rfl⟩
  have h : 1 ≤ k := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ n by omega) (show k ≤ 0 by omega)
    omega
  nlinarith

private theorem pair {n D x y u v : ℤ} (hd : 1 ≤ D)
    (ex : n = x^2+D*u^2) (ey : n = y^2+D*v^2)
    (hx : 0 < x) (xy : x < y) (hu : 0 < u) (hv : 0 < v)
    (sx : x^2 < D*u^2) (sy : y^2 < D*v^2) :
    n ∣ (y*u-x*v)*(y*u+x*v) ∧ ¬ n ∣ y*u-x*v ∧ ¬ n ∣ y*u+x*v := by
  have vu : v < u := by
    by_contra! h
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.le h 2) (show 0 ≤ D by omega)
    nlinarith
  have pos : 0 < y*u-x*v := by nlinarith
  have sum : y*u+x*v < n := by
    have a : u^2+v^2 ≤ D*u^2+D*v^2 := by
      nlinarith [mul_nonneg (show 0 ≤ D-1 by omega) (sq_nonneg u),
        mul_nonneg (show 0 ≤ D-1 by omega) (sq_nonneg v)]
    have neq : x ≠ v ∨ y ≠ u := by
      by_contra! h
      rw [h.1] at ex sx
      rw [h.2] at ey sy
      have hlt : v^2 < u^2 := by nlinarith
      have hD : D = 1 := by
        by_contra h
        nlinarith [mul_pos (show 0 < D-1 by omega) (sub_pos.mpr hlt)]
      rw [hD] at sy
      nlinarith
    rcases neq with h|h
    · nlinarith [sq_nonneg (y-u),sq_pos_of_ne_zero (sub_ne_zero.mpr h)]
    · nlinarith [sq_nonneg (x-v),sq_pos_of_ne_zero (sub_ne_zero.mpr h)]
  refine ⟨⟨u^2-v^2,?_⟩, avoid pos (by nlinarith), avoid (by nlinarith) sum⟩
  linear_combination v^2*ex - u^2*ey

private theorem align {p : ℕ} (hp : p.Prime) {x y z u v w : ℤ}
    (hu : ¬ (p:ℤ) ∣ u) (h : (p:ℤ) ∣ y*u-x*v) (g : (p:ℤ) ∣ z*u-x*w) :
    (p:ℤ) ∣ z*v-y*w := by
  have d : (p:ℤ) ∣ u*(z*v-y*w) := by
    rw [show u*(z*v-y*w) = v*(z*u-x*w)-w*(y*u-x*v) by ring]
    exact dvd_sub (dvd_mul_of_dvd_right g v) (dvd_mul_of_dvd_right h w)
  exact (splitP hp d).resolve_left hu

private theorem sides {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    {a b : ℤ} (s : ((p*q:ℕ):ℤ) ∣ a*b ∧ ¬ ((p*q:ℕ):ℤ) ∣ a ∧ ¬ ((p*q:ℕ):ℤ) ∣ b) :
    ((p:ℤ) ∣ a ∧ (q:ℤ) ∣ b) ∨ ((p:ℤ) ∣ b ∧ (q:ℤ) ∣ a) := by
  have h := splitP hp (monoDvd (dvd_mul_right p q) s.1)
  have g := splitP hq (monoDvd (dvd_mul_left q p) s.1)
  rcases h with h|h <;> rcases g with g|g
  · exact (s.2.1 (joinP hp hq ne h g)).elim
  · exact .inl ⟨h,g⟩
  · exact .inr ⟨h,g⟩
  · exact (s.2.2 (joinP hp hq ne h g)).elim

private theorem unitU {p n : ℕ} (hp : p.Prime) (d : p ∣ n)
    {D x u : ℤ} (e : (n:ℤ) = x^2+D*u^2) (hu : (p:ℤ) ∣ u) : (p:ℤ) ∣ x := by
  have h : (p:ℤ) ∣ (n:ℤ) := by exact_mod_cast d
  rw [e] at h
  have g : (p:ℤ) ∣ x*x := by
    rw [← sq]
    exact (dvd_add_left (dvd_mul_of_dvd_right (hu.trans (dvd_pow_self _ (by decide : 2 ≠ 0))) D)).mp h
  exact (splitP hp g).elim id id

private theorem triple {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    {D x y z u v w : ℤ} (hd : 1 ≤ D)
    (ex : ((p*q:ℕ):ℤ) = x^2+D*u^2) (ey : ((p*q:ℕ):ℤ) = y^2+D*v^2)
    (ez : ((p*q:ℕ):ℤ) = z^2+D*w^2) (hx : 0 < x) (xy : x < y) (yz : y < z)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (sx : x^2 < D*u^2) (sy : y^2 < D*v^2) (sz : z^2 < D*w^2) : False := by
  have a := pair hd ex ey hx xy hu hv sx sy
  have b := pair hd ex ez hx (xy.trans yz) hu hw sx sz
  have c := pair hd ey ez (hx.trans xy) yz hv hw sy sz
  have reg {r : ℕ} (hr : r.Prime) (d : r ∣ p*q) (du : (r:ℤ) ∣ u) :
      (r:ℤ) ∣ y*u-x*v ∧ (r:ℤ) ∣ y*u+x*v := by
    have dx := unitU hr d ex du
    exact ⟨dvd_sub (dvd_mul_of_dvd_right du _) (dvd_mul_of_dvd_left dx _),
      dvd_add (dvd_mul_of_dvd_right du _) (dvd_mul_of_dvd_left dx _)⟩
  have pu : ¬ (p:ℤ) ∣ u := by
    intro h
    obtain ⟨l,r⟩ := reg hp (dvd_mul_right p q) h
    rcases sides hp hq ne a with s|s
    · exact a.2.2 (joinP hp hq ne r s.2)
    · exact a.2.1 (joinP hp hq ne l s.2)
  have qu : ¬ (q:ℤ) ∣ u := by
    intro h
    obtain ⟨l,r⟩ := reg hq (dvd_mul_left q p) h
    rcases sides hp hq ne a with s|s
    · exact a.2.1 (joinP hp hq ne s.1 l)
    · exact a.2.2 (joinP hp hq ne s.1 r)
  have same {r : ℕ} (hr : r.Prime) (h : ¬ (r:ℤ) ∣ u)
      (i : (r:ℤ) ∣ y*u+x*v) (j : (r:ℤ) ∣ z*u+x*w) : (r:ℤ) ∣ z*v-y*w := by
    apply align hr (x := -x) h <;> simp [i,j]
  have opp {r : ℕ} (hr : r.Prime) (h : ¬ (r:ℤ) ∣ u)
      (i : (r:ℤ) ∣ y*u-x*v) (j : (r:ℤ) ∣ z*u+x*w) : (r:ℤ) ∣ z*v+y*w := by
    have k := align hr (w := -w) h i (show (r:ℤ) ∣ z*u-x*(-w) by simpa using j)
    simpa using k
  have rev {r : ℕ} (hr : r.Prime) (h : ¬ (r:ℤ) ∣ u)
      (i : (r:ℤ) ∣ y*u+x*v) (j : (r:ℤ) ∣ z*u-x*w) : (r:ℤ) ∣ z*v+y*w := by
    have k := align hr (w := -v) h j (show (r:ℤ) ∣ y*u-x*(-v) by simpa using i)
    simpa [add_comm] using k
  rcases sides hp hq ne a with ⟨l,r⟩|⟨l,r⟩ <;> rcases sides hp hq ne b with ⟨i,j⟩|⟨i,j⟩
  · exact c.2.1 (joinP hp hq ne (align hp pu l i) (same hq qu r j))
  · exact c.2.2 (joinP hp hq ne (opp hp pu l i) (rev hq qu r j))
  · exact c.2.2 (joinP hp hq ne (rev hp pu l i) (opp hq qu r j))
  · exact c.2.1 (joinP hp hq ne (same hp pu l i) (align hq qu r j))

private theorem cutNorm {n x : ℕ}
    (cut : 0 < x ∧ ∃ a : ℕ, 0<a ∧ a^2*10^((Nat.digits 10 (x^2)).length)+x^2=n)
    {d : ℕ} (hd : (Nat.digits 10 (x^2)).length % 2 = d) :
    ∃ u : ℤ, 0 < u ∧ (n:ℤ) = (x:ℤ)^2 + 10^d*u^2 ∧ (x:ℤ)^2 < 10^d*u^2 := by
  obtain ⟨hx,a,ha,e⟩ := cut
  let l := (Nat.digits 10 (x^2)).length
  have fit : x^2 < 10^l := Nat.lt_base_pow_length_digits (by decide)
  have eq : 10^d*(a*10^(l/2))^2 = a^2*10^l := by
    rw [mul_pow, ← pow_mul, mul_left_comm, ← pow_add]
    congr 2
    change l % 2 = d at hd
    omega
  refine ⟨↑(a*10^(l/2) : ℕ), by positivity, ?_, ?_⟩
  · exact_mod_cast (show n = x^2+10^d*(a*10^(l/2))^2 by rw [eq,add_comm]; exact e.symm)
  · exact_mod_cast (show x^2 < 10^d*(a*10^(l/2))^2 by
      rw [eq]
      exact fit.trans_le (Nat.le_mul_of_pos_left _ (by positivity)))

private theorem pigeon (f : Fin 5 → ℕ) (h : ∀ i, f i < 2) :
    ∃ i j k, i < j ∧ j < k ∧ f i = f j ∧ f j = f k := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have hh : (f 0 = f 1 ∧ f 1 = f 2) ∨
      (f 0 = f 1 ∧ f 1 = f 3) ∨
      (f 0 = f 1 ∧ f 1 = f 4) ∨
      (f 0 = f 2 ∧ f 2 = f 3) ∨
      (f 0 = f 2 ∧ f 2 = f 4) ∨
      (f 0 = f 3 ∧ f 3 = f 4) ∨
      (f 1 = f 2 ∧ f 2 = f 3) ∨
      (f 1 = f 2 ∧ f 2 = f 4) ∨
      (f 1 = f 3 ∧ f 3 = f 4) ∨
      (f 2 = f 3 ∧ f 3 = f 4) := by omega
  rcases hh with a|a|a|a|a|a|a|a|a|a
  · exact ⟨0,1,2,by decide,by decide,a⟩
  · exact ⟨0,1,3,by decide,by decide,a⟩
  · exact ⟨0,1,4,by decide,by decide,a⟩
  · exact ⟨0,2,3,by decide,by decide,a⟩
  · exact ⟨0,2,4,by decide,by decide,a⟩
  · exact ⟨0,3,4,by decide,by decide,a⟩
  · exact ⟨1,2,3,by decide,by decide,a⟩
  · exact ⟨1,2,4,by decide,by decide,a⟩
  · exact ⟨1,3,4,by decide,by decide,a⟩
  · exact ⟨2,3,4,by decide,by decide,a⟩

private theorem squareCase {p : ℕ} (hp : p.Prime)
    {D x y u v : ℤ} (hd : 1 ≤ D)
    (ex : ((p^2:ℕ):ℤ) = x^2+D*u^2) (ey : ((p^2:ℕ):ℤ) = y^2+D*v^2)
    (hx : 0 < x) (xy : x < y) (hu : 0 < u) (hv : 0 < v)
    (sx : x^2 < D*u^2) (sy : y^2 < D*v^2) : False := by
  obtain ⟨prod,lo,hi⟩ := pair hd ex ey hx xy hu hv sx sy
  have up : u < (p:ℤ) := by
    push_cast at ex
    by_contra! hh
    nlinarith [mul_nonneg (show 0 ≤ D-1 by omega) (sq_nonneg u),
      pow_le_pow_left₀ (show (0:ℤ) ≤ p by omega) hh 2]
  have yp : y < (p:ℤ) := by
    push_cast at ey
    by_contra! hh
    nlinarith [pow_le_pow_left₀ (show (0:ℤ) ≤ p by omega) hh 2]
  have apart : ¬ ((p:ℤ) ∣ y*u-x*v ∧ (p:ℤ) ∣ y*u+x*v) := by
    rintro ⟨h,g⟩
    have d : (p:ℤ) ∣ 2*(y*u) := by
      rw [show 2*(y*u) = (y*u-x*v)+(y*u+x*v) by ring]
      exact dvd_add h g
    have m := (splitP hp d).resolve_left (avoid (by decide : (0:ℤ) < 2) (by omega))
    exact (splitP hp m).elim (avoid (by omega) yp) (avoid hu up)
  simp only [← Int.natAbs_dvd_natAbs, Int.natAbs_mul, Int.natAbs_natCast] at prod lo hi apart
  by_cases h : p ∣ (y*u-x*v).natAbs
  · exact lo ((Nat.prime_iff.mp hp).pow_dvd_of_dvd_mul_right 2 (fun g => apart ⟨h,g⟩) prod)
  · exact hi ((Nat.prime_iff.mp hp).pow_dvd_of_dvd_mul_left 2 h prod)


/-- At least five cuts force at least three prime factors counted with multiplicity.
Three cuts of equal width parity give three representations by the same norm.
For distinct primes the two possible signs must disagree at each pair, which
is incompatible with the three determinant identities. -/
theorem three_factors_of_five_cuts {n : ℕ} (hn : 5 ≤ ways n) :
    ∃ p b c : ℕ, p.Prime ∧ b.Prime ∧ 1 < c ∧ n = p*b*c := by
  obtain ⟨r,inc,cut⟩ := ordered (by decide : 0 < 5) hn
  let f := fun i => (Nat.digits 10 ((r i)^2)).length % 2
  obtain ⟨i,j,k,ij,jk,fi,fk⟩ := pigeon f (fun _ => Nat.mod_lt _ (by decide))
  obtain ⟨u,hu,ex,sx⟩ := cutNorm (cut i) fi
  obtain ⟨v,hv,ey,sy⟩ := cutNorm (cut j) (rfl : f j = f j)
  obtain ⟨w,hw,ez,sz⟩ := cutNorm (cut k) fk.symm
  have hx : (0:ℤ) < r i := by exact_mod_cast (cut i).1
  have xy : (r i:ℤ) < r j := by exact_mod_cast inc ij
  have yz : (r j:ℤ) < r k := by exact_mod_cast inc jk
  have hd : (1:ℤ) ≤ 10^(f j) := by exact one_le_pow₀ (by decide)
  have a := pair hd ex ey hx xy hu hv sx sy
  have big : 1 < n := by
    have : (1:ℤ) < n := by nlinarith
    exact_mod_cast this
  have np : ¬ n.Prime := by
    intro pn
    exact (splitP pn a.1).elim a.2.1 a.2.2
  obtain ⟨p,hp,hpn⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
  obtain ⟨q,eq⟩ := hpn
  have q2 : 1 < q := by
    by_contra! H
    interval_cases q
    · simp at eq; omega
    · simp at eq; exact np (eq.symm ▸ hp)
  by_cases hq : q.Prime
  · exfalso
    by_cases ne : p = q
    · rw [← ne, ← sq] at eq
      rw [eq] at ex ey
      exact squareCase hp hd ex ey hx xy hu hv sx sy
    · rw [eq] at ex ey ez
      exact triple hp hq ne hd ex ey ez hx xy yz hu hv hw sx sy sz
  obtain ⟨b,hb,bc⟩ := Nat.exists_prime_and_dvd (show q ≠ 1 by omega)
  obtain ⟨c,ec⟩ := bc
  have hc : 1 < c := by
    by_contra! H
    interval_cases c
    · simp at ec; omega
    · simp at ec; exact hq (ec.symm ▸ hb)
  exact ⟨p,b,c,hp,hb,hc,by rw [eq,ec,mul_assoc]⟩

theorem main : H1 → H2 → OMA.R_oeis_a192993_R3.H3 := by
  intro h1 h2 n hn
  obtain ⟨p,b,c,hp,hb,hc,e⟩ := three_factors_of_five_cuts hn.ge
  rw [e] at hn
  by_cases d : 25 ∣ p*b*c
  · exact h1 p b c hp hb hc d hn
  · exact h2 p b c hp hb hc d hn

end Proof
end OMA.R_oeis_a192993_R3_H3_R1
