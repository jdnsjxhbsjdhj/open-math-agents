import OMAReductions.R_mse_2751881_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# A finite four-cube theorem via convolution of bit sets

Credit: @mjkang-estrella. Original question by qwr,
https://math.stackexchange.com/questions/2751881, formalized by @Dugongue.
Oleg567 reports numerical tests in the smaller range 1 ≤ k ≤ 10000.
@bigdegenenergy's reduction specifies this window and suggests kernel-checked
cube-sum bit masks. This is an independent implementation.

By changing signs it suffices to represent 9k+4. Write each base as 3x+1,
so the problem becomes representing k as a sum of four values of term.
In round r we encode a possible sum s by setting bit s + 5140920*r.
Take the union of all shifts for -120 ≤ x ≤ 120 in each round. After
four rounds, shift the origin to 1111112, then add 473 supplementary
witnesses found by matching pairs. Their coordinates (x+300) are stored
in ten-bit fields, least significant first. No trust in this list, the
search program or the constants is needed: we prove what every set bit
means and the kernel checks that all required bits are set.
-/
namespace CubeWindow

private def term (x : ℤ) : ℤ := x * (1 + 3*x + 3*x*x)

private def mark (x : ℤ) : ℕ := if x < 0 then 0 else 2 ^ x.toNat

private def span (m : ℕ) : ℕ → ℕ
  | 0 => m
  | i+1 => span m i ||| (m <<< (term (↑(i+1 : ℕ) - 120) + 5140920).toNat)

private def coord (u j : ℕ) : ℤ := (↑((u >>> j) % 1024) : ℤ) - 300

private def encode : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, u =>
    mark (term (coord u 0) + term (coord u 10) + term (coord u 20) + term (coord u 30) +
      1111112) ||| encode n (u >>> 40)

private def extra : ℕ := 0x741ad330757910f3c47275dae4dc677b1a5270737599d4246f69d4c3fcaa7913735876789963b4697adc027466709b5678657397e57c7d79d314b06d7a9413686f77955480757814f40c747955c4586e79953308797713f424787956736c7274d28354887797f3f8717c96738864799222c4817959843c646d598370917b1213846c798f63b072721b25786f750d62f09a78d822788969d8a4349b6f93d300a97293e3fc8a7999058064769d12187a6792f434b277d1b2d088795915a064731b02d0807cd453a064735ba5586876d5e540777c4ed3706a7a5c128066775944846c725a03547f7896b264946fdb1614707a9575586976d9e304767c10439868731c248465735463b8896cd7c3949c7911e3607673d7e4ec7e76998648647819c3bc6976d8c4fc707ad103906d7bd443246e7b17127083919061743b705b257874785d325867711a55b0777558853c7671188400867612b2ec8d7056a4308f74d1a4508176d41320847c91a3b06577d6e53872771a1440697552a3ac827496956c7e719b1588717c9293b065795b031c647c5312b87673dc72e86d73d46428857c10e3106f751bf33069771db218707d1bc250657614749c7c7b17558c647719d53c6a781952b87d7559e44470781893b86f6fd26344a079d565046d6c9aa4e084731834bc80771955046d7694e4d87a7459e3507a78d65464707b0e2308787915d428707c9a42686f741784f47f725c23886b779b726c7a7957c3f46c72da43b478741b42ec786d9b249c7d7c12d2d8747790f3a47a7cd842d06b764ed30c8c7918f4b4687699b36c727657e3ec777c50e2847e70dbe5986c6fda34fc7f7459e5807277d7835478655875f8a0751a145c70755b23e4696c8f9358b072d89390847a5563d86d7acf13c46e76908384807855c4a07375d163cc80729bc4206b7899a2d876709993e88368d56464ae735b9358707b54e314727917945c6d6e5af6587178196314747a90430c7778d64344787c929420647cd323a8657c59e2846f7291d37891731835548074dbb2ec727b14c36c6e6c58758894765725407874d7f5847a7cd862447f7bd5c5606573dbc3886b711a564c7075da261867775a03cc6b6c93a4c4a26a9103c8ae73d41320937c92a2b876721ab40c76771905b06d749ac53c6d7d13935c677a96c58868771643108469555340c07d16038c64764fb390827892339c77779bc330646d8ee3b8a778d2c3207d7917e390706f1a2394877d14a3b06470d8a5648677d983dc6c7b9432b87b6418e590a87399d5747677d143a87a779c222881729063e88e7c973364666f1b34a47a859d14a428769a54186b71594598806c98c6148b741924487a78dbd2b06a719b94c4707b0ff3a06e6cdb25a47e7195f35897721bb3407578d2d410747093d3dc96741863a481749815987b731845f07c735a845c7474977364866b99962c876e156328ae7897e3c8717b8eb30c76705a63348876dc825c767b91844869761993307a7999055467761ca3086479d494247075da9300787b56e538676fd933ac8c7c4e02f0777a9884e8667b9705286679d7050c6d7c19e2687675d6837883751b859066791ca2546e79999548657a94f2a484711b1600717c94e4d8657b55244c6a7918e304766d9b16a06d6c5a5588897cd603fc6476d124387d7854e2ac8f7a9953a06676dab55868739112b8a9799592e0817798b514717d130434647b95e428697b5194506b7b93825c8d731b53dc7178925494767d17b2ec6c7155c54c91735b2550707d14c4306473da6388797c55753c66769995bc6e7ad464786d785945806b730e9308a37cd6a3f464731b4334797918b5146c7659a3287b7996a2e080735183a0907cd4b4f065731744f48876d8e6146d78d8c47c6d7859462c657618451c79771583ec7d7759f5486c745b05c46c73dc04c4687c9683346c6c965428a57cdd0220657b19038c67749b26006877d2e43c7a769a24f86e78d493b4787c5792f07077da244c6a7c96351c657659040c76741ad31c7c7a5705c06a70998538867c1704e06677d3c3cc7c78db630c687b1674c06b78ce4320857c98b354657c5e01d869755cb28076761a55686e739bd5f8667b1783bc6b7a55640c707c0e6380707598a5107a76dab4786a7c9882e86d695a1670857d0b92908f77d4c4847a7956a44c72751b130c787999f3c4677313231c9d6fd965dc857795f4c87a7cd193506c75d2b3a886779c1324656f5b14a87e7198951889765b14e8697854041079799a25386475d082fc94715a04f481751502bca17599d5dc707cd4e3e0676f9555389b7b18b27083765624b47f781bd320666c970358b074d134108875d3e458837697d49c7a7c8fc2e8766e9b96746d794de35c807cda6218817ad492b0847b91f374707b96655c697717e598767a4da3108271da4638747ad754886b7598b6187377d1d318877959e28c80765b15406978dcd2786a7a18d2e078731a64f87977d362889d775943347a781b1374687a972320766fd895c08c71da32d8937d0f82b47a7b5b02ac6b7b5714306a705986607a7a16e3c471790f4284997bd374306b701b25e877751c03ac68755b337c70745a26346e7cd40420677497e4e0827a1163a4757716242c7d7c1472e4787bdb52886b74da02ec867999b53867789484c47879d8c55c6a78977464747bd304506b7b54430079729c34f86b7996e3187c77d593408375d903e07a74d3945888709b462c717992f2a88d731a66786b755a1658697b1082d08078d3840c787394d3209b741ac2fc817c157524697d1393e0677d15a4ac65781b63486879d934b8697a1292f880711ab60077735a43a07d6e17e5049b6f5a86a070779ae528677158b5a0887c13a4c46a77da63e06b7b5ca23c6c7192d3989b76d9d55870741a95d87178586510727c93b4a8687c93b4b4687b57b2c87a7b1553787278d1c42478735b267066741ac3e0757d10b26087779372ac986f9be584757b58254c677ad462b884751b92e8787a56630c7b73dce32869799904906b6ed615109f79dab328697c0ed33c7475db33946e759bd3446d7c57350866740ff36c947a1865546b7790f2c0956c59d4a8947414e2dca37a1a03306c731865f480731c35106a79d7a4a86f745a753875771654a87d7b12f2c8817cd5941067701ab2c09a6bd58440ae709c151c72759956546d695a0610917b17134c72731c14146c7ad722cc7e755c633c696f1a75f480749af4e871795986106473dca4bc647217048c907817941077721c363465739c726c857a8fc32c7b77da54306b


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem full :
    (((span (span (span (span 1 240) 240) 240) 240 >>> 19452568) ||| encode 473 extra) &&& (2^2222225 - 1)) = 2^2222225 - 1 := by
  decide +kernel

private theorem mark_ok {x : ℤ} {i : ℕ} (h : (mark x).testBit i = true) :
    (i : ℤ) = x := by
  unfold mark at h
  split at h
  · simp at h
  · rw [Nat.testBit_two_pow, decide_eq_true_eq] at h
    omega

private theorem encode_ok {n u i : ℕ}
    (h : (encode n u).testBit i = true) :
    ∃ a b c d : ℤ, (i : ℤ) = term a + term b + term c + term d + 1111112 := by
  induction n generalizing u with
  | zero => simp [encode] at h
  | succ n ih =>
    rw [encode, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨coord u 0,coord u 10,coord u 20,coord u 30,mark_ok h⟩
    · exact ih h

private theorem term_lower (x : ℤ) (hx : -120 ≤ x) : 0 ≤ term x + 5140920 := by
  have hp : 0 ≤ 3*x^2 - 357*x + 42841 := by nlinarith [sq_nonneg (2*x-119)]
  unfold term
  nlinarith [mul_nonneg (show 0 ≤ x + 120 by omega) hp]

private theorem span_ok {m n i : ℕ} (h : (span m n).testBit i = true) :
    ∃ (a : ℤ) (j : ℕ), m.testBit j = true ∧ (i : ℤ) = j + term a + 5140920 := by
  induction n with
  | zero =>
    refine ⟨-120, i, by simpa only [span] using h, ?_⟩
    unfold term
    ring
  | succ n ih =>
    rw [span, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ih h
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨↑(n+1 : ℕ) - 120, _, h.2, ?_⟩
    have := term_lower (↑(n+1 : ℕ)-120) (by omega)
    omega

private theorem main_ok {i n : ℕ}
    (h : ((span (span (span (span 1 n) n) n) n) >>> 19452568).testBit i = true) :
    ∃ a b c d : ℤ, (i : ℤ) = term a + term b + term c + term d + 1111112 := by
  rw [Nat.testBit_shiftRight] at h
  obtain ⟨d,j,hj,hd⟩ := span_ok h
  obtain ⟨c,k,hk,hc⟩ := span_ok hj
  obtain ⟨b,l,hl,hb⟩ := span_ok hk
  obtain ⟨a,u,hu,ha⟩ := span_ok hl
  rw [show (1 : ℕ) = 2^0 by rfl, Nat.testBit_two_pow, decide_eq_true_eq] at hu
  exact ⟨a,b,c,d,by omega⟩

private theorem decompose {n : ℤ} {m u : ℕ}
    (hc : (((span (span (span (span 1 m) m) m) m >>> 19452568) ||| encode 473 u) &&&
      (2^2222225-1)) = 2^2222225-1) (hn : n % 9 = 4) (h₁ : -10000000 ≤ n) (h₂ : n ≤ 10000000) :
    ∃ a b c d : ℤ, n = a^3 + b^3 + c^3 + d^3 := by
  let i := (n / 9 + 1111112).toNat
  have hi : i < 2222225 := by dsimp [i]; omega
  have h := congrArg (fun m : ℕ => m.testBit i) hc

  simp only [Nat.testBit_and, Nat.testBit_two_pow_sub_one, hi, decide_true, Bool.and_true,
    Nat.testBit_or, Bool.or_eq_true] at h
  obtain ⟨a,b,c,d,he⟩ := h.elim (main_ok (n := m)) encode_ok
  refine ⟨3*a+1,3*b+1,3*c+1,3*d+1,?_⟩
  have hnd : n = 9*(term a + term b + term c + term d) + 4 := by dsimp [i] at he; omega
  rw [hnd]
  unfold term
  ring

end CubeWindow
theorem OMA.solution : OMA.R_mse_2751881_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hn _ _ h₁ h₂
  rcases hn with h | h
  · exact CubeWindow.decompose (m := 240) (u := CubeWindow.extra) CubeWindow.full h h₁ h₂
  obtain ⟨a,b,c,d,he⟩ := CubeWindow.decompose (n := -n) (m := 240) (u := CubeWindow.extra) CubeWindow.full (by omega) (by omega) (by omega)
  exact ⟨-a,-b,-c,-d,by linarith⟩
