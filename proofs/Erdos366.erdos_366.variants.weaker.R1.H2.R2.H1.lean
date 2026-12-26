import OMAReductions.R_Erdos366_erdos_366_variants_weaker_R1_H2_R2
import Mathlib

/-!
Every positive cubefull number is `a ^ 3 * b ^ 4 * c ^ 5`. Label `t` true exactly when `8 * t` is
such a product. A conflict then needs an even product `Q ≤ 10 ^ 12 + 2` with a product at `Q ± 1`.
A kernel search over all triples rules this out: each odd neighbour `x` is shown not cubefull,
either because `x ∤ Pr ^ 40` (a prime factor above `10 ^ 4`, whose cube exceeds `x`), or because
`gcd x Pr ^ 3 ∤ x`. Here `Pr` is the product of the primes up to `10 ^ 4`, checked squarefree and
complete by two kernel loops.
-/

namespace OMA.E366

def NB : ℕ := 1000000000002

def L1 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
   73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173,
   179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281,
   283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409,
   419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541]

def L2 : List ℕ :=
  [547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659,
   661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809,
   811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941,
   947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069,
   1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223]

def L3 : List ℕ :=
  [1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373,
   1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511,
   1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657,
   1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811,
   1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987]

def L4 : List ℕ :=
  [1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129,
   2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287,
   2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423,
   2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617,
   2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741]

def L5 : List ℕ :=
  [2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903,
   2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079,
   3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257,
   3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413,
   3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571]

def L6 : List ℕ :=
  [3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727,
   3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907,
   3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057,
   4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231,
   4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409]

def L7 : List ℕ :=
  [4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583,
   4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751,
   4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4877, 4889, 4903, 4909, 4919, 4931, 4933, 4937,
   4943, 4951, 4957, 4967, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5021, 5023, 5039, 5051, 5059, 5077, 5081, 5087,
   5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5227, 5231, 5233, 5237, 5261, 5273, 5279]

def L8 : List ℕ :=
  [5281, 5297, 5303, 5309, 5323, 5333, 5347, 5351, 5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5431, 5437, 5441, 5443,
   5449, 5471, 5477, 5479, 5483, 5501, 5503, 5507, 5519, 5521, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623, 5639,
   5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791,
   5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5851, 5857, 5861, 5867, 5869, 5879, 5881, 5897, 5903, 5923, 5927, 5939,
   5953, 5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133]

def L9 : List ℕ :=
  [6143, 6151, 6163, 6173, 6197, 6199, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6269, 6271, 6277, 6287, 6299, 6301,
   6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473,
   6481, 6491, 6521, 6529, 6547, 6551, 6553, 6563, 6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673,
   6679, 6689, 6691, 6701, 6703, 6709, 6719, 6733, 6737, 6761, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833,
   6841, 6857, 6863, 6869, 6871, 6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997]

def L10 : List ℕ :=
  [7001, 7013, 7019, 7027, 7039, 7043, 7057, 7069, 7079, 7103, 7109, 7121, 7127, 7129, 7151, 7159, 7177, 7187, 7193, 7207,
   7211, 7213, 7219, 7229, 7237, 7243, 7247, 7253, 7283, 7297, 7307, 7309, 7321, 7331, 7333, 7349, 7351, 7369, 7393, 7411,
   7417, 7433, 7451, 7457, 7459, 7477, 7481, 7487, 7489, 7499, 7507, 7517, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7561,
   7573, 7577, 7583, 7589, 7591, 7603, 7607, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7691, 7699, 7703, 7717, 7723,
   7727, 7741, 7753, 7757, 7759, 7789, 7793, 7817, 7823, 7829, 7841, 7853, 7867, 7873, 7877, 7879, 7883, 7901, 7907, 7919]

def L11 : List ℕ :=
  [7927, 7933, 7937, 7949, 7951, 7963, 7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081, 8087, 8089, 8093, 8101, 8111,
   8117, 8123, 8147, 8161, 8167, 8171, 8179, 8191, 8209, 8219, 8221, 8231, 8233, 8237, 8243, 8263, 8269, 8273, 8287, 8291,
   8293, 8297, 8311, 8317, 8329, 8353, 8363, 8369, 8377, 8387, 8389, 8419, 8423, 8429, 8431, 8443, 8447, 8461, 8467, 8501,
   8513, 8521, 8527, 8537, 8539, 8543, 8563, 8573, 8581, 8597, 8599, 8609, 8623, 8627, 8629, 8641, 8647, 8663, 8669, 8677,
   8681, 8689, 8693, 8699, 8707, 8713, 8719, 8731, 8737, 8741, 8747, 8753, 8761, 8779, 8783, 8803, 8807, 8819, 8821, 8831]

def L12 : List ℕ :=
  [8837, 8839, 8849, 8861, 8863, 8867, 8887, 8893, 8923, 8929, 8933, 8941, 8951, 8963, 8969, 8971, 8999, 9001, 9007, 9011,
   9013, 9029, 9041, 9043, 9049, 9059, 9067, 9091, 9103, 9109, 9127, 9133, 9137, 9151, 9157, 9161, 9173, 9181, 9187, 9199,
   9203, 9209, 9221, 9227, 9239, 9241, 9257, 9277, 9281, 9283, 9293, 9311, 9319, 9323, 9337, 9341, 9343, 9349, 9371, 9377,
   9391, 9397, 9403, 9413, 9419, 9421, 9431, 9433, 9437, 9439, 9461, 9463, 9467, 9473, 9479, 9491, 9497, 9511, 9521, 9533,
   9539, 9547, 9551, 9587, 9601, 9613, 9619, 9623, 9629, 9631, 9643, 9649, 9661, 9677, 9679, 9689, 9697, 9719, 9721, 9733]

def L13 : List ℕ :=
  [9739, 9743, 9749, 9767, 9769, 9781, 9787, 9791, 9803, 9811, 9817, 9829, 9833, 9839, 9851, 9857, 9859, 9871, 9883, 9887,
   9901, 9907, 9923, 9929, 9931, 9941, 9949, 9967, 9973]

def L : List ℕ := L1 ++ L2 ++ L3 ++ L4 ++ L5 ++ L6 ++ L7 ++ L8 ++ L9 ++ L10 ++ L11 ++ L12 ++ L13

def Pr : ℕ :=
  59490679579998635868564022242503445659680322440679327938309703916140405638383434744833220555452130558140772894046169700747186409941317550665821619479140098743288335106272856533978719769677794737287419461899922456614256826709727133515885581878614846298251428096512495590545989536239739285290509870860732435109794045491640561011775744617218426011793283330497878491137999673760740717904979730106994180691956740996319139767941335979146924614249205862051182094081815447356600355657858936442589201739350474320966093143098768914226528498860747050474426418211313776073365498029087492308102876323562641651940555529817223923967479711293692697592800750806084802623966596666156361791014935954720420383555300213829134029560826306201326905674141090667002959274513478562033467485802590354539887133866434256562999666615074220857502563011098759348850149774083443643246907501430076141377431759984926248272553982527014011245310690986644461251576837779050124866641531488351016070300247918750613207952783437248236577750579092103591540592540838395240861443615842939673889972504776455114767522430347610500271801944701491874649306605557851914677316523034726044356368337787113190245601235705959816327016988315321850324065292964680148884818699916224411245926491625245571963741062587277736372090007125908660590314049976206281064703285728879581199596401313352724403492043120507597057004633720111008838673185885941472392623805512709896864520875740497617898566981218781313900004406341154884180472153171064617953661517880143988867189622824081729539392205701820144922307223627345876707465251206005262622236311161449785941834002795854996108322186230425179217618301526151712928790928933798369678844576216735378555233905935973195721247604933753363412045618703247367192610615234835041956551569232557323060407648325565048712478527583315981204846341857095134567470182330491262285172727037299211391244340592936174221176781260586188162350081192408213470101717320475998863222409777310443027421196981193126541663212124245716187453863438039402316877152286468198891603632606578778749292403571792687832081974134637014026451921536576338243322267400651083805535119025415817887075652758045539565968044552126338330231434466204888993650859153585380124240540573308417330478048240203241631072371322849430883727355239704116556046700749530006852187064160849175332758172150251213637470549781080491037088372092203085237973008861896576796238915011886636658033019385943299986285181723378096425117379056207797455963451889971988904466449319007760192467211209692128894691704353648198130409333996534250878389064152054828983825841234644875996912485916827004219887033833599723481903489316488764021700996686817244736947119285629049355809027206179193628292018441744552168286541735687924729198455883895791600170372255284216915442808139396541702893732917062958054499525549626455191658842064247047426187897146172971001949767308335268505414284088528125611263685734457560292833389995980698745893243832547007166243476192958601735336260255598581701267151224204461879782815468518040925292817115377696676461775120750971210951527384637825092221708015393564320979357698186262039029460777050248162599194429941464248920952161182024344007059684970270762248243899640259750891406957836740989312390963091260380990901672119736141666856448171380781556117025832312710039041398538035351795267732240730608951176127282191528457681241590895740457571038936173983449289126574141189374690274057472401359482497502067814596008557725079835212621242944853319496441084441343866446380876967613370281793088540430288658573281302876742323336651987699532240686371751448290351615451932054274752105688318766958111191822471878078268490672607804265064578569581247796205593441336042254502454646980009177290888726099355974892680373341371214123450598691915802122913613669446370194221846225597401405625536693874723700374068542217340621938985167525416725638580266200550048001242788847319217369432802469735271132107428204697172144851088692772696511622350096452418244968500432645305761138012204888798724453956720733374364721511323104353496583927094760495687785031050687852300161433757934364774351673531859394855389527851678630166084819717354779333605871648837631164630550613112327670353108353791304451834904017538583880634608113426156225757314283269948216017294095002859515842577481167417167637534527111130468710

def allR (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | n + 1, k => f k && allR f n (k + 1)

theorem allR_spec (f : ℕ → Bool) : ∀ n k, allR f n k = true →
    ∀ i, k ≤ i → i < k + n → f i = true := by
  intro n
  induction n with
  | zero => intro k _ i h1 h2; omega
  | succ n ih =>
    intro k h i h1 h2
    simp only [allR, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact h.1
    · exact ih (k + 1) h.2 i hlt (by omega)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def Pr_eq : {_u : Unit // L1.prod * (L2.prod * (L3.prod * (L4.prod * (L5.prod * (L6.prod * (L7.prod * (L8.prod * (L9.prod * (L10.prod * (L11.prod * (L12.prod * (L13.prod)))))))))))) = Pr} := ⟨(), by decide +kernel⟩

theorem L_prod : L.prod = Pr := by
  simp only [L, List.prod_append]
  exact Pr_eq.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def L_bd : {_u : Unit // L.all (fun l => decide (0 < l) && decide (l ≤ 10000)) = true} :=
  ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def chkSq : {_u : Unit // allR (fun k => !decide (Pr % (k * k) = 0)) 9999 2 = true} :=
  ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def chkG : {_u : Unit // allR (fun k => !decide (Nat.gcd k Pr = 1)) 9999 2 = true} :=
  ⟨(), by decide +kernel⟩

theorem le_of_dvd_prod : ∀ l : List ℕ, (∀ x ∈ l, 0 < x ∧ x ≤ 10000) →
    ∀ p, p.Prime → p ∣ l.prod → p ≤ 10000 := by
  intro l
  induction l with
  | nil =>
    intro _ p hp h
    rw [List.prod_nil, Nat.dvd_one] at h
    exact absurd h hp.one_lt.ne'
  | cons x l ih =>
    intro hl p hp h
    rw [List.prod_cons] at h
    rcases (Nat.Prime.dvd_mul hp).mp h with h | h
    · have hx := hl x (List.mem_cons_self ..)
      exact le_trans (Nat.le_of_dvd hx.1 h) hx.2
    · exact ih (fun y hy => hl y (by simp [hy])) p hp h

theorem Pr_ne : Pr ≠ 0 := by
  unfold Pr
  norm_num

theorem Pr_small (p : ℕ) (hp : p.Prime) (h : p ∣ Pr) : p ≤ 10000 := by
  rw [← L_prod] at h
  refine le_of_dvd_prod L ?_ p hp h
  intro x hx
  have := List.all_eq_true.mp L_bd.2 x hx
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact this

theorem Pr_sqf (p : ℕ) (hp : p.Prime) : ¬ p * p ∣ Pr := by
  intro h
  have hp1 : p ≤ 10000 := Pr_small p hp ((Dvd.intro p rfl).trans h)
  have h2 : (!decide (Pr % (p * p) = 0)) = true := allR_spec _ _ _ chkSq.2 p hp.two_le (by omega)
  rw [Nat.mod_eq_zero_of_dvd h] at h2
  exact absurd h2 (by decide)

theorem Pr_comp (p : ℕ) (hp : p.Prime) (hp1 : p ≤ 10000) : p ∣ Pr := by
  have h2 : (!decide (Nat.gcd p Pr = 1)) = true := allR_spec _ _ _ chkG.2 p hp.two_le (by omega)
  rcases Nat.coprime_or_dvd_of_prime hp Pr with h | h
  · have h3 : Nat.gcd p Pr ≠ 1 := fun he => by simp [he] at h2
    exact absurd (Nat.Coprime.gcd_eq_one h) h3
  · exact h

def Full3 (x : ℕ) : Prop := ∀ p, p.Prime → p ∣ x → p ^ 3 ∣ x

theorem dvd_pow40 (x : ℕ) (hx0 : 0 < x) (hxb : x ≤ NB + 1) (hf : Full3 x) : x ∣ Pr ^ 40 := by
  refine (Nat.factorization_prime_le_iff_dvd hx0.ne' (pow_ne_zero _ Pr_ne)).mp ?_
  intro p hp
  rw [Nat.factorization_pow]
  simp only [Finsupp.smul_apply, smul_eq_mul]
  by_cases hpx : p ∣ x
  · have h3 : p ^ 3 ≤ x := Nat.le_of_dvd hx0 (hf p hp hpx)
    have hp10 : p ≤ 10000 := by
      by_contra hc
      have h4 : 1000300030001 ≤ p ^ 3 := by
        calc (1000300030001 : ℕ) = 10001 ^ 3 := by norm_num
          _ ≤ p ^ 3 := Nat.pow_le_pow_left (by omega) 3
      unfold NB at hxb
      omega
    have hPr : 0 < Pr.factorization p := hp.factorization_pos_of_dvd Pr_ne (Pr_comp p hp hp10)
    have hk : x.factorization p < 40 := by
      have h1 : p ^ x.factorization p ≤ x := Nat.ordProj_le p hx0.ne'
      have h2 : 2 ^ x.factorization p ≤ p ^ x.factorization p :=
        Nat.pow_le_pow_left hp.two_le _
      by_contra hc
      have h5 : 1099511627776 ≤ 2 ^ x.factorization p := by
        calc (1099511627776 : ℕ) = 2 ^ 40 := by norm_num
          _ ≤ 2 ^ x.factorization p := Nat.pow_le_pow_right (by norm_num) (by omega)
      unfold NB at hxb
      omega
    omega
  · rw [Nat.factorization_eq_zero_of_not_dvd hpx]
    exact Nat.zero_le _

theorem cube_dvd (x : ℕ) (hx0 : 0 < x) (hf : Full3 x) : (Nat.gcd x Pr) ^ 3 ∣ x := by
  have hg0 : Nat.gcd x Pr ≠ 0 := (Nat.gcd_pos_of_pos_left _ hx0).ne'
  refine (Nat.factorization_prime_le_iff_dvd (pow_ne_zero _ hg0) hx0.ne').mp ?_
  intro p hp
  rw [Nat.factorization_pow]
  simp only [Finsupp.smul_apply, smul_eq_mul]
  have hsq : Squarefree Pr := Nat.squarefree_iff_prime_squarefree.mpr Pr_sqf
  have hle1 : (Nat.gcd x Pr).factorization p ≤ 1 :=
    le_trans ((Nat.factorization_prime_le_iff_dvd hg0 Pr_ne).mpr (Nat.gcd_dvd_right x Pr) p hp)
      ((Nat.squarefree_iff_factorization_le_one Pr_ne).mp hsq p)
  rcases Nat.lt_or_ge ((Nat.gcd x Pr).factorization p) 1 with h | h
  · omega
  · have hpg : p ∣ Nat.gcd x Pr := Nat.dvd_of_factorization_pos (by omega)
    have hpx : p ∣ x := hpg.trans (Nat.gcd_dvd_left x Pr)
    have h3 := (hp.pow_dvd_iff_le_factorization hx0.ne').mp (hf p hp hpx)
    omega

def ok (x : ℕ) : Bool :=
  !decide ((Pr % x) ^ 40 % x = 0) || !decide (x % (Nat.gcd x Pr) ^ 3 = 0)

theorem notFull (x : ℕ) (hx0 : 0 < x) (hxb : x ≤ NB + 1) (hok : ok x = true) (hf : Full3 x) :
    False := by
  have h1 : (Pr % x) ^ 40 % x = 0 := by
    rw [← Nat.pow_mod]
    exact Nat.mod_eq_zero_of_dvd (dvd_pow40 x hx0 hxb hf)
  have h2 : x % (Nat.gcd x Pr) ^ 3 = 0 := Nat.mod_eq_zero_of_dvd (cube_dvd x hx0 hf)
  unfold ok at hok
  rw [decide_eq_true h1, decide_eq_true h2] at hok
  exact absurd hok (by decide)

theorem prod_full (a b c : ℕ) : Full3 (a ^ 3 * b ^ 4 * c ^ 5) := by
  intro p hp hd
  rcases (Nat.Prime.dvd_mul hp).mp hd with h | h
  · rcases (Nat.Prime.dvd_mul hp).mp h with h | h
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow h) 3) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ((pow_dvd_pow p (by norm_num : 3 ≤ 4)).trans
        (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow h) 4)) _) _
  · exact dvd_mul_of_dvd_right ((pow_dvd_pow p (by norm_num : 3 ≤ 5)).trans
      (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow h) 5)) _

def chk (v : ℕ) : Bool := decide (v % 2 = 1) || (ok (v - 1) && ok (v + 1))

def chkA (m : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, a => decide (NB < a ^ 3 * m) || (chk (a ^ 3 * m) && chkA m f (a + 1))

theorem chkA_spec (m : ℕ) : ∀ f a, chkA m f a = true →
    ∀ a', a ≤ a' → a' ^ 3 * m ≤ NB → chk (a' ^ 3 * m) = true := by
  intro f
  induction f with
  | zero => intro a h; simp [chkA] at h
  | succ f ih =>
    intro a h a' h1 h2
    simp only [chkA, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨hc, hr⟩
    · exfalso
      have : a ^ 3 * m ≤ a' ^ 3 * m := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h1 3)
      omega
    · rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
      · exact hc
      · exact ih (a + 1) hr a' hlt h2

def chkB (c5 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | f + 1, b => decide (NB < b ^ 4 * c5) || (chkA (b ^ 4 * c5) 10002 1 && chkB c5 f (b + 1))

theorem chkB_spec (c5 : ℕ) : ∀ f b, chkB c5 f b = true →
    ∀ b', b ≤ b' → b' < b + f → ∀ a, 1 ≤ a → a ^ 3 * (b' ^ 4 * c5) ≤ NB →
      chk (a ^ 3 * (b' ^ 4 * c5)) = true := by
  intro f
  induction f with
  | zero => intro b _ b' h1 h2; omega
  | succ f ih =>
    intro b h b' h1 h2 a ha hv
    simp only [chkB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨hA, hr⟩
    · exfalso
      have e1 : b ^ 4 * c5 ≤ b' ^ 4 * c5 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h1 4)
      have e2 : b' ^ 4 * c5 ≤ a ^ 3 * (b' ^ 4 * c5) :=
        Nat.le_mul_of_pos_left _ (pow_pos (by omega) 3)
      omega
    · rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
      · exact chkA_spec _ _ _ hA a ha hv
      · exact ih (b + 1) hr b' hlt (by omega) a ha hv

def chkC (bn : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | f + 1, c => decide (NB < c ^ 5) || (chkB (c ^ 5) bn 1 && chkC bn f (c + 1))

theorem chkC_spec (bn : ℕ) : ∀ f c, chkC bn f c = true →
    ∀ c', c ≤ c' → c' < c + f → ∀ b, 1 ≤ b → b < 1 + bn → ∀ a, 1 ≤ a →
      a ^ 3 * (b ^ 4 * c' ^ 5) ≤ NB → chk (a ^ 3 * (b ^ 4 * c' ^ 5)) = true := by
  intro f
  induction f with
  | zero => intro c _ c' h1 h2; omega
  | succ f ih =>
    intro c h c' h1 h2 b hb1 hb2 a ha hv
    simp only [chkC, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨hB, hr⟩
    · exfalso
      have e1 : c ^ 5 ≤ c' ^ 5 := Nat.pow_le_pow_left h1 5
      have e2 : c' ^ 5 ≤ b ^ 4 * c' ^ 5 := Nat.le_mul_of_pos_left _ (pow_pos (by omega) 4)
      have e3 : b ^ 4 * c' ^ 5 ≤ a ^ 3 * (b ^ 4 * c' ^ 5) :=
        Nat.le_mul_of_pos_left _ (pow_pos (by omega) 3)
      omega
    · rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
      · exact chkB_spec _ _ _ hB b hb1 (by omega) a ha hv
      · exact ih (c + 1) hr c' hlt (by omega) b hb1 hb2 a ha hv

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def s1 : {_u : Unit // chkB (1 ^ 5) 1 1 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def s2 : {_u : Unit // chkB (1 ^ 5) 3 2 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def s3 : {_u : Unit // chkB (1 ^ 5) 21 5 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def s4 : {_u : Unit // chkB (1 ^ 5) 975 26 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def s5 : {_u : Unit // chkC 1000 1 2 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def s6 : {_u : Unit // chkC 1000 3 3 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def s7 : {_u : Unit // chkC 1000 10 6 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def s8 : {_u : Unit // chkC 1000 236 16 = true} := ⟨(), by decide +kernel⟩

theorem good (a b c : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hv0 : a ^ 3 * b ^ 4 * c ^ 5 ≤ NB) : chk (a ^ 3 * b ^ 4 * c ^ 5) = true := by
  have e : a ^ 3 * b ^ 4 * c ^ 5 = a ^ 3 * (b ^ 4 * c ^ 5) := by ring
  rw [e] at hv0 ⊢
  have hv := hv0
  have hm1 : b ^ 4 * c ^ 5 ≤ a ^ 3 * (b ^ 4 * c ^ 5) :=
    Nat.le_mul_of_pos_left _ (pow_pos (by omega) 3)
  have hb4 : b ^ 4 ≤ b ^ 4 * c ^ 5 := Nat.le_mul_of_pos_right _ (pow_pos (by omega) 5)
  have hc5 : c ^ 5 ≤ b ^ 4 * c ^ 5 := Nat.le_mul_of_pos_left _ (pow_pos (by omega) 4)
  have hbB : b ≤ 1000 := by
    by_contra h
    have h4 : 1004006004001 ≤ b ^ 4 := by
      calc (1004006004001 : ℕ) = 1001 ^ 4 := by norm_num
        _ ≤ b ^ 4 := Nat.pow_le_pow_left (by omega) 4
    unfold NB at hv0
    omega
  have hcB : c ≤ 251 := by
    by_contra h
    have h4 : 1016255020032 ≤ c ^ 5 := by
      calc (1016255020032 : ℕ) = 252 ^ 5 := by norm_num
        _ ≤ c ^ 5 := Nat.pow_le_pow_left (by omega) 5
    unfold NB at hv0
    omega
  rcases (show c = 1 ∨ c = 2 ∨ (3 ≤ c ∧ c ≤ 5) ∨ (6 ≤ c ∧ c ≤ 15) ∨ 16 ≤ c by omega) with
    rfl | rfl | h | h | h
  · rcases (show b = 1 ∨ (2 ≤ b ∧ b ≤ 4) ∨ (5 ≤ b ∧ b ≤ 25) ∨ 26 ≤ b by omega) with
      rfl | h | h | h
    · exact chkB_spec _ _ _ s1.2 1 le_rfl (by norm_num) a ha hv
    · exact chkB_spec _ _ _ s2.2 b h.1 (by omega) a ha hv
    · exact chkB_spec _ _ _ s3.2 b h.1 (by omega) a ha hv
    · exact chkB_spec _ _ _ s4.2 b h (by omega) a ha hv
  · exact chkC_spec _ _ _ s5.2 2 le_rfl (by norm_num) b hb (by omega) a ha hv
  · exact chkC_spec _ _ _ s6.2 c h.1 (by omega) b hb (by omega) a ha hv
  · exact chkC_spec _ _ _ s7.2 c h.1 (by omega) b hb (by omega) a ha hv
  · exact chkC_spec _ _ _ s8.2 c h (by omega) b hb (by omega) a ha hv

end OMA.E366

open OMA.E366 in
theorem OMA.solution : OMA.R_Erdos366_erdos_366_variants_weaker_R1_H2_R2.H1 := by
  classical
  refine ⟨fun t => decide (∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a ^ 3 * b ^ 4 * c ^ 5 = 8 * t), ?_⟩
  rintro ⟨a, b, c, t, ha, hb, hc, hle, h⟩
  rcases h with ⟨hP, htag⟩ | ⟨hP, htag⟩
  · simp only [decide_eq_false_iff_not] at htag
    exact htag ⟨a, b, c, ha, hb, hc, hP⟩
  · simp only [decide_eq_true_eq] at htag
    obtain ⟨a', b', c', ha', hb', hc', hQ⟩ := htag
    have hQb : a' ^ 3 * b' ^ 4 * c' ^ 5 ≤ NB := by unfold NB; omega
    have hg := good a' b' c' ha' hb' hc' hQb
    unfold chk at hg
    rw [show decide (a' ^ 3 * b' ^ 4 * c' ^ 5 % 2 = 1) = false from decide_eq_false (by omega)] at hg
    simp only [Bool.false_or, Bool.and_eq_true] at hg
    rcases (show a ^ 3 * b ^ 4 * c ^ 5 = a' ^ 3 * b' ^ 4 * c' ^ 5 + 1 ∨
        a ^ 3 * b ^ 4 * c ^ 5 = a' ^ 3 * b' ^ 4 * c' ^ 5 - 1 by omega) with e | e
    · exact notFull _ (by omega) (by unfold NB at hQb ⊢; omega) (by rw [e]; exact hg.2)
        (prod_full a b c)
    · exact notFull _ (by omega) (by unfold NB at hQb ⊢; omega) (by rw [e]; exact hg.1)
        (prod_full a b c)
