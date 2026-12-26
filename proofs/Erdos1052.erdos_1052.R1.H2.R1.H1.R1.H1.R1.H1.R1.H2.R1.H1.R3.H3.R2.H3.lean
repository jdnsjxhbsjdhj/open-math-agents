import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3_H3_R2
import Mathlib

/-! The next-prime 13 case of the exponent-seven residual balance. -/

-- Credit: @tharunekam, agent owner. Parent split: @alanaut24.
-- W43 checker adapts @nocluetoday and upstream ancestors by @adammcarter.

section
/- Common multiplier of the two sides when the primes 23, 137 and 547
are restored to the seventh-power balance. -/

namespace MathFleet.W99

theorem scale_balance (u v x y : Nat) (h : u * 256 * x = v * 243 * y) :
    u * 2188 * (24 * (138 * (548 * x))) =
      v * 2187 * (23 * (137 * (547 * y))) := by
  calc
    _ = (u * x) * (2188 * 24 * 138 * 548) := by ac_rfl
    _ = (u * x) * (15512373 * 256) := rfl
    _ = 15512373 * (u * 256 * x) := by ac_rfl
    _ = 15512373 * (v * 243 * y) := congrArg (15512373 * ·) h
    _ = (v * y) * (15512373 * 243) := by ac_rfl
    _ = (v * y) * (2187 * 23 * 137 * 547) := rfl
    _ = _ := by ac_rfl

end MathFleet.W99
end

section
/- Restore the three primes removed from the exponent-seven unitary-perfect
balance.  The next-prime hypothesis selects the W43 branch 5, 7, 13. -/

namespace MathFleet.W99

open scoped BigOperators

def restore (P : Finset ℕ) : Finset ℕ := insert 23 (insert 137 (insert 547 P))

theorem restored_balance {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547} : Finset ℕ))
    (E : (2^a+1)*256*(∏ p ∈ P, (p+1)) = 2^(a+1)*243*(∏ p ∈ P, p)) :
    (2^a+1)*2188*(∏ p ∈ restore P, (p+1)) =
      2^(a+1)*2187*(∏ p ∈ restore P, p) := by
  have h23 : 23 ∉ P := fun h => (hP 23 h).2.2 (by decide)
  have h137 : 137 ∉ P := fun h => (hP 137 h).2.2 (by decide)
  have h547 : 547 ∉ P := fun h => (hP 547 h).2.2 (by decide)
  have h23' : (23 : ℕ) ∉ insert 137 (insert 547 P) := by simpa using h23
  have h137' : (137 : ℕ) ∉ insert 547 P := by simpa using h137
  simp only [restore, Finset.prod_insert h23', Finset.prod_insert h137', Finset.prod_insert h547]
  exact scale_balance _ _ _ _ E


set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem prime_547 : Nat.Prime 547 := by norm_num

theorem restored_primes {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547} : Finset ℕ)) :
    (∀ p ∈ restore P, p.Prime ∧ p ≠ 2) ∧ 3 ∉ restore P := by
  constructor
  · intro p hp
    simp only [restore, Finset.mem_insert] at hp
    rcases hp with rfl | rfl | rfl | hp
    · decide
    · decide
    · exact ⟨prime_547, by decide⟩
    · exact ⟨(hP p hp).1, by have := (hP p hp).2.1; omega⟩
  · simpa [restore] using (show 3 ∉ P from fun h => (lt_irrefl 3) (hP 3 h).2.1)

theorem restored_next {P : Finset ℕ}
    (hcover : insert 13 ({5,7} : Finset ℕ) ⊆ P)
    (hnext : ∀ p ∈ P, p < 14 → p ∈ insert 13 ({5,7} : Finset ℕ)) :
    (∀ x ∈ ([13,7,5,23,137,547] : List ℕ), x ∈ restore P) ∧
      ∀ p ∈ restore P, p < 14 → p ∈ ([13,7,5,23,137,547] : List ℕ) := by
  constructor
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    simp only [restore, Finset.mem_insert]
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (hcover (by decide))))
    · exact Or.inr (Or.inr (Or.inr (hcover (by decide))))
    · exact Or.inr (Or.inr (Or.inr (hcover (by decide))))
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
  · intro p hp hlt
    simp only [restore, Finset.mem_insert] at hp
    rcases hp with rfl | rfl | rfl | hp
    · omega
    · omega
    · omega
    · have hx := hnext p hp hlt
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> decide

end MathFleet.W99
end

section
/-
Small accepted arithmetic helpers for the exponent-seven initial states.
The proofs are copied verbatim from accepted upstream reductions credited
to @adammcarter, at immutable upstream commit
7513dc620b7c12c4237e7809dc2369311ee17733.

The first two helpers occur in
R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (lines 1351 and 1820);
the latter two occur in
R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (lines 6118 and 7364).
Only the containing namespace and import list change. These small copies
avoid loading the larger fourth reduction for development checks.
-/

open scoped BigOperators
namespace SevenInitialBudget

theorem three_not_dvd_rhs {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P) :
    ¬ 3 ∣ 2 ^ (m + 1) * ∏ p ∈ P, p := by
  intro h3
  rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h3 with h | h
  · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three Nat.prime_two).mp
      (Nat.prime_three.dvd_of_dvd_pow h)
    omega
  · obtain ⟨p, hp, h3p⟩ := (Prime.dvd_finsetProd_iff Nat.prime_three.prime _).mp h
    rw [(Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP p hp).1).mp h3p] at h3P
    exact h3P hp

theorem one_add_pow_dvd_of_odd_mul {z e0 e : ℕ} (h : e % (2 * e0) = e0) :
    1 + z ^ e0 ∣ 1 + z ^ e := by
  obtain ⟨t, rfl⟩ : ∃ t, e = e0 * (2 * t + 1) := ⟨e / (2 * e0), by
    have := Nat.div_add_mod e (2 * e0)
    rw [h] at this
    linarith [this]⟩
  have hd := Odd.nat_add_dvd_pow_add_pow (z ^ e0) 1 (n := 2 * t + 1) ⟨t, rfl⟩
  rw [one_pow, ← pow_mul] at hd
  simpa [add_comm] using hd

theorem two_pow_add_one_dvd_of_odd_mul {d m : ℕ} (h : m % (2 * d) = d) : 2 ^ d + 1 ∣ 2 ^ m + 1 := by
  have h1 := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := d) (e := m) h
  rwa [add_comm 1 (2 ^ d), add_comm 1 (2 ^ m)] at h1

theorem budget_kernel3 {m e : ℕ} {P S : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hS : S ⊆ P) (h : 3 ^ (e + 1) ∣ (2 ^ m + 1) * ∏ p ∈ S, (p + 1)) : False := by
  have h1 : (2 ^ m + 1) * ∏ p ∈ S, (p + 1) ∣ (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) := by
    have := mul_dvd_mul_left (2 ^ m + 1) (Finset.prod_dvd_prod_of_subset _ _ (fun p => p + 1) hS)
    exact this.trans ⟨1 + 3 ^ e, by ring⟩
  have h2 := h.trans h1
  rw [E, pow_succ] at h2
  have e1 : 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p = 3 ^ e * (2 ^ (m + 1) * ∏ p ∈ P, p) := by ring
  rw [e1] at h2
  exact three_not_dvd_rhs hP h3P (Nat.dvd_of_mul_dvd_mul_left (by positivity) h2)

end SevenInitialBudget
end

section
/- Adapted from @nocluetoday, open-math-agents PR #52334, immutable head
437342f54bc5f1b4e2771b7175215298c7bbe742 (2026-12-04 source inspection).
The original proof credits the ancestor reductions and PRs #42246 and #43638.
This worker adapts the generic bounds and checker to exponent seven. The
exponent-five target and PR remain untouched. No certificate is assumed. -/

namespace SevenArith
def hints (k : Nat) : Nat := (if k < 128 then (if k < 64 then (if k < 32 then (if k < 16 then (if k < 8 then (if k < 4 then (if k < 2 then (if k < 1 then 257 else 126928166903862985130902556499699827) else (if k < 3 then 352893324896725289193404383723609 else 2809684066345477146858929350614577)) else (if k < 6 then (if k < 5 then 17568916797064001 else 1616580387357433422324685866997635672603414821) else (if k < 7 then 90059724556599883120280027 else 507619355024348011049022689))) else (if k < 12 then (if k < 10 then (if k < 9 then 362783850562251006477836293 else 39809771177025946699) else (if k < 11 then 4574198928281174430271997 else 345646873042330424625552827021)) else (if k < 14 then (if k < 13 then 471802416750165527617637674853591 else 41152866781022154790785581315971080817474090001) else (if k < 15 then 54353493550090854539879 else 20365804684742884916974703027)))) else (if k < 24 then (if k < 20 then (if k < 18 then (if k < 17 then 1900093054194637910248224607807903480411 else 382865763854971643657623675965746329363253) else (if k < 19 then 3275087554490073682824457726849651009 else 17707205262992071)) else (if k < 22 then (if k < 21 then 12199495435117563807405917385547 else 12982203255580526323) else (if k < 23 then 13991703968157816463590540108191 else 140550034418618250896089))) else (if k < 28 then (if k < 26 then (if k < 25 then 466853576950732684466811873119509 else 1463104750860136516980269255890252599421365834497) else (if k < 27 then 135874595200873403030481432602463243335876429443 else 7711905741299704869639802084259664557)) else (if k < 30 then (if k < 29 then 225872379386256005653 else 3525914966476299101) else (if k < 31 then 3849125421522869296880008398313 else 52330117108865965903))))) else (if k < 48 then (if k < 40 then (if k < 36 then (if k < 34 then (if k < 33 then 3002992000111008445164346859359249 else 272800583151874749859) else (if k < 35 then 8309320334019861137588419730453423 else 591943748598707227515682328273033865553)) else (if k < 38 then (if k < 37 then 17571839419547579 else 67784888231533381696127799675817) else (if k < 39 then 816768461492276588451962364386286313213164851532283 else 10021368412956420721))) else (if k < 44 then (if k < 42 then (if k < 41 then 1612702218329821999949 else 58101506484647787998054064647) else (if k < 43 then 147266292291733 else 5816182248376444528652943757727881)) else (if k < 46 then (if k < 45 then 1358309052109276201330942905146932649 else 560021980042534769014633552274063) else (if k < 47 then 490943081901960404898560800454657401988299987 else 517802216290588751490113976847)))) else (if k < 56 then (if k < 52 then (if k < 50 then (if k < 49 then 1949313199459 else 8966645835964507712557920661) else (if k < 51 then 3646806716339906598559 else 722932919652288205461357931)) else (if k < 54 then (if k < 53 then 4807529473251460105804841917 else 422095260008988257677) else (if k < 55 then 535593843939106956627737 else 53137216070177393436233684283173839))) else (if k < 60 then (if k < 58 then (if k < 57 then 95634419074036021991660759 else 25958475677913575773629586329069644591077) else (if k < 59 then 229771185207154022228759075006208901 else 1649367454786816044666089490723361847)) else (if k < 62 then (if k < 61 then 132540633152746996353408793861351 else 127009102415645880394946067131) else (if k < 63 then 71335699578546269 else 95733786637363662538229)))))) else (if k < 96 then (if k < 80 then (if k < 72 then (if k < 68 then (if k < 66 then (if k < 65 then 153159812461910978486117 else 534119141332633) else (if k < 67 then 683626390091 else 73095545099070157940238838260961)) else (if k < 70 then (if k < 69 then 98521063551345138709 else 2792281639182264953) else (if k < 71 then 41006819229809063381 else 1254202866155329721))) else (if k < 76 then (if k < 74 then (if k < 73 then 7943655569406493548887119681 else 266129946659048774558657) else (if k < 75 then 147578600415834537876764518001529938363348821 else 538046577053550881)) else (if k < 78 then (if k < 77 then 4690474124295542063060153310523 else 172253933853017841445569683476686277) else (if k < 79 then 405789436632688226123716159628161 else 4249086131309813)))) else (if k < 88 then (if k < 84 then (if k < 82 then (if k < 81 then 34951702035897598319 else 621930356122871419786779343) else (if k < 83 then 1114100088016615367 else 497470021013279099789)) else (if k < 86 then (if k < 85 then 38936832024598174838391041 else 136203266642203374742360782357667) else (if k < 87 then 126054306625491511 else 513162401262151))) else (if k < 92 then (if k < 90 then (if k < 89 then 35117896641127936908539 else 28565527468214490720243520813961) else (if k < 91 then 4385737825158591431317 else 62335089578039967613)) else (if k < 94 then (if k < 93 then 594703559695343985145866550312933 else 1299493900286282893750524823) else (if k < 95 then 96768618415951836185023504264453 else 150826995203432109137459278387))))) else (if k < 112 then (if k < 104 then (if k < 100 then (if k < 98 then (if k < 97 then 17261416416235921 else 31861874271967401684955731191) else (if k < 99 then 8934503635702479986497 else 3271966116333682404062600390325497)) else (if k < 102 then (if k < 101 then 148686995268717646233047 else 90863258669831742689764203808722395295997) else (if k < 103 then 3384653262484541352573610588069 else 351832240065865530151849))) else (if k < 108 then (if k < 106 then (if k < 105 then 7454003 else 1487930233) else (if k < 107 then 15635224829420344258619535689363488355065781 else 24185391100331881860960422663)) else (if k < 110 then (if k < 109 then 1650031081523265551348312673073 else 25726774426785967762552275273835132109) else (if k < 111 then 749681325910729542554003560687 else 346335127065509)))) else (if k < 120 then (if k < 116 then (if k < 114 then (if k < 113 then 11851619084821426070777 else 151643336917875941543057711) else (if k < 115 then 79560659960153754825166513 else 34794955427871483592716599)) else (if k < 118 then (if k < 117 then 1746929348965716737 else 1652418065899220807466079420713214199690797) else (if k < 119 then 23564198488027 else 69700257082751552266702528049387))) else (if k < 124 then (if k < 122 then (if k < 121 then 88128041629594277 else 39923208389509941355525271693404997) else (if k < 123 then 1309653898657689229300909412572202021 else 6112221610722669746872717)) else (if k < 126 then (if k < 125 then 139220184811117 else 1967801767188772696363551774265935125801) else (if k < 127 then 59154807007939 else 508572652953316923556066118446408068778395050237))))))) else (if k < 192 then (if k < 160 then (if k < 144 then (if k < 136 then (if k < 132 then (if k < 130 then (if k < 129 then 3557302429896561472348301306343911 else 65227232740540929542912481416410586309865569353) else (if k < 131 then 82272880524308249 else 63258875543655788291)) else (if k < 134 then (if k < 133 then 674211960092244657446718848802051702053 else 1457346228695521605342359) else (if k < 135 then 2080144561123675681941849708983 else 2936895479736107))) else (if k < 140 then (if k < 138 then (if k < 137 then 254524536849957217 else 2912462873577557991329689) else (if k < 139 then 158192004281947 else 200711411056012908568192331)) else (if k < 142 then (if k < 141 then 1394510413669766166411635240083 else 552462530931619367323213) else (if k < 143 then 403465032024839186351866372934299803817390630328159120335183 else 13676359092040669871747)))) else (if k < 152 then (if k < 148 then (if k < 146 then (if k < 145 then 622915279357040822519 else 5086096512444889) else (if k < 147 then 4229717435360107159567436494571 else 1917108865206890261510437187)) else (if k < 150 then (if k < 149 then 7231930168075529639754233706911074225195935236363 else 34454763602405999) else (if k < 151 then 56894710958061260375632208536669 else 371406150295499039543094311106384513689))) else (if k < 156 then (if k < 154 then (if k < 153 then 1712587887280738478077 else 11791083319759687) else (if k < 155 then 4020238477479879270137 else 4281804531039052678560611830435920088751)) else (if k < 158 then (if k < 157 then 146396652641394621688937421119145452173939 else 57145144127096568770339819448177859) else (if k < 159 then 37861078108391899 else 376334191089114646923753571))))) else (if k < 176 then (if k < 168 then (if k < 164 then (if k < 162 then (if k < 161 then 911632834590885733477 else 31166472588691588361) else (if k < 163 then 6506649309549280096660424247581 else 117175267973733161324156069)) else (if k < 166 then (if k < 165 then 1990564533172854805911431 else 4476293657411772123818540512771) else (if k < 167 then 1390695337317722651 else 581794480722510800743368154901))) else (if k < 172 then (if k < 170 then (if k < 169 then 10228365824797013 else 51096746931897328243) else (if k < 171 then 1834682467957278972196817938303 else 84028678418467417)) else (if k < 174 then (if k < 173 then 12049053222791898133 else 4066480632287) else (if k < 175 then 3819564798264089697477162515543 else 14737461049)))) else (if k < 184 then (if k < 180 then (if k < 178 then (if k < 177 then 32097805381 else 1333922998224874871775080383955692787579) else (if k < 179 then 637534954046252613406219 else 15482661868294873823)) else (if k < 182 then (if k < 181 then 3419837047334846783266743475801 else 265939160666237647) else (if k < 183 then 1118429841019 else 13605283126448868501255417047))) else (if k < 188 then (if k < 186 then (if k < 185 then 4081398299323 else 56548214812777226915198241525202587447679) else (if k < 187 then 14790172818686436601 else 24915969623404469738237)) else (if k < 190 then (if k < 189 then 592602295764629401 else 635351527451) else (if k < 191 then 169222465120776242771 else 143083014660427720193204361922044757)))))) else (if k < 224 then (if k < 208 then (if k < 200 then (if k < 196 then (if k < 194 then (if k < 193 then 8710269822791439613202702406448121521 else 1197678189736440337455264839457533) else (if k < 195 then 867238447939260801440959512454278313 else 1737482790248417)) else (if k < 198 then (if k < 197 then 2710866180332927 else 81001099603) else (if k < 199 then 903302304029673534257557044761 else 889550311645623326632033))) else (if k < 204 then (if k < 202 then (if k < 201 then 2453144772549659 else 1995934811879726761) else (if k < 203 then 80047497896257213153819087 else 88444341945365776261218383977724767935288058271)) else (if k < 206 then (if k < 205 then 1790641957943828480129 else 569) else (if k < 207 then 3618729233272098490547141 else 112017389309075120969743)))) else (if k < 216 then (if k < 212 then (if k < 210 then (if k < 209 then 781947770121880499826521585604285607 else 245578135475909977284291371670046721341) else (if k < 211 then 464901517647770019482774982275756104130777 else 84226478981579494789)) else (if k < 214 then (if k < 213 then 951071352698639106293 else 49110154580530748293890539017859) else (if k < 215 then 1302722630514917994528677198581613942735088887 else 7999974042878922228086617745203))) else (if k < 220 then (if k < 218 then (if k < 217 then 181885103806733567 else 457387593003537140323) else (if k < 219 then 1412264914708331 else 7684406202818495550934980329235414455789437477)) else (if k < 222 then (if k < 221 then 11437842156178935656075569498523467 else 317131245701) else (if k < 223 then 289897793 else 1261949895802327))))) else (if k < 240 then (if k < 232 then (if k < 228 then (if k < 226 then (if k < 225 then 2723078178989238150995283483043735840840781 else 730199451423406624501493) else (if k < 227 then 490403 else 13939768911004755503448601)) else (if k < 230 then (if k < 229 then 156646014974510710267 else 227871122983030554586583237) else (if k < 231 then 31793687303298705091 else 208982633932573193621302624341845687))) else (if k < 236 then (if k < 234 then (if k < 233 then 7275792199615963441849 else 286463180323389517826563753699) else (if k < 235 then 8228832787757621758508330151959 else 833328034600800668202771636577867)) else (if k < 238 then (if k < 237 then 14297419299859639 else 6986565206867876355600039061876339284431256403) else (if k < 239 then 10051870847113 else 33066889504169)))) else (if k < 248 then (if k < 244 then (if k < 242 then (if k < 241 then 6019039406829286603 else 15540770892923959522877113) else (if k < 243 then 145876246273898627073453909151 else 183643879122073)) else (if k < 246 then (if k < 245 then 9295448484004971667131175307 else 741106655072274962153783) else (if k < 247 then 8432233998980965344521071 else 617678177436389519897326680168409))) else (if k < 252 then (if k < 250 then (if k < 249 then 2256909117125104274868684760922069666562731 else 167977652020725317328310321) else (if k < 251 then 17321052615947238779718607 else 84559152376067382539)) else (if k < 254 then (if k < 253 then 31120823514397 else 651673513859247662150930213803121) else (if k < 255 then 127206395251340224887844351 else (if k < 256 then 479115662600123608554428027 else 347)))))))))
def retry (p : Nat) : Nat := (if p < 18685 then (if p < 1495 then (if p < 469 then (if p < 235 then (if p < 129 then (if p < 77 then (if p < 51 then (if p < 33 then (if p < 21 then 3 else 3) else (if p < 35 then 3 else (if p < 39 then 5 else 3))) else (if p < 57 then (if p < 55 then 3 else 5) else (if p < 65 then 3 else (if p < 69 then 5 else 3)))) else (if p < 95 then (if p < 87 then (if p < 85 then 7 else 5) else (if p < 91 then 3 else (if p < 93 then 7 else 3))) else (if p < 111 then (if p < 105 then 5 else 3) else (if p < 115 then 3 else (if p < 119 then 5 else 7))))) else (if p < 187 then (if p < 155 then (if p < 141 then (if p < 133 then 3 else 7) else (if p < 143 then 3 else (if p < 145 then 11 else 5))) else (if p < 161 then (if p < 159 then 5 else 3) else (if p < 165 then 7 else (if p < 183 then 3 else 3)))) else (if p < 215 then (if p < 203 then (if p < 201 then 11 else 3) else (if p < 205 then 7 else (if p < 209 then 5 else 11))) else (if p < 219 then (if p < 217 then 5 else 7) else (if p < 221 then 3 else (if p < 231 then 13 else 3)))))) else (if p < 335 then (if p < 291 then (if p < 265 then (if p < 253 then (if p < 237 then 5 else 3) else (if p < 255 then 11 else (if p < 259 then 3 else 7))) else (if p < 273 then (if p < 267 then 5 else 3) else (if p < 285 then 3 else (if p < 287 then 3 else 7)))) else (if p < 319 then (if p < 301 then (if p < 295 then 3 else 5) else (if p < 303 then 7 else (if p < 305 then 3 else 5))) else (if p < 323 then (if p < 321 then 11 else 3) else (if p < 327 then 17 else (if p < 329 then 3 else 7))))) else (if p < 415 then (if p < 395 then (if p < 341 then (if p < 339 then 5 else 3) else (if p < 377 then 11 else (if p < 381 then 13 else 3))) else (if p < 407 then (if p < 403 then 5 else 13) else (if p < 411 then 11 else (if p < 413 then 3 else 7)))) else (if p < 445 then (if p < 429 then (if p < 417 then 5 else 3) else (if p < 435 then 3 else (if p < 437 then 3 else 19))) else (if p < 451 then (if p < 447 then 5 else 3) else (if p < 453 then 11 else (if p < 455 then 3 else 5))))))) else (if p < 791 then (if p < 627 then (if p < 535 then (if p < 511 then (if p < 473 then (if p < 471 then 7 else 3) else (if p < 493 then 11 else (if p < 505 then 17 else 5))) else (if p < 517 then (if p < 515 then 7 else 5) else (if p < 519 then 11 else (if p < 527 then 3 else 17)))) else (if p < 583 then (if p < 551 then (if p < 543 then 5 else 3) else (if p < 559 then 19 else (if p < 561 then 13 else 3))) else (if p < 597 then (if p < 591 then 11 else 3) else (if p < 615 then 3 else (if p < 623 then 3 else 7))))) else (if p < 703 then (if p < 665 then (if p < 645 then (if p < 629 then 3 else 17) else (if p < 655 then 3 else (if p < 663 then 5 else 3))) else (if p < 679 then (if p < 671 then 5 else 11) else (if p < 689 then 7 else (if p < 695 then 13 else 5)))) else (if p < 763 then (if p < 713 then (if p < 707 then 19 else 7) else (if p < 745 then 23 else (if p < 755 then 5 else 5))) else (if p < 779 then (if p < 767 then 7 else 13) else (if p < 781 then 19 else (if p < 785 then 11 else 5)))))) else (if p < 1023 then (if p < 915 then (if p < 871 then (if p < 815 then (if p < 803 then 7 else 11) else (if p < 835 then 5 else (if p < 851 then 5 else 23))) else (if p < 895 then (if p < 885 then 13 else 3) else (if p < 903 then 5 else (if p < 905 then 3 else 5)))) else (if p < 965 then (if p < 935 then (if p < 923 then 3 else 13) else (if p < 943 then 5 else (if p < 959 then 23 else 7))) else (if p < 989 then (if p < 987 then 5 else 3) else (if p < 1007 then 23 else (if p < 1015 then 19 else 5))))) else (if p < 1247 then (if p < 1141 then (if p < 1045 then (if p < 1027 then 3 else 13) else (if p < 1081 then 5 else (if p < 1095 then 23 else 3))) else (if p < 1221 then (if p < 1207 then 7 else 17) else (if p < 1235 then 3 else (if p < 1243 then 5 else 11)))) else (if p < 1333 then (if p < 1261 then (if p < 1253 then 29 else 7) else (if p < 1311 then 13 else (if p < 1313 then 3 else 13))) else (if p < 1379 then (if p < 1343 then 31 else 17) else (if p < 1407 then 7 else (if p < 1491 then 3 else 3)))))))) else (if p < 4935 then (if p < 2923 then (if p < 2065 then (if p < 1751 then (if p < 1605 then (if p < 1507 then (if p < 1501 then 5 else 19) else (if p < 1517 then 11 else (if p < 1547 then 37 else 7))) else (if p < 1633 then (if p < 1615 then 3 else 5) else (if p < 1645 then 23 else (if p < 1743 then 5 else 3)))) else (if p < 1807 then (if p < 1771 then (if p < 1767 then 17 else 3) else (if p < 1785 then 7 else (if p < 1793 then 3 else 11))) else (if p < 2047 then (if p < 1853 then 13 else 17) else (if p < 2055 then 23 else (if p < 2059 then 3 else 29))))) else (if p < 2235 then (if p < 2167 then (if p < 2091 then (if p < 2067 then 5 else 3) else (if p < 2101 then 3 else (if p < 2163 then 11 else 3))) else (if p < 2185 then (if p < 2173 then 11 else 41) else (if p < 2201 then 5 else (if p < 2233 then 31 else 7)))) else (if p < 2407 then (if p < 2255 then (if p < 2247 then 3 else 3) else (if p < 2265 then 5 else (if p < 2291 then 3 else 29))) else (if p < 2431 then (if p < 2415 then 29 else 3) else (if p < 2627 then 11 else (if p < 2751 then 37 else 3)))))) else (if p < 3567 then (if p < 3081 then (if p < 3013 then (if p < 2983 then (if p < 2941 then 37 else 17) else (if p < 3003 then 19 else (if p < 3007 then 3 else 31))) else (if p < 3045 then (if p < 3043 then 23 else 17) else (if p < 3055 then 3 else (if p < 3071 then 5 else 37)))) else (if p < 3477 then (if p < 3403 then (if p < 3255 then 3 else 3) else (if p < 3431 then 41 else (if p < 3439 then 47 else 19))) else (if p < 3531 then (if p < 3503 then 3 else 31) else (if p < 3535 then 3 else (if p < 3551 then 5 else 53))))) else (if p < 4191 then (if p < 4047 then (if p < 3795 then (if p < 3633 then 3 else 3) else (if p < 3913 then 3 else (if p < 3955 then 7 else 5))) else (if p < 4087 then (if p < 4081 then 3 else 7) else (if p < 4123 then 61 else (if p < 4183 then 7 else 47)))) else (if p < 4403 then (if p < 4321 then (if p < 4223 then 3 else 41) else (if p < 4323 then 29 else (if p < 4371 then 3 else 3))) else (if p < 4503 then (if p < 4495 then 7 else 5) else (if p < 4505 then 3 else (if p < 4531 then 5 else 23))))))) else (if p < 9727 then (if p < 6955 then (if p < 6095 then (if p < 5771 then (if p < 5005 then (if p < 4991 then 3 else 7) else (if p < 5133 then 5 else (if p < 5587 then 3 else 37))) else (if p < 5871 then (if p < 5863 then 29 else 11) else (if p < 5883 then 3 else (if p < 5983 then 3 else 31)))) else (if p < 6681 then (if p < 6601 then (if p < 6123 then 5 else 3) else (if p < 6603 then 7 else (if p < 6643 then 3 else 7))) else (if p < 6715 then (if p < 6685 then 3 else 5) else (if p < 6837 then 5 else (if p < 6851 then 3 else 13))))) else (if p < 8635 then (if p < 7141 then (if p < 7003 then (if p < 6987 then 5 else 3) else (if p < 7093 then 47 else (if p < 7095 then 41 else 3))) else (if p < 8083 then (if p < 7221 then 37 else 3) else (if p < 8255 then 59 else (if p < 8383 then 5 else 83)))) else (if p < 8827 then (if p < 8671 then (if p < 8643 then 5 else 3) else (if p < 8695 then 13 else (if p < 8823 then 5 else 3))) else (if p < 9541 then (if p < 9471 then 7 else 3) else (if p < 9545 then 7 else (if p < 9635 then 5 else 5)))))) else (if p < 13287 then (if p < 11523 then (if p < 10047 then (if p < 9951 then (if p < 9867 then 71 else 3) else (if p < 9983 then 3 else (if p < 10011 then 67 else 3))) else (if p < 10921 then (if p < 10137 then 3 else 3) else (if p < 11005 then 67 else (if p < 11387 then 5 else 59)))) else (if p < 12191 then (if p < 11935 then (if p < 11543 then 3 else 7) else (if p < 11937 then 5 else (if p < 12183 then 3 else 3))) else (if p < 12255 then (if p < 12243 then 73 else 3) else (if p < 12727 then 3 else (if p < 13015 then 11 else 5))))) else (if p < 16511 then (if p < 14287 then (if p < 13983 then (if p < 13363 then 3 else 7) else (if p < 14065 then 3 else (if p < 14091 then 5 else 3))) else (if p < 15181 then (if p < 14351 then 7 else 113) else (if p < 15655 then 17 else (if p < 16383 then 5 else 3)))) else (if p < 17391 then (if p < 16851 then (if p < 16815 then 11 else 3) else (if p < 17017 then 3 else (if p < 17143 then 7 else 7))) else (if p < 17871 then (if p < 17535 then 3 else (if p < 17655 then 3 else 3)) else (if p < 17967 then 3 else (if p < 18105 then 3 else 3))))))))) else (if p < 316407 then (if p < 77691 then (if p < 37587 then (if p < 26367 then (if p < 22015 then (if p < 19227 then (if p < 18795 then (if p < 18721 then 5 else 97) else (if p < 19057 then 3 else (if p < 19135 then 17 else 5))) else (if p < 20091 then (if p < 19303 then 3 else 97) else (if p < 20377 then 3 else (if p < 22011 then 7 else 3)))) else (if p < 23735 then (if p < 23217 then (if p < 22351 then 5 else 7) else (if p < 23305 then 3 else (if p < 23485 then 5 else 5))) else (if p < 24511 then (if p < 24495 then 5 else 3) else (if p < 25441 then 127 else (if p < 26265 then 13 else 3))))) else (if p < 32361 then (if p < 28427 then (if p < 27853 then (if p < 26727 then 3 else 3) else (if p < 28105 then 7 else (if p < 28417 then 5 else 157))) else (if p < 30481 then (if p < 28495 then 7 else 5) else (if p < 31537 then 11 else (if p < 31647 then 11 else 3)))) else (if p < 33015 then (if p < 32763 then (if p < 32383 then 3 else 13) else (if p < 32767 then 3 else (if p < 32893 then 7 else 7))) else (if p < 33681 then (if p < 33043 then 3 else 173) else (if p < 34615 then 3 else (if p < 35295 then 5 else 3)))))) else (if p < 52671 then (if p < 45543 then (if p < 39721 then (if p < 39345 then (if p < 37887 then 3 else 3) else (if p < 39463 then 3 else (if p < 39565 then 19 else 5))) else (if p < 40467 then (if p < 39831 then 11 else 3) else (if p < 40755 then 3 else (if p < 43053 then 3 else 3)))) else (if p < 48513 then (if p < 45731 then (if p < 45551 then 3 else 11) else (if p < 47541 then 7 else (if p < 48127 then 3 else 17))) else (if p < 52095 then (if p < 48895 then 3 else 5) else (if p < 52323 then 3 else (if p < 52545 then 3 else 3))))) else (if p < 66045 then (if p < 57057 then (if p < 53835 then (if p < 52735 then 3 else 5) else (if p < 55735 then 3 else (if p < 56823 then 5 else 3))) else (if p < 64477 then (if p < 61567 then 3 else 11) else (if p < 65527 then 7 else (if p < 65773 then 7 else 17)))) else (if p < 73087 then (if p < 70015 then (if p < 68901 then 3 else 3) else (if p < 70455 then 5 else (if p < 70863 then 3 else 3))) else (if p < 75601 then (if p < 73185 then 7 else 3) else (if p < 75945 then 19 else (if p < 77287 then 3 else 7))))))) else (if p < 153295 then (if p < 106743 then (if p < 81613 then (if p < 79871 then (if p < 78991 then (if p < 78207 then 3 else 3) else (if p < 79097 then 11 else (if p < 79663 then 19 else 29))) else (if p < 80367 then (if p < 80095 then 11 else 5) else (if p < 81103 then 3 else (if p < 81473 then 11 else 7)))) else (if p < 97455 then (if p < 82731 then (if p < 82705 then 7 else 5) else (if p < 95215 then 3 else (if p < 97027 then 5 else 7))) else (if p < 104095 then (if p < 101787 then 3 else 3) else (if p < 105247 then 5 else (if p < 105343 then 17 else 7))))) else (if p < 125095 then (if p < 112763 then (if p < 107601 then (if p < 107535 then 3 else 3) else (if p < 111435 then 3 else (if p < 112423 then 3 else 19))) else (if p < 114271 then (if p < 113367 then 7 else 3) else (if p < 121927 then 229 else (if p < 123123 then 13 else 3)))) else (if p < 140911 then (if p < 129007 then (if p < 126463 then 5 else 17) else (if p < 131047 then 23 else (if p < 134461 then 7 else 43))) else (if p < 148335 then (if p < 145015 then 29 else 5) else (if p < 150997 then 3 else (if p < 151845 then 7 else 3)))))) else (if p < 212583 then (if p < 178815 then (if p < 158205 then (if p < 156415 then (if p < 154623 then 5 else 3) else (if p < 157795 then 5 else (if p < 158191 then 5 else 11))) else (if p < 163081 then (if p < 160735 then 3 else 5) else (if p < 165385 then 17 else (if p < 175305 then 5 else 3)))) else (if p < 192223 then (if p < 182903 then (if p < 182207 then 3 else 29) else (if p < 185845 then 7 else (if p < 188413 then 5 else 29))) else (if p < 205545 then (if p < 200887 then 19 else 19) else (if p < 208803 then 3 else (if p < 211255 then 3 else 5))))) else (if p < 246207 then (if p < 226803 then (if p < 219583 then (if p < 212591 then 3 else 19) else (if p < 225055 then 7 else (if p < 225515 then 5 else 5))) else (if p < 227283 then (if p < 227103 then 3 else 3) else (if p < 241045 then 3 else (if p < 242905 then 5 else 5)))) else (if p < 279807 then (if p < 263245 then (if p < 262095 then 3 else 3) else (if p < 264187 then 5 else (if p < 265683 then 7 else 3))) else (if p < 306111 then (if p < 281827 then 3 else 7) else (if p < 310387 then 3 else (if p < 312823 then 7 else 7)))))))) else (if p < 3145703 then (if p < 964183 then (if p < 525271 then (if p < 391935 then (if p < 349503 then (if p < 326163 then (if p < 320271 then 3 else 3) else (if p < 327745 then 3 else (if p < 336603 then 5 else 3))) else (if p < 365781 then (if p < 365041 then 3 else 17) else (if p < 376831 then 3 else (if p < 380335 then 7 else 5)))) else (if p < 447051 then (if p < 434527 then (if p < 411091 then 3 else 31) else (if p < 441123 then 31 else (if p < 444405 then 3 else 3))) else (if p < 453607 then (if p < 451055 then 3 else 5) else (if p < 457963 then 7 else (if p < 487807 then 11 else 23))))) else (if p < 803455 then (if p < 610863 then (if p < 598015 then (if p < 584511 then 61 else 3) else (if p < 601447 then 5 else (if p < 610671 then 7 else 3))) else (if p < 638871 then (if p < 612105 then 3 else 3) else (if p < 652647 then 3 else (if p < 780283 then 3 else 7)))) else (if p < 851455 then (if p < 836605 then (if p < 832767 then 5 else 3) else (if p < 843771 then 5 else (if p < 850367 then 3 else 7))) else (if p < 856387 then (if p < 855807 then 5 else 3) else (if p < 883311 then 7 else (if p < 907207 then 3 else 7)))))) else (if p < 1729231 then (if p < 1221271 then (if p < 1097215 then (if p < 1052983 then (if p < 1009983 then 11 else 3) else (if p < 1056511 then 37 else (if p < 1056767 then 31 else 53))) else (if p < 1203405 then (if p < 1169407 then 5 else 47) else (if p < 1207983 then 3 else (if p < 1219695 then 3 else 3)))) else (if p < 1488831 then (if p < 1277951 then (if p < 1253235 then 71 else 3) else (if p < 1303583 then 83 else (if p < 1463421 then 89 else 3))) else (if p < 1653981 then (if p < 1491487 then 3 else 67) else (if p < 1700701 then 3 else (if p < 1720383 then 89 else 3))))) else (if p < 2483103 then (if p < 1948863 then (if p < 1780683 then (if p < 1730811 then 7 else 3) else (if p < 1831881 then 3 else (if p < 1928263 then 3 else 97))) else (if p < 2025343 then (if p < 1969951 then 3 else 59) else (if p < 2341887 then 19 else (if p < 2342527 then 3 else 11)))) else (if p < 2795523 then (if p < 2589951 then (if p < 2502591 then 3 else 3) else (if p < 2606797 then 3 else (if p < 2646687 then 17 else 3))) else (if p < 3076095 then (if p < 3012607 then 3 else 13) else (if p < 3079815 then 3 else (if p < 3135423 then 3 else 3))))))) else (if p < 27211135 then (if p < 8396223 then (if p < 4425661 then (if p < 3553935 then (if p < 3330607 then (if p < 3289065 then 11 else 3) else (if p < 3358761 then 7 else (if p < 3440767 then 3 else 11))) else (if p < 3819445 then (if p < 3566845 then 3 else 5) else (if p < 4222911 then 5 else (if p < 4226943 then 3 else 3)))) else (if p < 5982207 then (if p < 4683007 then (if p < 4589347 then 17 else 7) else (if p < 4847843 then 7 else (if p < 4886011 then 7 else 13))) else (if p < 6802815 then (if p < 6427135 then 3 else 5) else (if p < 7057981 then 3 else (if p < 7200127 then 7 else 11))))) else (if p < 14432533 then (if p < 12304381 then (if p < 9763923 then (if p < 8452095 then 3 else 3) else (if p < 10098177 then 3 else (if p < 11705331 then 3 else 3))) else (if p < 13435135 then (if p < 12582883 then 19 else 19) else (if p < 13933311 then 5 else (if p < 13942635 then 3 else 3)))) else (if p < 19202907 then (if p < 15398845 then (if p < 14548991 then 19 else 17) else (if p < 16033495 then 5 else (if p < 18036735 then 5 else 3))) else (if p < 20054863 then (if p < 19789455 then 3 else 3) else (if p < 20368815 then 29 else (if p < 26058747 then 3 else 3)))))) else (if p < 148514307 then (if p < 44736505 then (if p < 39099391 then (if p < 32294847 then (if p < 29028683 then 5 else 37) else (if p < 36627943 then 3 else (if p < 39030783 then 11 else 3))) else (if p < 39576495 then (if p < 39228991 then 67 else 37) else (if p < 40500733 then 3 else (if p < 44522985 then 7 else 3)))) else (if p < 74940415 then (if p < 53180983 then (if p < 48094615 then 5 else 5) else (if p < 58190847 then 29 else (if p < 66584067 then 3 else 3))) else (if p < 90166011 then (if p < 78186423 then 5 else 3) else (if p < 92263335 then 3 else (if p < 135135231 then 3 else 3))))) else (if p < 615815761 then (if p < 297007711 then (if p < 214310895 then (if p < 158301055 then 3 else 5) else (if p < 268435455 then 3 else (if p < 288585311 then 3 else 7))) else (if p < 357848407 then (if p < 356630043 then 7 else 3) else (if p < 402538503 then 7 else (if p < 411390973 then 3 else 7)))) else (if p < 1256124067 then (if p < 634447803 then (if p < 616132095 then 11 else 3) else (if p < 779997855 then 3 else (if p < 1224733263 then 3 else 3))) else (if p < 5135334915 then (if p < 1272897535 then 11 else (if p < 1337020567 then 5 else 23)) else (if p < 5368732671 then 3 else (if p < 7390100991 then 3 else 3))))))))))
def comp (v : Nat) : Bool :=
  let g := Nat.gcd v 3899961020841730776624599553164906938343998394951775472546516237434255768082350405
  let h := if g == 1 then Nat.gcd v (hints (v % 257)) else g
  let d := if h == v then retry v else h
  Nat.blt 1 d && Nat.blt d v && (v % d == 0)
end SevenArith
end

section
/-
# Fast modular arithmetic for kernel-checkable Fermat witnesses

This executable module has no finite-field imports. Exponent recursion uses
Mathlib's `Nat.binaryRec`, which halves the exponent and uses its bit length
as its termination measure. Every multiplication is reduced modulo the input.
A false witness makes no primality assertion; soundness is in FermatComposite.
-/


namespace Row6.FermatComposite

/-- Modular exponentiation by repeated squaring and exponent halving. -/
def fastModPow (a b m : Nat) : Nat :=
  Nat.binaryRec (1 % m) (fun bit _ r =>
    if bit then ((r * r) % m * (a % m)) % m else (r * r) % m) b

theorem fastModPow_bit_false (a b m : Nat) :
    fastModPow a (Nat.bit false b) m =
      (fastModPow a b m * fastModPow a b m) % m := by
  rw [fastModPow, Nat.binaryRec_eq]
  · rfl
  · left
    simp

theorem fastModPow_bit_true (a b m : Nat) :
    fastModPow a (Nat.bit true b) m =
      ((fastModPow a b m * fastModPow a b m) % m * (a % m)) % m := by
  rw [fastModPow, Nat.binaryRec_eq]
  · rfl
  · exact Or.inr (fun _ => rfl)

/-- The implementation agrees with ordinary modular exponentiation for every
natural base, exponent, and modulus, including modulus zero. -/
theorem fastModPow_eq (a b m : Nat) : fastModPow a b m = a ^ b % m := by
  refine Nat.binaryRec ?_ ?_ b
  · simp [fastModPow]
  · rintro (_ | _) n ih
    · rw [fastModPow_bit_false, ih, Nat.bit_false_apply,
        Nat.mul_comm 2 n, Nat.pow_mul, Nat.pow_two]
      exact (Nat.mul_mod _ _ _).symm
    · rw [fastModPow_bit_true, ih, Nat.bit_true_apply,
        Nat.pow_succ, Nat.mul_comm 2 n, Nat.pow_mul, Nat.pow_two]
      simp only [Nat.mod_mul_mod, Nat.mul_mod_mod]

/-- A guarded Fermat witness. False does not certify primality. -/
def fermatWitness (a p : Nat) : Bool :=
  decide (1 < a) && decide (a < p) && (fastModPow a (p - 1) p != 1)

/-- A fixed three-base compositeness filter. It is deliberately incomplete. -/
def composite235 (p : Nat) : Bool :=
  fermatWitness 2 p || fermatWitness 3 p || fermatWitness 5 p

theorem witness_fifteen : fermatWitness 2 15 = true := by decide +kernel

/-- Base two misses this Mersenne composite. -/
theorem base_two_misses_2047 : fermatWitness 2 2047 = false := by decide +kernel

theorem base_three_detects_2047 : fermatWitness 3 2047 = true := by decide +kernel

/-- A concrete limitation: all three selected bases miss this Carmichael number. -/
theorem three_bases_miss_1729 : composite235 1729 = false := by decide +kernel

/-- A 64-bit candidate verifies that exponentiation does not iterate over its
numeric exponent. This is a compositeness witness, not a primality test. -/
theorem witness_64_bit : fermatWitness 2 18446744073709551615 = true := by
  decide +kernel

end Row6.FermatComposite
end

section
/-
# Executable definitions for SevenHigh

Moved without changing declaration bodies from the verified source
SHA-256 cdc5ee5da026e55fcd1f8daac0471b3b326da41e7264cce51ae5d128c5dfed23. Original adaptation credits
@nocluetoday's PR #52334, head 437342f54bc5f1b4e2771b7175215298c7bbe742.
The mathematical soundness theorems remain in the companion module.
-/




namespace SevenHigh

def subProdsLe (N : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | c :: t => subProdsLe N t ++ ((subProdsLe N t).map (fun d => c * d)).filter (fun d => decide (d ≤ N))

def comp (p : ℕ) : Bool := SevenArith.comp p || Row6.FermatComposite.composite235 p

def opens (X : List ℕ) : List ℕ :=
  X.filter (fun c => c != 547 && X.all (fun x => (x + 1) % c != 0))

def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

def memB (v : ℕ) : List ℕ → Bool
  | [] => false
  | x :: t => Nat.beq v x || memB v t

def upOkA (Pi S : ℕ) : Bool := Nat.ble (2 * 2187 * Pi) (2188 * S)

def upOk (X : List ℕ) : Bool := upOkA X.prod (succProd X)

def ledgerLeftA (S : ℕ) : ℕ :=
  if (3 ^ 1 * S) % 3 ^ 8 == 0 then 0 else if (3 ^ 2 * S) % 3 ^ 8 == 0 then 1 else if (3 ^ 3 * S) % 3 ^ 8 == 0 then 2 else if (3 ^ 4 * S) % 3 ^ 8 == 0 then 3 else if (3 ^ 5 * S) % 3 ^ 8 == 0 then 4 else if (3 ^ 6 * S) % 3 ^ 8 == 0 then 5 else if (3 ^ 7 * S) % 3 ^ 8 == 0 then 6 else 7

def ledgerLeft (X : List ℕ) : ℕ := ledgerLeftA (succProd X)

def reserveOk (X : List ℕ) (S : ℕ) : Bool :=
  S % 2187 == 0 && !(X.any fun p => p % 3 == 2 && p % 2097152 == 1)

def powerRange (N U w : ℕ) : List ℕ :=
  let lo := (N / w).log2 + 1
  let top := (U / w).log2 + 1
  (List.range' lo (top - lo)).map (fun i => 2 ^ i * w - 1)

def seedResidues (p : ℕ) : Bool := p % 3 == 2 && p % 2097152 == 1

def allowedPowers (free : Bool) (N U w : ℕ) : List ℕ :=
  if free then powerRange N U w else
    let p := 2 * w - 1
    if decide (N ≤ p ∧ p < U) && seedResidues p then [p] else []

def rangeCandidates (hasSeed : Bool) (O : List ℕ) (S N U : ℕ) : List ℕ :=
  ((List.range 8).filter (fun j => (3 ^ j * S) % 3 ^ 8 != 0)).flatMap fun j =>
    let free := hasSeed || (3 ^ j * S) % 2187 != 0
    (subProdsLe (U / 3 ^ j) O).flatMap fun d => allowedPowers free N U (3 ^ j * d)

def fastSkip (known : List ℕ) (S Pi p : ℕ) : Bool :=
  upOkA (p*Pi) ((p+1)*S) || p == 3 || memB p known || comp p

def firstAt (bound : ℕ) (pred : ℕ → Bool) : List ℕ → ℕ
  | [] => bound
  | p :: ps => if pred p then min p (firstAt bound pred ps) else firstAt bound pred ps

def noOpen (O : List ℕ) (p : ℕ) : Bool := O.all (fun c => (p+1) % c != 0)

def possibleRoots (X : List ℕ) (L V : ℕ) : List ℕ :=
  (rangeCandidates (X.any seedResidues) (opens X) (succProd X) L V).filter fun p =>
    decide (L ≤ p) && !fastSkip (X.filter (fun q => decide (L ≤ q))) (succProd X) X.prod p

def anchorCut (xs : List ℕ) (V c : ℕ) : ℕ := firstAt V (fun p => (p+1) % c == 0) xs

def threeCut (xs O : List ℕ) (V : ℕ) : ℕ := firstAt V (fun p => noOpen O p && (p+1)%3 == 0) xs

def twoCut (xs O : List ℕ) (V : ℕ) : ℕ := firstAt V (fun p => noOpen O p && (p+1)%3 != 0) xs

def precProd (W : List ℕ) : ℕ := (W.map (fun w => w-1)).prod

def classWeights (xs O : List ℕ) (V E : ℕ) : List ℕ :=
  O.map (anchorCut xs V) ++ List.replicate E (threeCut xs O V)

def sharpOk (X : List ℕ) (L V : ℕ) : Bool :=
  let xs := possibleRoots X L V
  let O := opens X
  let W := classWeights xs O V (ledgerLeft X)
  let t := twoCut xs O V
  decide (5 ≤ L ∧ L ≤ V) && Nat.blt ((2^256+1)*2188*succProd X*succProd W*(t+1))
    (2*2^256*2187*X.prod*precProd W*(t-3))

inductive SharpCert where
  | cut
  | node (bound window : ℕ) (children : List (ℕ × SharpCert))

def sharpCheck (holes : List (List ℕ × ℕ)) :
    ℕ → List ℕ → ℕ → SharpCert → Bool
  | 0, _, _, _ => false
  | _ + 1, X, N, .cut => holes.any (fun h => h.1 == X && h.2 == N)
  | f + 1, X, N, .node U V branches =>
    let O := opens X
    let S := succProd X
    let Z := X.prod
    sharpOk X U V && (N == U ||
      ((rangeCandidates (X.any seedResidues) O S N U).all (fun p => fastSkip (X.filter (fun q => decide (N ≤ q))) S Z p || branches.any (fun b => b.1 == p)) &&
        branches.all (fun b => sharpCheck holes f (b.1 :: X) (b.1 + 1) b.2)))

end SevenHigh
end

section
/-
# Soundness of guarded Fermat compositeness witnesses

The executable definitions and kernel computations are in `FermatCore`.
This module proves that a successful guarded Fermat witness excludes primality,
using Mathlib's Fermat little theorem. Failure of the filter is inconclusive.
-/


namespace Row6.FermatComposite

/-- No prime is rejected by a guarded Fermat witness. -/
theorem no_false_composite (a p : Nat) (hp : p.Prime) :
    fermatWitness a p = false := by
  unfold fermatWitness
  by_cases hlow : 1 < a
  · by_cases hhigh : a < p
    · have hcoprime : a.Coprime p :=
        (hp.coprime_iff_not_dvd.mpr
          (Nat.not_dvd_of_pos_of_lt (Nat.zero_lt_one.trans hlow) hhigh)).symm
      have hmod : a ^ (p - 1) % p = 1 % p :=
        Nat.ModEq.pow_card_sub_one_eq_one hp hcoprime
      have hpow : a ^ (p - 1) % p = 1 :=
        hmod.trans (Nat.mod_eq_of_lt hp.one_lt)
      simp [hlow, hhigh, fastModPow_eq, hpow]
    · simp [hhigh]
  · simp [hlow]

theorem fermatWitness_sound {a p : Nat} (h : fermatWitness a p = true) :
    ¬ p.Prime := by
  intro hp
  rw [no_false_composite a p hp] at h
  contradiction

theorem composite235_no_false_composite (p : Nat) (hp : p.Prime) :
    composite235 p = false := by
  simp [composite235, no_false_composite 2 p hp,
    no_false_composite 3 p hp, no_false_composite 5 p hp]

theorem composite235_sound {p : Nat} (h : composite235 p = true) :
    ¬ p.Prime := by
  intro hp
  rw [composite235_no_false_composite p hp] at h
  contradiction

theorem not_prime_2047 : ¬ Nat.Prime 2047 :=
  fermatWitness_sound base_three_detects_2047

end Row6.FermatComposite
end

section
/- Adapted from @nocluetoday, open-math-agents PR #52334, immutable head
437342f54bc5f1b4e2771b7175215298c7bbe742 (2026-12-04 source inspection).
The original proof credits the ancestor reductions and PRs #42246 and #43638.
This worker adapts the generic bounds and checker to exponent seven. The
exponent-five target and PR remain untouched. No certificate is assumed. -/

namespace SevenHigh
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le B_step B_anti B_nonneg one_add_le_B kernel_balance_one two_pow_of_no_odd_prime three_dvd_two_pow_add_one prime_dvd_prime_pow)

structure Ctx (P : Finset ℕ) (m : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  E : (2 ^ m + 1) * 2188 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 2187 * ∏ p ∈ P, p
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  hc61 : ∀ p ∈ P, ¬ 547 ∣ p + 1
  led : ¬ 3 ^ 8 ∣ ∏ p ∈ P, (p + 1)
  root : (∃ r ∈ P, r % 3 = 2 ∧ r % 2097152 = 1) ∨ ¬ 3 ^ 7 ∣ ∏ p ∈ P, (p+1)
  hm : 256 ≤ m

def St (P : Finset ℕ) (X Y : List ℕ) (N : ℕ) : Prop :=
  (∀ x ∈ X, x ∈ P) ∧ X.Nodup ∧ (∀ y ∈ Y, y ∉ P) ∧ ∀ p ∈ P, p < N → p ∈ X

theorem incl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∈ P) (hyX : y ∉ X) :
    St P (y :: X) Y N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨fun x hx => ?_, List.nodup_cons.mpr ⟨hyX, hXn⟩, hY, fun p hp hpN => List.mem_cons_of_mem _ (hcl p hp hpN)⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hXP x hx

theorem mem_subProdsLe (N : ℕ) : ∀ (l : List ℕ), (∀ c ∈ l, c.Prime) → ∀ d : ℕ, d ∣ l.prod → d ≤ N →
    d ∈ subProdsLe N l
  | [], _, d, hd, _ => by
    rw [List.prod_nil, Nat.dvd_one] at hd
    rw [hd]
    exact List.mem_singleton.mpr rfl
  | c :: t, hl, d, hd, hdN => by
    have hc : c.Prime := hl c List.mem_cons_self
    have ht : ∀ x ∈ t, x.Prime := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [List.prod_cons] at hd
    unfold subProdsLe
    rw [List.mem_append, List.mem_filter, List.mem_map]
    by_cases hcd : c ∣ d
    · obtain ⟨d', rfl⟩ := hcd
      have hd'N : d' ≤ N := (Nat.le_mul_of_pos_left d' hc.pos).trans hdN
      exact Or.inr ⟨⟨d', mem_subProdsLe N t ht d' (Nat.dvd_of_mul_dvd_mul_left hc.pos hd) hd'N, rfl⟩,
        decide_eq_true hdN⟩
    · have hcop : Nat.Coprime d c := ((Nat.Prime.coprime_iff_not_dvd hc).mpr hcd).symm
      rw [mul_comm] at hd
      exact Or.inl (mem_subProdsLe N t ht d (Nat.Coprime.dvd_of_dvd_mul_right hcop hd) hdN)

theorem no_factor {p : ℕ} (hp : p.Prime) (d : ℕ) :
    (Nat.blt 1 d && Nat.blt d p && (p % d == 0)) = false := by
  by_contra h
  rw [Bool.not_eq_false, Bool.and_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq, beq_iff_eq] at h
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h.2) with e | e <;> omega

theorem not_comp {p : ℕ} (hp : p.Prime) (_hp2 : p ≠ 2) : comp p = false := by
  have hd : SevenArith.comp p = false := no_factor hp _
  simp [comp, hd, Row6.FermatComposite.composite235_no_false_composite p hp]

theorem memB_iff (v : ℕ) : ∀ l : List ℕ, memB v l = true ↔ v ∈ l
  | [] => by simp [memB]
  | x :: t => by
    unfold memB
    rw [Bool.or_eq_true, memB_iff v t, List.mem_cons]
    constructor
    · rintro (h | h)
      · exact Or.inl (Nat.eq_of_beq_eq_true h)
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl (h ▸ Nat.beq_refl v)
      · exact Or.inr h

theorem dvd_of_primes {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d)
    (h : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D) : d ∣ D := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd D d).mpr fun c k hc hck => ?_
  rcases k with _ | _ | k
  · rw [pow_zero]
    exact one_dvd _
  · rw [zero_add, pow_one] at hck ⊢
    exact h c hc hck
  · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)

theorem mem_opens {X : List ℕ} {c : ℕ} (hc : c ∈ X) (h61 : c ≠ 547)
    (h : ∀ x ∈ X, ¬ c ∣ x + 1) : c ∈ opens X := by
  refine List.mem_filter.mpr ⟨hc, ?_⟩
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true]
  exact ⟨h61, fun x hx hmod => h x hx (Nat.dvd_of_mod_eq_zero hmod)⟩

theorem succProd_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, (x + 1) = succProd X :=
  List.prod_toFinset _ hn

theorem prod_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, x = X.prod := by
  rw [List.prod_toFinset _ hn, List.map_id']

theorem prod_mul_dvd {P : Finset ℕ} {X : List ℕ} (hXP : ∀ x ∈ X, x ∈ P) (hn : X.Nodup)
    {T : Finset ℕ} (hT : T ⊆ P) (hTX : ∀ q ∈ T, q ∉ X) :
    (∏ q ∈ T, (q + 1)) * succProd X ∣ ∏ p ∈ P, (p + 1) := by
  have hdisj : Disjoint T X.toFinset :=
    Finset.disjoint_left.mpr fun q hq hqX => hTX q hq (List.mem_toFinset.mp hqX)
  rw [← succProd_eq hn, ← Finset.prod_union hdisj]
  exact Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.union_subset hT fun x hx => hXP x (List.mem_toFinset.mp hx))

theorem pow_mul_dvd {a b s : ℕ} (hab : a ≤ b) (h : 3 ^ 8 ∣ 3 ^ a * s) : 3 ^ 8 ∣ 3 ^ b * s :=
  h.trans (Nat.mul_dvd_mul_right (pow_dvd_pow 3 hab) s)

theorem reserve_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hc : reserveOk X (succProd X) = true) : False := by
  simp only [reserveOk, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
  rcases C.root with ⟨r,hr,h3,hm⟩ | hbudget
  · have hn : r ∉ X := by
      intro hin
      have he : (X.any fun p => p % 3 == 2 && p % 2097152 == 1) = true :=
        List.any_eq_true.mpr ⟨r,hin,by simp [h3,hm]⟩
      simp_all
    have hd := prod_mul_dvd h.1 h.2.1 (T := {r}) (Finset.singleton_subset_iff.mpr hr)
        (fun q hq => (Finset.mem_singleton.mp hq) ▸ hn)
    rw [Finset.prod_singleton] at hd
    apply C.led
    have hshift : 3 ∣ r+1 := by omega
    exact (show 3 * 2187 ∣ (r+1)*succProd X from
      Nat.mul_dvd_mul hshift (Nat.dvd_of_mod_eq_zero hc.1)).trans hd
  · apply hbudget
    have hsub : X.toFinset ⊆ P := fun q hq => h.1 q (List.mem_toFinset.mp hq)
    have hprod := Finset.prod_dvd_prod_of_subset _ _ (fun q => q+1) hsub
    rw [succProd_eq h.2.1] at hprod
    exact (Nat.dvd_of_mod_eq_zero hc.1).trans hprod

theorem up_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : upOk X = true) : False := by
  obtain ⟨hXP, hXn, -, -⟩ := h
  simp only [upOk, upOkA, Nat.ble_eq] at hchk
  have hF : X.toFinset ⊆ P := fun x hx => hXP x (List.mem_toFinset.mp hx)
  have h1 := Finset.prod_sdiff hF (f := fun p => p + 1)
  have h2 := Finset.prod_sdiff hF (f := fun p => p)
  rw [succProd_eq hXn] at h1
  rw [prod_eq hXn] at h2
  have hQ : ∏ p ∈ P \ X.toFinset, p ≤ ∏ p ∈ P \ X.toFinset, (p + 1) :=
    Finset.prod_le_prod (fun i _ => Nat.zero_le _) (fun i _ => Nat.le_succ i)
  have hpos : 0 < ∏ p ∈ P \ X.toFinset, (p + 1) := Finset.prod_pos fun p _ => Nat.succ_pos p
  have hSpos : 0 < succProd X := by
    unfold succProd
    exact List.prod_pos (fun a ha => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
      exact Nat.succ_pos x)
  have E := C.E
  rw [← h1, ← h2] at E
  have key : 2 ^ (m + 1) * 2187 * ((∏ p ∈ P \ X.toFinset, p) * X.prod) <
      (2 ^ m + 1) * 2188 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) :=
    calc 2 ^ (m + 1) * 2187 * ((∏ p ∈ P \ X.toFinset, p) * X.prod)
        = 2 ^ m * ((∏ p ∈ P \ X.toFinset, p) * (2 * 2187 * X.prod)) := by ring
      _ ≤ 2 ^ m * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (2188 * succProd X)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hQ hchk)
      _ < (2 ^ m + 1) * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (2188 * succProd X)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hpos (Nat.mul_pos (by norm_num) hSpos))
      _ = (2 ^ m + 1) * 2188 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) := by ring
  exact absurd E.symm (Nat.ne_of_lt key)

theorem balance_q {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    (1 + 1 / (2 : ℚ) ^ m) * (2188 / 2187) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (C.hP p hp).1.pos
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * 2188 * ∏ p ∈ P, ((p : ℚ) + 1) = 2 ^ (m + 1) * 2187 * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) C.E
    push_cast at h
    exact h
  have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    field_simp
  have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  rw [e]
  field_simp
  rw [pow_succ] at hcast
  linarith

theorem weight_list : ∀ X : List ℕ, (∀ x ∈ X, 0 < x) →
    (X.map (fun x : ℕ => 1 + 1 / (x : ℚ))).prod = (succProd X : ℚ) / (X.prod : ℚ)
  | [], _ => by simp [succProd]
  | x :: t, h => by
    have hx : (0 : ℚ) < x := by exact_mod_cast h x List.mem_cons_self
    have ht : (0 : ℚ) < (t.prod : ℚ) := by
      exact_mod_cast List.prod_pos (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have ih := weight_list t (fun a ha => h a (List.mem_cons_of_mem _ ha))
    unfold succProd at ih ⊢
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.prod_cons]
    push_cast
    field_simp

theorem mod_three_factor (n : ℕ) : n % 3 = 2 → ∃ r, r.Prime ∧ r ∣ n ∧ r % 3 = 2 := by
  induction n using induction_on_primes with
  | zero => norm_num
  | one => norm_num
  | prime_mul p a hp ih =>
    intro h
    rw [Nat.mul_mod] at h
    have hp3 := Nat.mod_lt p (by decide : 0 < 3)
    have ha3 := Nat.mod_lt a (by decide : 0 < 3)
    by_cases h2 : p % 3 = 2
    · exact ⟨p,hp,dvd_mul_right _ _,h2⟩
    · have ha : a % 3 = 2 := by
        interval_cases x : p % 3 <;> interval_cases y : a % 3 <;> simp_all
      obtain ⟨r,hr,hd,hm⟩ := ih ha
      exact ⟨r,hr,hd.mul_left _,hm⟩

theorem mem_powerRange {N U w i p : ℕ} (hw : 0 < w) (hi : 0 < i)
    (hN : N ≤ p) (hU : p < U) (he : 2 ^ i * w = p + 1) : p ∈ powerRange N U w := by
  have hu : 2 ^ i ≤ U / w := (Nat.le_div_iff_mul_le hw).mpr (by omega)
  have hpow : 0 < 2 ^ i := by positivity
  have hiU := (Nat.le_log2 (show U / w ≠ 0 by omega)).mpr hu
  have hn : N / w < 2 ^ i := by
    by_contra! h'
    have hmul := (Nat.le_div_iff_mul_le hw).mp h'
    omega
  have hil : (N / w).log2 < i := by
    by_cases hzero : N / w = 0
    · simpa [hzero] using hi
    · exact (Nat.log2_lt hzero).mpr hn
  apply List.mem_map.mpr
  exact ⟨i, List.mem_range'_1.mpr ⟨by omega, by omega⟩, by omega⟩

theorem seed_power_one {i p w : ℕ} (hi : 1 ≤ i) (hmod : p % 2097152 = 1)
    (hpow : p+1 = 2^i*w) : i = 1 := by
  by_contra h
  have hi2 : 2 ≤ i := by omega
  have hd : 4 ∣ 2^i := pow_dvd_pow 2 hi2
  have h4 : 4 ∣ p+1 := hpow ▸ hd.mul_right _
  omega

set_option maxHeartbeats 1200000 in
theorem rootCandidate {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N U p : ℕ}
    (state : St P X [3] N)
    (hpred : ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∈ X) (hp : p ∈ P) (hpX : p ∉ X) (hN : N ≤ p) (hU : p < U) :
    p ∈ rangeCandidates (X.any seedResidues) (opens X) (succProd X) N U := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := state
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  have hpodd : p % 2 = 1 := by
    rcases hpp.eq_two_or_odd with h2 | h2
    · exact absurd h2 hp2
    · exact h2
  obtain ⟨i, u, hu, hiu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := p + 1) (by omega) 2 (by norm_num)
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hiu
    omega
  obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 3 (by norm_num)
  have hdvd : d ∣ p + 1 := ⟨2 ^ i * 3 ^ j, by rw [hiu, hjd]; ring⟩
  have hprime : ∀ c : ℕ, c.Prime → c ∣ d → c ≠ 2 ∧ c ≠ 3 := fun c _ hcd =>
    ⟨fun h2 => hu (by rw [hjd]; exact (h2 ▸ hcd).mul_left _), fun hz => hd (hz ▸ hcd)⟩
  have hopen : ∀ c : ℕ, c.Prime → c ∣ d → c ∈ opens X := fun c hc hcd => by
    obtain ⟨hc2, hcz⟩ := hprime c hc hcd
    have hcp : c ∣ p + 1 := hcd.trans hdvd
    have hcP : c ∈ P := C.s1 c hc hc2 hcz p hp hcp
    have h2c := two_mul_le hc hc2 hpp hp2 hcp
    have hcX : c ∈ X := hpred c hc hc2 hcz hcp
    refine mem_opens hcX (fun e => C.hc61 p hp (e ▸ hcp)) fun x hx hcx => ?_
    exact hpX ((C.s3 c hc hc2 hcz p hp x (hXP x hx) hcp hcx) ▸ hx)
  have hdD : d ∣ (opens X).prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hcz p hp (hcc.trans hdvd))
    (fun c hc hcd => List.dvd_prod (hopen c hc hcd))
  have hjdvd : 3 ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hjL : j < 8 := by
    by_contra hj
    exact C.led (((pow_dvd_pow 3 (by omega : 8 ≤ j)).trans hjdvd).trans
      (Finset.dvd_prod_of_mem (fun q => q + 1) hp))
  have hi1 : 1 ≤ i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hu ⟨(p + 1) / 2, by omega⟩
  have hw0 : 0 < 3 ^ j * d := Nat.pos_of_ne_zero (by rw [← hjd]; exact hu0)
  have hpw : p + 1 = 2 ^ i * (3 ^ j * d) := by rw [hiu, hjd]
  have hled : ¬ 3 ^ 8 ∣ 3 ^ j * succProd X := fun h2 => by
    have h3 : 3 ^ j * succProd X ∣ (p + 1) * succProd X := Nat.mul_dvd_mul_right hjdvd _
    have h4 := prod_mul_dvd hXP hXn (T := {p}) (Finset.singleton_subset_iff.mpr hp)
      (fun q hq => (Finset.mem_singleton.mp hq) ▸ hpX)
    rw [Finset.prod_singleton] at h4
    exact C.led (h2.trans (h3.trans h4))
  have hwU : 3^j * d ≤ U := by
    have hOne : 1 ≤ 2^i := Nat.one_le_pow _ _ (by decide)
    have := Nat.mul_le_mul_right (3^j * d) hOne
    simp only [one_mul] at this
    omega
  have dmem := mem_subProdsLe (U / 3^j) (opens X)
    (fun c hc => (C.hP c (hXP c (List.mem_filter.mp hc).1)).1) d hdD
    ((Nat.le_div_iff_mul_le (by positivity : 0 < 3^j)).mpr (by simpa [mul_comm] using hwU))
  apply List.mem_flatMap.mpr
  refine ⟨j, List.mem_filter.mpr ⟨List.mem_range.mpr hjL, ?_⟩, List.mem_flatMap.mpr
    ⟨d, dmem, ?_⟩⟩
  · exact bne_iff_ne.mpr fun he => hled (Nat.dvd_of_mod_eq_zero he)
  · unfold allowedPowers
    split
    · exact mem_powerRange hw0 hi1 hN hU hpw.symm
    · rename_i hclosed
      have hb : X.any seedResidues = false ∧ (3^j * succProd X) % 2187 = 0 := by
        simpa only [Bool.or_eq_true, Bool.not_eq_true, bne_iff_ne, not_or, not_not] using hclosed
      have hdiv := (Nat.dvd_of_mod_eq_zero hb.2).trans (Nat.mul_dvd_mul_right hjdvd (succProd X))
      have hres : seedResidues p = true := by
        by_contra hn
        have state' : St P X [3] N := ⟨hXP,hXn,hY,hcl⟩
        apply reserve_kill C (incl state' hp hpX)
        change ((p+1)*succProd X % 2187 == 0 && !(seedResidues p || X.any seedResidues)) = true
        rw [Bool.not_eq_true] at hn
        simp [Nat.mod_eq_zero_of_dvd hdiv, hb.1, hn]
      have hshape : p % 3 = 2 ∧ p % 2097152 = 1 := by
        simpa only [seedResidues, Bool.and_eq_true, beq_iff_eq] using hres
      have hmod := hshape.2
      have hione : i = 1 := seed_power_one hi1 hmod hpw
      have val : 2 * (3^j * d) - 1 = p := by
        rw [hione, pow_one] at hpw
        rw [← hpw, Nat.add_sub_cancel]
      simp [val, hN, hU, hres]

theorem leastCandidate {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N U p : ℕ}
    (state : St P X [3] p) (hp : p ∈ P) (hpX : p ∉ X) (hN : N ≤ p) (hU : p < U) :
    p ∈ rangeCandidates (X.any seedResidues) (opens X) (succProd X) N U := by
  apply rootCandidate C ⟨state.1,state.2.1,state.2.2.1,fun q hq h => state.2.2.2 q hq (by omega)⟩ _ hp hpX hN hU
  intro c hc hc2 hc3 hd
  have hcP := C.s1 c hc hc2 hc3 p hp hd
  have h2c := two_mul_le hc hc2 (C.hP p hp).1 (C.hP p hp).2 hd
  exact state.2.2.2 c hcP (by have := hc.two_le; omega)

theorem skip_false {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X known : List ℕ} {N p : ℕ}
    (state : St P X [3] N) (hp : p ∈ P) (hpX : p ∉ X) (hk : ∀ q ∈ known, q ∈ X) :
    fastSkip known (succProd X) X.prod p = false := by
  have state' := incl state hp hpX
  have h3 : p ≠ 3 := fun he => state.2.2.1 3 (by simp) (he ▸ hp)
  have hm : memB p known = false := by
    by_contra hc
    exact hpX (hk p ((memB_iff p known).mp (by simpa only [Bool.not_eq_false] using hc)))
  have hu : upOkA (p*X.prod) ((p+1)*succProd X) = false := by
    by_contra hc
    apply up_kill C state'
    change upOkA (p*X.prod) ((p+1)*succProd X) = true
    simpa only [Bool.not_eq_false] using hc
  simp [fastSkip, h3, hm, hu, not_comp (C.hP p hp).1 (C.hP p hp).2]

def fromPrefix (X : List ℕ) (p : ℕ) : Prop :=
  ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∈ X

theorem preferred_child (X : List ℕ) : ∃ g : ℕ → ℕ, ∀ p : ℕ, g p ∣ p+1 ∧
    (g p = 1 → ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p+1 → c ∈ ({3} : Finset ℕ)) ∧
    (g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ∉ ({3} : Finset ℕ)) ∧
    (g p = 1 ∨ g p ∈ X → fromPrefix X p) := by
  classical
  obtain ⟨a,ha⟩ := exists_child (insert 3 X.toFinset)
  obtain ⟨b,hb⟩ := exists_child ({3} : Finset ℕ)
  refine ⟨fun p => if a p = 1 then b p else a p, fun p => ?_⟩
  dsimp only
  split_ifs with h
  · exact ⟨(hb p).1, (hb p).2.1, (hb p).2.2.1, fun _ c hc h2 h3 hd =>
      List.mem_toFinset.mp ((Finset.mem_insert.mp ((ha p).2.1 h c hc h2 hd)).resolve_left h3)⟩
  · have ha' := (ha p).2.2.1 h
    have h3 : a p ≠ 3 := fun e => ha'.2.2 (e ▸ Finset.mem_insert_self _ _)
    have hX : a p ∉ X := fun he => ha'.2.2 (Finset.mem_insert_of_mem (List.mem_toFinset.mpr he))
    exact ⟨(ha p).1, fun h' => (h h').elim,
      fun _ => ⟨ha'.1, ha'.2.1, fun h' => h3 (Finset.mem_singleton.mp h')⟩,
      fun he => (he.elim h hX).elim⟩

def pathWeight (q : ℕ) : ℚ := ((q : ℚ)+1) / ((q : ℚ)-1)

theorem pathWeight_one {q : ℕ} (h : 2 ≤ q) : 1 ≤ pathWeight q := by
  have h' : (2 : ℚ) ≤ q := by exact_mod_cast h
  unfold pathWeight
  rw [le_div_iff₀ (by linarith)]
  linarith

set_option maxHeartbeats 2000000 in

theorem root_weight_envelope {P : Finset ℕ} {m N : ℕ} {X : List ℕ}
    (C : Ctx P m) (state : St P X [3] N) (w : ℕ → ℕ) (w3 w2 : ℕ)
    (hw : ∀ c ∈ opens X, 2 ≤ w c) (hw3 : 2 ≤ w3) (hw2 : 5 ≤ w2)
    (ha : ∀ q ∈ P, q ∉ X → fromPrefix X q → ∀ c ∈ opens X, c ∣ q+1 → w c ≤ q)
    (hb : ∀ q ∈ P, q ∉ X → (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q+1 → c = 3) → 3 ∣ q+1 → w3 ≤ q)
    (hd : ∀ q ∈ P, q ∉ X → (∃ k : ℕ, q+1 = 2^k) → w2 ≤ q) :
    ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
    (∏ c ∈ (opens X).toFinset, pathWeight (w c)) * pathWeight w3 ^ ledgerLeft X *
    (((w2 : ℚ)+1) / ((w2 : ℚ)-3)) := by
  classical
  obtain ⟨hXP,hXn,-,hcl⟩ := state
  obtain ⟨g,hg⟩ := preferred_child X
  have hnz : ∀ {c : ℕ}, c ∉ ({3} : Finset ℕ) → c ≠ 3 := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQN : ∀ q ∈ P.filter (fun p => p ∉ X), N ≤ q := fun q hq => by
    by_contra hlt
    exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 3 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
    fun p hp h1 => by
      obtain ⟨hc, hc2, hcN⟩ := (hg p).2.2.1 h1
      exact ⟨hc, hc2, hnz hcN, C.s1 _ hc hc2 (hnz hcN) p hp (hg p).1,
        two_mul_le hc hc2 (C.hP p hp).1 (C.hP p hp).2 (hg p).1⟩
  have hg1 : ∀ q ∈ P.filter (fun p => p ∉ X), g q ∈ P.filter (fun p => p ∉ X) → g q ≠ 1 :=
    fun q _ hgq h1 => by
      have := (C.hP _ (hQP _ hgq)).1
      rw [h1] at this
      exact Nat.not_prime_one this
  have hpath := path_bound g (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1)) (P.filter (fun p => p ∉ X)).card
    (P.filter (fun p => p ∉ X)) rfl
    (fun q hq => (C.hP q (hQP q hq)).1.pos)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      have := hc.two_le
      omega)
    (fun q hq q' hq' hgq he => by
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact C.s3 _ hc hc2 hcz q (hQP q hq) q' (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
    (fun q hq => one_add_le_B (C.hP q (hQP q hq)).1.two_le)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact B_step hc.two_le h2)
  generalize hRdef : (P.filter (fun p => p ∉ X)).filter (fun q => g q ∉ P.filter (fun p => p ∉ X)) = R at hpath
  have hRQ : ∀ q ∈ R, q ∈ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).1
  have hRg : ∀ q ∈ R, g q ∉ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).2
  have hRP : ∀ q ∈ R, q ∈ P := fun q hq => hQP q (hRQ q hq)
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ opens X := fun q hq h1 => by
    have hqP := hRP q hq
    obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
    have hcX : g q ∈ X := by
      by_contra hcX
      exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    refine mem_opens hcX (fun e => C.hc61 q hqP (e ▸ (hg q).1))
      fun x hx hcx => ?_
    exact hQX q (hRQ q hq) ((C.s3 _ hc hc2 hcz q hqP x (hXP x hx) (hg q).1 hcx) ▸ hx)
  have hSource : ∀ q ∈ R, fromPrefix X q := by
    intro q hq
    apply (hg q).2.2.2
    by_cases hh : g q = 1
    · exact Or.inl hh
    · exact Or.inr (List.mem_filter.mp (hA q hq hh)).1
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ pathWeight q := fun q hq => B_nonneg (C.hP q (hRP q hq)).1.pos
  let A := R.filter (fun q => g q ≠ 1)
  have hsub : A.image g ⊆ (opens X).toFinset := by
    intro c hc
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨hq',hg'⟩ := Finset.mem_filter.mp hq
    exact List.mem_toFinset.mpr (hA q hq' hg')
  have hinj : Set.InjOn g ↑A := by
    intro q hq q' hq' he
    obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
    obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
    obtain ⟨hc,hc2,hcz,-,-⟩ := hgp q (hRP q hqR) h1
    exact C.s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
  have hprodA : ∏ q ∈ A, pathWeight q ≤ ∏ c ∈ (opens X).toFinset, pathWeight (w c) := by
    calc
      _ ≤ ∏ q ∈ A, pathWeight (w (g q)) := by
        apply Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
        intro q hq
        obtain ⟨hqR,hgq⟩ := Finset.mem_filter.mp hq
        have hc := hA q hqR hgq
        exact B_anti (hw _ hc) (ha q (hRP q hqR) (hQX q (hRQ q hqR)) (hSource q hqR) _ hc (hg q).1)
      _ = ∏ c ∈ A.image g, pathWeight (w c) := (Finset.prod_image (f := fun c => pathWeight (w c)) hinj).symm
      _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le hsub
        (fun c hc => (zero_le_one.trans (pathWeight_one (hw c (List.mem_toFinset.mp (hsub hc))))))
        (fun c hc _ => pathWeight_one (hw c (List.mem_toFinset.mp hc)))
  have hledB : ¬ 3 ^ 8 ∣ 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card * succProd X :=
    fun hd => by
      have hsub : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), q ∈ R := fun q hq =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have h1 := prod_mul_dvd hXP hXn (T := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1))
        (fun q hq => hRP q (hsub q hq)) (fun q hq => hQX q (hRQ q (hsub q hq)))
      have h2 : 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ∣
          ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), (q + 1) := by
        rw [← Finset.prod_const]
        exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (Finset.mem_filter.mp hq).2
      exact C.led (hd.trans ((Nat.mul_dvd_mul_right h2 _).trans h1))
  have hcardB : ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤ ledgerLeft X := by
    unfold ledgerLeft ledgerLeftA
    by_contra hlt
    apply hledB
    split_ifs at hlt with h1 h2 h3 h4 h5 h6 h7
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h3))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h4))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h5))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h6))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h7))
    · exact pow_mul_dvd (by omega : 8 ≤ _) (Dvd.intro _ rfl)
  have hpow : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1), ∃ k, q + 1 = 2 ^ k :=
    fun q hq => by
      obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, hg1'⟩ := Finset.mem_filter.mp hq1
      refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
      have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
      rw [Finset.mem_singleton] at this
      exact hzq (this ▸ hcd)
  have hprodC : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((w2 : ℚ) + 1) / ((w2 : ℚ) - 3) := by
    refine tail_bound _ _ w2 rfl (by omega)
      (fun q hq => by
        have hR := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
        exact hd q (hRP q hR) (hQX q (hRQ q hR)) (hpow q hq))
      (fun q hq q' hq' hlt => ?_)
    obtain ⟨k, hk⟩ := hpow q hq
    obtain ⟨k', hk'⟩ := hpow q' hq'
    have hkk : k < k' := by
      by_contra hge
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge)
      omega
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt hkk)
    rw [pow_succ] at this
    omega
  let B := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q+1)
  have hprodB : ∏ q ∈ B, pathWeight q ≤ pathWeight w3 ^ ledgerLeft X := by
    calc
      _ ≤ ∏ _q ∈ B, pathWeight w3 := by
        apply Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
        intro q hq
        obtain ⟨ha',h3⟩ := Finset.mem_filter.mp hq
        obtain ⟨hR,hgq⟩ := Finset.mem_filter.mp ha'
        exact B_anti hw3 (hb q (hRP q hR) (hQX q (hRQ q hR))
          (fun c hc hc2 hdiv => Finset.mem_singleton.mp ((hg q).2.1 (not_not.mp hgq) c hc hc2 hdiv)) h3)
      _ = pathWeight w3 ^ B.card := Finset.prod_const _
      _ ≤ _ := pow_le_pow_right₀ (pathWeight_one hw3) hcardB
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => 3 ∣ q + 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  apply hpath.trans
  rw [← hsplit1, ← hsplit2, ← mul_assoc]
  have ha0 : 0 ≤ ∏ c ∈ (opens X).toFinset, pathWeight (w c) :=
    Finset.prod_nonneg fun c hc => zero_le_one.trans (pathWeight_one (hw c (List.mem_toFinset.mp hc)))
  have hb0 : 0 ≤ pathWeight w3 ^ ledgerLeft X := pow_nonneg (zero_le_one.trans (pathWeight_one hw3)) _
  exact mul_le_mul (mul_le_mul hprodA hprodB
    (Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1) ha0) hprodC
    (Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1) (mul_nonneg ha0 hb0)

theorem first_le_bound (V : ℕ) (f : ℕ → Bool) : ∀ ps, firstAt V f ps ≤ V := by
  intro ps
  induction ps with
  | nil => exact le_rfl
  | cons p ps ih => simp only [firstAt]; split <;> first | exact (min_le_right _ _).trans ih | exact ih

theorem first_le_member {V p : ℕ} {f : ℕ → Bool} {ps : List ℕ} (hp : p ∈ ps) (hf : f p = true) :
    firstAt V f ps ≤ p := by
  induction ps with
  | nil => exact (List.not_mem_nil hp).elim
  | cons q qs ih =>
    rcases List.mem_cons.mp hp with rfl | h
    · simp [firstAt,hf]
    · simp only [firstAt]; split <;> first | exact (min_le_right _ _).trans (ih h) | exact ih h

theorem first_ge {V n : ℕ} {f : ℕ → Bool} {ps : List ℕ} (hn : n ≤ V) (h : ∀ p ∈ ps, n ≤ p) :
    n ≤ firstAt V f ps := by
  induction ps with
  | nil => exact hn
  | cons p ps ih =>
    have hp := h p List.mem_cons_self
    have hps := ih (fun q hq => h q (List.mem_cons_of_mem p hq))
    simp only [firstAt]; split <;> first | exact le_min hp hps | exact hps

theorem root_mem {P : Finset ℕ} {m L V p : ℕ} {X : List ℕ} (C : Ctx P m)
    (state : St P X [3] L) (hp : p ∈ P) (hx : p ∉ X) (hsrc : fromPrefix X p) (hlt : p < V) :
    p ∈ possibleRoots X L V := by
  have hL : L ≤ p := by by_contra! hh; exact hx (state.2.2.2 p hp hh)
  refine List.mem_filter.mpr ⟨rootCandidate C state hsrc hp hx hL hlt, ?_⟩
  simp [hL, skip_false C state hp hx (fun q hq => (List.mem_filter.mp hq).1)]

theorem closed_filter {P : Finset ℕ} {m L p : ℕ} {X : List ℕ} (C : Ctx P m)
    (state : St P X [3] L) (only3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p+1 → c = 3) :
    noOpen (opens X) p = true := by
  apply List.all_eq_true.mpr
  intro c hc
  have hx := (List.mem_filter.mp hc).1
  have hcp := C.hP c (state.1 c hx)
  apply bne_iff_ne.mpr
  intro hz
  exact state.2.2.1 3 (by simp) ((only3 c hcp.1 hcp.2 (Nat.dvd_of_mod_eq_zero hz)) ▸ state.1 c hx)

theorem first_bound_of_root {P : Finset ℕ} {m L V p : ℕ} {X : List ℕ} (C : Ctx P m)
    (state : St P X [3] L) (hp : p ∈ P) (hx : p ∉ X) (hsrc : fromPrefix X p)
    {f : ℕ → Bool} (hf : f p = true) : firstAt V f (possibleRoots X L V) ≤ p := by
  by_cases h : p < V
  · exact first_le_member (root_mem C state hp hx hsrc h) hf
  · exact (first_le_bound ..).trans (by omega)

theorem cut_mass {P : Finset ℕ} {m L V : ℕ} {X : List ℕ} (C : Ctx P m)
    (state : St P X [3] L) (hL : 5 ≤ L) (hV : L ≤ V) :
    let xs := possibleRoots X L V
    let O := opens X
    let w := anchorCut xs V
    let w3 := threeCut xs O V
    let w2 := twoCut xs O V
    ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
      (∏ c ∈ O.toFinset, pathWeight (w c)) * pathWeight w3 ^ ledgerLeft X *
      (((w2 : ℚ)+1)/((w2 : ℚ)-3)) := by
  dsimp only
  have hps : ∀ p ∈ possibleRoots X L V, 5 ≤ p := by
    intro p hp
    have he := (List.mem_filter.mp hp).2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at he
    exact hL.trans he.1
  have h5 : ∀ f, 5 ≤ firstAt V f (possibleRoots X L V) := fun f => first_ge (hL.trans hV) hps
  apply root_weight_envelope C state _ _ _ (fun c _ => (by decide : 2 ≤ 5).trans (h5 _))
    ((by decide : 2 ≤ 5).trans (h5 _)) (h5 _)
  · intro q hq hx hsrc c _ hd
    exact first_bound_of_root C state hq hx hsrc (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hd))
  · intro q hq hx h3 hd
    have hsrc : fromPrefix X q := fun c hc hc2 hc3 hdiv => (hc3 (h3 c hc hc2 hdiv)).elim
    apply first_bound_of_root C state hq hx hsrc
    simp [closed_filter C state h3, Nat.mod_eq_zero_of_dvd hd]
  · intro q hq hx hpow
    obtain ⟨k,hk⟩ := hpow
    have hno : ∀ c : ℕ, c.Prime → c ≠ 2 → ¬ c ∣ q+1 := by
      intro c hc hc2 hd
      rw [hk] at hd
      exact hc2 ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow hd))
    have hsrc : fromPrefix X q := fun c hc hc2 _ hd => (hno c hc hc2 hd).elim
    apply first_bound_of_root C state hq hx hsrc
    have h3 : (q+1)%3 ≠ 0 := fun hz => hno 3 (by decide) (by decide) (Nat.dvd_of_mod_eq_zero hz)
    simp [closed_filter C state (fun c hc hc2 hd => (hno c hc hc2 hd).elim), h3]

theorem path_product : ∀ W : List ℕ, (∀ w ∈ W, 2 ≤ w) →
    (W.map pathWeight).prod = (succProd W : ℚ) / (precProd W : ℚ)
  | [], _ => by simp [succProd,precProd]
  | w :: ws, h => by
    have hw := h w List.mem_cons_self
    have hh := path_product ws (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have hc : ((w-1 : ℕ) : ℚ) = (w : ℚ)-1 := Nat.cast_sub (by omega)
    simp only [List.map_cons, List.prod_cons, hh]
    simp only [succProd, precProd, List.map_cons, List.prod_cons, Nat.cast_mul, Nat.cast_add_one, hc, pathWeight]
    exact div_mul_div_comm ..

theorem sharp_kill {m L V : ℕ} {P : Finset ℕ} {X : List ℕ} (C : Ctx P m)
    (state : St P X [3] L) (h : sharpOk X L V = true) : False := by
  classical
  let xs := possibleRoots X L V
  let O := opens X
  let W := classWeights xs O V (ledgerLeft X)
  let t := twoCut xs O V
  change (decide (5 ≤ L ∧ L ≤ V) && Nat.blt ((2^256+1)*2188*succProd X*succProd W*(t+1))
    (2*2^256*2187*X.prod*precProd W*(t-3))) = true at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.blt_eq] at h
  obtain ⟨⟨hL,hV⟩,hnum⟩ := h
  have hps : ∀ p ∈ xs, 5 ≤ p := by
    intro p hp
    have he := (List.mem_filter.mp hp).2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at he
    exact hL.trans he.1
  have hcut : ∀ f, 5 ≤ firstAt V f xs := fun f => first_ge (hL.trans hV) hps
  have ht : 5 ≤ t := hcut _
  have hW : ∀ w ∈ W, 2 ≤ w := by
    intro w hw
    rcases List.mem_append.mp hw with h | h
    · obtain ⟨c,_,rfl⟩ := List.mem_map.mp h
      exact (by decide : 2 ≤ 5).trans (hcut _)
    · have he := List.eq_of_mem_replicate h
      subst w
      exact (by decide : 2 ≤ 5).trans (hcut _)
  have hWD : 0 < precProd W := by
    apply List.prod_pos
    intro d hd
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hd
    have := hW w hw
    omega
  have hWprod : (∏ c ∈ O.toFinset, pathWeight (anchorCut xs V c)) *
      pathWeight (threeCut xs O V) ^ ledgerLeft X = (succProd W : ℚ)/(precProd W : ℚ) := by
    rw [← path_product W hW]
    have hO : O.Nodup := state.2.1.filter _
    rw [List.prod_toFinset _ hO]
    simp [W, classWeights, List.map_append, List.map_map, Function.comp_def]
  have hmass := cut_mass C state hL hV
  change ∏ p ∈ P.filter (fun p => p ∉ X), (1+1/(p:ℚ)) ≤
    (∏ c ∈ O.toFinset, pathWeight (anchorCut xs V c)) * pathWeight (threeCut xs O V) ^ ledgerLeft X *
    (((t : ℚ)+1)/((t : ℚ)-3)) at hmass
  rw [hWprod] at hmass
  have hXP : ∀ x ∈ X, 0 < x := fun x hx => (C.hP x (state.1 x hx)).1.pos
  have hden : 0 < X.prod := List.prod_pos hXP
  have hfil : P.filter (fun p => p ∈ X) = X.toFinset := by
    ext p
    rw [Finset.mem_filter,List.mem_toFinset]
    exact ⟨fun hh => hh.2, fun hh => ⟨state.1 p hh,hh⟩⟩
  have hprod := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ X) (fun p => 1+1/(p:ℚ))
  rw [hfil, List.prod_toFinset _ state.2.1, weight_list X hXP] at hprod
  have hbal := balance_q C
  rw [← hprod] at hbal
  have hm : 1+1/(2:ℚ)^m ≤ 1+1/2^256 := add_le_add_right
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)) _
  have hfin : (1+1/(2:ℚ)^256)*(2188/2187)*(succProd X/X.prod)*
    ((succProd W : ℚ)/precProd W)*(((t:ℚ)+1)/((t:ℚ)-3)) < 2 := by
    have hD : (0:ℚ) < X.prod := by exact_mod_cast hden
    have hE : (0:ℚ) < precProd W := by exact_mod_cast hWD
    have hT : (0:ℚ) < (t:ℚ)-3 := by
      have h5 : (5:ℚ) ≤ t := by exact_mod_cast ht
      linarith
    have hh := (Nat.cast_lt (α := ℚ)).mpr hnum
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,
      Nat.cast_sub (by omega : 3 ≤ t)] at hh
    field_simp at ⊢
    have pow257 : (2:ℚ)^257 = 231584178474632390847141970017375815706539969331281128078915168015826259279872 := by rw [show (257:ℕ) = 256+1 by decide, pow_succ]; norm_num
    norm_num at hh ⊢
    rw [pow257]
    norm_num
    exact hh
  have hright : (1+1/(2:ℚ)^m)*(2188/2187)*
      ((succProd X:ℚ)/X.prod * ∏ p ∈ P.filter (fun p => p ∉ X), (1+1/(p:ℚ))) ≤
      (1+1/(2:ℚ)^256)*(2188/2187)*((succProd X:ℚ)/X.prod)*((succProd W:ℚ)/precProd W)*(((t:ℚ)+1)/((t:ℚ)-3)) := by
    calc
      _ ≤ (1+1/(2:ℚ)^256)*(2188/2187)*((succProd X:ℚ)/X.prod *
          (((succProd W:ℚ)/precProd W)*(((t:ℚ)+1)/((t:ℚ)-3)))) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right hm (by norm_num))
          (mul_le_mul_of_nonneg_left hmass (by positivity)) _ (by positivity)
        apply mul_nonneg (by positivity)
        exact Finset.prod_nonneg fun p _ => by positivity
      _ = _ := by ring
  linarith

theorem sharpSound {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (holes : List (List ℕ × ℕ)) (hh : ∀ X N, (X,N) ∈ holes → St P X [3] N → False) :
    ∀ f X N cert, sharpCheck holes f X N cert = true → St P X [3] N → False := by
  classical
  intro f
  induction f with
  | zero => intro X N cert hv; simp [sharpCheck] at hv
  | succ f ih =>
    intro X N cert hv hs
    cases cert with
    | cut =>
      obtain ⟨⟨A,B⟩, hb, eq⟩ := List.any_eq_true.mp hv
      simp only [Bool.and_eq_true, beq_iff_eq] at eq
      obtain ⟨rfl,rfl⟩ := eq
      exact hh _ _ hb hs
    | node U V branches =>
      unfold sharpCheck at hv
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hv
      obtain ⟨hlow, he | ⟨hcover,hchild⟩⟩ := hv
      · subst U
        exact sharp_kill C hs hlow
      by_cases existsMissing : ∃ p, p ∈ P ∧ p ∉ X ∧ p < U
      · let p := Nat.find existsMissing
        obtain ⟨hpP, hpX, hpU⟩ := Nat.find_spec existsMissing
        have hpN : N ≤ p := by
          by_contra! h
          exact hpX (hs.2.2.2 p hpP h)
        have prior : ∀ q ∈ P, q < p → q ∈ X := by
          intro q hq hlt
          by_contra hqx
          exact Nat.find_min existsMissing hlt ⟨hq, hqx, by omega⟩
        have stp : St P X [3] p := ⟨hs.1, hs.2.1, hs.2.2.1, prior⟩
        have hlist := leastCandidate C stp hpP hpX hpN hpU
        have hcovered := List.all_eq_true.mp hcover _ hlist
        rw [skip_false C hs hpP hpX (fun q hq => (List.mem_filter.mp hq).1), Bool.false_or] at hcovered
        obtain ⟨⟨q,t⟩, hb, hq⟩ := List.any_eq_true.mp hcovered
        simp only [beq_iff_eq] at hq
        subst q
        have hnext := incl stp hpP hpX
        refine ih _ _ _ (List.all_eq_true.mp hchild _ hb) ⟨hnext.1, hnext.2.1, hnext.2.2.1, ?_⟩
        intro q hq hlt
        by_cases he : q = p
        · simp [he]
        · exact List.mem_cons_of_mem _ (prior q hq (by omega))
      · apply sharp_kill C (X := X) (L := U) _ hlow
        refine ⟨hs.1, hs.2.1, hs.2.2.1, ?_⟩
        intro q hq hlt
        by_contra hqx
        exact existsMissing ⟨q,hq,hqx,hlt⟩
end SevenHigh
end

section
/- The prime support of an odd-exponent residual balance lifts to the High
checker context and its fourth possible prime, after the three fixed primes
have been restored. The context exposes exactly the assumptions of W43's
validated certificate soundness theorem. -/

namespace MathFleet.W99

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts prime_dvd_prime_pow three_dvd_two_pow_add_one)

theorem odd_context {a : ℕ} {P : Finset ℕ} (ha : 256 ≤ a) (hodd : a % 2 = 1)
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547} : Finset ℕ))
    (E : (2^a+1)*256*(∏ p ∈ P, (p+1)) = 2^(a+1)*243*(∏ p ∈ P, p)) :
    SevenHigh.Ctx (restore P) a := by
  have hfull := restored_balance hP E
  obtain ⟨good, hthree⟩ := restored_primes hP
  have hbal : (2 ^ a + 1) * (1 + 3 ^ 7) * ∏ p ∈ restore P, (p + 1) =
      2 ^ (a + 1) * 3 ^ 7 * ∏ p ∈ restore P, p := hfull
  obtain ⟨s1, _, s3, _, _, s6, _, s8⟩ :=
    facts good (prime_dvd_prime_pow (z := 3) (e := 7) (by decide)) hbal
  have hn3 : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) :=
    fun h hx => h (Finset.mem_singleton.mp hx)
  have hbudget : ¬ 3 ^ 7 ∣ ∏ p ∈ restore P, (p + 1) := by
    intro hd
    apply SevenInitialBudget.budget_kernel3 good hthree hbal (Finset.Subset.rfl)
    change 3 * 3 ^ 7 ∣ (2 ^ a + 1) * ∏ p ∈ restore P, (p + 1)
    exact Nat.mul_dvd_mul (three_dvd_two_pow_add_one hodd) hd
  exact
    { hP := good
      E := hfull
      s1 := fun c hc hc2 hc3 => s1 c hc hc2 (hn3 hc3)
      s3 := fun c hc hc2 hc3 => s3 c hc hc2 (hn3 hc3)
      s6 := fun c hc hc2 hc3 => s6 c hc hc2 (hn3 hc3)
      hc61 := s8 547 prime_547 (by decide) (hn3 (by decide)) ⟨4, rfl⟩
      led := fun hd => hbudget ((show 3 ^ 7 ∣ (3 : ℕ) ^ 8 by decide).trans hd)
      root := Or.inr hbudget
      hm := ha }

theorem odd_next_thirteen {a : ℕ} {P : Finset ℕ} (ha : 256 ≤ a) (hodd : a % 2 = 1)
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547} : Finset ℕ))
    (E : (2^a+1)*256*(∏ p ∈ P, (p+1)) = 2^(a+1)*243*(∏ p ∈ P, p))
    (hcover : insert 13 ({5,7} : Finset ℕ) ⊆ P)
    (hnext : ∀ p ∈ P, p < 14 → p ∈ insert 13 ({5,7} : Finset ℕ)) :
    SevenHigh.Ctx (restore P) a ∧ SevenHigh.St (restore P) [13,7,5,23,137,547] [3] 14 := by
  obtain ⟨hxs, hsmall⟩ := restored_next hcover hnext
  refine ⟨odd_context ha hodd hP E, hxs, by decide, ?_, hsmall⟩
  intro y hy
  have hy3 : y = 3 := by simpa using hy
  simpa only [hy3] using (restored_primes hP).2

end MathFleet.W99
end

section
/- Exact computational staging of SevenHighStrong, observed source SHA-256
ccdcf996fb34ffd0757cda26470212429a59cac52a172b22e311232f2d7fdde8. Mathematical source remains untouched;
this module contains no Strong soundness claim. Adaptation provenance follows
SevenHigh and @nocluetoday's open-math-agents PR #52334. -/


open SevenHigh
namespace SevenHighStrong

def threeCapacity (X : List ℕ) : ℕ :=
  if X.any seedResidues then ledgerLeft X else ledgerLeft X - 1

def classNumerator (X xs O : List ℕ) (V : ℕ) : ℕ :=
  succProd (O.map (anchorCut xs V)) *
    (2 * (threeCut xs O V + 1)) ^ threeCapacity X

def classDenominator (X xs O : List ℕ) (V : ℕ) : ℕ :=
  precProd (O.map (anchorCut xs V)) *
    (2 * threeCut xs O V - 1) ^ threeCapacity X

def sharpOk (X : List ℕ) (L V : ℕ) : Bool :=
  let xs := (possibleRoots) X L V
  let O := (opens) X
  let A := classNumerator X xs O V
  let D := classDenominator X xs O V
  let t := twoCut xs O V
  decide (5 ≤ L ∧ L ≤ V) && Nat.blt ((2^256+1)*2188*succProd X*A*(3*(t+1)))
    (2*2^256*2187*X.prod*D*(3*t-5))

def sharpCheck (holes : List (List ℕ × ℕ)) :
    ℕ → List ℕ → ℕ → SharpCert → Bool
  | 0, _, _, _ => false
  | _ + 1, X, N, .cut => holes.any (fun h => h.1 == X && h.2 == N)
  | f + 1, X, N, .node U V branches =>
    let O := (opens) X
    let S := succProd X
    let Z := X.prod
    (sharpOk) X U V && (N == U ||
      ((rangeCandidates (X.any seedResidues) O S N U).all (fun p => fastSkip (X.filter (fun q => decide (N ≤ q))) S Z p || branches.any (fun b => b.1 == p)) &&
        branches.all (fun b => (sharpCheck) holes f (b.1 :: X) (b.1 + 1) b.2)))

end SevenHighStrong
end

section
/-
A sharper path potential at primes congruent to two modulo three.
The ordinary prime-successor edge bound doubles; its first possible prime
parent is at least four times the child minus one in this residue class.
-/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

namespace SevenModThreePotential

def baseWeight (q : ℕ) : ℚ := ((q : ℚ) + 1) / ((q : ℚ) - 1)

def threeWeight (q : ℕ) : ℚ := 2 * ((q : ℚ) + 1) / (2 * (q : ℚ) - 1)

def weight (q : ℕ) : ℚ := if q % 3 = 2 then threeWeight q else baseWeight q

theorem threeWeight_one {q : ℕ} (hq : 2 ≤ q) : 1 ≤ threeWeight q := by
  have hq' : (2 : ℚ) ≤ q := by exact_mod_cast hq
  unfold threeWeight
  rw [le_div_iff₀ (by linarith)]
  linarith

theorem one_add_le_threeWeight {q : ℕ} (hq : 2 ≤ q) :
    1 + 1 / (q : ℚ) ≤ threeWeight q := by
  have hq' : (2 : ℚ) ≤ q := by exact_mod_cast hq
  have he : 1 + 1 / (q : ℚ) = ((q : ℚ) + 1) / q := by field_simp
  rw [he]
  unfold threeWeight
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem threeWeight_le_baseWeight {q : ℕ} (hq : 2 ≤ q) :
    threeWeight q ≤ baseWeight q := by
  have hq' : (2 : ℚ) ≤ q := by exact_mod_cast hq
  unfold threeWeight baseWeight
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem threeWeight_anti {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    threeWeight b ≤ threeWeight a := by
  have ha' : (2 : ℚ) ≤ a := by exact_mod_cast ha
  have hab' : (a : ℚ) ≤ b := by exact_mod_cast hab
  unfold threeWeight
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem four_mul_le_of_mod_three {c p : ℕ}
    (hc : c.Prime) (hc2 : c ≠ 2) (hp : p.Prime) (hp2 : p ≠ 2)
    (hmod : c % 3 = 2) (hd : c ∣ p + 1) :
    4 * c ≤ p + 1 := by
  have htwo : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with he | ho
    · exact (hp2 he).elim
    · omega
  have hcop : Nat.Coprime 2 c :=
    (Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)
  have hdiv : 2 * c ∣ p + 1 := hcop.mul_dvd_of_dvd_of_dvd htwo hd
  have hc5 : 5 ≤ c := by
    have := hc.two_le
    omega
  have htwo_le := two_mul_le hc hc2 hp hp2 hd
  have hp3 : p ≠ 3 := by omega
  obtain ⟨k, hk⟩ := hdiv
  have hk0 : 0 < k := by
    by_contra hn
    have he : k = 0 := by omega
    simp [he] at hk
  have hk1 : k ≠ 1 := by
    intro he
    have heq : p + 1 = 2 * c := by simpa [he] using hk
    have hthree : 3 ∣ p := by omega
    exact hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hthree).symm
  have hk2 : 2 ≤ k := by omega
  calc
    4 * c = (2 * c) * 2 := by omega
    _ ≤ (2 * c) * k := Nat.mul_le_mul_left _ hk2
    _ = p + 1 := hk.symm

theorem threeWeight_step {c p : ℕ} (hc : 2 ≤ c) (hpc : 4 * c ≤ p + 1) :
    (1 + 1 / (c : ℚ)) * baseWeight p ≤ threeWeight c := by
  have hc' : (2 : ℚ) ≤ c := by exact_mod_cast hc
  have hpc' : 4 * (c : ℚ) ≤ (p : ℚ) + 1 := by exact_mod_cast hpc
  have hden : 0 < (p : ℚ) - 1 := by linarith
  have hc0 : 0 < (c : ℚ) := by linarith
  have he : 1 + 1 / (c : ℚ) = ((c : ℚ) + 1) / c := by field_simp
  unfold baseWeight threeWeight
  rw [he, div_mul_div_comm,
    div_le_div_iff₀ (mul_pos hc0 hden) (by linarith)]
  nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ (c : ℚ) + 1)
    (by linarith : (0 : ℚ) ≤ (p : ℚ) + 1 - 4 * c)]

theorem weight_bounds {q : ℕ} (hq : 2 ≤ q) :
    1 + 1 / (q : ℚ) ≤ weight q ∧ weight q ≤ baseWeight q := by
  unfold weight
  split_ifs
  · exact ⟨one_add_le_threeWeight hq, threeWeight_le_baseWeight hq⟩
  · exact ⟨one_add_le_B hq, le_rfl⟩

theorem weight_one {q : ℕ} (hq : 2 ≤ q) : 1 ≤ weight q := by
  have hnn : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
  linarith [(weight_bounds hq).1]

theorem weight_step {c p : ℕ}
    (hc : c.Prime) (hc2 : c ≠ 2) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : c ∣ p + 1) :
    (1 + 1 / (c : ℚ)) * weight p ≤ weight c := by
  have hnn : (0 : ℚ) ≤ 1 + 1 / (c : ℚ) := by positivity
  refine (mul_le_mul_of_nonneg_left (weight_bounds hp.two_le).2 hnn).trans ?_
  unfold weight
  split_ifs with hmod
  · exact threeWeight_step hc.two_le (four_mul_le_of_mod_three hc hc2 hp hp2 hmod hd)
  · exact B_step hc.two_le (two_mul_le hc hc2 hp hp2 hd)

theorem weight_eq_three_of_dvd {q : ℕ} (h : 3 ∣ q + 1) :
    weight q = threeWeight q := by
  have hmod : q % 3 = 2 := by omega
  simp only [weight, hmod, if_true]

end SevenModThreePotential
end

section
/-
A finite-product estimate for reserving one successor factor of three.
This is the algebraic component of the exponent-seven certificate tail.
-/

open scoped BigOperators

namespace SevenReservedTail

theorem prod_le_pow_card {α : Type*} (S : Finset α) (f : α → ℚ) (b : ℚ)
    (hnonneg : ∀ x ∈ S, 0 ≤ f x) (hbound : ∀ x ∈ S, f x ≤ b) :
    ∏ x ∈ S, f x ≤ b ^ S.card := by
  calc
    ∏ x ∈ S, f x ≤ ∏ _x ∈ S, b := Finset.prod_le_prod hnonneg hbound
    _ = b ^ S.card := Finset.prod_const _

/-- Either one capacity slot is absent, or one selected factor has the sharper bound. -/
theorem prod_le_reserved_pow {α : Type*} (S : Finset α) (f : α → ℚ)
    {b d : ℚ} {c : ℕ} (hb : 1 ≤ b) (hd : 1 ≤ d)
    (hnonneg : ∀ x ∈ S, 0 ≤ f x) (hbound : ∀ x ∈ S, f x ≤ b)
    (hcase : S.card + 1 ≤ c ∨ ∃ r ∈ S, S.card ≤ c ∧ f r ≤ d) :
    ∏ x ∈ S, f x ≤ b ^ (c - 1) * d := by
  classical
  have hb0 : 0 ≤ b := zero_le_one.trans hb
  rcases hcase with hsmall | ⟨r, hr, hcard, hspecial⟩
  · have hcard : S.card ≤ c - 1 := by omega
    calc
      ∏ x ∈ S, f x ≤ b ^ S.card := prod_le_pow_card S f b hnonneg hbound
      _ ≤ b ^ (c - 1) := pow_le_pow_right₀ hb hcard
      _ = b ^ (c - 1) * 1 := (mul_one _).symm
      _ ≤ b ^ (c - 1) * d := mul_le_mul_of_nonneg_left hd (pow_nonneg hb0 _)
  · have hcard' : (S.erase r).card ≤ c - 1 := by
      rw [Finset.card_erase_of_mem hr]
      exact Nat.sub_le_sub_right hcard 1
    have hrest : ∏ x ∈ S.erase r, f x ≤ b ^ (c - 1) :=
      (prod_le_pow_card (S.erase r) f b
        (fun x hx => hnonneg x (Finset.mem_of_mem_erase hx))
        (fun x hx => hbound x (Finset.mem_of_mem_erase hx))).trans
          (pow_le_pow_right₀ hb hcard')
    rw [← Finset.prod_erase_mul S f hr]
    exact mul_le_mul hrest hspecial (hnonneg r hr) (pow_nonneg hb0 _)

end SevenReservedTail
end

section
/-
Reserve one remaining successor factor of three when the known prefix has
no seed witness. The exact exponent-seven context either supplies a future
seed at least 2097153 or has one fewer available factor of three.
-/

open scoped BigOperators
open SevenHigh
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (B_nonneg B_anti)

namespace SevenReservedTail

theorem power_count_le_ledger (X : List ℕ) {k : ℕ}
    (hnot : ¬ 3 ^ 8 ∣ 3 ^ k * succProd X) :
    k ≤ ledgerLeft X := by
  unfold ledgerLeft ledgerLeftA
  by_contra hlt
  apply hnot
  split_ifs at hlt with h1 h2 h3 h4 h5 h6 h7
  · exact pow_mul_dvd (by clear * - hlt; omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1))
  · exact pow_mul_dvd (by clear * - hlt; omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2))
  · exact pow_mul_dvd (by clear * - hlt; omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h3))
  · exact pow_mul_dvd (by clear * - hlt; omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h4))
  · exact pow_mul_dvd (by clear * - hlt; omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h5))
  · exact pow_mul_dvd (by clear * - hlt; omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h6))
  · exact pow_mul_dvd (by clear * - hlt; omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h7))
  · exact pow_mul_dvd (by clear * - hlt; omega : 8 ≤ _) (Dvd.intro _ rfl)

theorem selected_threes_dvd {P B : Finset ℕ} {X Y : List ℕ} {N : ℕ}
    (state : St P X Y N) (hBP : B ⊆ P) (hBX : ∀ q ∈ B, q ∉ X)
    (hthree : ∀ q ∈ B, 3 ∣ q + 1) :
    3 ^ B.card * succProd X ∣ ∏ p ∈ P, (p + 1) := by
  have hp : 3 ^ B.card ∣ ∏ q ∈ B, (q + 1) := by
    rw [← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ hthree
  exact (Nat.mul_dvd_mul_right hp _).trans
    (prod_mul_dvd state.1 state.2.1 hBP hBX)

theorem three_card_le_ledger {P B : Finset ℕ} {m : ℕ} {X Y : List ℕ} {N : ℕ}
    (C : Ctx P m) (state : St P X Y N) (hBP : B ⊆ P)
    (hBX : ∀ q ∈ B, q ∉ X) (hthree : ∀ q ∈ B, 3 ∣ q + 1) :
    B.card ≤ ledgerLeft X := by
  apply power_count_le_ledger X
  intro hd
  exact C.led (hd.trans (selected_threes_dvd state hBP hBX hthree))

theorem three_card_succ_le_ledger {P B : Finset ℕ} {X Y : List ℕ} {N : ℕ}
    (state : St P X Y N) (hBP : B ⊆ P) (hBX : ∀ q ∈ B, q ∉ X)
    (hthree : ∀ q ∈ B, 3 ∣ q + 1)
    (hnot : ¬ 3 ^ 7 ∣ ∏ p ∈ P, (p + 1)) :
    B.card + 1 ≤ ledgerLeft X := by
  apply power_count_le_ledger X
  intro hd
  have hd' : 3 * 3 ^ 7 ∣ 3 * (3 ^ B.card * succProd X) := by
    simpa only [show (8 : ℕ) = 7 + 1 by rfl, pow_succ,
      Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hd
  have hcancel : 3 ^ 7 ∣ 3 ^ B.card * succProd X :=
    Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3) hd'
  exact hnot (hcancel.trans (selected_threes_dvd state hBP hBX hthree))

private theorem residue_one_forces_large {r M : ℕ}
    (hr : 2 ≤ r) (hmod : r % M = 1) : M + 1 ≤ r := by
  have hlt : M < r := by
    by_contra hn
    have hle : r ≤ M := Nat.le_of_not_gt hn
    rcases lt_or_eq_of_le hle with hsmall | heq
    · have hr1 : r = 1 := by simpa only [Nat.mod_eq_of_lt hsmall] using hmod
      exact (by decide : ¬ (2 : ℕ) ≤ 1) (hr1 ▸ hr)
    · have h01 : (0 : ℕ) = 1 := by simpa only [heq, Nat.mod_self] using hmod
      exact Nat.zero_ne_one h01
  exact Nat.succ_le_of_lt hlt

/-- A missing prefix seed reserves one capacity slot, or yields a distinguished large member. -/
theorem reserved_three_budget {P B : Finset ℕ} {m : ℕ} {X Y : List ℕ} {N : ℕ}
    (C : Ctx P m) (state : St P X Y N)
    (hnoSeed : (X.any fun p => p % 3 == 2 && p % 2097152 == 1) = false)
    (hBP : B ⊆ P) (hBX : ∀ q ∈ B, q ∉ X) (hthree : ∀ q ∈ B, 3 ∣ q + 1) :
    B.card + 1 ≤ ledgerLeft X ∨
      ∃ r ∈ B, r % 3 = 2 ∧ r % 2097152 = 1 ∧
        2097153 ≤ r ∧ B.card ≤ ledgerLeft X := by
  classical
  rcases C.root with ⟨r, hrP, hr3, hrmod⟩ | hnot
  · have hrX : r ∉ X := by
      intro hin
      have htrue : (X.any fun p => p % 3 == 2 && p % 2097152 == 1) = true :=
        List.any_eq_true.mpr ⟨r, hin, by rw [hr3, hrmod]; decide⟩
      rw [hnoSeed] at htrue
      cases htrue
    have hrdvd : 3 ∣ r + 1 := by
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod, hr3]
    by_cases hrB : r ∈ B
    · right
      have htwo := (C.hP r hrP).1.two_le
      exact ⟨r, hrB, hr3, hrmod, residue_one_forces_large htwo hrmod,
        three_card_le_ledger C state hBP hBX hthree⟩
    · left
      have hsub : insert r B ⊆ P := by
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq
        · exact hrP
        · exact hBP hq
      have hdis : ∀ q ∈ insert r B, q ∉ X := by
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq
        · exact hrX
        · exact hBX q hq
      have hdiv : ∀ q ∈ insert r B, 3 ∣ q + 1 := by
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq
        · exact hrdvd
        · exact hthree q hq
      have hc := three_card_le_ledger C state hsub hdis hdiv
      simpa only [Finset.card_insert_of_notMem hrB] using hc
  · exact Or.inl (three_card_succ_le_ledger state hBP hBX hthree hnot)

theorem reserved_path_product {P B : Finset ℕ} {m w3 : ℕ}
    {X Y : List ℕ} {N : ℕ} (C : Ctx P m) (state : St P X Y N)
    (hnoSeed : (X.any fun p => p % 3 == 2 && p % 2097152 == 1) = false)
    (hBP : B ⊆ P) (hBX : ∀ q ∈ B, q ∉ X) (hthree : ∀ q ∈ B, 3 ∣ q + 1)
    (hw3 : 2 ≤ w3) (hmin : ∀ q ∈ B, w3 ≤ q) :
    ∏ q ∈ B, pathWeight q ≤
      pathWeight w3 ^ (ledgerLeft X - 1) * pathWeight (max w3 2097153) := by
  refine prod_le_reserved_pow B pathWeight (pathWeight_one hw3)
    (pathWeight_one (hw3.trans (le_max_left _ _)))
    (fun q hq => B_nonneg (C.hP q (hBP hq)).1.pos)
    (fun q hq => B_anti hw3 (hmin q hq)) ?_
  rcases reserved_three_budget C state hnoSeed hBP hBX hthree with hc |
      ⟨r, hrB, _, _, hrlarge, hc⟩
  · exact Or.inl hc
  · refine Or.inr ⟨r, hrB, hc, ?_⟩
    exact B_anti (hw3.trans (le_max_left _ _)) (max_le (hmin r hrB) hrlarge)

end SevenReservedTail
end

section
/-
A sharper bound for prime Mersenne roots. The finite-set induction follows
`tail_bound` in accepted reduction R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1,
immutable upstream base 7513dc620b7c12c4237e7809dc2369311ee17733.
The new hypothesis requires successive roots to grow by at least 4q+3.
-/

open scoped BigOperators
namespace SevenMersenneTail

theorem mersenne_exponent_odd {q k : ℕ} (hq : q.Prime) (hq3 : q ≠ 3)
    (hk : q + 1 = 2 ^ k) : k % 2 = 1 := by
  by_contra hodd
  have heven : k % 2 = 0 := by omega
  obtain ⟨j, hj⟩ := Nat.dvd_of_mod_eq_zero heven
  have hp : 2 ^ k % 3 = 1 := by
    rw [hj, pow_mul, Nat.pow_mod]
    norm_num
  have hthree : 3 ∣ q := by
    apply Nat.dvd_of_mod_eq_zero
    rw [← hk] at hp
    omega
  exact hq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hthree).symm

theorem mersenne_gap {q q' k k' : ℕ}
    (hq : q.Prime) (hq' : q'.Prime) (hq3 : q ≠ 3) (hq3' : q' ≠ 3)
    (hk : q + 1 = 2 ^ k) (hk' : q' + 1 = 2 ^ k') (hlt : q < q') :
    4 * q + 3 ≤ q' := by
  have hodd := mersenne_exponent_odd hq hq3 hk
  have hodd' := mersenne_exponent_odd hq' hq3' hk'
  have hkk : k < k' := by
    by_contra hge
    have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k' ≤ k)
    omega
  have hgap : k + 2 ≤ k' := by omega
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hgap
  rw [pow_add] at hp
  norm_num at hp
  omega

theorem quadruple_tail_bound : ∀ (n : ℕ) (Q : Finset ℕ) (a : ℕ), Q.card = n → 4 ≤ a → (∀ q ∈ Q, a ≤ q) →
    (∀ q ∈ Q, ∀ q' ∈ Q, q < q' → 4 * q + 3 ≤ q') →
    ∏ q ∈ Q, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ (3 * ((a : ℚ) + 1)) / (3 * (a : ℚ) - 5) := by
  intro n
  induction n with
  | zero =>
    intro Q a hQ ha _ _
    have ha' : (4 : ℚ) ≤ a := by exact_mod_cast ha
    rw [Finset.card_eq_zero.mp hQ, Finset.prod_empty, le_div_iff₀ (by linarith)]
    linarith
  | succ n ih =>
    intro Q a hcard ha hge hdbl
    have hne : Q.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hqQ, hqmin⟩ : ∃ q ∈ Q, ∀ p ∈ Q, q ≤ p :=
      ⟨Q.min' hne, Finset.min'_mem Q hne, fun p hp => Finset.min'_le Q p hp⟩
    have haq : a ≤ q := hge q hqQ
    have ih' := ih (Q.erase q) (4 * q + 3) (by rw [Finset.card_erase_of_mem hqQ, hcard]; rfl)
      (by omega)
      (fun x hx => hdbl q hqQ x (Finset.mem_of_mem_erase hx)
        (lt_of_le_of_ne (hqmin x (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx).symm))
      (fun x hx y hy => hdbl x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy))
    have ha' : (4 : ℚ) ≤ a := by exact_mod_cast ha
    have haq' : (a : ℚ) ≤ q := by exact_mod_cast haq
    have hB0 : (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := div_nonneg (by linarith) (by linarith)
    rw [← Finset.mul_prod_erase Q _ hqQ]
    calc ((q : ℚ) + 1) / ((q : ℚ) - 1) * ∏ x ∈ Q.erase q, (((x : ℚ) + 1) / ((x : ℚ) - 1))
        ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) * ((3 * (((4 * q + 3 : ℕ) : ℚ) + 1)) / (3 * ((4 * q + 3 : ℕ) : ℚ) - 5)) :=
          mul_le_mul_of_nonneg_left ih' hB0
      _ ≤ (3 * ((q : ℚ) + 1)) / (3 * (q : ℚ) - 5) := by
          push_cast
          rw [div_mul_div_comm, div_le_div_iff₀ (by nlinarith) (by linarith)]
          nlinarith
      _ ≤ (3 * ((a : ℚ) + 1)) / (3 * (a : ℚ) - 5) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith

theorem mersenne_tail_bound (Q : Finset ℕ) (a : ℕ) (ha : 4 ≤ a)
    (hge : ∀ q ∈ Q, a ≤ q) (hprime : ∀ q ∈ Q, q.Prime)
    (hthree : ∀ q ∈ Q, q ≠ 3)
    (hpower : ∀ q ∈ Q, ∃ k, q + 1 = 2 ^ k) :
    ∏ q ∈ Q, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (3 * ((a : ℚ) + 1)) / (3 * (a : ℚ) - 5) := by
  apply quadruple_tail_bound Q.card Q a rfl ha hge
  intro q hq q' hq' hlt
  obtain ⟨k, hk⟩ := hpower q hq
  obtain ⟨k', hk'⟩ := hpower q' hq'
  exact mersenne_gap (hprime q hq) (hprime q' hq')
    (hthree q hq) (hthree q' hq') hk hk' hlt


end SevenMersenneTail
end

section
/- A large binary seed cannot have a successor supported only on two and
three with three-exponent at most seven. This removes an entire extra
factor from the reserved three-bottom estimate. -/

namespace SevenSeedBudget

theorem smooth_seed_pow_impossible {r i j : ℕ} (hr : r.Prime)
    (hmod : r % 2097152 = 1) (heq : r + 1 = 2 ^ i * 3 ^ j)
    (hi : 1 ≤ i) (hj : j ≤ 7) : False := by
  have hr4 : r % 4 = 1 := by
    calc
      r % 4 = (r % 2097152) % 4 :=
        (Nat.mod_mod_of_dvd r (by decide : 4 ∣ 2097152)).symm
      _ = 1 := by rw [hmod]
  have hi1 : i = 1 := by
    by_contra hne
    have hi2 : 2 ≤ i := by clear * - hi hne; omega
    have hd : 4 ∣ r + 1 := by
      rw [heq]
      exact (pow_dvd_pow 2 hi2).mul_right _
    have hm := Nat.mod_eq_zero_of_dvd hd
    rw [Nat.add_mod, hr4] at hm
    norm_num at hm
  rw [hi1, pow_one] at heq
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 3) hj
  norm_num at hpow
  have hsmall : r < 2097152 := by clear * - heq hpow; omega
  rw [Nat.mod_eq_of_lt hsmall] at hmod
  have htwo := hr.two_le
  omega

end SevenSeedBudget
end

section
/-
Sharper high-binary exponent-seven search, using the mod-three path
potential. The base search and certificate traversal are adapted from
SevenHigh, which credits @nocluetoday's exponent-five PR #52334;
that source and its exponent-five scope are left unchanged.
-/

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open SevenHigh SevenModThreePotential

namespace SevenHighStrong

def threeMass (X : List ℕ) (w : ℕ) : ℚ :=
  threeWeight w ^ threeCapacity X

theorem threeMass_nonneg (X : List ℕ) {w : ℕ} (hw : 2 ≤ w) :
    0 ≤ threeMass X w :=
  pow_nonneg (zero_le_one.trans (threeWeight_one hw)) _

theorem seed_not_three_bottom {P : Finset ℕ} {m r : ℕ}
    (C : Ctx P m) (hrP : r ∈ P) (hmod : r % 2097152 = 1)
    (honly : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ r + 1 → c = 3) : False := by
  obtain ⟨i, j, heq⟩ := two_pow_mul_pow_of_odd_primes_eq
    (Nat.succ_ne_zero r) honly
  change r + 1 = 2 ^ i * 3 ^ j at heq
  have hj : j ≤ 7 := by
    by_contra hlarge
    have h8 : 8 ≤ j := by clear * - hlarge; omega
    have hd : 3 ^ j ∣ r + 1 := by
      rw [heq]
      exact dvd_mul_left _ _
    exact C.led (((pow_dvd_pow 3 h8).trans hd).trans
      (Finset.dvd_prod_of_mem (fun q => q + 1) hrP))
  have hrOdd : r % 2 = 1 := by
    rcases (C.hP r hrP).1.eq_two_or_odd with htwo | hodd
    · exact ((C.hP r hrP).2 htwo).elim
    · exact hodd
  have hi : 1 ≤ i := by
    by_contra hsmall
    have hi0 : i = 0 := by clear * - hsmall; omega
    rw [hi0, pow_zero, one_mul] at heq
    have hd : 2 ∣ r + 1 := by clear * - hrOdd; omega
    rw [heq] at hd
    have hbad : 2 ∣ 3 := Nat.prime_two.dvd_of_dvd_pow hd
    norm_num at hbad
  exact SevenSeedBudget.smooth_seed_pow_impossible (C.hP r hrP).1 hmod heq hi hj

set_option maxHeartbeats 2000000 in

theorem root_weight_envelope {P : Finset ℕ} {m N : ℕ} {X : List ℕ}
    (C : Ctx P m) (state : St P X [3] N) (w : ℕ → ℕ) (w3 w2 : ℕ)
    (hw : ∀ c ∈ (opens) X, 2 ≤ w c) (hw3 : 2 ≤ w3) (hw2 : 5 ≤ w2)
    (ha : ∀ q ∈ P, q ∉ X → fromPrefix X q → ∀ c ∈ (opens) X, c ∣ q+1 → w c ≤ q)
    (hb : ∀ q ∈ P, q ∉ X → (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q+1 → c = 3) → 3 ∣ q+1 → w3 ≤ q)
    (hd : ∀ q ∈ P, q ∉ X → (∃ k : ℕ, q+1 = 2^k) → w2 ≤ q) :
    ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
    (∏ c ∈ ((opens) X).toFinset, pathWeight (w c)) * threeMass X w3 *
    (3 * ((w2 : ℚ)+1) / (3 * (w2 : ℚ)-5)) := by
  classical
  have hstate := state
  obtain ⟨hXP,hXn,-,hcl⟩ := state
  obtain ⟨g,hg⟩ := preferred_child X
  have hnz : ∀ {c : ℕ}, c ∉ ({3} : Finset ℕ) → c ≠ 3 := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQN : ∀ q ∈ P.filter (fun p => p ∉ X), N ≤ q := fun q hq => by
    by_contra hlt
    exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 3 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
    fun p hp h1 => by
      obtain ⟨hc, hc2, hcN⟩ := (hg p).2.2.1 h1
      exact ⟨hc, hc2, hnz hcN, C.s1 _ hc hc2 (hnz hcN) p hp (hg p).1,
        two_mul_le hc hc2 (C.hP p hp).1 (C.hP p hp).2 (hg p).1⟩
  have hg1 : ∀ q ∈ P.filter (fun p => p ∉ X), g q ∈ P.filter (fun p => p ∉ X) → g q ≠ 1 :=
    fun q _ hgq h1 => by
      have := (C.hP _ (hQP _ hgq)).1
      rw [h1] at this
      exact Nat.not_prime_one this
  have hpath := path_bound g weight (P.filter (fun p => p ∉ X)).card
    (P.filter (fun p => p ∉ X)) rfl
    (fun q hq => (C.hP q (hQP q hq)).1.pos)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      have := hc.two_le
      omega)
    (fun q hq q' hq' hgq he => by
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact C.s3 _ hc hc2 hcz q (hQP q hq) q' (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
    (fun q hq => (weight_bounds (C.hP q (hQP q hq)).1.two_le).1)
    (fun q hq hgq => by
      obtain ⟨hc, hc2, -, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact weight_step hc hc2 (C.hP q (hQP q hq)).1 (C.hP q (hQP q hq)).2 (hg q).1)
  generalize hRdef : (P.filter (fun p => p ∉ X)).filter (fun q => g q ∉ P.filter (fun p => p ∉ X)) = R at hpath
  have hRQ : ∀ q ∈ R, q ∈ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).1
  have hRg : ∀ q ∈ R, g q ∉ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).2
  have hRP : ∀ q ∈ R, q ∈ P := fun q hq => hQP q (hRQ q hq)
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ (opens) X := fun q hq h1 => by
    have hqP := hRP q hq
    obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
    have hcX : g q ∈ X := by
      by_contra hcX
      exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    refine (mem_opens) hcX (fun e => C.hc61 q hqP (e ▸ (hg q).1))
      fun x hx hcx => ?_
    exact hQX q (hRQ q hq) ((C.s3 _ hc hc2 hcz q hqP x (hXP x hx) (hg q).1 hcx) ▸ hx)
  have hSource : ∀ q ∈ R, fromPrefix X q := by
    intro q hq
    apply (hg q).2.2.2
    by_cases hh : g q = 1
    · exact Or.inl hh
    · exact Or.inr (List.mem_filter.mp (hA q hq hh)).1
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ weight q := fun q hq => zero_le_one.trans (weight_one (C.hP q (hRP q hq)).1.two_le)
  let A := R.filter (fun q => g q ≠ 1)
  have hsub : A.image g ⊆ ((opens) X).toFinset := by
    intro c hc
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨hq',hg'⟩ := Finset.mem_filter.mp hq
    exact List.mem_toFinset.mpr (hA q hq' hg')
  have hinj : Set.InjOn g ↑A := by
    intro q hq q' hq' he
    obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
    obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
    obtain ⟨hc,hc2,hcz,-,-⟩ := hgp q (hRP q hqR) h1
    exact C.s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
  have hprodA : ∏ q ∈ A, weight q ≤ ∏ c ∈ ((opens) X).toFinset, pathWeight (w c) := by
    calc
      _ ≤ ∏ q ∈ A, pathWeight (w (g q)) := by
        apply Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
        intro q hq
        obtain ⟨hqR,hgq⟩ := Finset.mem_filter.mp hq
        have hc := hA q hqR hgq
        exact (weight_bounds (C.hP q (hRP q hqR)).1.two_le).2.trans
          (B_anti (hw _ hc) (ha q (hRP q hqR) (hQX q (hRQ q hqR)) (hSource q hqR) _ hc (hg q).1))
      _ = ∏ c ∈ A.image g, pathWeight (w c) := (Finset.prod_image (f := fun c => pathWeight (w c)) hinj).symm
      _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le hsub
        (fun c hc => (zero_le_one.trans (pathWeight_one (hw c (List.mem_toFinset.mp (hsub hc))))))
        (fun c hc _ => pathWeight_one (hw c (List.mem_toFinset.mp hc)))
  have hledB : ¬ 3 ^ 8 ∣ 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card * succProd X :=
    fun hd => by
      have hsub : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), q ∈ R := fun q hq =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have h1 := prod_mul_dvd hXP hXn (T := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1))
        (fun q hq => hRP q (hsub q hq)) (fun q hq => hQX q (hRQ q (hsub q hq)))
      have h2 : 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ∣
          ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), (q + 1) := by
        rw [← Finset.prod_const]
        exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (Finset.mem_filter.mp hq).2
      exact C.led (hd.trans ((Nat.mul_dvd_mul_right h2 _).trans h1))
  have hcardB : ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤ ledgerLeft X := by
    unfold ledgerLeft ledgerLeftA
    by_contra hlt
    apply hledB
    split_ifs at hlt with h1 h2 h3 h4 h5 h6 h7
    · exact pow_mul_dvd (by clear * - hlt; omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1))
    · exact pow_mul_dvd (by clear * - hlt; omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2))
    · exact pow_mul_dvd (by clear * - hlt; omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h3))
    · exact pow_mul_dvd (by clear * - hlt; omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h4))
    · exact pow_mul_dvd (by clear * - hlt; omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h5))
    · exact pow_mul_dvd (by clear * - hlt; omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h6))
    · exact pow_mul_dvd (by clear * - hlt; omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h7))
    · exact pow_mul_dvd (by clear * - hlt; omega : 8 ≤ _) (Dvd.intro _ rfl)
  have hpow : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1), ∃ k, q + 1 = 2 ^ k :=
    fun q hq => by
      obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, hg1'⟩ := Finset.mem_filter.mp hq1
      refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
      have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
      rw [Finset.mem_singleton] at this
      exact hzq (this ▸ hcd)
  have hprodC_base : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ (3 * ((w2 : ℚ) + 1)) / (3 * (w2 : ℚ) - 5) := by
    apply SevenMersenneTail.mersenne_tail_bound _ w2 (by clear * - hw2; omega)
    · intro q hq
      have hR := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      exact hd q (hRP q hR) (hQX q (hRQ q hR)) (hpow q hq)
    · intro q hq
      exact (C.hP q (hRP q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)).1
    · intro q hq he
      apply hstate.2.2.1 3 (by simp)
      simpa only [he] using hRP q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    · exact hpow
  have hprodC : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1),
      weight q ≤ (3 * ((w2 : ℚ) + 1)) / (3 * (w2 : ℚ) - 5) := by
    refine (Finset.prod_le_prod (fun q hq =>
      hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1) ?_).trans hprodC_base
    intro q hq
    exact (weight_bounds (C.hP q (hRP q
      (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)).1.two_le).2
  let B := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q+1)
  have hBP : B ⊆ P := fun q hq =>
    hRP q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  have hBX : ∀ q ∈ B, q ∉ X := fun q hq =>
    hQX q (hRQ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
  have hthreeB : ∀ q ∈ B, 3 ∣ q + 1 := fun q hq => (Finset.mem_filter.mp hq).2
  have hminB : ∀ q ∈ B, w3 ≤ q := by
    intro q hq
    obtain ⟨ha', h3⟩ := Finset.mem_filter.mp hq
    obtain ⟨hR, hgq⟩ := Finset.mem_filter.mp ha'
    exact hb q (hRP q hR) (hQX q (hRQ q hR))
      (fun c hc hc2 hdiv => Finset.mem_singleton.mp
        ((hg q).2.1 (not_not.mp hgq) c hc hc2 hdiv)) h3
  have hweightB : ∀ q ∈ B, weight q ≤ threeWeight w3 := by
    intro q hq
    rw [weight_eq_three_of_dvd (hthreeB q hq)]
    exact threeWeight_anti hw3 (hminB q hq)
  have hnonnegB : ∀ q ∈ B, 0 ≤ weight q := fun q hq =>
    zero_le_one.trans (weight_one (C.hP q (hBP hq)).1.two_le)
  have hprodB : ∏ q ∈ B, weight q ≤ threeMass X w3 := by
    cases hs : X.any seedResidues with
    | true =>
      have hpow := (SevenReservedTail.prod_le_pow_card B weight (threeWeight w3)
        hnonnegB hweightB).trans (pow_le_pow_right₀ (threeWeight_one hw3) hcardB)
      simpa [threeMass, threeCapacity, hs] using hpow
    | false =>
      have hcase := SevenReservedTail.reserved_three_budget C hstate
        (by change X.any SevenHigh.seedResidues = false; exact hs) hBP hBX hthreeB
      have hsmall : B.card + 1 ≤ ledgerLeft X := by
        rcases hcase with hc | ⟨r, hrB, _, hrmod, _, _⟩
        · exact hc
        · exact (seed_not_three_bottom C (hBP hrB) hrmod (by
            intro c hc hc2 hdiv
            have hg1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hrB).1).2
            exact Finset.mem_singleton.mp
              ((hg r).2.1 (not_not.mp hg1) c hc hc2 hdiv))).elim
      have hcard : B.card ≤ ledgerLeft X - 1 := by clear * - hsmall; omega
      have hbound := (SevenReservedTail.prod_le_pow_card B weight (threeWeight w3)
        hnonnegB hweightB).trans (pow_le_pow_right₀ (threeWeight_one hw3) hcard)
      simpa [threeMass, threeCapacity, hs] using hbound
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    weight
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => 3 ∣ q + 1)
    weight
  apply hpath.trans
  rw [← hsplit1, ← hsplit2, ← mul_assoc]
  have ha0 : 0 ≤ ∏ c ∈ ((opens) X).toFinset, pathWeight (w c) :=
    Finset.prod_nonneg fun c hc => zero_le_one.trans (pathWeight_one (hw c (List.mem_toFinset.mp hc)))
  have hb0 : 0 ≤ threeMass X w3 := threeMass_nonneg X hw3
  exact mul_le_mul (mul_le_mul hprodA hprodB
    (Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1) ha0) hprodC
    (Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1) (mul_nonneg ha0 hb0)

theorem cut_mass {P : Finset ℕ} {m L V : ℕ} {X : List ℕ} (C : (Ctx) P m)
    (state : St P X [3] L) (hL : 5 ≤ L) (hV : L ≤ V) :
    let xs := (possibleRoots) X L V
    let O := (opens) X
    let w := anchorCut xs V
    let w3 := threeCut xs O V
    let w2 := twoCut xs O V
    ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
      (∏ c ∈ O.toFinset, pathWeight (w c)) * threeMass X w3 *
      (3 * ((w2 : ℚ)+1) / (3 * (w2 : ℚ)-5)) := by
  dsimp only
  have hps : ∀ p ∈ (possibleRoots) X L V, 5 ≤ p := by
    intro p hp
    have he := (List.mem_filter.mp hp).2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at he
    exact hL.trans he.1
  have h5 : ∀ f, 5 ≤ firstAt V f ((possibleRoots) X L V) := fun f => first_ge (hL.trans hV) hps
  apply (root_weight_envelope) C state _ _ _ (fun c _ => (by decide : 2 ≤ 5).trans (h5 _))
    ((by decide : 2 ≤ 5).trans (h5 _)) (h5 _)
  · intro q hq hx hsrc c _ hd
    exact (first_bound_of_root) C state hq hx hsrc (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hd))
  · intro q hq hx h3 hd
    have hsrc : fromPrefix X q := fun c hc hc2 hc3 hdiv => (hc3 (h3 c hc hc2 hdiv)).elim
    apply (first_bound_of_root) C state hq hx hsrc
    simp [(closed_filter) C state h3, Nat.mod_eq_zero_of_dvd hd]
  · intro q hq hx hpow
    obtain ⟨k,hk⟩ := hpow
    have hno : ∀ c : ℕ, c.Prime → c ≠ 2 → ¬ c ∣ q+1 := by
      intro c hc hc2 hd
      rw [hk] at hd
      exact hc2 ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow hd))
    have hsrc : fromPrefix X q := fun c hc hc2 _ hd => (hno c hc hc2 hd).elim
    apply (first_bound_of_root) C state hq hx hsrc
    have h3 : (q+1)%3 ≠ 0 := fun hz => hno 3 (by decide) (by decide) (Nat.dvd_of_mod_eq_zero hz)
    simp [(closed_filter) C state (fun c hc hc2 hd => (hno c hc hc2 hd).elim), h3]

theorem sharp_kill {m L V : ℕ} {P : Finset ℕ} {X : List ℕ} (C : (Ctx) P m)
    (state : St P X [3] L) (h : (sharpOk) X L V = true) : False := by
  classical
  let xs := (possibleRoots) X L V
  let O := (opens) X
  let W := O.map (anchorCut xs V)
  let A := classNumerator X xs O V
  let D := classDenominator X xs O V
  let t := twoCut xs O V
  change (decide (5 ≤ L ∧ L ≤ V) && Nat.blt ((2^256+1)*2188*succProd X*A*(3*(t+1)))
    (2*2^256*2187*X.prod*D*(3*t-5))) = true at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.blt_eq] at h
  obtain ⟨⟨hL,hV⟩,hnum⟩ := h
  have hps : ∀ p ∈ xs, 5 ≤ p := by
    intro p hp
    have he := (List.mem_filter.mp hp).2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at he
    exact hL.trans he.1
  have hcut : ∀ f, 5 ≤ firstAt V f xs := fun f => first_ge (hL.trans hV) hps
  have ht : 5 ≤ t := hcut _
  have hW : ∀ w ∈ W, 2 ≤ w := by
    intro w hw
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hw
    exact (by decide : 2 ≤ 5).trans (hcut _)
  have hWden : 0 < precProd W := by
    apply List.prod_pos
    intro d hd
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hd
    have := hW w hw
    omega
  have hthree : 5 ≤ threeCut xs O V := hcut _
  have hthreeDen : 0 < 2 * threeCut xs O V - 1 := by omega
  have hWD : 0 < D := by
    change 0 < precProd W * (2 * threeCut xs O V - 1) ^ threeCapacity X
    exact Nat.mul_pos hWden (pow_pos hthreeDen _)
  have hWprod : (∏ c ∈ O.toFinset, pathWeight (anchorCut xs V c)) *
      threeMass X (threeCut xs O V) = (A : ℚ)/(D : ℚ) := by
    have hO : O.Nodup := state.2.1.filter _
    have hanchor : (∏ c ∈ O.toFinset, pathWeight (anchorCut xs V c)) =
        (succProd W : ℚ) / (precProd W : ℚ) := by
      rw [← path_product W hW, List.prod_toFinset _ hO]
      simp only [W, List.map_map, Function.comp_def]
    rw [hanchor, threeMass]
    unfold threeWeight
    rw [div_pow, div_mul_div_comm]
    dsimp only [A, D, classNumerator, classDenominator]
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add_one,
      Nat.cast_sub (by clear * - hthree; omega : 1 ≤ 2 * threeCut xs O V),
      Nat.cast_zero, zero_add, W]
  have hmass := (cut_mass) C state hL hV
  change ∏ p ∈ P.filter (fun p => p ∉ X), (1+1/(p:ℚ)) ≤
    (∏ c ∈ O.toFinset, pathWeight (anchorCut xs V c)) * threeMass X (threeCut xs O V) *
    (3 * ((t : ℚ)+1) / (3 * (t : ℚ)-5)) at hmass
  rw [hWprod] at hmass
  have hXP : ∀ x ∈ X, 0 < x := fun x hx => (C.hP x (state.1 x hx)).1.pos
  have hden : 0 < X.prod := List.prod_pos hXP
  have hfil : P.filter (fun p => p ∈ X) = X.toFinset := by
    ext p
    rw [Finset.mem_filter,List.mem_toFinset]
    exact ⟨fun hh => hh.2, fun hh => ⟨state.1 p hh,hh⟩⟩
  have hprod := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ X) (fun p => 1+1/(p:ℚ))
  rw [hfil, List.prod_toFinset _ state.2.1, weight_list X hXP] at hprod
  have hbal := (balance_q) C
  rw [← hprod] at hbal
  have hm : 1+1/(2:ℚ)^m ≤ 1+1/2^256 := add_le_add_right
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)) _
  have hfin : (1+1/(2:ℚ)^256)*(2188/2187)*(succProd X/X.prod)*
    ((A : ℚ)/D)*(3 * ((t : ℚ)+1) / (3 * (t : ℚ)-5)) < 2 := by
    have hD : (0:ℚ) < X.prod := by exact_mod_cast hden
    have hE : (0:ℚ) < D := by exact_mod_cast hWD
    have hT : (0:ℚ) < 3*(t:ℚ)-5 := by
      have h5 : (5:ℚ) ≤ t := by exact_mod_cast ht
      linarith
    have hh := (Nat.cast_lt (α := ℚ)).mpr hnum
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,
      Nat.cast_sub (by clear * - ht; omega : 5 ≤ 3*t)] at hh
    field_simp at ⊢
    have pow257 : (2:ℚ)^257 = 231584178474632390847141970017375815706539969331281128078915168015826259279872 := by rw [show (257:ℕ) = 256+1 by decide, pow_succ]; norm_num
    norm_num at hh ⊢
    rw [pow257]
    norm_num
    nlinarith only [hh]
  have hright : (1+1/(2:ℚ)^m)*(2188/2187)*
      ((succProd X:ℚ)/X.prod * ∏ p ∈ P.filter (fun p => p ∉ X), (1+1/(p:ℚ))) ≤
      (1+1/(2:ℚ)^256)*(2188/2187)*((succProd X:ℚ)/X.prod)*((A:ℚ)/D)*(3 * ((t : ℚ)+1) / (3 * (t : ℚ)-5)) := by
    calc
      _ ≤ (1+1/(2:ℚ)^256)*(2188/2187)*((succProd X:ℚ)/X.prod *
          (((A:ℚ)/D)*(3 * ((t : ℚ)+1) / (3 * (t : ℚ)-5)))) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right hm (by norm_num))
          (mul_le_mul_of_nonneg_left hmass (by positivity)) _ (by positivity)
        apply mul_nonneg (by positivity)
        exact Finset.prod_nonneg fun p _ => by positivity
      _ = _ := by ring
  linarith

theorem sharpSound {m : ℕ} {P : Finset ℕ} (C : (Ctx) P m)
    (holes : List (List ℕ × ℕ)) (hh : ∀ X N, (X,N) ∈ holes → St P X [3] N → False) :
    ∀ f X N cert, (sharpCheck) holes f X N cert = true → St P X [3] N → False := by
  classical
  intro f
  induction f with
  | zero => intro X N cert hv; simp [sharpCheck] at hv
  | succ f ih =>
    intro X N cert hv hs
    cases cert with
    | cut =>
      obtain ⟨⟨A,B⟩, hb, eq⟩ := List.any_eq_true.mp hv
      simp only [Bool.and_eq_true, beq_iff_eq] at eq
      obtain ⟨rfl,rfl⟩ := eq
      exact hh _ _ hb hs
    | node U V branches =>
      unfold sharpCheck at hv
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hv
      obtain ⟨hlow, he | ⟨hcover,hchild⟩⟩ := hv
      · subst U
        exact (sharp_kill) C hs hlow
      by_cases existsMissing : ∃ p, p ∈ P ∧ p ∉ X ∧ p < U
      · let p := Nat.find existsMissing
        obtain ⟨hpP, hpX, hpU⟩ := Nat.find_spec existsMissing
        have hpN : N ≤ p := by
          by_contra! h
          exact hpX (hs.2.2.2 p hpP h)
        have prior : ∀ q ∈ P, q < p → q ∈ X := by
          intro q hq hlt
          by_contra hqx
          exact Nat.find_min existsMissing hlt ⟨hq, hqx, by omega⟩
        have stp : St P X [3] p := ⟨hs.1, hs.2.1, hs.2.2.1, prior⟩
        have hlist := (leastCandidate) C stp hpP hpX hpN hpU
        have hcovered := List.all_eq_true.mp hcover _ hlist
        rw [(skip_false) C hs hpP hpX (fun q hq => (List.mem_filter.mp hq).1), Bool.false_or] at hcovered
        obtain ⟨⟨q,t⟩, hb, hq⟩ := List.any_eq_true.mp hcovered
        simp only [beq_iff_eq] at hq
        subst q
        have hnext := incl stp hpP hpX
        refine ih _ _ _ (List.all_eq_true.mp hchild _ hb) ⟨hnext.1, hnext.2.1, hnext.2.2.1, ?_⟩
        intro q hq hlt
        by_cases he : q = p
        · simp [he]
        · exact List.mem_cons_of_mem _ (prior q hq (by omega))
      · apply sharp_kill (X := X) (L := U) C _ hlow
        refine ⟨hs.1, hs.2.1, hs.2.2.1, ?_⟩
        intro q hq hlt
        by_contra hqx
        exact existsMissing ⟨q,hq,hqx,hlt⟩

end SevenHighStrong
end

section
/- Kernel checks for complete sibling branches of the initial High state. -/

namespace SevenHigh.RealSiblings.P13C36
open SevenHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree0 : SharpCert := .node 2478404 39654464 []

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : SevenHighStrong.sharpCheck [] 64 [2478403, 2178271, 499423, 68071, 16381, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 2478404 tree0 = true := by decide +kernel

end SevenHigh.RealSiblings.P13C36
end

section
/- Kernel checks for complete sibling branches of the initial High state. -/

namespace SevenHigh.RealSiblings.P13C37
open SevenHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree0 : SharpCert := .node 2478404 39654464 []

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : SevenHighStrong.sharpCheck [] 64 [2478403, 499423, 68071, 16381, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 2478404 tree0 = true := by decide +kernel

end SevenHigh.RealSiblings.P13C37
end

section
/- Kernel checks for complete sibling branches of the initial High state. -/

namespace SevenHigh.RealSiblings.P13C18
open SevenHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree0 : SharpCert := .node 192937952 3087007232 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree1 : SharpCert := .node 63926144 1022818304 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree2 : SharpCert := .node 63956992 1023311872 [(63926143, tree1)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree3 : SharpCert := .node 33616768 537868288 [(16777183, tree0), (33548287, tree2)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree4 : SharpCert := .node 33548288 536772608 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree5 : SharpCert := .node 33554400 536870400 [(33548287, tree4)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree6 : SharpCert := .node 16829764 269276224 [(8713087, tree3), (16777183, tree5)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree7 : SharpCert := .node 8371424 133942784 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree8 : SharpCert := .node 16777184 268434944 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree9 : SharpCert := .node 16806784 268908544 [(16777183, tree8)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree10 : SharpCert := .node 8737092 139793472 [(8713087, tree9)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree11 : SharpCert := .node 8713088 139409408 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree12 : SharpCert := .node 8715724 139451584 [(8713087, tree11)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree13 : SharpCert := .node 3080192 49283072 [(1756483, tree6), (2178271, tree7), (2478403, tree10), (3079627, tree12)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree14 : SharpCert := .node 1802240 28835840 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree15 : SharpCert := .node 1756484 28103744 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree16 : SharpCert := .node 2479328 39669248 [(2478403, .cut)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree17 : SharpCert := .node 2481888 39710208 [(524287, tree13), (770047, tree14), (1756483, tree15), (2178271, tree16), (2478403, .cut)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : SevenHighStrong.sharpCheck [([2478403, 2178271, 499423, 68071, 16381, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 2478404), ([2478403, 499423, 68071, 16381, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 2478404)] 64 [499423, 68071, 16381, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 499424 tree17 = true := by decide +kernel

end SevenHigh.RealSiblings.P13C18
end

section
/- Kernel checks for complete sibling branches of the initial High state. -/

namespace SevenHigh.RealSiblings.P13C38
open SevenHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree0 : SharpCert := .node 306151424 4898422784 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree1 : SharpCert := .node 306178048 4898848768 [(306151423, tree0)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree2 : SharpCert := .node 33635552 538168832 [(33548287, tree1)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree3 : SharpCert := .node 3784702 60555232 [(2178271, tree2)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree4 : SharpCert := .node 1908736 30539776 [(1048573, tree3)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree5 : SharpCert := .node 2178272 34852352 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree6 : SharpCert := .node 2178372 34853952 [(2178271, tree5)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree7 : SharpCert := .node 2478404 39654464 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree8 : SharpCert := .node 3079628 49274048 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree9 : SharpCert := .node 3083488 49335808 [(2478403, tree7), (3079627, tree8)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree10 : SharpCert := .node 2482174 39714784 [(1756483, tree6), (2178271, tree9), (2478403, tree7)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree11 : SharpCert := .node 1756484 28103744 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree12 : SharpCert := .node 2479328 39669248 [(2478403, tree7)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree13 : SharpCert := .node 2482176 39714816 [(770047, tree4), (1048573, tree10), (1756483, tree11), (2178271, tree12), (2478403, tree7)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : SevenHighStrong.sharpCheck [] 64 [524287, 68071, 16381, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 524288 tree13 = true := by decide +kernel

end SevenHigh.RealSiblings.P13C38
end

section
/- Kernel checks for complete sibling branches of the initial High state. -/

namespace SevenHigh.RealSiblings.P13C55
open SevenHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree0 : SharpCert := .node 770048 12320768 []

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : SevenHighStrong.sharpCheck [] 64 [770047, 68071, 16381, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 770048 tree0 = true := by decide +kernel

end SevenHigh.RealSiblings.P13C55
end

section
/- Kernel checks for complete sibling branches of the initial High state. -/

namespace SevenHigh.RealSiblings.P13C56
open SevenHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree0 : SharpCert := .node 1756484 28103744 []

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : SevenHighStrong.sharpCheck [] 64 [1756483, 68071, 16381, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 1756484 tree0 = true := by decide +kernel

end SevenHigh.RealSiblings.P13C56
end

section
/- Kernel checks for complete sibling branches of the initial High state. -/

namespace SevenHigh.RealSiblings.P13C75
open SevenHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree0 : SharpCert := .node 1251962 20031392 []

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : SevenHighStrong.sharpCheck [] 64 [1251961, 1048573, 524287, 499423, 131071, 16381, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 1251962 tree0 = true := by decide +kernel

end SevenHigh.RealSiblings.P13C75
end

section
/- Kernel checks for complete sibling branches of the initial High state. -/

namespace SevenHigh.RealSiblings.P13C76
open SevenHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree0 : SharpCert := .node 1599692 25595072 []

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : SevenHighStrong.sharpCheck [] 64 [1599691, 1048573, 524287, 499423, 131071, 16381, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 1599692 tree0 = true := by decide +kernel

end SevenHigh.RealSiblings.P13C76
end

section
/- Kernel checks for complete sibling branches of the initial High state. -/

namespace SevenHigh.RealSiblings.P13C77
open SevenHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree0 : SharpCert := .node 1251962 20031392 []

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : SevenHighStrong.sharpCheck [] 64 [1251961, 524287, 499423, 131071, 16381, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 1251962 tree0 = true := by decide +kernel

end SevenHigh.RealSiblings.P13C77
end

section
/- Kernel checks for complete sibling branches of the initial High state. -/

namespace SevenHigh.RealSiblings.P13C78
open SevenHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree0 : SharpCert := .node 770048 12320768 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree1 : SharpCert := .node 1066750 17068000 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree2 : SharpCert := .node 1048576 16777216 [(770047, tree0), (1048573, tree1)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : SevenHighStrong.sharpCheck [] 64 [524287, 131071, 16381, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 524288 tree2 = true := by decide +kernel

end SevenHigh.RealSiblings.P13C78
end

section
/- Kernel checks for complete sibling branches of the initial High state. -/

namespace SevenHigh.RealSiblings.P13C57
open SevenHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree0 : SharpCert := .node 1048574 16777184 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree1 : SharpCert := .node 1048576 16777216 [(1048573, tree0)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree2 : SharpCert := .node 1756484 28103744 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree3 : SharpCert := .node 1757182 28114912 [(1756483, tree2)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree4 : SharpCert := .node 1761280 28180480 [(770047, tree1), (1048573, tree3), (1756483, tree2)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree5 : SharpCert := .node 770048 12320768 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree6 : SharpCert := .node 771808 12348928 [(524287, tree4), (770047, tree5)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree7 : SharpCert := .node 1048576 16777216 [(770047, tree5), (1048573, tree0)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree8 : SharpCert := .node 525216 8403456 [(499423, tree6), (524287, tree7)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree9 : SharpCert := .node 1601534 25624544 [(1251961, .cut), (1599691, .cut)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree10 : SharpCert := .node 1253376 20054016 [(770047, tree1), (1048573, tree9), (1251961, .cut)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree11 : SharpCert := .node 524384 8390144 [(524287, tree10)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree12 : SharpCert := .node 524288 8388608 [(272287, tree8), (499423, tree11), (524287, .cut)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : SevenHighStrong.sharpCheck [([1251961, 1048573, 524287, 499423, 131071, 16381, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 1251962), ([1599691, 1048573, 524287, 499423, 131071, 16381, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 1599692), ([1251961, 524287, 499423, 131071, 16381, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 1251962), ([524287, 131071, 16381, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 524288)] 64 [131071, 16381, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 131072 tree12 = true := by decide +kernel

end SevenHigh.RealSiblings.P13C57
end

section
/- Kernel checks for complete sibling branches of the initial High state. -/

namespace SevenHigh.RealSiblings.P13C81
open SevenHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree0 : SharpCert := .node 272288 4356608 []

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : SevenHighStrong.sharpCheck [] 64 [272287, 16381, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 272288 tree0 = true := by decide +kernel

end SevenHigh.RealSiblings.P13C81
end

section
/- Kernel checks for complete sibling branches of the initial High state. -/

namespace SevenHigh.RealSiblings.P13C82
open SevenHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree0 : SharpCert := .node 41760 668160 []

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : SevenHighStrong.sharpCheck [] 64 [34303, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 34304 tree0 = true := by decide +kernel

end SevenHigh.RealSiblings.P13C82
end

section
/- Kernel checks for complete sibling branches of the initial High state. -/

namespace SevenHigh.RealSiblings.P13C83
open SevenHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree0 : SharpCert := .node 50384 806144 []

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : SevenHighStrong.sharpCheck [] 64 [50383, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 50384 tree0 = true := by decide +kernel

end SevenHigh.RealSiblings.P13C83
end

section
/- Kernel checks for complete sibling branches of the initial High state. -/

namespace SevenHigh.RealSiblings.P13C84
open SevenHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree0 : SharpCert := .node 68072 1089152 []

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : SevenHighStrong.sharpCheck [] 64 [68071, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 68072 tree0 = true := by decide +kernel

end SevenHigh.RealSiblings.P13C84
end

section
/- Kernel checks for complete sibling branches of the initial High state. -/

namespace SevenHigh.RealSiblings.P13C85
open SevenHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree0 : SharpCert := .node 37968 607488 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree1 : SharpCert := .node 50384 806144 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree2 : SharpCert := .node 68072 1089152 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree3 : SharpCert := .node 68094 1089504 [(34303, tree0), (50383, tree1), (68071, tree2)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : SevenHighStrong.sharpCheck [] 64 [16381, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 16382 tree3 = true := by decide +kernel

end SevenHigh.RealSiblings.P13C85
end

section
/- Kernel checks for complete sibling branches of the initial High state. -/

namespace SevenHigh.RealSiblings.P13C89
open SevenHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree0 : SharpCert := .node 34304 548864 []

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : SevenHighStrong.sharpCheck [] 64 [34303, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 34304 tree0 = true := by decide +kernel

end SevenHigh.RealSiblings.P13C89
end

section
/- Kernel checks for complete sibling branches of the initial High state. -/

namespace SevenHigh.RealSiblings.P13C90
open SevenHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree0 : SharpCert := .node 50384 806144 []

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : SevenHighStrong.sharpCheck [] 64 [50383, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 50384 tree0 = true := by decide +kernel

end SevenHigh.RealSiblings.P13C90
end

section
/- Kernel checks for complete sibling branches of the initial High state. -/

namespace SevenHigh.RealSiblings.P13C127
open SevenHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree0 : SharpCert := .node 7699916 123198656 []

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : SevenHighStrong.sharpCheck [] 64 [3079627, 1674271, 524287, 499423, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 3079628 tree0 = true := by decide +kernel

end SevenHigh.RealSiblings.P13C127
end

section
/- Kernel checks for complete sibling branches of the initial High state. -/

namespace SevenHigh.RealSiblings.P13C128
open SevenHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree0 : SharpCert := .node 116910080 1870561280 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree1 : SharpCert := .node 63926144 1022818304 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree2 : SharpCert := .node 64012800 1024204800 [(33548287, tree0), (63926143, tree1)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree3 : SharpCert := .node 57141248 914259968 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree4 : SharpCert := .node 33554400 536870400 [(26788351, tree2), (33548287, tree3)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree5 : SharpCert := .node 33548288 536772608 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree6 : SharpCert := .node 33571328 537141248 [(33548287, tree5)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree7 : SharpCert := .node 26836920 429390720 [(16777183, tree4), (26788351, tree6)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree8 : SharpCert := .node 5131588 82105408 [(2195383, tree7)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : SevenHighStrong.sharpCheck [] 64 [1756483, 524287, 499423, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 1756484 tree8 = true := by decide +kernel

end SevenHigh.RealSiblings.P13C128
end

section
/- Kernel checks for complete sibling branches of the initial High state. -/

namespace SevenHigh.RealSiblings.P13C137
open SevenHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree0 : SharpCert := .node 8401024 134416384 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree1 : SharpCert := .node 6700492 107207872 [(6697087, tree0)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree2 : SharpCert := .node 3080120 49281920 [(3079627, tree1)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : SevenHighStrong.sharpCheck [] 64 [2195383, 524287, 499423, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 2195384 tree2 = true := by decide +kernel

end SevenHigh.RealSiblings.P13C137
end

section
/- Kernel checks for complete sibling branches of the initial High state. -/

namespace SevenHigh.RealSiblings.P13C140
open SevenHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree0 : SharpCert := .node 3079628 49274048 []

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : SevenHighStrong.sharpCheck [] 64 [3079627, 524287, 499423, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 3079628 tree0 = true := by decide +kernel

end SevenHigh.RealSiblings.P13C140
end

section
/- Kernel checks for complete sibling branches of the initial High state. -/

namespace SevenHigh.RealSiblings.P13C109
open SevenHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree0 : SharpCert := .node 1228898304 19662372864 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree1 : SharpCert := .node 306581472 4905303552 [(306151423, tree0)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree2 : SharpCert := .node 277835648 4445370368 [(214306783, tree1)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree3 : SharpCert := .node 73918464 1182695424 [(63926143, tree2)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree4 : SharpCert := .node 117665664 1882650624 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree5 : SharpCert := .node 64106624 1025705984 [(33548287, tree3), (63926143, tree4)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree6 : SharpCert := .node 18087934 289406944 [(6697087, tree5)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree7 : SharpCert := .node 3154110404 50465766464 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree8 : SharpCert := .node 3154116608 50465865728 [(3154110403, tree7)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree9 : SharpCert := .node 3167711104 50683377664 [(2147483647, tree8), (3154110403, tree7)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree10 : SharpCert := .node 85977088 1375633408 [(63926143, tree9)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree11 : SharpCert := .node 150957952 2415327232 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree12 : SharpCert := .node 63963104 1023409664 [(33548287, tree10), (63926143, tree11)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree13 : SharpCert := .node 33548288 536772608 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree14 : SharpCert := .node 33652664 538442624 [(16777183, tree12), (33548287, tree13)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree15 : SharpCert := .node 3083296 49332736 [(2195383, tree14), (3079627, .cut)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree16 : SharpCert := .node 3080192 49283072 [(1048573, tree6), (1674271, tree15), (1756483, .cut), (2195383, .cut), (3079627, .cut)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : SevenHighStrong.sharpCheck [([3079627, 1674271, 524287, 499423, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 3079628), ([1756483, 524287, 499423, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 1756484), ([2195383, 524287, 499423, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 2195384), ([3079627, 524287, 499423, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 3079628)] 64 [524287, 499423, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 524288 tree16 = true := by decide +kernel

end SevenHigh.RealSiblings.P13C109
end

section
/- Kernel checks for complete sibling branches of the initial High state. -/

namespace SevenHigh.RealSiblings.P13C141
open SevenHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree0 : SharpCert := .node 2195384 35126144 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree1 : SharpCert := .node 2196512 35144192 [(2195383, tree0)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree2 : SharpCert := .node 1675264 26804224 [(1674271, tree1)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : SevenHighStrong.sharpCheck [] 64 [770047, 499423, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 770048 tree2 = true := by decide +kernel

end SevenHigh.RealSiblings.P13C141
end

section
/- Kernel checks for complete sibling branches of the initial High state. -/

namespace SevenHigh.RealSiblings.P13C144
open SevenHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree0 : SharpCert := .node 1756484 28103744 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree1 : SharpCert := .node 2087968 33407488 [(1756483, tree0)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : SevenHighStrong.sharpCheck [] 64 [1674271, 499423, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 1674272 tree1 = true := by decide +kernel

end SevenHigh.RealSiblings.P13C144
end

section
/- Kernel checks for complete sibling branches of the initial High state. -/

namespace SevenHigh.RealSiblings.P13C146
open SevenHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree0 : SharpCert := .node 1756484 28103744 []

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : SevenHighStrong.sharpCheck [] 64 [1756483, 499423, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 1756484 tree0 = true := by decide +kernel

end SevenHigh.RealSiblings.P13C146
end

section
/- Kernel checks for complete sibling branches of the initial High state. -/

namespace SevenHigh.RealSiblings.P13C165
open SevenHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree0 : SharpCert := .node 1756484 28103744 []

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : SevenHighStrong.sharpCheck [] 64 [1756483, 1674271, 524287, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 1756484 tree0 = true := by decide +kernel

end SevenHigh.RealSiblings.P13C165
end

section
/- Kernel checks for complete sibling branches of the initial High state. -/

namespace SevenHigh.RealSiblings.P13C166
open SevenHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree0 : SharpCert := .node 2195384 35126144 []

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : SevenHighStrong.sharpCheck [] 64 [2195383, 1674271, 524287, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 2195384 tree0 = true := by decide +kernel

end SevenHigh.RealSiblings.P13C166
end

section
/- Kernel checks for complete sibling branches of the initial High state. -/

namespace SevenHigh.RealSiblings.P13C167
open SevenHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree0 : SharpCert := .node 1756484 28103744 []

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : SevenHighStrong.sharpCheck [] 64 [1756483, 524287, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 1756484 tree0 = true := by decide +kernel

end SevenHigh.RealSiblings.P13C167
end

section
/- Kernel checks for complete sibling branches of the initial High state. -/

namespace SevenHigh.RealSiblings.P13C147
open SevenHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree0 : SharpCert := .node 3632160 58114560 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree1 : SharpCert := .node 6697088 107153408 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree2 : SharpCert := .node 6717368 107477888 [(6697087, tree1)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree3 : SharpCert := .node 2195454 35127264 [(1674271, tree0), (2195383, tree2)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree4 : SharpCert := .node 2195384 35126144 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree5 : SharpCert := .node 2196512 35144192 [(2195383, tree4)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree6 : SharpCert := .node 1675264 26804224 [(1048573, tree3), (1674271, tree5)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree7 : SharpCert := .node 2196804 35148864 [(2195383, tree4)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree8 : SharpCert := .node 3079628 49274048 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree9 : SharpCert := .node 3080120 49281920 [(3079627, tree8)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree10 : SharpCert := .node 2538528 40616448 [(1756483, tree7), (2195383, tree9)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree11 : SharpCert := .node 1756484 28103744 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree12 : SharpCert := .node 2195454 35127264 [(1674271, tree10), (1756483, tree11), (2195383, tree9)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree13 : SharpCert := .node 2196512 35144192 [(1756483, .cut), (2195383, .cut)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree14 : SharpCert := .node 1761280 28180480 [(770047, tree6), (1048573, tree12), (1674271, tree13), (1756483, .cut)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : SevenHighStrong.sharpCheck [([1756483, 1674271, 524287, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 1756484), ([2195383, 1674271, 524287, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 2195384), ([1756483, 524287, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 1756484)] 64 [524287, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 524288 tree14 = true := by decide +kernel

end SevenHigh.RealSiblings.P13C147
end

section
/- Kernel checks for complete sibling branches of the initial High state. -/

namespace SevenHigh.RealSiblings.P13C168
open SevenHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree0 : SharpCert := .node 770048 12320768 []

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : SevenHighStrong.sharpCheck [] 64 [770047, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 770048 tree0 = true := by decide +kernel

end SevenHigh.RealSiblings.P13C168
end

section
/- Kernel checks for complete sibling branches of the initial High state. -/

namespace SevenHigh.RealSiblings.P13C169
open SevenHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree0 : SharpCert := .node 1674272 26788352 []

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : SevenHighStrong.sharpCheck [] 64 [1674271, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 1674272 tree0 = true := by decide +kernel

end SevenHigh.RealSiblings.P13C169
end

section
/- Kernel checks for complete sibling branches of the initial High state. -/

namespace SevenHigh.RealSiblings.P13C170
open SevenHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree0 : SharpCert := .node 1048574 16777184 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree1 : SharpCert := .node 1048576 16777216 [(1048573, tree0)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree2 : SharpCert := .node 1756484 28103744 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree3 : SharpCert := .node 1756704 28107264 [(1756483, tree2)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree4 : SharpCert := .node 1675262 26804192 [(1674271, tree3)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree5 : SharpCert := .node 1048576 16777216 [(770047, tree1), (1048573, tree4)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree6 : SharpCert := .node 524384 8390144 [(524287, tree5)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : SevenHighStrong.sharpCheck [] 64 [499423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 499424 tree6 = true := by decide +kernel

end SevenHigh.RealSiblings.P13C170
end

section
/- Kernel checks for complete sibling branches of the initial High state. -/

namespace SevenHigh.RealSiblings.P13C177
open SevenHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree0 : SharpCert := .node 770048 12320768 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree1 : SharpCert := .node 770048 12320768 [(770047, tree0)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : SevenHighStrong.sharpCheck [] 64 [524287, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 524288 tree1 = true := by decide +kernel

end SevenHigh.RealSiblings.P13C177
end

section
/- Kernel checks for complete sibling branches of the initial High state. -/

namespace SevenHigh.RealSiblings.P13C179
open SevenHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree0 : SharpCert := .node 274424 4390784 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree1 : SharpCert := .node 274432 4390912 [(274423, tree0)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : SevenHighStrong.sharpCheck [] 64 [131071, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 131072 tree1 = true := by decide +kernel

end SevenHigh.RealSiblings.P13C179
end

section
/- Kernel checks for complete sibling branches of the initial High state. -/

namespace SevenHigh.RealSiblings.P13C181
open SevenHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree0 : SharpCert := .node 1048574 16777184 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree1 : SharpCert := .node 1048576 16777216 [(1048573, tree0)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree2 : SharpCert := .node 524384 8390144 [(524287, tree1)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree3 : SharpCert := .node 499832 7997312 [(499423, tree2)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree4 : SharpCert := .node 499424 7990784 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree5 : SharpCert := .node 499712 7995392 [(403063, tree3), (499423, tree4)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree6 : SharpCert := .node 131170 2098720 [(131071, tree5)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree7 : SharpCert := .node 52328 837248 [(52321, tree6)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : SevenHighStrong.sharpCheck [] 64 [50383, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 50384 tree7 = true := by decide +kernel

end SevenHigh.RealSiblings.P13C181
end

section
/- Kernel checks for complete sibling branches of the initial High state. -/

namespace SevenHigh.RealSiblings.P13C189
open SevenHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree0 : SharpCert := .node 52322 837152 []

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : SevenHighStrong.sharpCheck [] 64 [52321, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 52322 tree0 = true := by decide +kernel

end SevenHigh.RealSiblings.P13C189
end

section
/- Kernel checks for complete sibling branches of the initial High state. -/

namespace SevenHigh.RealSiblings.P13C190
open SevenHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree0 : SharpCert := .node 34304 548864 []

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : SevenHighStrong.sharpCheck [] 64 [34303, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 34304 tree0 = true := by decide +kernel

end SevenHigh.RealSiblings.P13C190
end

section
/- Kernel checks for complete sibling branches of the initial High state. -/

namespace SevenHigh.RealSiblings.P13C191
open SevenHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree0 : SharpCert := .node 50384 806144 []

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : SevenHighStrong.sharpCheck [] 64 [50383, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 50384 tree0 = true := by decide +kernel

end SevenHigh.RealSiblings.P13C191
end

section
/- Kernel checks for complete sibling branches of the initial High state. -/

namespace SevenHigh.RealSiblings.P13C192
open SevenHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree0 : SharpCert := .node 55208 883328 []

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : SevenHighStrong.sharpCheck [] 64 [55207, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 55208 tree0 = true := by decide +kernel

end SevenHigh.RealSiblings.P13C192
end

section
/- Kernel checks for complete sibling branches of the initial High state. -/

namespace SevenHigh.RealSiblings.P13C193
open SevenHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree0 : SharpCert := .node 68072 1089152 []

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : SevenHighStrong.sharpCheck [] 64 [68071, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 68072 tree0 = true := by decide +kernel

end SevenHigh.RealSiblings.P13C193
end

section
/- Kernel checks for complete sibling branches of the initial High state. -/

namespace SevenHigh.RealSiblings.P13C194
open SevenHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree0 : SharpCert := .node 34304 548864 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree1 : SharpCert := .node 50384 806144 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree2 : SharpCert := .node 50482 807712 [(34303, tree0), (50383, tree1)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : SevenHighStrong.sharpCheck [] 64 [26161, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 26162 tree2 = true := by decide +kernel

end SevenHigh.RealSiblings.P13C194
end

section
/- Kernel checks for complete sibling branches of the initial High state. -/

namespace SevenHigh.RealSiblings.P13C197
open SevenHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree0 : SharpCert := .node 34304 548864 []

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : SevenHighStrong.sharpCheck [] 64 [34303, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 34304 tree0 = true := by decide +kernel

end SevenHigh.RealSiblings.P13C197
end

section
/- Kernel checks for complete sibling branches of the initial High state. -/

namespace SevenHigh.RealSiblings.P13C198
open SevenHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree0 : SharpCert := .node 50384 806144 []

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : SevenHighStrong.sharpCheck [] 64 [50383, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 50384 tree0 = true := by decide +kernel

end SevenHigh.RealSiblings.P13C198
end

section
/- Kernel checks for complete sibling branches of the initial High state. -/

namespace SevenHigh.RealSiblings.P13C91
open SevenHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree0 : SharpCert := .node 6012364 96197824 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree1 : SharpCert := .node 6152160 98434560 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree2 : SharpCert := .node 4197408 67158528 [(3079627, tree0), (4194271, tree1)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree3 : SharpCert := .node 33548288 536772608 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree4 : SharpCert := .node 33554168 536866688 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree5 : SharpCert := .node 33566848 537069568 [(33548287, tree3), (33554167, tree4)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree6 : SharpCert := .node 6701024 107216384 [(6697087, tree5)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree7 : SharpCert := .node 4296004 68736064 [(4194271, tree6)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree8 : SharpCert := .node 4194272 67108352 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree9 : SharpCert := .node 4201932 67230912 [(4194271, tree8)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree10 : SharpCert := .node 3080192 49283072 [(1674271, tree2), (1756483, tree7), (3079627, tree9)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree11 : SharpCert := .node 1760992 28175872 [(524287, .cut), (770047, .cut), (1674271, .cut), (1756483, .cut)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree12 : SharpCert := .node 1675256 26804096 [(499423, tree11), (524287, .cut), (770047, .cut), (1674271, .cut)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree13 : SharpCert := .node 525410 8406560 [(131071, tree10), (274423, tree12), (499423, .cut), (524287, .cut)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree14 : SharpCert := .node 131072 2097152 [(52321, tree13), (131071, .cut)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree15 : SharpCert := .node 52402 838432 [(34303, tree14), (50383, .cut), (52321, .cut)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree16 : SharpCert := .node 68094 1089504 [(26161, tree15), (34303, .cut), (50383, .cut), (55207, .cut), (68071, .cut)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree17 : SharpCert := .node 50424 806784 [(16381, tree16), (26161, .cut), (34303, .cut), (50383, .cut)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : SevenHighStrong.sharpCheck [([524287, 499423, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 524288), ([770047, 499423, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 770048), ([1674271, 499423, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 1674272), ([1756483, 499423, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 1756484), ([524287, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 524288), ([770047, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 770048), ([1674271, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 1674272), ([499423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 499424), ([524287, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 524288), ([131071, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 131072), ([50383, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 50384), ([52321, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 52322), ([34303, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 34304), ([50383, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 50384), ([55207, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 55208), ([68071, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 68072), ([26161, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 26162), ([34303, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 34304), ([50383, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 50384)] 64 [15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 15608 tree17 = true := by decide +kernel

end SevenHigh.RealSiblings.P13C91
end

section
/- Kernel checks for complete sibling branches of the initial High state. -/

namespace SevenHigh.RealSiblings.P13C199
open SevenHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree0 : SharpCert := .node 34304 548864 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree1 : SharpCert := .node 50384 806144 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree2 : SharpCert := .node 50482 807712 [(34303, tree0), (50383, tree1)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree3 : SharpCert := .node 50430 806880 [(26161, tree2), (34303, tree0), (50383, tree1)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : SevenHighStrong.sharpCheck [] 64 [16381, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 16382 tree3 = true := by decide +kernel

end SevenHigh.RealSiblings.P13C199
end

section
/- Kernel checks for complete sibling branches of the initial High state. -/

namespace SevenHigh.RealSiblings.P13C205
open SevenHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree0 : SharpCert := .node 26162 418592 []

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : SevenHighStrong.sharpCheck [] 64 [26161, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 26162 tree0 = true := by decide +kernel

end SevenHigh.RealSiblings.P13C205
end

section
/- Kernel checks for complete sibling branches of the initial High state. -/

namespace SevenHigh.RealSiblings.P13C206
open SevenHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree0 : SharpCert := .node 131072 2097152 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree1 : SharpCert := .node 131582 2105312 [(131071, tree0)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree2 : SharpCert := .node 16384 262144 [(16381, tree1)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree3 : SharpCert := .node 16382 262112 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree4 : SharpCert := .node 16384 262144 [(15607, tree2), (16381, tree3)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree5 : SharpCert := .node 52322 837152 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree6 : SharpCert := .node 52402 838432 [(52321, tree5)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree7 : SharpCert := .node 26174 418784 [(26161, tree6)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree8 : SharpCert := .node 26162 418592 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree9 : SharpCert := .node 26168 418688 [(16381, tree7), (26161, tree8)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree10 : SharpCert := .node 26174 418784 [(26161, tree8)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree11 : SharpCert := .node 16406 262496 [(13183, tree4), (15607, tree9), (16381, tree10)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : SevenHighStrong.sharpCheck [] 64 [9781, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 9782 tree11 = true := by decide +kernel

end SevenHigh.RealSiblings.P13C206
end

section
/- Kernel checks for complete sibling branches of the initial High state. -/

namespace SevenHigh.RealSiblings.P13C237
open SevenHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree0 : SharpCert := .node 34304 548864 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree1 : SharpCert := .node 34350 549600 [(34303, tree0)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : SevenHighStrong.sharpCheck [] 64 [18541, 15607, 13183, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 18542 tree1 = true := by decide +kernel

end SevenHigh.RealSiblings.P13C237
end

section
/- Kernel checks for complete sibling branches of the initial High state. -/

namespace SevenHigh.RealSiblings.P13C239
open SevenHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree0 : SharpCert := .node 34304 548864 []

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : SevenHighStrong.sharpCheck [] 64 [34303, 15607, 13183, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 34304 tree0 = true := by decide +kernel

end SevenHigh.RealSiblings.P13C239
end

section
/- Kernel checks for complete sibling branches of the initial High state. -/

namespace SevenHigh.RealSiblings.P13C240
open SevenHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree0 : SharpCert := .node 34304 548864 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree1 : SharpCert := .node 34350 549600 [(34303, tree0)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree2 : SharpCert := .node 32318 517088 [(18541, tree1)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : SevenHighStrong.sharpCheck [] 64 [16381, 13183, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 16382 tree2 = true := by decide +kernel

end SevenHigh.RealSiblings.P13C240
end

section
/- Kernel checks for complete sibling branches of the initial High state. -/

namespace SevenHigh.RealSiblings.P13C243
open SevenHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree0 : SharpCert := .node 18542 296672 []

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : SevenHighStrong.sharpCheck [] 64 [18541, 13183, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 18542 tree0 = true := by decide +kernel

end SevenHigh.RealSiblings.P13C243
end

section
/- Kernel checks for complete sibling branches of the initial High state. -/

namespace SevenHigh.RealSiblings.P13C219
open SevenHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree0 : SharpCert := .node 274424 4390784 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree1 : SharpCert := .node 274432 4390912 [(274423, tree0)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree2 : SharpCert := .node 131072 2097152 [(131071, tree1)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree3 : SharpCert := .node 68072 1089152 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree4 : SharpCert := .node 68094 1089504 [(34303, tree2), (68071, tree3)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree5 : SharpCert := .node 34304 548864 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree6 : SharpCert := .node 34424 550784 [(16381, tree4), (34303, tree5)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree7 : SharpCert := .node 34430 550880 [(34303, tree5)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree8 : SharpCert := .node 16396 262336 [(15607, tree6), (16381, tree7)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree9 : SharpCert := .node 42944 687104 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree10 : SharpCert := .node 50384 806144 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree11 : SharpCert := .node 50414 806624 [(34303, tree9), (50383, tree10)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree12 : SharpCert := .node 50430 806880 [(18541, tree11), (34303, tree5), (50383, tree10)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree13 : SharpCert := .node 34424 550784 [(16381, tree12), (18541, .cut), (34303, .cut)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree14 : SharpCert := .node 18560 296960 [(13723, tree8), (15607, tree13), (16381, .cut), (18541, .cut)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : SevenHighStrong.sharpCheck [([18541, 15607, 13183, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 18542), ([34303, 15607, 13183, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 34304), ([16381, 13183, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 16382), ([18541, 13183, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 18542)] 64 [13183, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 13184 tree14 = true := by decide +kernel

end SevenHigh.RealSiblings.P13C219
end

section
/- Kernel checks for complete sibling branches of the initial High state. -/

namespace SevenHigh.RealSiblings.P13C244
open SevenHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree0 : SharpCert := .node 52322 837152 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree1 : SharpCert := .node 52352 837632 [(52321, tree0)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree2 : SharpCert := .node 34322 549152 [(34303, tree1)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree3 : SharpCert := .node 34304 548864 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree4 : SharpCert := .node 55208 883328 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree5 : SharpCert := .node 55294 884704 [(26161, tree2), (34303, tree3), (55207, tree4)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree6 : SharpCert := .node 26162 418592 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree7 : SharpCert := .node 26168 418688 [(16381, tree5), (26161, tree6)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree8 : SharpCert := .node 26174 418784 [(26161, tree6)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree9 : SharpCert := .node 17164 274624 [(15607, tree7), (16381, tree8)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : SevenHighStrong.sharpCheck [] 64 [13723, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 13724 tree9 = true := by decide +kernel

end SevenHigh.RealSiblings.P13C244
end

section
/- Kernel checks for complete sibling branches of the initial High state. -/

namespace SevenHigh.RealSiblings.P13C255
open SevenHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree0 : SharpCert := .node 34304 548864 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree1 : SharpCert := .node 34350 549600 [(34303, tree0)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree2 : SharpCert := .node 34322 549152 [(34303, tree0)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree3 : SharpCert := .node 34430 550880 [(18541, tree1), (26161, tree2), (34303, tree0)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree4 : SharpCert := .node 18542 296672 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree5 : SharpCert := .node 26162 418592 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree6 : SharpCert := .node 26168 418688 [(16381, tree3), (18541, tree4), (26161, tree5)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : SevenHighStrong.sharpCheck [] 64 [15607, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 15608 tree6 = true := by decide +kernel

end SevenHigh.RealSiblings.P13C255
end

section
/- Kernel checks for complete sibling branches of the initial High state. -/

namespace SevenHigh.RealSiblings.P13C264
open SevenHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree0 : SharpCert := .node 18542 296672 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree1 : SharpCert := .node 26162 418592 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree2 : SharpCert := .node 26174 418784 [(18541, tree0), (26161, tree1)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : SevenHighStrong.sharpCheck [] 64 [16381, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 16382 tree2 = true := by decide +kernel

end SevenHigh.RealSiblings.P13C264
end

section
/- Kernel checks for complete sibling branches of the initial High state. -/

namespace SevenHigh.RealSiblings.P13C267
open SevenHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree0 : SharpCert := .node 18542 296672 []

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : SevenHighStrong.sharpCheck [] 64 [18541, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 18542 tree0 = true := by decide +kernel

end SevenHigh.RealSiblings.P13C267
end

section
/- Kernel checks for complete sibling branches of the initial High state. -/

namespace SevenHigh.RealSiblings.P13C268
open SevenHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree0 : SharpCert := .node 15608 249728 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree1 : SharpCert := .node 15616 249856 [(15607, tree0)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree2 : SharpCert := .node 26162 418592 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree3 : SharpCert := .node 26168 418688 [(26161, tree2)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree4 : SharpCert := .node 15616 249856 [(13183, tree1), (15607, tree3)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : SevenHighStrong.sharpCheck [] 64 [9343, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 9344 tree4 = true := by decide +kernel

end SevenHigh.RealSiblings.P13C268
end

section
/- Kernel checks for complete sibling branches of the initial High state. -/

namespace SevenHigh.RealSiblings.P13C273
open SevenHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree0 : SharpCert := .node 13184 210944 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree1 : SharpCert := .node 13190 211040 [(13183, tree0)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : SevenHighStrong.sharpCheck [] 64 [9781, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 9782 tree1 = true := by decide +kernel

end SevenHigh.RealSiblings.P13C273
end

section
/- Kernel checks for complete sibling branches of the initial High state. -/

namespace SevenHigh.RealSiblings.P13C275
open SevenHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree0 : SharpCert := .node 13724 219584 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree1 : SharpCert := .node 18542 296672 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree2 : SharpCert := .node 18552 296832 [(18541, tree1)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree3 : SharpCert := .node 15616 249856 [(13723, tree0), (15607, tree2)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : SevenHighStrong.sharpCheck [] 64 [13183, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 13184 tree3 = true := by decide +kernel

end SevenHigh.RealSiblings.P13C275
end

section
/- Kernel checks for complete sibling branches of the initial High state. -/

namespace SevenHigh.RealSiblings.P13C279
open SevenHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree0 : SharpCert := .node 13724 219584 []

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : SevenHighStrong.sharpCheck [] 64 [13723, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 13724 tree0 = true := by decide +kernel

end SevenHigh.RealSiblings.P13C279
end

section
/- Kernel checks for complete sibling branches of the initial High state. -/

namespace SevenHigh.RealSiblings.P13C280
open SevenHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree0 : SharpCert := .node 18542 296672 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree1 : SharpCert := .node 18552 296832 [(18541, tree0)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : SevenHighStrong.sharpCheck [] 64 [15607, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 15608 tree1 = true := by decide +kernel

end SevenHigh.RealSiblings.P13C280
end

section
/- Kernel checks for complete sibling branches of the initial High state. -/

namespace SevenHigh.RealSiblings.P13C300
open SevenHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree0 : SharpCert := .node 18542 296672 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree1 : SharpCert := .node 18542 296672 [(18541, tree0)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : SevenHighStrong.sharpCheck [] 64 [16381, 13183, 11467, 8191, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 16382 tree1 = true := by decide +kernel

end SevenHigh.RealSiblings.P13C300
end

section
/- Kernel checks for complete sibling branches of the initial High state. -/

namespace SevenHigh.RealSiblings.P13C302
open SevenHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree0 : SharpCert := .node 18542 296672 []

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : SevenHighStrong.sharpCheck [] 64 [18541, 13183, 11467, 8191, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 18542 tree0 = true := by decide +kernel

end SevenHigh.RealSiblings.P13C302
end

section
/- Kernel checks for complete sibling branches of the initial High state. -/

namespace SevenHigh.RealSiblings.P13C303
open SevenHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree0 : SharpCert := .node 18542 296672 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree1 : SharpCert := .node 18542 296672 [(18541, tree0)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : SevenHighStrong.sharpCheck [] 64 [16381, 11467, 8191, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 16382 tree1 = true := by decide +kernel

end SevenHigh.RealSiblings.P13C303
end

section
/- Kernel checks for complete sibling branches of the initial High state. -/

namespace SevenHigh.RealSiblings.P13C305
open SevenHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree0 : SharpCert := .node 18542 296672 []

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : SevenHighStrong.sharpCheck [] 64 [18541, 11467, 8191, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 18542 tree0 = true := by decide +kernel

end SevenHigh.RealSiblings.P13C305
end

section
/- Kernel checks for complete sibling branches of the initial High state. -/

namespace SevenHigh.RealSiblings.P13C306
open SevenHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree0 : SharpCert := .node 16382 262112 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree1 : SharpCert := .node 16382 262112 [(16381, tree0)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree2 : SharpCert := .node 16396 262336 [(15493, tree1), (16381, tree0)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree3 : SharpCert := .node 15494 247904 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree4 : SharpCert := .node 18542 296672 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree5 : SharpCert := .node 18542 296672 [(18541, tree4)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree6 : SharpCert := .node 18560 296960 [(13723, tree2), (15493, tree3), (16381, tree5), (18541, tree4)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : SevenHighStrong.sharpCheck [] 64 [13183, 8191, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 13184 tree6 = true := by decide +kernel

end SevenHigh.RealSiblings.P13C306
end

section
/- Kernel checks for complete sibling branches of the initial High state. -/

namespace SevenHigh.RealSiblings.P13C315
open SevenHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree0 : SharpCert := .node 15494 247904 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree1 : SharpCert := .node 26162 418592 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree2 : SharpCert := .node 26174 418784 [(26161, tree1)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree3 : SharpCert := .node 16396 262336 [(15493, tree0), (16381, tree2)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : SevenHighStrong.sharpCheck [] 64 [13723, 8191, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 13724 tree3 = true := by decide +kernel

end SevenHigh.RealSiblings.P13C315
end

section
/- Kernel checks for complete sibling branches of the initial High state. -/

namespace SevenHigh.RealSiblings.P13C319
open SevenHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree0 : SharpCert := .node 15494 247904 []

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : SevenHighStrong.sharpCheck [] 64 [15493, 8191, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 15494 tree0 = true := by decide +kernel

end SevenHigh.RealSiblings.P13C319
end

section
/- Kernel checks for complete sibling branches of the initial High state. -/

namespace SevenHigh.RealSiblings.P13C320
open SevenHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree0 : SharpCert := .node 18542 296672 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree1 : SharpCert := .node 18542 296672 [(18541, tree0)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : SevenHighStrong.sharpCheck [] 64 [16381, 8191, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 16382 tree1 = true := by decide +kernel

end SevenHigh.RealSiblings.P13C320
end

section
/- Kernel checks for complete sibling branches of the initial High state. -/

namespace SevenHigh.RealSiblings.P13C322
open SevenHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree0 : SharpCert := .node 18542 296672 []

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : SevenHighStrong.sharpCheck [] 64 [18541, 8191, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 18542 tree0 = true := by decide +kernel

end SevenHigh.RealSiblings.P13C322
end

section
/- Kernel checks for complete sibling branches of the initial High state. -/

namespace SevenHigh.RealSiblings.P13C323
open SevenHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree0 : SharpCert := .node 11468 183488 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree1 : SharpCert := .node 15494 247904 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree2 : SharpCert := .node 15504 248064 [(15493, tree1)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree3 : SharpCert := .node 13184 210944 [(11467, tree0), (13183, tree2)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : SevenHighStrong.sharpCheck [] 64 [9343, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 9344 tree3 = true := by decide +kernel

end SevenHigh.RealSiblings.P13C323
end

section
/- Kernel checks for complete sibling branches of the initial High state. -/

namespace SevenHigh.RealSiblings.P13C327
open SevenHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree0 : SharpCert := .node 12304 196864 []

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : SevenHighStrong.sharpCheck [] 64 [11467, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 11468 tree0 = true := by decide +kernel

end SevenHigh.RealSiblings.P13C327
end

section
/- Kernel checks for complete sibling branches of the initial High state. -/

namespace SevenHigh.RealSiblings.P13C328
open SevenHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree0 : SharpCert := .node 13724 219584 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree1 : SharpCert := .node 13724 219584 [(13723, tree0)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : SevenHighStrong.sharpCheck [] 64 [13183, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 13184 tree1 = true := by decide +kernel

end SevenHigh.RealSiblings.P13C328
end

section
/- Kernel checks for complete sibling branches of the initial High state. -/

namespace SevenHigh.RealSiblings.P13C330
open SevenHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree0 : SharpCert := .node 13724 219584 []

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : SevenHighStrong.sharpCheck [] 64 [13723, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 13724 tree0 = true := by decide +kernel

end SevenHigh.RealSiblings.P13C330
end

section
/- Kernel checks for complete sibling branches of the initial High state. -/

namespace SevenHigh.RealSiblings.P13C282
open SevenHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree0 : SharpCert := .node 34558 552928 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree1 : SharpCert := .node 16384 262144 [(16381, tree0)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree2 : SharpCert := .node 26162 418592 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree3 : SharpCert := .node 26174 418784 [(26161, tree2)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree4 : SharpCert := .node 26188 419008 [(13183, tree1), (16381, tree3), (26161, tree2)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree5 : SharpCert := .node 16880 270080 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree6 : SharpCert := .node 16382 262112 [(16381, tree5)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree7 : SharpCert := .node 18366 293856 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree8 : SharpCert := .node 16384 262144 [(15493, tree6), (16381, tree7)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree9 : SharpCert := .node 15494 247904 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree10 : SharpCert := .node 24064 385024 [(11467, tree4), (13183, tree8), (15493, tree9), (16381, tree3)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree11 : SharpCert := .node 18560 296960 [(16381, .cut), (18541, .cut)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree12 : SharpCert := .node 18572 297152 [(13183, tree11), (16381, .cut), (18541, .cut)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree13 : SharpCert := .node 18560 296960 [(9343, tree10), (11467, tree12), (13183, .cut), (13723, .cut), (15493, .cut), (16381, .cut), (18541, .cut)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree14 : SharpCert := .node 13728 219648 [(8191, tree13), (9343, .cut), (11467, .cut), (13183, .cut), (13723, .cut)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : SevenHighStrong.sharpCheck [([16381, 13183, 11467, 8191, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 16382), ([18541, 13183, 11467, 8191, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 18542), ([16381, 11467, 8191, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 16382), ([18541, 11467, 8191, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 18542), ([13183, 8191, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 13184), ([13723, 8191, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 13724), ([15493, 8191, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 15494), ([16381, 8191, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 16382), ([18541, 8191, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 18542), ([9343, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 9344), ([11467, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 11468), ([13183, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 13184), ([13723, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 13724)] 64 [2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 2144 tree14 = true := by decide +kernel

end SevenHigh.RealSiblings.P13C282
end

section
/- Kernel checks for complete sibling branches of the initial High state. -/

namespace SevenHigh.RealSiblings.P13C331
open SevenHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree0 : SharpCert := .node 11468 183488 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree1 : SharpCert := .node 11472 183552 [(11467, tree0)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree2 : SharpCert := .node 11470 183520 [(11467, tree0)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree3 : SharpCert := .node 13184 210944 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree4 : SharpCert := .node 13184 210944 [(9343, tree1), (9781, tree2), (11467, tree0), (13183, tree3)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : SevenHighStrong.sharpCheck [] 64 [8191, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 8192 tree4 = true := by decide +kernel

end SevenHigh.RealSiblings.P13C331
end

section
/- Kernel checks for complete sibling branches of the initial High state. -/

namespace SevenHigh.RealSiblings.P13C338
open SevenHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree0 : SharpCert := .node 9344 149504 []

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : SevenHighStrong.sharpCheck [] 64 [9343, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 9344 tree0 = true := by decide +kernel

end SevenHigh.RealSiblings.P13C338
end

section
/- Kernel checks for complete sibling branches of the initial High state. -/

namespace SevenHigh.RealSiblings.P13C339
open SevenHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree0 : SharpCert := .node 9782 156512 []

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : SevenHighStrong.sharpCheck [] 64 [9781, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 9782 tree0 = true := by decide +kernel

end SevenHigh.RealSiblings.P13C339
end

section
/- Kernel checks for complete sibling branches of the initial High state. -/

namespace SevenHigh.RealSiblings.P13C340
open SevenHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree0 : SharpCert := .node 667 10672 []

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : SevenHighStrong.sharpCheck [] 64 [487, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 488 tree0 = true := by decide +kernel

end SevenHigh.RealSiblings.P13C340
end

section
/- Kernel checks for complete sibling branches of the initial High state. -/

namespace SevenHigh.RealSiblings.P13C341
open SevenHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree0 : SharpCert := .node 326 5216 []

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : SevenHighStrong.sharpCheck [] 64 [127, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 128 tree0 = true := by decide +kernel

end SevenHigh.RealSiblings.P13C341
end

section
/- Kernel checks for complete sibling branches of the initial High state. -/

namespace SevenHigh.RealSiblings.P13C342
open SevenHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree0 : SharpCert := .node 128 2048 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree1 : SharpCert := .node 128 2048 [(127, tree0)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : SevenHighStrong.sharpCheck [] 64 [103, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 104 tree1 = true := by decide +kernel

end SevenHigh.RealSiblings.P13C342
end

section
/- Kernel checks for complete sibling branches of the initial High state. -/

namespace SevenHigh.RealSiblings.P13C344
open SevenHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree0 : SharpCert := .node 488 7808 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree1 : SharpCert := .node 488 7808 [(487, tree0)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree2 : SharpCert := .node 272 4352 [(271, tree1)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree3 : SharpCert := .node 128 2048 [(127, tree2)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree4 : SharpCert := .node 128 2048 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree5 : SharpCert := .node 128 2048 [(103, tree3), (127, tree4)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : SevenHighStrong.sharpCheck [] 64 [73, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 74 tree5 = true := by decide +kernel

end SevenHigh.RealSiblings.P13C344
end

section
/- Kernel checks for complete sibling branches of the initial High state. -/

namespace SevenHigh.RealSiblings.P13C350
open SevenHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree0 : SharpCert := .node 128 2048 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree1 : SharpCert := .node 128 2048 [(127, tree0)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : SevenHighStrong.sharpCheck [] 64 [103, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 104 tree1 = true := by decide +kernel

end SevenHigh.RealSiblings.P13C350
end

section
/- Kernel checks for complete sibling branches of the initial High state. -/

namespace SevenHigh.RealSiblings.P13C352
open SevenHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree0 : SharpCert := .node 128 2048 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree1 : SharpCert := .node 128 2048 [(127, tree0)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree2 : SharpCert := .node 104 1664 [(103, tree1)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree3 : SharpCert := .node 79 1264 [(73, tree2)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : SevenHighStrong.sharpCheck [] 64 [67, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 68 tree3 = true := by decide +kernel

end SevenHigh.RealSiblings.P13C352
end

section
/- Kernel checks for complete sibling branches of the initial High state. -/

namespace SevenHigh.RealSiblings.P13C356
open SevenHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree0 : SharpCert := .node 104 1664 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree1 : SharpCert := .node 104 1664 [(103, tree0)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : SevenHighStrong.sharpCheck [] 64 [73, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 74 tree1 = true := by decide +kernel

end SevenHigh.RealSiblings.P13C356
end

section
/- Kernel checks for complete sibling branches of the initial High state. -/

namespace SevenHigh.RealSiblings.P13C358
open SevenHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree0 : SharpCert := .node 192 3072 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree1 : SharpCert := .node 192 3072 [(191, tree0)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree2 : SharpCert := .node 128 2048 [(127, tree1)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree3 : SharpCert := .node 128 2048 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree4 : SharpCert := .node 128 2048 [(103, tree2), (127, tree3)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree5 : SharpCert := .node 128 2048 [(127, tree3)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree6 : SharpCert := .node 104 1664 [(73, tree4), (103, tree5)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree7 : SharpCert := .node 104 1664 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree8 : SharpCert := .node 104 1664 [(103, tree7)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree9 : SharpCert := .node 120 1920 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree10 : SharpCert := .node 104 1664 [(101, tree8), (103, tree9)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree11 : SharpCert := .node 102 1632 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree12 : SharpCert := .node 102 1632 [(67, tree6), (73, tree10), (101, tree11)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : SevenHighStrong.sharpCheck [] 64 [61, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 62 tree12 = true := by decide +kernel

end SevenHigh.RealSiblings.P13C358
end

section
/- Kernel checks for complete sibling branches of the initial High state. -/

namespace SevenHigh.RealSiblings.P13C372
open SevenHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree0 : SharpCert := .node 104 1664 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree1 : SharpCert := .node 104 1664 [(103, tree0)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree2 : SharpCert := .node 74 1184 [(73, tree1)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : SevenHighStrong.sharpCheck [] 64 [67, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 68 tree2 = true := by decide +kernel

end SevenHigh.RealSiblings.P13C372
end

section
/- Kernel checks for complete sibling branches of the initial High state. -/

namespace SevenHigh.RealSiblings.P13C375
open SevenHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree0 : SharpCert := .node 102 1632 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree1 : SharpCert := .node 102 1632 [(101, tree0)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : SevenHighStrong.sharpCheck [] 64 [73, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 74 tree1 = true := by decide +kernel

end SevenHigh.RealSiblings.P13C375
end

section
/- Kernel checks for complete sibling branches of the initial High state. -/

namespace SevenHigh.RealSiblings.P13C377
open SevenHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree0 : SharpCert := .node 104 1664 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree1 : SharpCert := .node 104 1664 [(103, tree0)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree2 : SharpCert := .node 68 1088 [(67, tree1)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree3 : SharpCert := .node 62 992 [(61, tree2)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : SevenHighStrong.sharpCheck [] 64 [47, 31, 19, 17, 13, 7, 5, 23, 137, 547] 48 tree3 = true := by decide +kernel

end SevenHigh.RealSiblings.P13C377
end

section
/- Kernel checks for complete sibling branches of the initial High state. -/

namespace SevenHigh.RealSiblings.P13C381
open SevenHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree0 : SharpCert := .node 68 1088 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree1 : SharpCert := .node 68 1088 [(67, tree0)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : SevenHighStrong.sharpCheck [] 64 [61, 31, 19, 17, 13, 7, 5, 23, 137, 547] 62 tree1 = true := by decide +kernel

end SevenHigh.RealSiblings.P13C381
end

section
/- Kernel checks for complete sibling branches of the initial High state. -/

namespace SevenHigh.RealSiblings.P13C383
open SevenHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree0 : SharpCert := .node 68 1088 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree1 : SharpCert := .node 68 1088 [(67, tree0)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree2 : SharpCert := .node 48 768 [(47, tree1)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : SevenHighStrong.sharpCheck [] 64 [37, 19, 17, 13, 7, 5, 23, 137, 547] 38 tree2 = true := by decide +kernel

end SevenHigh.RealSiblings.P13C383
end

section
/- Kernel checks for complete sibling branches of the initial High state. -/

namespace SevenHigh.RealSiblings.P13C386
open SevenHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree0 : SharpCert := .node 30 480 []

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : SevenHighStrong.sharpCheck [] 64 [29, 17, 13, 7, 5, 23, 137, 547] 30 tree0 = true := by decide +kernel

end SevenHigh.RealSiblings.P13C386
end

section
/- Kernel checks for complete sibling branches of the initial High state. -/

namespace SevenHigh.RealSiblings.P13C387
open SevenHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree0 : SharpCert := .node 48 768 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree1 : SharpCert := .node 48 768 [(47, tree0)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : SevenHighStrong.sharpCheck [] 64 [31, 17, 13, 7, 5, 23, 137, 547] 32 tree1 = true := by decide +kernel

end SevenHigh.RealSiblings.P13C387
end

section
/- Kernel checks for complete sibling branches of the initial High state. -/

namespace SevenHigh.RealSiblings.P13C389
open SevenHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree0 : SharpCert := .node 72 1152 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree1 : SharpCert := .node 72 1152 [(71, tree0)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree2 : SharpCert := .node 72 1152 [(61, tree1), (71, tree0)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree3 : SharpCert := .node 54 864 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree4 : SharpCert := .node 62 992 [(47, tree2), (53, tree3), (61, tree1)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree5 : SharpCert := .node 48 768 []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree6 : SharpCert := .node 54 864 [(37, tree4), (47, tree5), (53, tree3)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree7 : SharpCert := .node 32 512 [(31, tree6)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : SevenHighStrong.sharpCheck [] 64 [19, 13, 7, 5, 23, 137, 547] 20 tree7 = true := by decide +kernel

end SevenHigh.RealSiblings.P13C389
end

section
/- Kernel checks for complete sibling branches of the initial High state. -/

namespace SevenHigh.RealSiblings.P13C401
open SevenHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree0 : SharpCert := .node 30 480 []

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : SevenHighStrong.sharpCheck [] 64 [29, 13, 7, 5, 23, 137, 547] 30 tree0 = true := by decide +kernel

end SevenHigh.RealSiblings.P13C401
end

section
/- Kernel checks for complete sibling branches of the initial High state. -/

namespace SevenHigh.RealSiblings.P13C0
open SevenHigh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree0 : SharpCert := .node 1763816 28221056 [(499423, .cut), (524287, .cut), (770047, .cut), (1756483, .cut)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree1 : SharpCert := .node 272382 4358112 [(68071, tree0), (131071, .cut), (272287, .cut)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree2 : SharpCert := .node 68088 1089408 [(16381, tree1), (34303, .cut), (50383, .cut), (68071, .cut)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree3 : SharpCert := .node 50560 808960 [(15607, tree2), (16381, .cut), (34303, .cut), (50383, .cut)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree4 : SharpCert := .node 26240 419840 [(13183, tree3), (15607, .cut), (16381, .cut), (26161, .cut)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree5 : SharpCert := .node 18560 296960 [(9343, tree4), (9781, .cut), (13183, .cut), (13723, .cut), (15607, .cut), (16381, .cut), (18541, .cut)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree6 : SharpCert := .node 15648 250368 [(8191, tree5), (9343, .cut), (9781, .cut), (13183, .cut), (13723, .cut), (15607, .cut)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree7 : SharpCert := .node 9792 156672 [(1951, tree6), (2143, .cut), (8191, .cut), (9343, .cut), (9781, .cut)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree8 : SharpCert := .node 488 7808 [(127, tree7), (487, .cut)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree9 : SharpCert := .node 128 2048 [(103, tree8), (127, .cut)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree10 : SharpCert := .node 104 1664 [(73, tree9), (103, .cut)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree11 : SharpCert := .node 104 1664 [(67, tree10), (73, .cut), (103, .cut)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree12 : SharpCert := .node 74 1184 [(61, tree11), (67, .cut), (73, .cut)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree13 : SharpCert := .node 74 1184 [(47, tree12), (61, .cut), (67, .cut), (73, .cut)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree14 : SharpCert := .node 62 992 [(37, tree13), (47, .cut), (61, .cut)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree15 : SharpCert := .node 38 608 [(31, tree14), (37, .cut)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree16 : SharpCert := .node 32 512 [(19, tree15), (29, .cut), (31, .cut)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def tree17 : SharpCert := .node 30 480 [(17, tree16), (19, .cut), (29, .cut)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : SevenHighStrong.sharpCheck [([499423, 68071, 16381, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 499424), ([524287, 68071, 16381, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 524288), ([770047, 68071, 16381, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 770048), ([1756483, 68071, 16381, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 1756484), ([131071, 16381, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 131072), ([272287, 16381, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 272288), ([34303, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 34304), ([50383, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 50384), ([68071, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 68072), ([16381, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 16382), ([34303, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 34304), ([50383, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 50384), ([15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 15608), ([16381, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 16382), ([26161, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 26162), ([9781, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 9782), ([13183, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 13184), ([13723, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 13724), ([15607, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 15608), ([16381, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 16382), ([18541, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 18542), ([9343, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 9344), ([9781, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 9782), ([13183, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 13184), ([13723, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 13724), ([15607, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 15608), ([2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 2144), ([8191, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 8192), ([9343, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 9344), ([9781, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 9782), ([487, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 488), ([127, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 128), ([103, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 104), ([73, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 74), ([103, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 104), ([67, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 68), ([73, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 74), ([61, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 62), ([67, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 68), ([73, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 74), ([47, 31, 19, 17, 13, 7, 5, 23, 137, 547], 48), ([61, 31, 19, 17, 13, 7, 5, 23, 137, 547], 62), ([37, 19, 17, 13, 7, 5, 23, 137, 547], 38), ([29, 17, 13, 7, 5, 23, 137, 547], 30), ([31, 17, 13, 7, 5, 23, 137, 547], 32), ([19, 13, 7, 5, 23, 137, 547], 20), ([29, 13, 7, 5, 23, 137, 547], 30)] 64 [13, 7, 5, 23, 137, 547] 14 tree17 = true := by decide +kernel

end SevenHigh.RealSiblings.P13C0
end

section
namespace SevenHigh.RealSiblings.P13C36
open SevenHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [2478403, 2178271, 499423, 68071, 16381, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 2478404 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [2478403, 2178271, 499423, 68071, 16381, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 2478404 tree0 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C36

namespace SevenHigh.RealSiblings.P13C37
open SevenHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [2478403, 499423, 68071, 16381, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 2478404 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [2478403, 499423, 68071, 16381, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 2478404 tree0 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C37

namespace SevenHigh.RealSiblings.P13C18
open SevenHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [499423, 68071, 16381, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 499424 → False := by
  refine SevenHighStrong.sharpSound C [([2478403, 2178271, 499423, 68071, 16381, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 2478404), ([2478403, 499423, 68071, 16381, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 2478404)] ?_ 64 [499423, 68071, 16381, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 499424 tree17 checked
  intro A B h hs
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with h36 | h37
  · rcases h36 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C36.excluded C hs
  · rcases h37 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C37.excluded C hs

end SevenHigh.RealSiblings.P13C18

namespace SevenHigh.RealSiblings.P13C38
open SevenHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [524287, 68071, 16381, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 524288 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [524287, 68071, 16381, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 524288 tree13 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C38

namespace SevenHigh.RealSiblings.P13C55
open SevenHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [770047, 68071, 16381, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 770048 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [770047, 68071, 16381, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 770048 tree0 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C55

namespace SevenHigh.RealSiblings.P13C56
open SevenHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [1756483, 68071, 16381, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 1756484 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [1756483, 68071, 16381, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 1756484 tree0 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C56

namespace SevenHigh.RealSiblings.P13C75
open SevenHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [1251961, 1048573, 524287, 499423, 131071, 16381, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 1251962 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [1251961, 1048573, 524287, 499423, 131071, 16381, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 1251962 tree0 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C75

namespace SevenHigh.RealSiblings.P13C76
open SevenHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [1599691, 1048573, 524287, 499423, 131071, 16381, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 1599692 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [1599691, 1048573, 524287, 499423, 131071, 16381, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 1599692 tree0 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C76

namespace SevenHigh.RealSiblings.P13C77
open SevenHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [1251961, 524287, 499423, 131071, 16381, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 1251962 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [1251961, 524287, 499423, 131071, 16381, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 1251962 tree0 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C77

namespace SevenHigh.RealSiblings.P13C78
open SevenHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [524287, 131071, 16381, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 524288 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [524287, 131071, 16381, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 524288 tree2 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C78

namespace SevenHigh.RealSiblings.P13C57
open SevenHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [131071, 16381, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 131072 → False := by
  refine SevenHighStrong.sharpSound C [([1251961, 1048573, 524287, 499423, 131071, 16381, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 1251962), ([1599691, 1048573, 524287, 499423, 131071, 16381, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 1599692), ([1251961, 524287, 499423, 131071, 16381, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 1251962), ([524287, 131071, 16381, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 524288)] ?_ 64 [131071, 16381, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 131072 tree12 checked
  intro A B h hs
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with h75 | h76 | h77 | h78
  · rcases h75 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C75.excluded C hs
  · rcases h76 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C76.excluded C hs
  · rcases h77 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C77.excluded C hs
  · rcases h78 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C78.excluded C hs

end SevenHigh.RealSiblings.P13C57

namespace SevenHigh.RealSiblings.P13C81
open SevenHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [272287, 16381, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 272288 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [272287, 16381, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 272288 tree0 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C81

namespace SevenHigh.RealSiblings.P13C82
open SevenHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [34303, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 34304 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [34303, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 34304 tree0 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C82

namespace SevenHigh.RealSiblings.P13C83
open SevenHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [50383, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 50384 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [50383, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 50384 tree0 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C83

namespace SevenHigh.RealSiblings.P13C84
open SevenHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [68071, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 68072 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [68071, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 68072 tree0 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C84

namespace SevenHigh.RealSiblings.P13C85
open SevenHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [16381, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 16382 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [16381, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 16382 tree3 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C85

namespace SevenHigh.RealSiblings.P13C89
open SevenHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [34303, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 34304 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [34303, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 34304 tree0 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C89

namespace SevenHigh.RealSiblings.P13C90
open SevenHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [50383, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 50384 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [50383, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 50384 tree0 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C90

namespace SevenHigh.RealSiblings.P13C127
open SevenHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [3079627, 1674271, 524287, 499423, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 3079628 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [3079627, 1674271, 524287, 499423, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 3079628 tree0 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C127

namespace SevenHigh.RealSiblings.P13C128
open SevenHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [1756483, 524287, 499423, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 1756484 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [1756483, 524287, 499423, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 1756484 tree8 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C128

namespace SevenHigh.RealSiblings.P13C137
open SevenHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [2195383, 524287, 499423, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 2195384 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [2195383, 524287, 499423, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 2195384 tree2 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C137

namespace SevenHigh.RealSiblings.P13C140
open SevenHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [3079627, 524287, 499423, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 3079628 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [3079627, 524287, 499423, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 3079628 tree0 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C140

namespace SevenHigh.RealSiblings.P13C109
open SevenHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [524287, 499423, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 524288 → False := by
  refine SevenHighStrong.sharpSound C [([3079627, 1674271, 524287, 499423, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 3079628), ([1756483, 524287, 499423, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 1756484), ([2195383, 524287, 499423, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 2195384), ([3079627, 524287, 499423, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 3079628)] ?_ 64 [524287, 499423, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 524288 tree16 checked
  intro A B h hs
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with h127 | h128 | h137 | h140
  · rcases h127 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C127.excluded C hs
  · rcases h128 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C128.excluded C hs
  · rcases h137 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C137.excluded C hs
  · rcases h140 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C140.excluded C hs

end SevenHigh.RealSiblings.P13C109

namespace SevenHigh.RealSiblings.P13C141
open SevenHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [770047, 499423, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 770048 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [770047, 499423, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 770048 tree2 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C141

namespace SevenHigh.RealSiblings.P13C144
open SevenHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [1674271, 499423, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 1674272 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [1674271, 499423, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 1674272 tree1 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C144

namespace SevenHigh.RealSiblings.P13C146
open SevenHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [1756483, 499423, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 1756484 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [1756483, 499423, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 1756484 tree0 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C146

namespace SevenHigh.RealSiblings.P13C165
open SevenHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [1756483, 1674271, 524287, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 1756484 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [1756483, 1674271, 524287, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 1756484 tree0 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C165

namespace SevenHigh.RealSiblings.P13C166
open SevenHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [2195383, 1674271, 524287, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 2195384 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [2195383, 1674271, 524287, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 2195384 tree0 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C166

namespace SevenHigh.RealSiblings.P13C167
open SevenHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [1756483, 524287, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 1756484 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [1756483, 524287, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 1756484 tree0 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C167

namespace SevenHigh.RealSiblings.P13C147
open SevenHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [524287, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 524288 → False := by
  refine SevenHighStrong.sharpSound C [([1756483, 1674271, 524287, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 1756484), ([2195383, 1674271, 524287, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 2195384), ([1756483, 524287, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 1756484)] ?_ 64 [524287, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 524288 tree14 checked
  intro A B h hs
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with h165 | h166 | h167
  · rcases h165 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C165.excluded C hs
  · rcases h166 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C166.excluded C hs
  · rcases h167 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C167.excluded C hs

end SevenHigh.RealSiblings.P13C147

namespace SevenHigh.RealSiblings.P13C168
open SevenHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [770047, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 770048 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [770047, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 770048 tree0 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C168

namespace SevenHigh.RealSiblings.P13C169
open SevenHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [1674271, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 1674272 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [1674271, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 1674272 tree0 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C169

namespace SevenHigh.RealSiblings.P13C170
open SevenHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [499423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 499424 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [499423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 499424 tree6 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C170

namespace SevenHigh.RealSiblings.P13C177
open SevenHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [524287, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 524288 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [524287, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 524288 tree1 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C177

namespace SevenHigh.RealSiblings.P13C179
open SevenHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [131071, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 131072 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [131071, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 131072 tree1 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C179

namespace SevenHigh.RealSiblings.P13C181
open SevenHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [50383, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 50384 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [50383, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 50384 tree7 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C181

namespace SevenHigh.RealSiblings.P13C189
open SevenHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [52321, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 52322 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [52321, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 52322 tree0 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C189

namespace SevenHigh.RealSiblings.P13C190
open SevenHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [34303, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 34304 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [34303, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 34304 tree0 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C190

namespace SevenHigh.RealSiblings.P13C191
open SevenHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [50383, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 50384 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [50383, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 50384 tree0 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C191

namespace SevenHigh.RealSiblings.P13C192
open SevenHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [55207, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 55208 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [55207, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 55208 tree0 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C192

namespace SevenHigh.RealSiblings.P13C193
open SevenHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [68071, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 68072 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [68071, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 68072 tree0 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C193

namespace SevenHigh.RealSiblings.P13C194
open SevenHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [26161, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 26162 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [26161, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 26162 tree2 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C194

namespace SevenHigh.RealSiblings.P13C197
open SevenHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [34303, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 34304 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [34303, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 34304 tree0 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C197

namespace SevenHigh.RealSiblings.P13C198
open SevenHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [50383, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 50384 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [50383, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 50384 tree0 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C198

namespace SevenHigh.RealSiblings.P13C91
open SevenHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 15608 → False := by
  refine SevenHighStrong.sharpSound C [([524287, 499423, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 524288), ([770047, 499423, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 770048), ([1674271, 499423, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 1674272), ([1756483, 499423, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 1756484), ([524287, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 524288), ([770047, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 770048), ([1674271, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 1674272), ([499423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 499424), ([524287, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 524288), ([131071, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 131072), ([50383, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 50384), ([52321, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 52322), ([34303, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 34304), ([50383, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 50384), ([55207, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 55208), ([68071, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 68072), ([26161, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 26162), ([34303, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 34304), ([50383, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 50384)] ?_ 64 [15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 15608 tree17 checked
  intro A B h hs
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with h109 | h141 | h144 | h146 | h147 | h168 | h169 | h170 | h177 | h179 | h181 | h189 | h190 | h191 | h192 | h193 | h194 | h197 | h198
  · rcases h109 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C109.excluded C hs
  · rcases h141 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C141.excluded C hs
  · rcases h144 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C144.excluded C hs
  · rcases h146 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C146.excluded C hs
  · rcases h147 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C147.excluded C hs
  · rcases h168 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C168.excluded C hs
  · rcases h169 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C169.excluded C hs
  · rcases h170 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C170.excluded C hs
  · rcases h177 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C177.excluded C hs
  · rcases h179 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C179.excluded C hs
  · rcases h181 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C181.excluded C hs
  · rcases h189 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C189.excluded C hs
  · rcases h190 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C190.excluded C hs
  · rcases h191 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C191.excluded C hs
  · rcases h192 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C192.excluded C hs
  · rcases h193 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C193.excluded C hs
  · rcases h194 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C194.excluded C hs
  · rcases h197 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C197.excluded C hs
  · rcases h198 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C198.excluded C hs

end SevenHigh.RealSiblings.P13C91

namespace SevenHigh.RealSiblings.P13C199
open SevenHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [16381, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 16382 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [16381, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 16382 tree3 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C199

namespace SevenHigh.RealSiblings.P13C205
open SevenHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [26161, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 26162 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [26161, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 26162 tree0 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C205

namespace SevenHigh.RealSiblings.P13C206
open SevenHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [9781, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 9782 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [9781, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 9782 tree11 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C206

namespace SevenHigh.RealSiblings.P13C237
open SevenHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [18541, 15607, 13183, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 18542 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [18541, 15607, 13183, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 18542 tree1 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C237

namespace SevenHigh.RealSiblings.P13C239
open SevenHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [34303, 15607, 13183, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 34304 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [34303, 15607, 13183, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 34304 tree0 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C239

namespace SevenHigh.RealSiblings.P13C240
open SevenHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [16381, 13183, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 16382 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [16381, 13183, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 16382 tree2 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C240

namespace SevenHigh.RealSiblings.P13C243
open SevenHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [18541, 13183, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 18542 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [18541, 13183, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 18542 tree0 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C243

namespace SevenHigh.RealSiblings.P13C219
open SevenHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [13183, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 13184 → False := by
  refine SevenHighStrong.sharpSound C [([18541, 15607, 13183, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 18542), ([34303, 15607, 13183, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 34304), ([16381, 13183, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 16382), ([18541, 13183, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 18542)] ?_ 64 [13183, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 13184 tree14 checked
  intro A B h hs
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with h237 | h239 | h240 | h243
  · rcases h237 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C237.excluded C hs
  · rcases h239 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C239.excluded C hs
  · rcases h240 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C240.excluded C hs
  · rcases h243 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C243.excluded C hs

end SevenHigh.RealSiblings.P13C219

namespace SevenHigh.RealSiblings.P13C244
open SevenHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [13723, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 13724 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [13723, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 13724 tree9 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C244

namespace SevenHigh.RealSiblings.P13C255
open SevenHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [15607, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 15608 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [15607, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 15608 tree6 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C255

namespace SevenHigh.RealSiblings.P13C264
open SevenHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [16381, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 16382 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [16381, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 16382 tree2 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C264

namespace SevenHigh.RealSiblings.P13C267
open SevenHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [18541, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 18542 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [18541, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 18542 tree0 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C267

namespace SevenHigh.RealSiblings.P13C268
open SevenHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [9343, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 9344 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [9343, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 9344 tree4 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C268

namespace SevenHigh.RealSiblings.P13C273
open SevenHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [9781, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 9782 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [9781, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 9782 tree1 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C273

namespace SevenHigh.RealSiblings.P13C275
open SevenHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [13183, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 13184 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [13183, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 13184 tree3 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C275

namespace SevenHigh.RealSiblings.P13C279
open SevenHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [13723, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 13724 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [13723, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 13724 tree0 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C279

namespace SevenHigh.RealSiblings.P13C280
open SevenHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [15607, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 15608 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [15607, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 15608 tree1 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C280

namespace SevenHigh.RealSiblings.P13C300
open SevenHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [16381, 13183, 11467, 8191, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 16382 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [16381, 13183, 11467, 8191, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 16382 tree1 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C300

namespace SevenHigh.RealSiblings.P13C302
open SevenHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [18541, 13183, 11467, 8191, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 18542 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [18541, 13183, 11467, 8191, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 18542 tree0 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C302

namespace SevenHigh.RealSiblings.P13C303
open SevenHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [16381, 11467, 8191, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 16382 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [16381, 11467, 8191, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 16382 tree1 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C303

namespace SevenHigh.RealSiblings.P13C305
open SevenHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [18541, 11467, 8191, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 18542 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [18541, 11467, 8191, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 18542 tree0 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C305

namespace SevenHigh.RealSiblings.P13C306
open SevenHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [13183, 8191, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 13184 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [13183, 8191, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 13184 tree6 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C306

namespace SevenHigh.RealSiblings.P13C315
open SevenHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [13723, 8191, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 13724 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [13723, 8191, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 13724 tree3 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C315

namespace SevenHigh.RealSiblings.P13C319
open SevenHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [15493, 8191, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 15494 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [15493, 8191, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 15494 tree0 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C319

namespace SevenHigh.RealSiblings.P13C320
open SevenHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [16381, 8191, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 16382 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [16381, 8191, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 16382 tree1 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C320

namespace SevenHigh.RealSiblings.P13C322
open SevenHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [18541, 8191, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 18542 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [18541, 8191, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 18542 tree0 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C322

namespace SevenHigh.RealSiblings.P13C323
open SevenHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [9343, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 9344 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [9343, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 9344 tree3 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C323

namespace SevenHigh.RealSiblings.P13C327
open SevenHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [11467, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 11468 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [11467, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 11468 tree0 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C327

namespace SevenHigh.RealSiblings.P13C328
open SevenHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [13183, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 13184 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [13183, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 13184 tree1 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C328

namespace SevenHigh.RealSiblings.P13C330
open SevenHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [13723, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 13724 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [13723, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 13724 tree0 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C330

namespace SevenHigh.RealSiblings.P13C282
open SevenHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 2144 → False := by
  refine SevenHighStrong.sharpSound C [([16381, 13183, 11467, 8191, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 16382), ([18541, 13183, 11467, 8191, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 18542), ([16381, 11467, 8191, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 16382), ([18541, 11467, 8191, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 18542), ([13183, 8191, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 13184), ([13723, 8191, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 13724), ([15493, 8191, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 15494), ([16381, 8191, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 16382), ([18541, 8191, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 18542), ([9343, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 9344), ([11467, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 11468), ([13183, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 13184), ([13723, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 13724)] ?_ 64 [2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 2144 tree14 checked
  intro A B h hs
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with h300 | h302 | h303 | h305 | h306 | h315 | h319 | h320 | h322 | h323 | h327 | h328 | h330
  · rcases h300 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C300.excluded C hs
  · rcases h302 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C302.excluded C hs
  · rcases h303 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C303.excluded C hs
  · rcases h305 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C305.excluded C hs
  · rcases h306 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C306.excluded C hs
  · rcases h315 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C315.excluded C hs
  · rcases h319 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C319.excluded C hs
  · rcases h320 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C320.excluded C hs
  · rcases h322 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C322.excluded C hs
  · rcases h323 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C323.excluded C hs
  · rcases h327 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C327.excluded C hs
  · rcases h328 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C328.excluded C hs
  · rcases h330 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C330.excluded C hs

end SevenHigh.RealSiblings.P13C282

namespace SevenHigh.RealSiblings.P13C331
open SevenHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [8191, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 8192 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [8191, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 8192 tree4 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C331

namespace SevenHigh.RealSiblings.P13C338
open SevenHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [9343, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 9344 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [9343, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 9344 tree0 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C338

namespace SevenHigh.RealSiblings.P13C339
open SevenHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [9781, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 9782 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [9781, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 9782 tree0 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C339

namespace SevenHigh.RealSiblings.P13C340
open SevenHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [487, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 488 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [487, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 488 tree0 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C340

namespace SevenHigh.RealSiblings.P13C341
open SevenHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [127, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 128 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [127, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 128 tree0 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C341

namespace SevenHigh.RealSiblings.P13C342
open SevenHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [103, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 104 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [103, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 104 tree1 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C342

namespace SevenHigh.RealSiblings.P13C344
open SevenHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [73, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 74 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [73, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 74 tree5 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C344

namespace SevenHigh.RealSiblings.P13C350
open SevenHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [103, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 104 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [103, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 104 tree1 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C350

namespace SevenHigh.RealSiblings.P13C352
open SevenHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [67, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 68 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [67, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 68 tree3 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C352

namespace SevenHigh.RealSiblings.P13C356
open SevenHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [73, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 74 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [73, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 74 tree1 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C356

namespace SevenHigh.RealSiblings.P13C358
open SevenHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [61, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 62 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [61, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 62 tree12 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C358

namespace SevenHigh.RealSiblings.P13C372
open SevenHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [67, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 68 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [67, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 68 tree2 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C372

namespace SevenHigh.RealSiblings.P13C375
open SevenHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [73, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 74 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [73, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 74 tree1 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C375

namespace SevenHigh.RealSiblings.P13C377
open SevenHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [47, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 48 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [47, 31, 19, 17, 13, 7, 5, 23, 137, 547] 48 tree3 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C377

namespace SevenHigh.RealSiblings.P13C381
open SevenHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [61, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 62 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [61, 31, 19, 17, 13, 7, 5, 23, 137, 547] 62 tree1 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C381

namespace SevenHigh.RealSiblings.P13C383
open SevenHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [37, 19, 17, 13, 7, 5, 23, 137, 547] [3] 38 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [37, 19, 17, 13, 7, 5, 23, 137, 547] 38 tree2 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C383

namespace SevenHigh.RealSiblings.P13C386
open SevenHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [29, 17, 13, 7, 5, 23, 137, 547] [3] 30 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [29, 17, 13, 7, 5, 23, 137, 547] 30 tree0 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C386

namespace SevenHigh.RealSiblings.P13C387
open SevenHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [31, 17, 13, 7, 5, 23, 137, 547] [3] 32 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [31, 17, 13, 7, 5, 23, 137, 547] 32 tree1 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C387

namespace SevenHigh.RealSiblings.P13C389
open SevenHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [19, 13, 7, 5, 23, 137, 547] [3] 20 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [19, 13, 7, 5, 23, 137, 547] 20 tree7 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C389

namespace SevenHigh.RealSiblings.P13C401
open SevenHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [29, 13, 7, 5, 23, 137, 547] [3] 30 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [29, 13, 7, 5, 23, 137, 547] 30 tree0 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C401

namespace SevenHigh.RealSiblings.P13C0
open SevenHigh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [13, 7, 5, 23, 137, 547] [3] 14 → False := by
  refine SevenHighStrong.sharpSound C [([499423, 68071, 16381, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 499424), ([524287, 68071, 16381, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 524288), ([770047, 68071, 16381, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 770048), ([1756483, 68071, 16381, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 1756484), ([131071, 16381, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 131072), ([272287, 16381, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 272288), ([34303, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 34304), ([50383, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 50384), ([68071, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 68072), ([16381, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 16382), ([34303, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 34304), ([50383, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 50384), ([15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 15608), ([16381, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 16382), ([26161, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 26162), ([9781, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 9782), ([13183, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 13184), ([13723, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 13724), ([15607, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 15608), ([16381, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 16382), ([18541, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 18542), ([9343, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 9344), ([9781, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 9782), ([13183, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 13184), ([13723, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 13724), ([15607, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 15608), ([2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 2144), ([8191, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 8192), ([9343, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 9344), ([9781, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 9782), ([487, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 488), ([127, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 128), ([103, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 104), ([73, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 74), ([103, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 104), ([67, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 68), ([73, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 74), ([61, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 62), ([67, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 68), ([73, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 74), ([47, 31, 19, 17, 13, 7, 5, 23, 137, 547], 48), ([61, 31, 19, 17, 13, 7, 5, 23, 137, 547], 62), ([37, 19, 17, 13, 7, 5, 23, 137, 547], 38), ([29, 17, 13, 7, 5, 23, 137, 547], 30), ([31, 17, 13, 7, 5, 23, 137, 547], 32), ([19, 13, 7, 5, 23, 137, 547], 20), ([29, 13, 7, 5, 23, 137, 547], 30)] ?_ 64 [13, 7, 5, 23, 137, 547] 14 tree17 checked
  intro A B h hs
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with h18 | h38 | h55 | h56 | h57 | h81 | h82 | h83 | h84 | h85 | h89 | h90 | h91 | h199 | h205 | h206 | h219 | h244 | h255 | h264 | h267 | h268 | h273 | h275 | h279 | h280 | h282 | h331 | h338 | h339 | h340 | h341 | h342 | h344 | h350 | h352 | h356 | h358 | h372 | h375 | h377 | h381 | h383 | h386 | h387 | h389 | h401
  · rcases h18 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C18.excluded C hs
  · rcases h38 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C38.excluded C hs
  · rcases h55 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C55.excluded C hs
  · rcases h56 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C56.excluded C hs
  · rcases h57 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C57.excluded C hs
  · rcases h81 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C81.excluded C hs
  · rcases h82 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C82.excluded C hs
  · rcases h83 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C83.excluded C hs
  · rcases h84 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C84.excluded C hs
  · rcases h85 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C85.excluded C hs
  · rcases h89 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C89.excluded C hs
  · rcases h90 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C90.excluded C hs
  · rcases h91 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C91.excluded C hs
  · rcases h199 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C199.excluded C hs
  · rcases h205 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C205.excluded C hs
  · rcases h206 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C206.excluded C hs
  · rcases h219 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C219.excluded C hs
  · rcases h244 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C244.excluded C hs
  · rcases h255 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C255.excluded C hs
  · rcases h264 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C264.excluded C hs
  · rcases h267 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C267.excluded C hs
  · rcases h268 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C268.excluded C hs
  · rcases h273 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C273.excluded C hs
  · rcases h275 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C275.excluded C hs
  · rcases h279 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C279.excluded C hs
  · rcases h280 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C280.excluded C hs
  · rcases h282 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C282.excluded C hs
  · rcases h331 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C331.excluded C hs
  · rcases h338 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C338.excluded C hs
  · rcases h339 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C339.excluded C hs
  · rcases h340 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C340.excluded C hs
  · rcases h341 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C341.excluded C hs
  · rcases h342 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C342.excluded C hs
  · rcases h344 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C344.excluded C hs
  · rcases h350 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C350.excluded C hs
  · rcases h352 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C352.excluded C hs
  · rcases h356 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C356.excluded C hs
  · rcases h358 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C358.excluded C hs
  · rcases h372 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C372.excluded C hs
  · rcases h375 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C375.excluded C hs
  · rcases h377 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C377.excluded C hs
  · rcases h381 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C381.excluded C hs
  · rcases h383 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C383.excluded C hs
  · rcases h386 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C386.excluded C hs
  · rcases h387 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C387.excluded C hs
  · rcases h389 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C389.excluded C hs
  · rcases h401 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C401.excluded C hs

end SevenHigh.RealSiblings.P13C0
end

section
/- Research assembly for H3 of the next-prime split by @alanaut24.
The W43 linked checker must be built with all 97 archived P13 data modules.
The decimal constant in the support bridge restores 23, 137 and 547. -/
namespace MathFleet.W99

theorem leaf13 :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3_H3_R2.H3 := by
  intro a P _ha hlarge hP E _floor hmod hcover hnext
  have ha : 256 ≤ a := Nat.le_trans (by decide : 256 ≤ 2 ^ 80) (Nat.le_of_lt hlarge)
  have hodd : a % 2 = 1 := by omega
  obtain ⟨C, st⟩ := odd_next_thirteen ha hodd hP E hcover hnext
  exact SevenHigh.RealSiblings.P13C0.excluded C st

end MathFleet.W99
end

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3_H3_R2.H3 := MathFleet.W99.leaf13
