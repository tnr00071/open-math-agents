import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H4_R1_H3_R1_H1_R1
import Mathlib

/-!
Proof of `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R3.H3.R1.H4.R1.H3.R1.H1.R1.H3`:
No prime support `U` containing `{5, 7, 11, 13, 31, 43}` with `17, 19, 23, 29, 137, 547 ∉ U`
and either `47 ∈ U` or `59 ∉ U ∧ {61, 79, 103, 127} ⊆ U` satisfies
`∏ (p + 1) ∣ 2^a * 3^3 * ∏ p` in the abundance window `[459/256 * (1 - 2^-90), 459/256)`.
Proved via universal forest-peeling, exact Mersenne-gap lower bounds `nextMers`, Bernoulli
linearization, and a bottom-up chunked kernel-verified Graham search.
-/

namespace OMA.P_L136_H3

open Finset

private def forceNat {α : Type} (x : ℕ) (k : ℕ → α) : α :=
  match x with
  | 0 => k 0
  | Nat.succ m => k (Nat.succ m)

private lemma forceNat_eq {α : Type} (x : ℕ) (k : ℕ → α) : forceNat x k = k x := by
  cases x <;> rfl

private lemma blt_false_of_le {a b : ℕ} (h : a ≤ b) : Nat.blt b a = false :=
  Bool.eq_false_iff.mpr (fun hm => Nat.not_lt.mpr h (Nat.blt_eq.mp hm))

private lemma ble_false_of_lt {a b : ℕ} (h : a < b) : Nat.ble b a = false :=
  Bool.eq_false_iff.mpr (fun hm => Nat.not_le.mpr h (Nat.ble_eq.mp hm))

private lemma nat_add_eq (a b : ℕ) : Nat.add a b = a + b := rfl
private lemma nat_sub_eq (a b : ℕ) : Nat.sub a b = a - b := rfl
private lemma nat_mul_eq (a b : ℕ) : Nat.mul a b = a * b := rfl
private lemma nat_div_eq (a b : ℕ) : Nat.div a b = a / b := rfl

private inductive DivTree where
  | tip : DivTree
  | node (k d : ℕ) (l r : DivTree) : DivTree

private def DivTree.lookup : DivTree → ℕ → ℕ
  | .tip, _ => 0
  | .node k d l r, x =>
    match Nat.beq x k with
    | true => d
    | false =>
      match Nat.blt x k with
      | true => l.lookup x
      | false => r.lookup x

set_option maxRecDepth 20000 in
private def compTreeA : DivTree :=
  (.node 9750093853 193 (.node 323747653 107 (.node 27828223 3049 (.node 3059887 71 (.node 616831 109 (.node 96127 97 (.node 20191 61 (.node 10237 29 (.node 6583 29 (.node 3007 31 (.node 2077 31 (.node 2059 29 .tip .tip) .tip) (.node 4897 59 (.node 3901 47 .tip .tip) .tip)) (.node 8083 59 (.node 7807 37 (.node 7519 73 .tip .tip) .tip) (.node 8137 79 .tip .tip))) (.node 13303 53 (.node 12013 41 (.node 11653 43 (.node 10921 67 .tip .tip) .tip) (.node 13207 47 (.node 12031 53 .tip .tip) .tip)) (.node 16459 109 (.node 15871 59 (.node 15853 83 .tip .tip) .tip) (.node 17887 31 .tip .tip)))) (.node 62431 149 (.node 35743 31 (.node 32551 43 (.node 26623 79 (.node 20221 73 .tip .tip) .tip) (.node 32863 59 (.node 32761 181 .tip .tip) .tip)) (.node 54343 31 (.node 54007 53 (.node 40951 31 .tip .tip) .tip) (.node 60079 73 .tip .tip))) (.node 79501 107 (.node 65623 137 (.node 65077 59 (.node 64681 71 .tip .tip) .tip) (.node 78103 83 (.node 75763 239 .tip .tip) .tip)) (.node 88063 83 (.node 80887 47 (.node 80383 31 .tip .tip) .tip) (.node 95503 43 .tip .tip))))) (.node 262753 103 (.node 170623 97 (.node 129343 211 (.node 105463 263 (.node 104647 227 (.node 104641 269 .tip .tip) .tip) (.node 118627 313 (.node 105631 73 .tip .tip) .tip)) (.node 163831 173 (.node 156181 47 (.node 141727 239 .tip .tip) .tip) (.node 167527 233 .tip .tip))) (.node 216031 349 (.node 202903 331 (.node 186463 199 (.node 174751 37 .tip .tip) .tip) (.node 206257 239 (.node 204661 103 .tip .tip) .tip)) (.node 253663 29 (.node 250603 131 (.node 220117 43 .tip .tip) .tip) (.node 260311 163 .tip .tip)))) (.node 440233 193 (.node 327637 47 (.node 308257 281 (.node 307927 71 (.node 286207 503 .tip .tip) .tip) (.node 320503 79 (.node 311671 227 .tip .tip) .tip)) (.node 384511 29 (.node 353281 401 (.node 341161 41 .tip .tip) .tip) (.node 430687 83 .tip .tip))) (.node 507391 67 (.node 474631 521 (.node 474511 83 (.node 470563 569 .tip .tip) .tip) (.node 475261 31 (.node 475231 41 .tip .tip) .tip)) (.node 525823 191 (.node 520831 31 (.node 516601 359 .tip .tip) .tip) (.node 566221 137 .tip .tip)))))) (.node 1480057 859 (.node 999301 181 (.node 811543 173 (.node 699781 37 (.node 654463 193 (.node 647167 37 (.node 641023 137 .tip .tip) .tip) (.node 681721 31 (.node 655327 67 .tip .tip) .tip)) (.node 706567 73 (.node 706471 41 (.node 704383 43 .tip .tip) .tip) (.node 731473 43 .tip .tip))) (.node 845023 83 (.node 824407 59 (.node 818647 41 (.node 816583 193 .tip .tip) .tip) (.node 832651 109 (.node 825031 263 .tip .tip) .tip)) (.node 869503 43 (.node 862837 29 (.node 845311 887 .tip .tip) .tip) (.node 998911 967 .tip .tip)))) (.node 1249663 149 (.node 1041247 67 (.node 1015543 211 (.node 999421 53 (.node 999391 97 .tip .tip) .tip) (.node 1041037 307 (.node 1015621 683 .tip .tip) .tip)) (.node 1135543 101 (.node 1133617 53 (.node 1053277 877 .tip .tip) .tip) (.node 1249453 37 .tip .tip))) (.node 1364647 103 (.node 1294207 53 (.node 1292287 653 (.node 1286143 757 .tip .tip) .tip) (.node 1342903 29 (.node 1340137 571 .tip .tip) .tip)) (.node 1413127 683 (.node 1398013 173 (.node 1364863 43 .tip .tip) .tip) (.node 1413151 223 .tip .tip))))) (.node 2031607 587 (.node 1690111 701 (.node 1544581 61 (.node 1528063 37 (.node 1491901 73 (.node 1480123 97 .tip .tip) .tip) (.node 1540093 271 (.node 1539907 167 .tip .tip) .tip)) (.node 1674367 547 (.node 1623121 43 (.node 1620727 277 .tip .tip) .tip) (.node 1687423 29 .tip .tip))) (.node 1998481 37 (.node 1739263 1069 (.node 1721977 197 (.node 1703623 509 .tip .tip) .tip) (.node 1901047 41 (.node 1901023 37 .tip .tip) .tip)) (.node 2014981 97 (.node 2004643 59 (.node 1998847 991 .tip .tip) .tip) (.node 2031583 1051 .tip .tip)))) (.node 2481463 1217 (.node 2289241 337 (.node 2096767 233 (.node 2083327 101 (.node 2080513 71 .tip .tip) .tip) (.node 2269741 569 (.node 2177863 101 .tip .tip) .tip)) (.node 2462113 31 (.node 2422003 223 (.node 2289631 839 .tip .tip) .tip) (.node 2467327 73 .tip .tip))) (.node 2799127 599 (.node 2498911 317 (.node 2493181 1447 (.node 2483101 769 .tip .tip) .tip) (.node 2588197 313 (.node 2530291 79 .tip .tip) .tip)) (.node 2983423 53 (.node 2980927 487 (.node 2825887 1129 .tip .tip) .tip) (.node 2983807 59 .tip .tip))))))) (.node 10485247 127 (.node 5652607 2099 (.node 4164151 773 (.node 3451351 47 (.node 3315313 197 (.node 3246247 127 (.node 3241261 47 (.node 3080191 31 .tip .tip) .tip) (.node 3297631 1801 (.node 3272281 47 .tip .tip) .tip)) (.node 3444127 29 (.node 3381247 1069 (.node 3379213 251 .tip .tip) .tip) (.node 3445417 71 .tip .tip))) (.node 4058623 1367 (.node 3997687 317 (.node 3802111 113 (.node 3517951 139 .tip .tip) .tip) (.node 4030471 857 (.node 4027423 43 .tip .tip) .tip)) (.node 4134103 1373 (.node 4106671 1291 (.node 4063231 1567 .tip .tip) .tip) (.node 4160773 113 .tip .tip)))) (.node 4965703 79 (.node 4535287 1091 (.node 4193767 41 (.node 4164991 181 (.node 4164757 31 .tip .tip) .tip) (.node 4431751 29 (.node 4355641 137 .tip .tip) .tip)) (.node 4934497 719 (.node 4576573 2017 (.node 4575223 89 .tip .tip) .tip) (.node 4949767 457 .tip .tip))) (.node 5109001 1879 (.node 5002303 373 (.node 4980061 919 (.node 4966207 41 .tip .tip) .tip) (.node 5108743 673 (.node 5005183 313 .tip .tip) .tip)) (.node 5458591 709 (.node 5417311 1523 (.node 5368807 71 .tip .tip) .tip) (.node 5593927 433 .tip .tip))))) (.node 8011243 83 (.node 6760063 191 (.node 6159631 1607 (.node 5961847 37 (.node 5961103 61 (.node 5920231 821 .tip .tip) .tip) (.node 6119023 37 (.node 5967607 463 .tip .tip) .tip)) (.node 6725713 877 (.node 6600151 89 (.node 6492901 61 .tip .tip) .tip) (.node 6732853 37 .tip .tip))) (.node 7295401 37 (.node 6890941 257 (.node 6887911 107 (.node 6814903 953 .tip .tip) .tip) (.node 7035487 29 (.node 6902617 97 .tip .tip) .tip)) (.node 7603711 31 (.node 7529023 1193 (.node 7473187 619 .tip .tip) .tip) (.node 7990783 59 .tip .tip)))) (.node 9069901 89 (.node 8387551 137 (.node 8267191 211 (.node 8059927 151 (.node 8053831 31 .tip .tip) .tip) (.node 8324977 127 (.node 8268181 1181 .tip .tip) .tip)) (.node 8778277 269 (.node 8413183 31 (.node 8388607 47 .tip .tip) .tip) (.node 8862277 37 .tip .tip))) (.node 10020991 619 (.node 9157537 37 (.node 9156991 647 (.node 9070591 29 .tip .tip) .tip) (.node 9932407 109 (.node 9929407 131 .tip .tip) .tip)) (.node 10287103 83 (.node 10256383 59 (.node 10176223 137 .tip .tip) .tip) (.node 10352791 31 .tip .tip)))))) (.node 19858807 199 (.node 13524991 29 (.node 12338377 43 (.node 11187871 101 (.node 10907551 113 (.node 10743463 509 (.node 10721791 419 .tip .tip) .tip) (.node 11182081 29 (.node 10917097 2087 .tip .tip) .tip)) (.node 12239551 1459 (.node 11923711 733 (.node 11270143 31 .tip .tip) .tip) (.node 12318511 43 .tip .tip))) (.node 13192183 1039 (.node 13065343 389 (.node 12984997 137 (.node 12965023 1223 .tip .tip) .tip) (.node 13098367 53 (.node 13089127 41 .tip .tip) .tip)) (.node 13451587 59 (.node 13443691 37 (.node 13200511 181 .tip .tip) .tip) (.node 13516861 2113 .tip .tip)))) (.node 16553023 37 (.node 14464873 233 (.node 13775737 2099 (.node 13674343 683 (.node 13631461 557 .tip .tip) .tip) (.node 13826047 181 (.node 13781671 631 .tip .tip) .tip)) (.node 16119601 41 (.node 15208447 937 (.node 15089443 3533 .tip .tip) .tip) (.node 16129513 67 .tip .tip))) (.node 17421793 101 (.node 16775071 1447 (.node 16659967 53 (.node 16646143 113 .tip .tip) .tip) (.node 16777087 71 (.node 16775167 1531 .tip .tip) .tip)) (.node 19849201 83 (.node 19799047 181 (.node 17727007 401 .tip .tip) .tip) (.node 19858801 41 .tip .tip))))) (.node 24608767 89 (.node 21439687 37 (.node 20436007 59 (.node 20242147 3307 (.node 19991263 2617 (.node 19920247 89 .tip .tip) .tip) (.node 20352511 283 (.node 20344381 151 .tip .tip) .tip)) (.node 20510263 239 (.node 20503543 2357 (.node 20503423 79 .tip .tip) .tip) (.node 20578303 2351 .tip .tip))) (.node 22544383 41 (.node 21835903 41 (.node 21834367 47 (.node 21442207 911 .tip .tip) .tip) (.node 22364191 29 (.node 21839527 1289 .tip .tip) .tip)) (.node 23862463 43 (.node 22610431 47 (.node 22610047 1423 .tip .tip) .tip) (.node 23871487 3079 .tip .tip)))) (.node 26863303 229 (.node 26385157 29 (.node 25931263 47 (.node 24641503 29 (.node 24638527 43 .tip .tip) .tip) (.node 26384383 659 (.node 26190133 31 .tip .tip) .tip)) (.node 26685283 751 (.node 26644861 61 (.node 26400607 1123 .tip .tip) .tip) (.node 26789887 37 .tip .tip))) (.node 27259621 4007 (.node 26968063 643 (.node 26903551 37 (.node 26887297 127 .tip .tip) .tip) (.node 27259543 53 (.node 27000703 157 .tip .tip) .tip)) (.node 27564007 29 (.node 27552991 397 (.node 27262897 59 .tip .tip) .tip) (.node 27564013 41 .tip .tip)))))))) (.node 106702951 41 (.node 55102951 1213 (.node 39703423 1531 (.node 33318253 47 (.node 32254861 37 (.node 30416863 1277 (.node 30179263 139 (.node 30179167 1549 (.node 28141951 331 .tip .tip) .tip) (.node 30414847 1483 (.node 30376447 43 .tip .tip) .tip)) (.node 32074303 103 (.node 31913983 139 (.node 30718903 577 .tip .tip) .tip) (.node 32215327 71 .tip .tip))) (.node 33112063 3299 (.node 33059623 29 (.node 32505721 37 (.node 32473087 37 .tip .tip) .tip) (.node 33072727 113 (.node 33062023 877 .tip .tip) .tip)) (.node 33288223 887 (.node 33208507 1289 (.node 33118207 2357 .tip .tip) .tip) (.node 33318037 709 .tip .tip)))) (.node 36336007 199 (.node 35449543 41 (.node 33554431 31 (.node 33550303 29 (.node 33550207 761 .tip .tip) .tip) (.node 34845133 263 (.node 33646573 53 .tip .tip) .tip)) (.node 35465137 1091 (.node 35453983 73 (.node 35453911 1861 .tip .tip) .tip) (.node 36231751 5927 .tip .tip))) (.node 38747173 41 (.node 36627901 3259 (.node 36348343 47 (.node 36336031 103 .tip .tip) .tip) (.node 36634111 439 (.node 36627967 59 .tip .tip) .tip)) (.node 39347647 499 (.node 38776477 4919 (.node 38761201 167 .tip .tip) .tip) (.node 39657283 2579 .tip .tip))))) (.node 48958141 37 (.node 42950377 37 (.node 40083583 103 (.node 39770557 197 (.node 39729631 31 (.node 39727837 71 .tip .tip) .tip) (.node 39890911 313 (.node 39830143 367 .tip .tip) .tip)) (.node 41940991 41 (.node 40811557 47 (.node 40484671 41 .tip .tip) .tip) (.node 42887167 31 .tip .tip))) (.node 45088423 1213 (.node 44736511 2731 (.node 43294807 173 (.node 42950461 1109 .tip .tip) .tip) (.node 44791423 37 (.node 44764633 47 .tip .tip) .tip)) (.node 48936211 269 (.node 47742787 29 (.node 47742223 107 .tip .tip) .tip) (.node 48938653 61 .tip .tip)))) (.node 53045023 71 (.node 51939967 191 (.node 49276867 607 (.node 49274047 37 (.node 48958207 31 .tip .tip) .tip) (.node 49426183 31 (.node 49283071 3659 .tip .tip) .tip)) (.node 52762111 37 (.node 52356511 6899 (.node 51939991 139 .tip .tip) .tip) (.node 52802047 97 .tip .tip))) (.node 53805727 601 (.node 53726521 59 (.node 53579521 443 (.node 53289727 1607 .tip .tip) .tip) (.node 53797327 127 (.node 53774767 1153 .tip .tip) .tip)) (.node 54090061 211 (.node 54067423 59 (.node 53807077 2053 .tip .tip) .tip) (.node 54519217 29 .tip .tip)))))) (.node 77522407 113 (.node 66236263 2017 (.node 64081867 31 (.node 60742783 197 (.node 55304191 3613 (.node 55221631 113 (.node 55127551 131 .tip .tip) .tip) (.node 60358273 41 (.node 56273677 71 .tip .tip) .tip)) (.node 61427581 1063 (.node 60833791 41 (.node 60752863 73 .tip .tip) .tip) (.node 63832063 47 .tip .tip))) (.node 64503553 367 (.node 64138453 1283 (.node 64131961 53 (.node 64089763 613 .tip .tip) .tip) (.node 64438783 29 (.node 64430623 197 .tip .tip) .tip)) (.node 66099223 31 (.node 65011327 83 (.node 64987063 53 .tip .tip) .tip) (.node 66145663 461 .tip .tip)))) (.node 70226017 2161 (.node 66636517 73 (.node 66599821 3617 (.node 66576193 61 (.node 66236383 43 .tip .tip) .tip) (.node 66636511 6571 (.node 66636127 71 .tip .tip) .tip)) (.node 67100287 29 (.node 67096573 397 (.node 66639871 8059 .tip .tip) .tip) (.node 69789457 29 .tip .tip))) (.node 72653143 4993 (.node 72559231 71 (.node 71997823 1031 (.node 70907797 2137 .tip .tip) .tip) (.node 72631807 167 (.node 72564607 43 .tip .tip) .tip)) (.node 72696823 29 (.node 72696703 43 (.node 72683623 31 .tip .tip) .tip) (.node 73255807 41 .tip .tip))))) (.node 82829311 463 (.node 80036863 59 (.node 79435231 6067 (.node 79196287 1913 (.node 78855967 137 (.node 78695041 37 .tip .tip) .tip) (.node 79425193 31 (.node 79396831 59 .tip .tip) .tip)) (.node 79786183 241 (.node 79540861 37 (.node 79459327 2411 .tip .tip) .tip) (.node 79917127 29 .tip .tip))) (.node 81106513 193 (.node 80084887 61 (.node 80084863 29 (.node 80070301 2999 .tip .tip) .tip) (.node 80969257 5237 (.node 80937001 31 .tip .tip) .tip)) (.node 82826917 4813 (.node 81745063 61 (.node 81410047 29 .tip .tip) .tip) (.node 82827391 157 .tip .tip)))) (.node 90440191 373 (.node 89456701 7951 (.node 87325087 1801 (.node 86668831 8971 (.node 86589361 37 .tip .tip) .tip) (.node 87358111 103 (.node 87326461 673 .tip .tip) .tip)) (.node 90166441 2137 (.node 89462101 211 (.node 89456767 1033 .tip .tip) .tip) (.node 90177277 113 .tip .tip))) (.node 98565391 487 (.node 98417047 2731 (.node 95389561 271 (.node 93613087 31 .tip .tip) .tip) (.node 98553547 167 (.node 98548063 127 .tip .tip) .tip)) (.node 104779063 3989 (.node 104699761 67 (.node 103879807 1373 .tip .tip) .tip) (.node 105746803 2971 .tip .tip))))))) (.node 190904173 967 (.node 145092097 6229 (.node 129892351 227 (.node 110212093 29 (.node 108167167 709 (.node 107611423 239 (.node 107594467 2243 (.node 107187433 43 .tip .tip) .tip) (.node 108134911 89 (.node 107614207 149 .tip .tip) .tip)) (.node 110205817 251 (.node 109394407 2129 (.node 109038463 29 .tip .tip) .tip) (.node 110211967 43 .tip .tip))) (.node 120716653 1997 (.node 111292513 127 (.node 110256127 347 (.node 110255071 29 .tip .tip) .tip) (.node 120509503 8713 (.node 119571007 73 .tip .tip) .tip)) (.node 128287231 79 (.node 127663153 349 (.node 121473553 37 .tip .tip) .tip) (.node 129005581 173 .tip .tip)))) (.node 133249537 79 (.node 132290911 101 (.node 129990583 37 (.node 129989623 2239 (.node 129972223 373 .tip .tip) .tip) (.node 131389627 37 (.node 130022911 577 .tip .tip) .tip)) (.node 132472201 439 (.node 132436417 29 (.node 132424003 12893 .tip .tip) .tip) (.node 133168897 109 .tip .tip))) (.node 134610943 337 (.node 134200831 41 (.node 134193151 1381 (.node 133272151 1021 .tip .tip) .tip) (.node 134216701 31 (.node 134216671 229 .tip .tip) .tip)) (.node 143995441 61 (.node 143995393 263 (.node 134809357 127 .tip .tip) .tip) (.node 144927007 29 .tip .tip))))) (.node 167542783 61 (.node 157390591 563 (.node 145393663 1759 (.node 145366993 89 (.node 145341367 59 (.node 145306201 79 .tip .tip) .tip) (.node 145393447 491 (.node 145367143 7057 .tip .tip) .tip)) (.node 146538463 37 (.node 146511487 31 (.node 146450431 127 .tip .tip) .tip) (.node 155106001 83 .tip .tip))) (.node 164626117 269 (.node 162745927 43 (.node 159351757 487 (.node 158392567 53 .tip .tip) .tip) (.node 164380543 61 (.node 162755071 3539 .tip .tip) .tip)) (.node 165674941 29 (.node 165654583 29 (.node 165644671 37 .tip .tip) .tip) (.node 165675007 173 .tip .tip)))) (.node 179005951 29 (.node 178913311 59 (.node 173337727 29 (.node 173288197 67 (.node 171537577 11779 .tip .tip) .tip) (.node 174717943 5197 (.node 174650143 1301 .tip .tip) .tip)) (.node 178945783 113 (.node 178913407 89 (.node 178913341 617 .tip .tip) .tip) (.node 178946023 37 .tip .tip))) (.node 180880927 4463 (.node 179166103 4451 (.node 179164543 1123 (.node 179163703 2297 .tip .tip) .tip) (.node 180332797 31 (.node 180332023 53 .tip .tip) .tip)) (.node 190896703 647 (.node 189265051 6271 (.node 187214161 12437 .tip .tip) .tip) (.node 190899523 409 .tip .tip)))))) (.node 233452861 541 (.node 213546733 317 (.node 209045503 233 (.node 196868641 5351 (.node 195744847 53 (.node 194278393 2711 (.node 190963711 12107 .tip .tip) .tip) (.node 195832597 47 (.node 195807943 397 .tip .tip) .tip)) (.node 207440767 113 (.node 205443871 6043 (.node 197131723 83 .tip .tip) .tip) (.node 207759967 79 .tip .tip))) (.node 211207957 29 (.node 209481457 37 (.node 209426047 11471 (.node 209399527 1873 .tip .tip) .tip) (.node 211157761 617 (.node 211074943 433 .tip .tip) .tip)) (.node 213403921 151 (.node 211755391 1931 (.node 211208191 83 .tip .tip) .tip) (.node 213546181 1151 .tip .tip)))) (.node 218063863 2503 (.node 215744383 101 (.node 215222911 9001 (.node 215188747 1093 (.node 214318087 13963 .tip .tip) .tip) (.node 215228311 41 (.node 215228071 31 .tip .tip) .tip)) (.node 216399871 31 (.node 216373447 37 (.node 216269791 29 .tip .tip) .tip) (.node 217932823 313 .tip .tip))) (.node 220472191 73 (.node 218077183 14639 (.node 218076973 3229 (.node 218076871 1307 .tip .tip) .tip) (.node 220413097 5281 (.node 220373137 71 .tip .tip) .tip)) (.node 221132551 109 (.node 220886527 3967 (.node 220506751 31 .tip .tip) .tip) (.node 222585343 5437 .tip .tip))))) (.node 264896167 193 (.node 258011167 773 (.node 254589787 41 (.node 241025023 293 (.node 240915043 31 (.node 239141263 3659 .tip .tip) .tip) (.node 245710327 1697 (.node 242987551 499 .tip .tip) .tip)) (.node 256574431 53 (.node 256527847 7351 (.node 256359463 53 .tip .tip) .tip) (.node 257913631 167 .tip .tip))) (.node 262914991 2791 (.node 262826623 29 (.node 259948543 67 (.node 259752991 2153 .tip .tip) .tip) (.node 262827007 4523 (.node 262826743 23057 .tip .tip) .tip)) (.node 264463783 47 (.node 264381877 157 (.node 263149741 29 .tip .tip) .tip) (.node 264848383 113 .tip .tip)))) (.node 278757991 149 (.node 266305537 41 (.node 264945151 5189 (.node 264944893 211 (.node 264896383 43 .tip .tip) .tip) (.node 265665781 29 (.node 264945661 43 .tip .tip) .tip)) (.node 266546047 29 (.node 266544511 191 (.node 266337541 131 .tip .tip) .tip) (.node 266559487 661 .tip .tip))) (.node 310089631 109 (.node 290734183 509 (.node 290733733 13229 (.node 290682751 61 .tip .tip) .tip) (.node 292847647 47 (.node 290786911 883 .tip .tip) .tip)) (.node 319860733 151 (.node 319860223 421 (.node 317740831 18973 .tip .tip) .tip) (.node 320300863 1601 .tip .tip))))))))) (.node 2115617311 61 (.node 844299871 107 (.node 513042631 8623 (.node 394216447 311 (.node 349085521 41 (.node 326981503 43 (.node 325493821 281 (.node 323874367 97 (.node 323869291 41 (.node 323748013 41 .tip .tip) .tip) (.node 325491601 89 (.node 323877031 151 .tip .tip) .tip)) (.node 326492461 5639 (.node 325510111 41 (.node 325493887 353 .tip .tip) .tip) (.node 326976127 31 .tip .tip))) (.node 331309567 17327 (.node 329252863 29 (.node 328164223 151 (.node 328056823 307 .tip .tip) .tip) (.node 331309093 157 (.node 331307671 97 .tip .tip) .tip)) (.node 346358461 233 (.node 343783423 97 (.node 331317247 9067 .tip .tip) .tip) (.node 346675327 59 .tip .tip)))) (.node 381799423 109 (.node 355531927 37 (.node 349347133 167 (.node 349305343 131 (.node 349242391 67 .tip .tip) .tip) (.node 349405183 83 (.node 349349887 191 .tip .tip) .tip)) (.node 360710143 139 (.node 358331263 31 (.node 357892063 61 .tip .tip) .tip) (.node 374989123 4373 .tip .tip))) (.node 391665037 2293 (.node 391184383 8819 (.node 381847363 37 (.node 381844543 251 .tip .tip) .tip) (.node 391489591 571 (.node 391487251 31 .tip .tip) .tip)) (.node 391665661 41 (.node 391665247 241 (.node 391665151 811 .tip .tip) .tip) (.node 394216441 1543 .tip .tip))))) (.node 435945463 79 (.node 428638207 317 (.node 418851841 4721 (.node 414900223 61 (.node 394264063 367 (.node 394263823 37 .tip .tip) .tip) (.node 415519231 1069 (.node 415497223 2377 .tip .tip) .tip)) (.node 426940291 29 (.node 422415967 83 (.node 422149927 223 .tip .tip) .tip) (.node 427092871 727 .tip .tip))) (.node 432013303 31 (.node 431980543 71 (.node 430899817 37 (.node 429812863 4651 .tip .tip) .tip) (.node 432012487 53 (.node 432011263 47 .tip .tip) .tip)) (.node 432746911 79 (.node 432668671 191 (.node 432539647 227 .tip .tip) .tip) (.node 435945343 31 .tip .tip)))) (.node 470982103 1103 (.node 441020287 277 (.node 437577631 1409 (.node 436153951 277 (.node 436127743 409 .tip .tip) .tip) (.node 440826367 18367 (.node 437578753 487 .tip .tip) .tip)) (.node 441772711 37 (.node 441024127 37 (.node 441020413 631 .tip .tip) .tip) (.node 466905853 1129 .tip .tip))) (.node 486670147 31 (.node 481830463 1471 (.node 478284031 53 (.node 478069147 29 .tip .tip) .tip) (.node 486669823 199 (.node 481833343 83 .tip .tip) .tip)) (.node 512906551 83 (.node 512717923 127 (.node 509179387 227 .tip .tip) .tip) (.node 513042223 6827 .tip .tip)))))) (.node 651280381 34061 (.node 580473727 43 (.node 525653263 109 (.node 519569143 211 (.node 516022327 73 (.node 515835391 41 (.node 515834881 421 .tip .tip) .tip) (.node 519504001 1949 (.node 516144511 71 .tip .tip) .tip)) (.node 520091647 37 (.node 520091581 347 (.node 519833623 269 .tip .tip) .tip) (.node 525558133 1399 .tip .tip))) (.node 536803327 5197 (.node 529163647 47 (.node 528927463 1231 (.node 525653503 181 .tip .tip) .tip) (.node 533331943 3359 (.node 533011447 1747 .tip .tip) .tip)) (.node 567263911 263 (.node 561807937 2719 (.node 536870911 233 .tip .tip) .tip) (.node 575981767 31 .tip .tip)))) (.node 633522247 853 (.node 586045951 653 (.node 581365471 3947 (.node 580515127 29 (.node 580473853 31 .tip .tip) .tip) (.node 585801703 67 (.node 581468263 223 .tip .tip) .tip)) (.node 620423647 10223 (.node 609381151 73 (.node 586047487 3361 .tip .tip) .tip) (.node 630212353 41 .tip .tip))) (.node 635674111 1033 (.node 635254783 709 (.node 634516543 5783 (.node 633570271 1009 .tip .tip) .tip) (.node 635673601 43 (.node 635290321 71 .tip .tip) .tip)) (.node 648853921 521 (.node 647495311 113 (.node 640599283 31 .tip .tip) .tip) (.node 650987521 101 .tip .tip))))) (.node 763695103 239 (.node 687570943 41 (.node 662694973 43 (.node 657522433 47 (.node 656406697 5279 (.node 656392063 7583 .tip .tip) .tip) (.node 662634463 2003 (.node 662513161 20117 .tip .tip) .tip)) (.node 671055871 181 (.node 670171063 29 (.node 662699767 73 .tip .tip) .tip) (.node 686194687 7127 .tip .tip))) (.node 721418911 487 (.node 715784191 41 (.node 715653247 10333 (.node 711063601 367 .tip .tip) .tip) (.node 721414783 167 (.node 721332223 113 .tip .tip) .tip)) (.node 757887223 173 (.node 757633231 18713 (.node 723521401 179 .tip .tip) .tip) (.node 763116511 5749 .tip .tip)))) (.node 788432143 103 (.node 783331327 3061 (.node 763875583 2389 (.node 763853821 41 (.node 763714981 44041 .tip .tip) .tip) (.node 782979391 2351 (.node 782979157 47 .tip .tip) .tip)) (.node 787480423 103 (.node 787384447 571 (.node 787349503 53 .tip .tip) .tip) (.node 788384767 2521 .tip .tip))) (.node 829791223 25307 (.node 789656173 179 (.node 788529151 1171 (.node 788522947 37 .tip .tip) .tip) (.node 829763071 53 (.node 821775391 1129 .tip .tip) .tip)) (.node 837704191 241 (.node 833167393 431 (.node 831039871 109 .tip .tip) .tip) (.node 844197223 5449 .tip .tip))))))) (.node 1280589823 1553 (.node 1039007743 3343 (.node 875157253 53 (.node 860913247 619 (.node 853615687 1447 (.node 844831927 51827 (.node 844831831 193 (.node 844311751 43 .tip .tip) .tip) (.node 852635647 271 (.node 844832767 89 .tip .tip) .tip)) (.node 860754991 8147 (.node 859624351 29 (.node 853623613 29 .tip .tip) .tip) (.node 860756683 103 .tip .tip))) (.node 865288183 43 (.node 865079041 487 (.node 864026623 6091 (.node 863855623 181 .tip .tip) .tip) (.node 865178893 1019 (.node 865079167 823 .tip .tip) .tip)) (.node 872412733 157 (.node 872303743 271 (.node 871784503 67 .tip .tip) .tip) (.node 872415223 547 .tip .tip)))) (.node 965733247 17359 (.node 956138041 727 (.node 882048511 3329 (.node 881652703 61 (.node 881647231 41 .tip .tip) .tip) (.node 941967043 2767 (.node 900378847 197 .tip .tip) .tip)) (.node 956567041 3613 (.node 956544187 883 (.node 956186047 73 .tip .tip) .tip) (.node 956567047 61 .tip .tip))) (.node 1030890493 12437 (.node 1026215263 113 (.node 1025814841 53 (.node 973336543 31 .tip .tip) .tip) (.node 1026457813 29 (.node 1026297823 37 .tip .tip) .tip)) (.node 1032056863 53 (.node 1031669767 24337 (.node 1031654527 1993 .tip .tip) .tip) (.node 1039006021 331 .tip .tip))))) (.node 1162937221 151 (.node 1065597151 37 (.node 1057808671 2531 (.node 1040183167 2063 (.node 1039793023 79 (.node 1039130887 5879 .tip .tip) .tip) (.node 1057494721 293 (.node 1051115707 577 .tip .tip) .tip)) (.node 1059780607 67 (.node 1058000893 53 (.node 1057854901 37 .tip .tip) .tip) (.node 1062663127 61 .tip .tip))) (.node 1073733631 8941 (.node 1073545183 1483 (.node 1066663903 31 (.node 1066237951 131 .tip .tip) .tip) (.node 1073733613 29 (.node 1073604607 43 .tip .tip) .tip)) (.node 1151965183 197 (.node 1134384991 68947 (.node 1076133943 29 .tip .tip) .tip) (.node 1162541767 307 .tip .tip)))) (.node 1172307967 829 (.node 1172092927 82699 (.node 1163149153 79 (.node 1163147647 1093 (.node 1162937473 6143 .tip .tip) .tip) (.node 1171603423 1187 (.node 1171257343 47 .tip .tip) .tip)) (.node 1172304613 29 (.node 1172094463 397 (.node 1172093311 2731 .tip .tip) .tip) (.node 1172307943 61 .tip .tip))) (.node 1270739671 2111 (.node 1240848031 53 (.node 1240847191 71 (.node 1240358527 41 .tip .tip) .tip) (.node 1270584463 5399 (.node 1270348927 15907 .tip .tip) .tip)) (.node 1270963711 5861 (.node 1270963327 31 (.node 1270891903 31 .tip .tip) .tip) (.node 1279442917 7699 .tip .tip)))))) (.node 1579312351 2267 (.node 1422118567 6271 (.node 1312067143 12227 (.node 1295508127 4327 (.node 1282686463 283 (.node 1281358207 401 (.node 1281196123 10459 .tip .tip) .tip) (.node 1294992121 59 (.node 1294992031 14533 .tip .tip) .tip)) (.node 1302556663 29 (.node 1302040447 227 (.node 1301975263 53 .tip .tip) .tip) (.node 1302560767 577 .tip .tip))) (.node 1325396263 71 (.node 1325268991 4397 (.node 1325026327 29 (.node 1312784383 29 .tip .tip) .tip) (.node 1325389951 20549 (.node 1325389633 107 .tip .tip) .tip)) (.node 1397398777 41 (.node 1397221303 59 (.node 1375133623 15193 .tip .tip) .tip) (.node 1397729791 29 .tip .tip)))) (.node 1526233153 79 (.node 1447067647 111493 (.node 1442663071 233 (.node 1424080183 41 (.node 1424079847 761 .tip .tip) .tip) (.node 1447047421 47 (.node 1446802681 13441 .tip .tip) .tip)) (.node 1526232991 367 (.node 1515242587 67 (.node 1497809407 7727 .tip .tip) .tip) (.node 1526233087 181 .tip .tip))) (.node 1574672767 997 (.node 1527501433 103 (.node 1527196543 257 (.node 1526234383 2851 .tip .tip) .tip) (.node 1564451023 29 (.node 1554418213 31 .tip .tip) .tip)) (.node 1576856767 103 (.node 1576769527 29 (.node 1574960887 7607 .tip .tip) .tip) (.node 1576865767 71 .tip .tip))))) (.node 1763393503 1621 (.node 1727605783 457 (.node 1675407367 4049 (.node 1643445511 139 (.node 1581638143 3617 (.node 1579312381 389 .tip .tip) .tip) (.node 1662079717 89 (.node 1662078973 71 .tip .tip) .tip)) (.node 1720792573 73 (.node 1708371487 83 (.node 1689665023 127 .tip .tip) .tip) (.node 1721511487 25951 .tip .tip))) (.node 1731185767 863 (.node 1730456821 349 (.node 1730357791 152441 (.node 1728049951 131 .tip .tip) .tip) (.node 1731185713 13729 (.node 1730987581 47 .tip .tip) .tip)) (.node 1750313527 37 (.node 1744830463 229 (.node 1731195673 7529 .tip .tip) .tip) (.node 1762974097 311 .tip .tip)))) (.node 2052430591 229 (.node 1927430143 10259 (.node 1912276591 83 (.node 1801084927 37 (.node 1764098047 47 .tip .tip) .tip) (.node 1913134087 41 (.node 1913133841 41 .tip .tip) .tip)) (.node 1944092671 3581 (.node 1928198143 41 (.node 1928152063 67 .tip .tip) .tip) (.node 2034853993 6733 .tip .tip))) (.node 2079469663 6131 (.node 2063826943 53 (.node 2063339527 47 (.node 2052595711 733 .tip .tip) .tip) (.node 2078016007 809 (.node 2064089311 43 .tip .tip) .tip)) (.node 2079834103 4021 (.node 2079588673 25463 (.node 2079586303 281 .tip .tip) .tip) (.node 2080366591 29 .tip .tip)))))))) (.node 5036482687 313 (.node 3350816767 613 (.node 2615841961 3229 (.node 2460754081 29 (.node 2147466751 31 (.node 2132354431 71 (.node 2118905323 1973 (.node 2116654591 1753 (.node 2116001791 29 .tip .tip) .tip) (.node 2130702367 61 (.node 2119169341 61 .tip .tip) .tip)) (.node 2147090431 7247 (.node 2133327871 3691 (.node 2133059317 41 .tip .tip) .tip) (.node 2147213311 71 .tip .tip))) (.node 2326298311 31 (.node 2325871903 41 (.node 2324899231 29 (.node 2153775103 29 .tip .tip) .tip) (.node 2326295263 307 (.node 2325874951 149 .tip .tip) .tip)) (.node 2344583167 11071 (.node 2344189951 199 (.node 2344185847 167 .tip .tip) .tip) (.node 2344611463 1033 .tip .tip)))) (.node 2542695193 53 (.node 2541926623 31 (.node 2518249471 67 (.node 2481696253 353 (.node 2481694591 3187 .tip .tip) .tip) (.node 2526462943 127 (.node 2521167391 881 .tip .tip) .tip)) (.node 2542527373 673 (.node 2542527367 523 (.node 2541928447 59 .tip .tip) .tip) (.node 2542694431 31 .tip .tip))) (.node 2603950087 71437 (.node 2589984127 37 (.node 2558417341 5879 (.node 2542696447 89 .tip .tip) .tip) (.node 2603934847 83 (.node 2589984223 1607 .tip .tip) .tip)) (.node 2611939711 52973 (.node 2605121527 193 (.node 2605056511 31 .tip .tip) .tip) (.node 2615808991 97 .tip .tip))))) (.node 2863136767 149 (.node 2770858561 79 (.node 2650800127 67 (.node 2625626791 59 (.node 2624436223 31 (.node 2623974103 37 .tip .tip) .tip) (.node 2625634303 170021 (.node 2625629287 10597 .tip .tip) .tip)) (.node 2749780183 331 (.node 2744276167 71 (.node 2680684543 43 .tip .tip) .tip) (.node 2750326783 23827 .tip .tip))) (.node 2844237127 311 (.node 2794799101 641 (.node 2794797727 59 (.node 2770858567 71 .tip .tip) .tip) (.node 2842266631 239 (.node 2795487103 29 .tip .tip) .tip)) (.node 2862616573 11393 (.node 2862614527 61 (.node 2862613471 1123 .tip .tip) .tip) (.node 2863136383 743 .tip .tip)))) (.node 3054466783 4457 (.node 3002173567 1609 (.node 2885152681 2927 (.node 2866657663 523 (.node 2866619263 41 .tip .tip) .tip) (.node 2885675647 179 (.node 2885312383 31 .tip .tip) .tip)) (.node 3052470271 5849 (.node 3052466167 26003 (.node 3052466047 53 .tip .tip) .tip) (.node 3054393343 257 .tip .tip))) (.node 3149537791 37 (.node 3129470983 47 (.node 3055419391 14897 (.node 3054778723 617 .tip .tip) .tip) (.node 3148821343 103 (.node 3131916631 2063 .tip .tip) .tip)) (.node 3154091791 941 (.node 3149922301 43 (.node 3149921791 1123 .tip .tip) .tip) (.node 3319052287 131 .tip .tip)))))) (.node 4103259367 61 (.node 3461971993 41023 (.node 3441572767 29 (.node 3410526421 103 (.node 3377201143 3769 (.node 3377199487 24197 (.node 3351914623 2053 .tip .tip) .tip) (.node 3388086271 479 (.node 3377247007 173 .tip .tip) .tip)) (.node 3416747743 28753 (.node 3414492481 37363 (.node 3410542591 347 .tip .tip) .tip) (.node 3429089407 41 .tip .tip))) (.node 3447198541 103 (.node 3443028991 83 (.node 3443022787 5081 (.node 3443019967 659 .tip .tip) .tip) (.node 3443653903 3677 (.node 3443566591 293 .tip .tip) .tip)) (.node 3461962087 29 (.node 3461955481 83 (.node 3461218303 59 .tip .tip) .tip) (.node 3461971231 137 .tip .tip)))) (.node 3562005877 109 (.node 3489234943 89 (.node 3462397951 37 (.node 3462371431 31 (.node 3462371281 59 .tip .tip) .tip) (.node 3489021847 4261 (.node 3487124743 41 .tip .tip) .tip)) (.node 3534184447 349 (.node 3525970207 67 (.node 3489654061 59 .tip .tip) .tip) (.node 3561365503 29 .tip .tip))) (.node 3826268191 461 (.node 3735246847 1367 (.node 3606269983 197 (.node 3601515391 64891 .tip .tip) .tip) (.node 3826268167 47 (.node 3826176751 109 .tip .tip) .tip)) (.node 4084504063 61 (.node 3893346271 2819 (.node 3854640703 8429 .tip .tip) .tip) (.node 4093509631 149 .tip .tip))))) (.node 4294443007 33601 (.node 4205227903 31 (.node 4156523551 83 (.node 4127719423 283 (.node 4123561951 487 (.node 4104340711 41 .tip .tip) .tip) (.node 4156047871 9371 (.node 4156024087 157 .tip .tip) .tip)) (.node 4204465087 2347 (.node 4160724991 67 (.node 4159698943 79 .tip .tip) .tip) (.node 4204468087 2239 .tip .tip))) (.node 4261404481 3931 (.node 4238336107 5431 (.node 4231234687 73 (.node 4230110047 787 .tip .tip) .tip) (.node 4239118327 89 (.node 4238344183 1259 .tip .tip) .tip)) (.node 4294418431 37 (.node 4264708837 37 (.node 4264091581 317 .tip .tip) .tip) (.node 4294436863 21407 .tip .tip)))) (.node 4651011751 41 (.node 4538099053 47 (.node 4306761313 223 (.node 4294967293 9241 (.node 4294959103 59 .tip .tip) .tip) (.node 4466839303 83 (.node 4307537881 29 .tip .tip) .tip)) (.node 4644121021 11593 (.node 4643790847 269 (.node 4538111293 17359 .tip .tip) .tip) (.node 4644121087 2953 .tip .tip))) (.node 4688373247 29 (.node 4687807591 503 (.node 4652596831 269 (.node 4651746943 29 .tip .tip) .tip) (.node 4688373223 1229 (.node 4688371711 233 .tip .tip) .tip)) (.node 4963388767 277 (.node 4961434111 179 (.node 4960257223 109 .tip .tip) .tip) (.node 4963392061 32381 .tip .tip))))))) (.node 6911688703 25097 (.node 5688474247 2203 (.node 5207901151 83 (.node 5085114823 29 (.node 5083850293 1283 (.node 5081397247 43 (.node 5042334823 317 (.node 5041682977 661 .tip .tip) .tip) (.node 5082958687 2521 (.node 5082035767 4519 .tip .tip) .tip)) (.node 5084776027 1321 (.node 5083856863 127 (.node 5083854847 79 .tip .tip) .tip) (.node 5085036337 43 .tip .tip))) (.node 5125400383 36467 (.node 5117771773 701 (.node 5090630407 317 (.node 5085388831 31 .tip .tip) .tip) (.node 5124813823 5749 (.node 5122340863 41 .tip .tip) .tip)) (.node 5179968511 8147 (.node 5179968223 27827 (.node 5179968127 6269 .tip .tip) .tip) (.node 5207865631 59 .tip .tip)))) (.node 5497648381 103 (.node 5300105311 53 (.node 5250620071 31 (.node 5249171383 1613 (.node 5207902207 277 .tip .tip) .tip) (.node 5268045823 53 (.node 5251258567 409 .tip .tip) .tip)) (.node 5361358861 101 (.node 5301598207 31 (.node 5301559807 331 .tip .tip) .tip) (.node 5489205247 31 .tip .tip))) (.node 5588885503 719 (.node 5585368297 569 (.node 5541719167 53 (.node 5500534783 719 .tip .tip) .tip) (.node 5588805631 379 (.node 5587878271 461 .tip .tip) .tip)) (.node 5589595111 29 (.node 5589553831 137 (.node 5588893663 3727 .tip .tip) .tip) (.node 5590919167 107 .tip .tip))))) (.node 6298795903 607 (.node 5788270591 387253 (.node 5733265381 41 (.node 5726265343 73 (.node 5726262613 2339 (.node 5725541761 106397 .tip .tip) .tip) (.node 5733263743 127 (.node 5726273023 11351 .tip .tip) .tip)) (.node 5771350951 149 (.node 5771345791 677 (.node 5770652287 293 .tip .tip) .tip) (.node 5787210727 31 .tip .tip))) (.node 6216908293 59 (.node 6061061791 5281 (.node 6060970351 17489 (.node 6000067921 5651 .tip .tip) .tip) (.node 6110040697 31 (.node 6104195311 197 .tip .tip) .tip)) (.node 6258950143 29 (.node 6258902203 37 (.node 6217672861 1693 .tip .tip) .tip) (.node 6265860343 163 .tip .tip)))) (.node 6754398943 1667 (.node 6648318871 47 (.node 6307463101 239 (.node 6307454143 149 (.node 6307078111 59 .tip .tip) .tip) (.node 6574203133 127 (.node 6308225023 577 .tip .tip) .tip)) (.node 6701629471 149 (.node 6665333011 83 (.node 6665331223 157 .tip .tip) .tip) (.node 6701630233 137 .tip .tip))) (.node 6832255741 139 (.node 6758655487 23053 (.node 6758655391 229 (.node 6757837111 2927 .tip .tip) .tip) (.node 6831419953 157 (.node 6828982981 313 .tip .tip) .tip)) (.node 6877005823 197 (.node 6833495551 103 (.node 6833485951 71 .tip .tip) .tip) (.node 6886046977 941 .tip .tip)))))) (.node 8319401983 353 (.node 7649104081 149 (.node 7053565933 5233 (.node 6978043903 67 (.node 6923950591 3691 (.node 6922698751 41 (.node 6912199807 37 .tip .tip) .tip) (.node 6975125503 43 (.node 6924743071 653 .tip .tip) .tip)) (.node 6979308541 50647 (.node 6979301887 1367 (.node 6979268503 3313 .tip .tip) .tip) (.node 7001263501 283 .tip .tip))) (.node 7203020557 25601 (.node 7056326623 47 (.node 7056324607 109 (.node 7053565951 33533 .tip .tip) .tip) (.node 7124025343 665113 (.node 7056386047 337 .tip .tip) .tip)) (.node 7466909551 59 (.node 7204339711 1009 (.node 7204338937 61 .tip .tip) .tip) (.node 7470491647 337 .tip .tip)))) (.node 8211662527 64921 (.node 7786715263 1583 (.node 7712741923 5861 (.node 7709287423 71 (.node 7652536351 337 .tip .tip) .tip) (.node 7786692607 67939 (.node 7712790751 31247 .tip .tip) .tip)) (.node 8207196211 163 (.node 8203486783 37 (.node 8169979903 89 .tip .tip) .tip) (.node 8210382463 137 .tip .tip))) (.node 8313045121 109 (.node 8253366271 269 (.node 8248160287 37 (.node 8247123967 31 .tip .tip) .tip) (.node 8258312191 9973 (.node 8256357247 41 .tip .tip) .tip)) (.node 8318289943 181 (.node 8317337983 61 (.node 8313106303 145007 .tip .tip) .tip) (.node 8319378181 101 .tip .tip))))) (.node 8589868927 761 (.node 8521265023 191 (.node 8462469247 97 (.node 8408930143 113 (.node 8408929987 29 (.node 8321466367 3089 .tip .tip) .tip) (.node 8458172641 857 (.node 8410464253 71 .tip .tip) .tip)) (.node 8476688383 12263 (.node 8475645547 1093 (.node 8465564473 1601 .tip .tip) .tip) (.node 8478236671 111317 .tip .tip))) (.node 8533287073 41 (.node 8521785343 29 (.node 8521777213 821 (.node 8521773151 2267 .tip .tip) .tip) (.node 8533245757 227 (.node 8529477631 157 .tip .tip) .tip)) (.node 8588869633 1447 (.node 8588296201 61 (.node 8533311433 12821 .tip .tip) .tip) (.node 8589867007 43 .tip .tip)))) (.node 9303493783 193 (.node 9286447957 59 (.node 8933674423 5231 (.node 8932997407 433 (.node 8613522943 6217 .tip .tip) .tip) (.node 9080302183 613 (.node 9076198111 163 .tip .tip) .tip)) (.node 9301847977 257 (.node 9299596927 109 (.node 9286554631 37 .tip .tip) .tip) (.node 9303492223 208519 .tip .tip))) (.node 9376742911 78191 (.node 9372827263 41 (.node 9305180767 61 (.node 9303493861 1489 .tip .tip) .tip) (.node 9376735231 61 .tip .tip)) (.node 9378332671 47 (.node 9376753663 71 (.node 9376743391 29 .tip .tip) .tip) (.node 9378391501 109 .tip .tip)))))))))) (.node 135820861927 61 (.node 34355412991 131 (.node 18756783007 79 (.node 13772115967 163 (.node 11538514303 66697 (.node 10420406641 8627 (.node 10249617871 29 (.node 10170777703 69779 (.node 10165853911 71 (.node 9926775247 293 (.node 9920523307 2557 .tip .tip) .tip) (.node 10170109471 4271 (.node 10167706621 953 .tip .tip) .tip)) (.node 10244685823 54851 (.node 10235543551 59 (.node 10170785791 67 .tip .tip) .tip) (.node 10244718403 199 .tip .tip))) (.node 10278984997 113 (.node 10250865661 10193 (.node 10250849647 17713 (.node 10249627543 22091 .tip .tip) .tip) (.node 10261490593 347 (.node 10261428223 13721 .tip .tip) .tip)) (.node 10415802367 61609 (.node 10364071021 97 (.node 10359932017 67 .tip .tip) .tip) (.node 10420225663 47 .tip .tip)))) (.node 10603200511 53 (.node 10502507167 103 (.node 10463367847 131 (.node 10463235967 43 (.node 10447758847 3169 .tip .tip) .tip) (.node 10501215103 181 (.node 10497818623 467 .tip .tip) .tip)) (.node 10602131713 53 (.node 10536008437 283447 (.node 10502517127 29 .tip .tip) .tip) (.node 10603196287 47 .tip .tip))) (.node 11170736701 53 (.node 10722737023 1583 (.node 10722707497 96757 (.node 10720774783 49927 .tip .tip) .tip) (.node 11083434253 53 (.node 11083434247 31 .tip .tip) .tip)) (.node 11450454013 139 (.node 11450453983 277 (.node 11179196407 41 .tip .tip) .tip) (.node 11452459351 173 .tip .tip))))) (.node 12614878207 409 (.node 12209863933 47 (.node 11542636543 5527 (.node 11540611063 58099 (.node 11540594437 194309 (.node 11539207681 43 .tip .tip) .tip) (.node 11542633447 29 (.node 11541299071 5647 .tip .tip) .tip)) (.node 12122122567 227 (.node 12114474373 4349 (.node 11576379391 48497 .tip .tip) .tip) (.node 12122131711 43487 .tip .tip))) (.node 12222009343 2729 (.node 12209881087 241 (.node 12209874883 3533 (.node 12209864671 79 .tip .tip) .tip) (.node 12220169281 1297 (.node 12220104703 2003 .tip .tip) .tip)) (.node 12527663503 103 (.node 12517876411 709 (.node 12515608003 1447 .tip .tip) .tip) (.node 12531720703 26161 .tip .tip)))) (.node 13507155583 37 (.node 13328996833 157 (.node 12616367167 311 (.node 12614926327 167 (.node 12614914303 53 .tip .tip) .tip) (.node 13148407807 463 (.node 12616370167 139 .tip .tip) .tip)) (.node 13411706983 26951 (.node 13331654143 4903 (.node 13330678303 157 .tip .tip) .tip) (.node 13411720183 1151 .tip .tip))) (.node 13662865063 97 (.node 13517324287 433 (.node 13514096767 229 (.node 13508701543 983 .tip .tip) .tip) (.node 13662089257 53 (.node 13572319447 53 .tip .tip) .tip)) (.node 13754011561 173 (.node 13716357631 24821 (.node 13701568351 971 .tip .tip) .tip) (.node 13766340043 1063 .tip .tip)))))) (.node 16337965183 419 (.node 13958536183 167 (.node 13845291871 168913 (.node 13824425983 19571 (.node 13788878197 701 (.node 13774611967 53 (.node 13774569343 59 .tip .tip) .tip) (.node 13824386431 88747 (.node 13821689983 29311 .tip .tip) .tip)) (.node 13842862303 503 (.node 13842338143 10177 (.node 13841266687 97 .tip .tip) .tip) (.node 13844611063 251 .tip .tip))) (.node 13950228493 41491 (.node 13849482841 31 (.node 13847884927 61 (.node 13847848351 313 .tip .tip) .tip) (.node 13849552183 55793 (.node 13849485127 359 .tip .tip) .tip)) (.node 13956926461 569 (.node 13956087391 109 (.node 13950255103 10939 .tip .tip) .tip) (.node 13958533471 269 .tip .tip)))) (.node 14112784381 61 (.node 14107148287 28927 (.node 14002394143 5903 (.node 13958643583 421 (.node 13958617087 4519 .tip .tip) .tip) (.node 14103880831 73 (.node 14103781777 1471 .tip .tip) .tip)) (.node 14112784297 53 (.node 14112776191 89 (.node 14112653311 31 .tip .tip) .tip) (.node 14112784351 263 .tip .tip))) (.node 15451717381 61357 (.node 15298208671 523 (.node 14248045183 199 (.node 14248009837 5273 .tip .tip) .tip) (.node 15304707007 28537 (.node 15298975261 31 .tip .tip) .tip)) (.node 15573444547 43 (.node 15573384703 83 (.node 15550152703 1223 .tip .tip) .tip) (.node 16289506693 229 .tip .tip))))) (.node 17043505663 251 (.node 16634612503 563 (.node 16624092193 37 (.node 16506472447 317 (.node 16420765183 97 (.node 16417362847 101 .tip .tip) .tip) (.node 16624076341 1223 (.node 16506714253 61 .tip .tip) .tip)) (.node 16626094207 9851 (.node 16624191487 67 (.node 16624096351 90931 .tip .tip) .tip) (.node 16633660543 937 .tip .tip))) (.node 16933289983 409 (.node 16817851327 13049 (.node 16642899967 18671 (.node 16634660101 29 .tip .tip) .tip) (.node 16920440191 643 (.node 16841583487 14851 .tip .tip) .tip)) (.node 16956473311 30763 (.node 16951242403 71 (.node 16950267007 8191 .tip .tip) .tip) (.node 17043473143 193 .tip .tip)))) (.node 17179737823 59 (.node 17064441991 4133 (.node 17045517343 131 (.node 17045516833 41 (.node 17043554431 331 .tip .tip) .tip) (.node 17058848767 373 (.node 17045521153 61 .tip .tip) .tip)) (.node 17177640967 67 (.node 17176690693 263 (.node 17066492767 1289 .tip .tip) .tip) (.node 17177673727 73 .tip .tip))) (.node 18160604383 509 (.node 17230151431 31643 (.node 17179820023 29 (.node 17179738111 61 .tip .tip) .tip) (.node 18152396287 61 (.node 17667039253 73999 .tip .tip) .tip)) (.node 18745647103 251 (.node 18576484351 103 (.node 18575163391 37 .tip .tip) .tip) (.node 18745654951 37 .tip .tip))))))) (.node 25232883223 8089 (.node 21005074303 29 (.node 20501718847 113171 (.node 20331834751 179 (.node 19853568247 593 (.node 19686048511 29 (.node 18756927313 29 (.node 18756927103 79 .tip .tip) .tip) (.node 19845736447 409 (.node 19838634763 419 .tip .tip) .tip)) (.node 20331691957 7349 (.node 20277528703 2467 (.node 19853570047 67 .tip .tip) .tip) (.node 20331697453 151 .tip .tip))) (.node 20339088481 127 (.node 20335403233 13537 (.node 20334272383 41 (.node 20334272323 12157 .tip .tip) .tip) (.node 20335427071 127 (.node 20335413247 626341 .tip .tip) .tip)) (.node 20499137983 29 (.node 20489437183 54881 (.node 20340145351 31 .tip .tip) .tip) (.node 20501233663 3851 .tip .tip)))) (.node 20838348721 29 (.node 20728142047 431 (.node 20522981503 313 (.node 20501757943 521 (.node 20501757823 977 .tip .tip) .tip) (.node 20719873981 71 (.node 20719873021 73 .tip .tip) .tip)) (.node 20832647167 83 (.node 20831604223 31 (.node 20831462527 103 .tip .tip) .tip) (.node 20832648961 71 .tip .tip))) (.node 20996625751 193 (.node 20926797271 29 (.node 20895517567 43 (.node 20840452063 1087 .tip .tip) .tip) (.node 20995597201 37 (.node 20995489663 59 .tip .tip) .tip)) (.node 21004550143 101 (.node 21002480287 131 (.node 20996685823 421 .tip .tip) .tip) (.node 21004908541 59 .tip .tip))))) (.node 23078305303 59 (.node 22166941441 5717 (.node 21206340223 239 (.node 21204303871 331 (.node 21202517383 359 (.node 21072141847 3191 .tip .tip) .tip) (.node 21206234173 193 (.node 21206234143 41 .tip .tip) .tip)) (.node 21998110423 191 (.node 21952820737 14821 (.node 21206392567 41 .tip .tip) .tip) (.node 22166909983 1327 .tip .tip))) (.node 22900903933 27793 (.node 22351513087 311 (.node 22341473533 37 (.node 22341473191 2777 .tip .tip) .tip) (.node 22898120701 29 (.node 22355574271 76123 .tip .tip) .tip)) (.node 22930347871 31 (.node 22900916221 43 (.node 22900915711 79 .tip .tip) .tip) (.node 22933061527 163 .tip .tip)))) (.node 24443322367 6709 (.node 24419575867 1117 (.node 24244245127 1723 (.node 24228982783 191 (.node 23152758751 972029 .tip .tip) .tip) (.node 24416781247 3701 (.node 24264513703 47 .tip .tip) .tip)) (.node 24430688923 431 (.node 24419750143 211 (.node 24419730463 67 .tip .tip) .tip) (.node 24435144703 173 .tip .tip))) (.node 25228304383 3571 (.node 25035768061 149 (.node 25031216383 31 (.node 24870691423 104879 .tip .tip) .tip) (.node 25199378431 59 (.node 25055333887 31 .tip .tip) .tip)) (.node 25229852287 35159 (.node 25229756407 359 (.node 25228312573 101 .tip .tip) .tip) (.node 25232733583 709 .tip .tip)))))) (.node 30837125443 2593 (.node 27699183361 1987 (.node 27144638551 29 (.node 26823413713 241951 (.node 26803261861 29 (.node 26657993671 36217 (.node 26593230847 43 .tip .tip) .tip) (.node 26817173881 131 (.node 26815290583 57241 .tip .tip) .tip)) (.node 27034621951 73 (.node 27017595391 739 (.node 26823413863 83 .tip .tip) .tip) (.node 27034640383 1499 .tip .tip))) (.node 27333969727 107 (.node 27329022967 2713 (.node 27325711207 89 (.node 27317565973 461 .tip .tip) .tip) (.node 27333943807 101 (.node 27333911041 2543 .tip .tip) .tip)) (.node 27695802367 61 (.node 27695775697 173 (.node 27549138943 89 .tip .tip) .tip) (.node 27699130783 257 .tip .tip)))) (.node 28490883583 3037 (.node 27917207551 37 (.node 27913846783 283 (.node 27897064471 53 (.node 27699183583 73 .tip .tip) .tip) (.node 27917072383 647 (.node 27917066917 173 .tip .tip) .tip)) (.node 28209130381 317 (.node 28005016447 26297 (.node 27917234167 33479 .tip .tip) .tip) (.node 28214296063 479 .tip .tip))) (.node 30143017087 83579 (.node 28817355751 31 (.node 28812123133 113 (.node 28496019847 877 .tip .tip) .tip) (.node 29874696667 2017 (.node 28817358847 35419 .tip .tip) .tip)) (.node 30597950527 647 (.node 30596418703 43 (.node 30596416327 37 .tip .tip) .tip) (.node 30610081603 107 .tip .tip))))) (.node 33277512727 150889 (.node 32814039067 151 (.node 31146889471 41 (.node 30847260523 1933 (.node 30838882303 143159 (.node 30837302161 41 .tip .tip) .tip) (.node 30851202883 31 (.node 30851170303 449 .tip .tip) .tip)) (.node 32681758657 43 (.node 32676031537 59 (.node 32557663903 1069 .tip .tip) .tip) (.node 32809904383 103 .tip .tip))) (.node 33013432447 37 (.node 32838889471 29 (.node 32834233087 607 (.node 32826019327 62723 .tip .tip) .tip) (.node 32992641151 79 (.node 32988629983 103 .tip .tip) .tip)) (.node 33272889343 59 (.node 33269161543 29 (.node 33013465087 229 .tip .tip) .tip) (.node 33273380863 69383 .tip .tip)))) (.node 33906656527 163771 (.node 33641856991 281 (.node 33420017233 37 (.node 33277607863 26597 (.node 33277589503 68699 .tip .tip) .tip) (.node 33635719951 73 (.node 33635708671 2309 .tip .tip) .tip)) (.node 33900549127 61 (.node 33866579863 41 (.node 33856028671 10861 .tip .tip) .tip) (.node 33902582191 139 .tip .tip))) (.node 34091033671 74887 (.node 34086946303 31 (.node 33912946687 257 (.node 33906709471 1439 .tip .tip) .tip) (.node 34087092607 182803 (.node 34087092541 41 .tip .tip) .tip)) (.node 34353184807 89519 (.node 34117670911 739 (.node 34112732671 947 .tip .tip) .tip) (.node 34355281951 53 .tip .tip)))))))) (.node 66571223041 107 (.node 50071457893 77969 (.node 41439747343 6653 (.node 39707100967 37 (.node 37207391911 1493 (.node 35728161463 5351 (.node 34436286463 89 (.node 34359738367 31 (.node 34359670783 33773 .tip .tip) .tip) (.node 35681022631 37 (.node 35336345983 67 .tip .tip) .tip)) (.node 37145791831 107 (.node 36862833151 761 (.node 36304792471 47 .tip .tip) .tip) (.node 37198404223 47 .tip .tip))) (.node 37506940927 5779 (.node 37213999231 37 (.node 37213988863 881 (.node 37213950463 523 .tip .tip) .tip) (.node 37220777221 45497 (.node 37220257663 31 .tip .tip) .tip)) (.node 37513559737 337 (.node 37507039231 37 (.node 37506971647 79 .tip .tip) .tip) (.node 39707100427 139 .tip .tip)))) (.node 40670806471 53 (.node 40663415647 43 (.node 40545423871 47 (.node 39707128063 151 (.node 39707113471 39419 .tip .tip) .tip) (.node 40656286141 1217 (.node 40651169791 1319 .tip .tip) .tip)) (.node 40665700351 83 (.node 40665655297 467 (.node 40663653637 29 .tip .tip) .tip) (.node 40668545023 2797 .tip .tip))) (.node 40683143167 31 (.node 40680437983 31 (.node 40670826487 67 (.node 40670825983 2447 .tip .tip) .tip) (.node 40683110527 53 (.node 40682865547 773 .tip .tip) .tip)) (.node 41003437687 89 (.node 40998471487 89 (.node 40683175681 229 .tip .tip) .tip) (.node 41132386681 61 .tip .tip))))) (.node 44682821503 103 (.node 42010068511 491 (.node 41852943871 977 (.node 41662924801 809 (.node 41456284087 2909 (.node 41439747967 43 .tip .tip) .tip) (.node 41681944573 131 (.node 41681944321 1709 .tip .tip) .tip)) (.node 41988185431 859 (.node 41985988423 30763 (.node 41853471391 2237 .tip .tip) .tip) (.node 41993291551 229 .tip .tip))) (.node 43916460031 31 (.node 42412680703 24371 (.node 42407382007 12163 (.node 42405036031 89 .tip .tip) .tip) (.node 42890952703 797 (.node 42890829991 31 .tip .tip) .tip)) (.node 44333861293 983 (.node 44333736991 101 (.node 43981187071 653 .tip .tip) .tip) (.node 44353783783 317 .tip .tip)))) (.node 45866522623 541 (.node 45793445881 71 (.node 44716785577 89 (.node 44702982151 2729 (.node 44682946807 37 .tip .tip) .tip) (.node 45473711137 197 (.node 44716785661 53 .tip .tip) .tip)) (.node 45810120703 2111 (.node 45801865183 41 (.node 45801815551 31 .tip .tip) .tip) (.node 45810188287 2053 .tip .tip))) (.node 48839524351 41 (.node 46305517567 2267 (.node 46170533791 53 (.node 46162509823 857 .tip .tip) .tip) (.node 48839458687 113 (.node 48457941691 71 .tip .tip) .tip)) (.node 48870293503 71 (.node 48870278143 102593 (.node 48870262807 853 .tip .tip) .tip) (.node 48886644607 2521 .tip .tip)))))) (.node 55365066751 83 (.node 54035185663 71 (.node 50465479951 53 (.node 50133137407 197 (.node 50082887431 157 (.node 50071536127 79 (.node 50071535743 58153 .tip .tip) .tip) (.node 50126833663 4409 (.node 50110667743 31 .tip .tip) .tip)) (.node 50456625133 57349 (.node 50398748671 337 (.node 50389527073 4271 .tip .tip) .tip) (.node 50465468671 1051 .tip .tip))) (.node 53322663907 42391 (.node 52932356173 83 (.node 52593631231 131 (.node 50465865727 264553 .tip .tip) .tip) (.node 53104836607 33191 (.node 53104836601 677 .tip .tip) .tip)) (.node 53646827173 11299 (.node 53637368023 1439 (.node 53515649023 79843 .tip .tip) .tip) (.node 53646880351 22291 .tip .tip)))) (.node 54667991143 53 (.node 54568422751 353 (.node 54069243391 73 (.node 54056387071 7487 (.node 54035190973 109 .tip .tip) .tip) (.node 54069297151 751 (.node 54069297133 1039 .tip .tip) .tip)) (.node 54658085221 89 (.node 54648357031 223 (.node 54635131951 97 .tip .tip) .tip) (.node 54664338583 107 .tip .tip))) (.node 55091552023 2927 (.node 55016046487 31 (.node 54865430527 1291 (.node 54806273407 389 .tip .tip) .tip) (.node 55088367427 53 (.node 55088319487 43 .tip .tip) .tip)) (.node 55297545727 97 (.node 55155357793 8821 (.node 55098343423 97 .tip .tip) .tip) (.node 55365058687 383 .tip .tip))))) (.node 56451137527 761 (.node 55834464991 29 (.node 55398367231 1039 (.node 55391287717 61 (.node 55381484383 73 (.node 55381167487 97 .tip .tip) .tip) (.node 55397942911 619 (.node 55397931367 31139 .tip .tip) .tip)) (.node 55827705847 31 (.node 55827705343 53 (.node 55790802943 37 .tip .tip) .tip) (.node 55827759103 149 .tip .tip))) (.node 56425422847 151 (.node 55987739263 10733 (.node 55987664671 59 (.node 55834574821 67 .tip .tip) .tip) (.node 56415501313 53 (.node 56010032887 127 .tip .tip) .tip)) (.node 56443705921 167 (.node 56428592377 8501 (.node 56428527487 5309 .tip .tip) .tip) (.node 56451104767 61 .tip .tip)))) (.node 65669451391 59 (.node 61220163583 131 (.node 59724748717 479 (.node 59724724537 461 (.node 57624246271 47 .tip .tip) .tip) (.node 61218828031 53 (.node 59749393147 76039 .tip .tip) .tip)) (.node 62293778191 59 (.node 62189221543 10729 (.node 61807052407 89 .tip .tip) .tip) (.node 65657525671 709 .tip .tip))) (.node 66066464983 61 (.node 65985281287 83 (.node 65976991231 292577 (.node 65682866173 86293 .tip .tip) .tip) (.node 66026865133 67 (.node 66025889791 45853 .tip .tip) .tip)) (.node 66555183103 317 (.node 66546700333 283 (.node 66504376831 277 .tip .tip) .tip) (.node 66555215743 67 .tip .tip))))))) (.node 92324843551 349 (.node 80677103743 97 (.node 72609584863 31 (.node 67813474303 2017 (.node 67681760767 97 (.node 67283648503 1579 (.node 67271489503 151 (.node 67271441407 31 .tip .tip) .tip) (.node 67283681407 45893 (.node 67283681383 47 .tip .tip) .tip)) (.node 67801186303 191 (.node 67712055967 67 (.node 67681802623 59 .tip .tip) .tip) (.node 67805132047 709 .tip .tip))) (.node 68266491487 593 (.node 68212973911 41 (.node 68182471711 43 (.node 68174185087 53 .tip .tip) .tip) (.node 68235341407 7351 (.node 68225466367 101 .tip .tip) .tip)) (.node 68719345663 20897 (.node 68710563871 373 (.node 68710301761 151 .tip .tip) .tip) (.node 68920605727 277 .tip .tip)))) (.node 75013971583 41 (.node 74441446117 197 (.node 74305936381 13297 (.node 72642227143 7243 (.node 72609780223 1381 .tip .tip) .tip) (.node 74427835903 701 (.node 74396816407 367 .tip .tip) .tip)) (.node 75004492237 18713 (.node 74982619807 3583 (.node 74441549311 113891 .tip .tip) .tip) (.node 75013947391 15823 .tip .tip))) (.node 78762719911 29 (.node 75027132031 179 (.node 75017073541 42967 (.node 75014078437 67 .tip .tip) .tip) (.node 78744194047 61 (.node 77131333693 59123 .tip .tip) .tip)) (.node 79414201927 101 (.node 79382945791 181 (.node 78793792663 163 .tip .tip) .tip) (.node 79414220287 15797 .tip .tip))))) (.node 83982546943 118691 (.node 82006406143 659 (.node 81341607937 41 (.node 81312571033 2213 (.node 81302355583 1021 (.node 80802644983 1013 .tip .tip) .tip) (.node 81327339007 19727 (.node 81312572287 29 .tip .tip) .tip)) (.node 81450582841 876199 (.node 81356419453 1223 (.node 81356353927 59 .tip .tip) .tip) (.node 82006384147 283 .tip .tip))) (.node 83353450783 31 (.node 82912568191 491 (.node 82879399747 151 (.node 82879399423 83 .tip .tip) .tip) (.node 83326435327 104369 (.node 83326402813 89 .tip .tip) .tip)) (.node 83982024703 967 (.node 83976410911 31 (.node 83363250631 307 .tip .tip) .tip) (.node 83982516223 887 .tip .tip)))) (.node 88707504103 197 (.node 84020137471 499 (.node 84007623943 31 (.node 83986742143 9871 (.node 83986082503 23561 .tip .tip) .tip) (.node 84020137087 443 (.node 84019656703 179 .tip .tip) .tip)) (.node 85781741791 31 (.node 84801684991 2441 (.node 84288733183 31 .tip .tip) .tip) (.node 88008556543 570569 .tip .tip))) (.node 89454706687 97 (.node 89422168063 1879 (.node 89405953297 89 (.node 89365892767 96479 .tip .tip) .tip) (.node 89433571327 587 (.node 89422312981 137 .tip .tip) .tip)) (.node 91620368383 421559 (.node 91620245503 59 (.node 91603730431 80527 .tip .tip) .tip) (.node 91732219903 170827 .tip .tip)))))) (.node 111655092223 631 (.node 100919025631 211 (.node 100130882287 191 (.node 97667124991 839 (.node 92611035007 53 (.node 92595371173 569 (.node 92341615231 53 .tip .tip) .tip) (.node 96977052943 43 (.node 95859802111 31 .tip .tip) .tip)) (.node 97760651167 14083 (.node 97740652543 1564877 (.node 97678917631 29 .tip .tip) .tip) (.node 99482765791 91019 .tip .tip))) (.node 100266409357 1777 (.node 100221335551 101 (.node 100143202303 432713 (.node 100130977783 227 .tip .tip) .tip) (.node 100253765503 100391 (.node 100221359731 183523 .tip .tip) .tip)) (.node 100913250271 1822427 (.node 100797513727 79559 (.node 100780734463 137 .tip .tip) .tip) (.node 100918833151 2477 .tip .tip)))) (.node 109302719263 126433 (.node 100931538943 79 (.node 100919410687 67 (.node 100919410681 41 (.node 100919409631 1193 .tip .tip) .tip) (.node 100930961407 109 (.node 100930961311 11927 .tip .tip) .tip)) (.node 108138486271 73 (.node 108070436863 431 (.node 107293760677 25169 .tip .tip) .tip) (.node 109262776351 4271 .tip .tip))) (.node 110783102791 167 (.node 110586702871 114769 (.node 110311025497 41 (.node 109328676823 1447 .tip .tip) .tip) (.node 110782575487 541 (.node 110594883583 97 .tip .tip) .tip)) (.node 110796734437 193373 (.node 110796733447 3181 (.node 110795889151 71 .tip .tip) .tip) (.node 111602038783 179 .tip .tip))))) (.node 132156885841 1193 (.node 122384842351 61 (.node 112830342271 73 (.node 111668295847 15217 (.node 111668271103 461 (.node 111655411711 620663 .tip .tip) .tip) (.node 112020161023 59 (.node 112017427231 83 .tip .tip) .tip)) (.node 115248328927 179 (.node 112857184927 431 (.node 112857055231 83 .tip .tip) .tip) (.node 115269423007 37 .tip .tip))) (.node 124587075583 37 (.node 123349365823 127 (.node 123349336063 701 (.node 123348598783 97 .tip .tip) .tip) (.node 124409606401 167 (.node 123355527523 41 .tip .tip) .tip)) (.node 131256156271 37 (.node 130727034631 2819 (.node 130704126151 67 .tip .tip) .tip) (.node 131315139391 108379 .tip .tip)))) (.node 135330762271 137 (.node 134542834423 31 (.node 133074803143 107 (.node 133069284223 59 (.node 133009768447 43 .tip .tip) .tip) (.node 133110169921 43 (.node 133092639103 13477 .tip .tip) .tip)) (.node 134567253343 101 (.node 134542979071 25999 (.node 134542882303 2861 .tip .tip) .tip) (.node 134567363071 29 .tip .tip))) (.node 135601338043 3727 (.node 135465893887 9749 (.node 135449031583 47 (.node 135424114687 71 .tip .tip) .tip) (.node 135585819583 53 .tip .tip)) (.node 135626837887 43 (.node 135626626111 2657 (.node 135602196511 35839 .tip .tip) .tip) (.node 135626838013 26557 .tip .tip))))))))) (.node 1064749236223 2801 (.node 333303400447 140443 (.node 216277188607 2543 (.node 166723616767 59 (.node 150027894271 43 (.node 137438953471 223 (.node 137421127807 619 (.node 136471638781 7687 (.node 136470683647 29 (.node 136364168977 569 .tip .tip) .tip) (.node 136515559423 293 (.node 136515535831 53 .tip .tip) .tip)) (.node 137437642753 89 (.node 137421914143 7817 (.node 137421651967 28627 .tip .tip) .tip) (.node 137437904893 31 .tip .tip))) (.node 148829567647 2153 (.node 147450844543 1753 (.node 145284834943 3637 (.node 145219169791 29 .tip .tip) .tip) (.node 148793550847 769 (.node 148611872767 73 .tip .tip) .tip)) (.node 148883091703 89 (.node 148882892287 2213 (.node 148836887623 211 .tip .tip) .tip) (.node 148883091967 29 .tip .tip)))) (.node 162721751551 59 (.node 162436235263 297023 (.node 158828403967 53 (.node 150054263977 41 (.node 150053322751 43 .tip .tip) .tip) (.node 161354635633 5237 (.node 158828546047 577 .tip .tip) .tip)) (.node 162674178943 53 (.node 162653535661 29 (.node 162625144567 23813 .tip .tip) .tip) (.node 162712832707 61 .tip .tip))) (.node 164014062103 28729 (.node 163994042263 311 (.node 163994040703 3769 (.node 162732572671 338993 .tip .tip) .tip) (.node 164013850591 151 (.node 164013741007 37 .tip .tip) .tip)) (.node 166652866591 89 (.node 165758984191 11383 (.node 164183851903 1777 .tip .tip) .tip) (.node 166661191441 66089 .tip .tip))))) (.node 184682184703 89 (.node 169651208191 5689 (.node 167972160001 709 (.node 167943545983 199 (.node 167942724721 2143 (.node 167414378017 31 .tip .tip) .tip) (.node 167965097983 47 (.node 167963729041 2473 .tip .tip) .tip)) (.node 168040114687 163 (.node 167973484543 22037 (.node 167973156193 1439 .tip .tip) .tip) (.node 168040274047 151 .tip .tip))) (.node 183207264223 73 (.node 177312911647 997 (.node 176016777361 43 (.node 175924748287 61 .tip .tip) .tip) (.node 183206063101 124693 (.node 182031123871 53 .tip .tip) .tip)) (.node 184649676097 99089 (.node 184627322911 47 (.node 183350330677 1327 .tip .tip) .tip) (.node 184682135167 1429 .tip .tip)))) (.node 201838821241 83 (.node 200286144511 821 (.node 195481051231 38189 (.node 195357822943 71 (.node 193831589983 53 .tip .tip) .tip) (.node 200261953543 83 (.node 195546578431 71 .tip .tip) .tip)) (.node 201838628863 443059 (.node 201561473023 37 (.node 201558081541 181 .tip .tip) .tip) (.node 201838819327 1033 .tip .tip))) (.node 216114489343 191 (.node 214452273151 113 (.node 212419346431 4517 (.node 202151980543 47 .tip .tip) .tip) (.node 214587522943 41 (.node 214536159217 503 .tip .tip) .tip)) (.node 216140767231 2711 (.node 216140763133 79 (.node 216139224703 109 .tip .tip) .tip) (.node 216277188541 61 .tip .tip)))))) (.node 269463395941 31 (.node 225714369511 97 (.node 221485469383 1361 (.node 220353469711 41 (.node 218897826397 193 (.node 218593428127 21613 (.node 217249637503 20051 .tip .tip) .tip) (.node 220261440703 7213 (.node 219461722111 283 .tip .tip) .tip)) (.node 221189345281 37 (.node 220393791487 149 (.node 220353855487 5407 .tip .tip) .tip) (.node 221460168703 109 .tip .tip))) (.node 223336535341 167 (.node 221565150847 2423 (.node 221525726263 29 (.node 221517953023 41 .tip .tip) .tip) (.node 223309332583 607 (.node 223204081663 331 .tip .tip) .tip)) (.node 223337859967 47 (.node 223337659903 67 (.node 223336535551 503 .tip .tip) .tip) (.node 223338299287 37 .tip .tip)))) (.node 262773200383 131 (.node 246710738047 59 (.node 238898898151 139 (.node 227968158751 283 (.node 227967010597 6301 .tip .tip) .tip) (.node 244771338751 521 (.node 238997572591 79 .tip .tip) .tip)) (.node 261841485823 41 (.node 247228435183 191 (.node 246809152507 41 .tip .tip) .tip) (.node 262677805567 23567 .tip .tip))) (.node 266153800063 59 (.node 264107460607 13249 (.node 264107428063 277 (.node 264107427967 1009 .tip .tip) .tip) (.node 266019405823 10859 (.node 265985541631 10463 .tip .tip) .tip)) (.node 269085765631 71 (.node 266286923767 73 (.node 266220101821 229153 .tip .tip) .tip) (.node 269134725631 2371 .tip .tip))))) (.node 300055789567 2131 (.node 274827567103 677 (.node 272943277567 31 (.node 270848228863 179 (.node 270727043071 2473 (.node 269465846623 34589 .tip .tip) .tip) (.node 272941366783 10859 (.node 271253675743 805933 .tip .tip) .tip)) (.node 273065965951 41 (.node 273063884287 461 (.node 273031071871 61 .tip .tip) .tip) (.node 273065967583 127 .tip .tip))) (.node 290569670143 13781 (.node 274875736063 79 (.node 274842190087 347 (.node 274841993473 4507 .tip .tip) .tip) (.node 275683210783 173 (.node 274877120383 1511 .tip .tip) .tip)) (.node 300018017041 43 (.node 300017968951 32441 (.node 297223745527 41 .tip .tip) .tip) (.node 300055741543 43 .tip .tip)))) (.node 325464884221 109 (.node 317656881151 719 (.node 315175186663 1283 (.node 300110833663 9719 (.node 300056313751 5209 .tip .tip) .tip) (.node 317656807807 613 (.node 317531783167 569 .tip .tip) .tip)) (.node 325250289151 2377 (.node 323210584063 31 (.node 322767813223 101 .tip .tip) .tip) (.node 325307004817 2687 .tip .tip))) (.node 328025600323 7963 (.node 326373308167 633271 (.node 325802331367 59 (.node 325464885247 89 .tip .tip) .tip) (.node 328025536591 37 (.node 327986207743 4289 .tip .tip) .tip)) (.node 328027602943 313 (.node 328027501567 152617 (.node 328027482007 29 .tip .tip) .tip) (.node 328027701247 29 .tip .tip))))))) (.node 532370413621 23609 (.node 403723845631 816691 (.node 366414659581 59 (.node 336081190903 113 (.node 335946312391 541 (.node 334828756351 21599 (.node 334328281087 163 (.node 333305741311 97 .tip .tip) .tip) (.node 335929555231 1439 (.node 335927633023 41 .tip .tip) .tip)) (.node 336080548351 521 (.node 336078621181 41 (.node 335946973183 587 .tip .tip) .tip) (.node 336080549863 43 .tip .tip))) (.node 357463574527 59 (.node 339299746783 71 (.node 339299736703 103 (.node 339268861951 439 .tip .tip) .tip) (.node 354625823263 2801 (.node 339301445473 103 .tip .tip) .tip)) (.node 366369931231 83 (.node 364019272381 37 (.node 357624209407 131 .tip .tip) .tip) (.node 366412115197 47 .tip .tip)))) (.node 403049120017 218599 (.node 369364269991 487 (.node 369252884863 37 (.node 366481506217 2039 (.node 366414921727 587 .tip .tip) .tip) (.node 369320689663 136739 (.node 369299374207 191 .tip .tip) .tip)) (.node 390715645951 37 (.node 387907922047 29 (.node 369366130687 59 .tip .tip) .tip) (.node 400523529151 73 .tip .tip))) (.node 403677642727 367 (.node 403676102527 457 (.node 403675578433 163 (.node 403675332607 773 .tip .tip) .tip) (.node 403677638647 1229 (.node 403677638527 67 .tip .tip) .tip)) (.node 403723838863 103 (.node 403723737343 41 (.node 403677642751 43 .tip .tip) .tip) (.node 403723845247 2221 .tip .tip))))) (.node 446675720191 199 (.node 443052720127 4229 (.node 432553951231 2677 (.node 429174621823 41 (.node 428904546277 53 (.node 428852189791 3137 .tip .tip) .tip) (.node 432499100071 1604243 (.node 432281527807 563 .tip .tip) .tip)) (.node 442378268677 13291 (.node 437264367487 31 (.node 437264329783 37 .tip .tip) .tip) (.node 443027554303 839 .tip .tip))) (.node 446673158143 31 (.node 443183556553 3967 (.node 443132837887 210127 (.node 443132411167 158993 .tip .tip) .tip) (.node 446621646781 463 (.node 443186937343 829 .tip .tip) .tip)) (.node 446673190783 1435339 (.node 446673183421 572879 (.node 446673183391 47 .tip .tip) .tip) (.node 446673190903 461 .tip .tip)))) (.node 522816504607 401 (.node 451604774911 107 (.node 446676598783 367 (.node 446675746687 41 (.node 446675746303 239 .tip .tip) .tip) (.node 451428739711 3907 (.node 451321369087 47 .tip .tip) .tip)) (.node 493394010103 134219 (.node 455936725207 31 (.node 452375434591 61 .tip .tip) .tip) (.node 497638425607 12497 .tip .tip))) (.node 527818079743 4177 (.node 525024625087 61 (.node 522910772221 79 (.node 522908138527 89 .tip .tip) .tip) (.node 527815929853 271177 (.node 525260161351 103 .tip .tip) .tip)) (.node 528215441407 37 (.node 528211395577 113 (.node 527878491103 241 .tip .tip) .tip) (.node 532039073791 1873 .tip .tip)))))) (.node 738509995903 37 (.node 629953551967 3373 (.node 549655150591 18719 (.node 542408786047 29 (.node 541863575551 67 (.node 541323049087 71 (.node 532573847551 7019 .tip .tip) .tip) (.node 542408455867 4591 (.node 542340174643 43 .tip .tip) .tip)) (.node 546062143327 887 (.node 545913826417 37 (.node 545391140863 181 .tip .tip) .tip) (.node 546127768447 1597 .tip .tip))) (.node 595174203391 653 (.node 580876679167 10091 (.node 549751611391 18583 (.node 549684510853 1451 .tip .tip) .tip) (.node 595065981703 1783 (.node 594449266687 8233 .tip .tip) .tip)) (.node 600111579103 41 (.node 600110434513 5209 (.node 595424247391 97 .tip .tip) .tip) (.node 600112627711 15383 .tip .tip)))) (.node 672160458751 67 (.node 666611351551 313 (.node 656053954561 13763 (.node 650650484767 1009 (.node 635313615487 151 .tip .tip) .tip) (.node 656056254463 1117 (.node 656054964031 71 .tip .tip) .tip)) (.node 669657512071 509 (.node 669647101951 37 (.node 666909016063 86077 .tip .tip) .tip) (.node 671855673343 157 .tip .tip))) (.node 715468570591 71 (.node 678604562431 41 (.node 673303232383 37 (.node 672162381823 53 .tip .tip) .tip) (.node 715468570111 593 (.node 678604832767 97 .tip .tip) .tip)) (.node 732739846081 109 (.node 732736193401 257 (.node 728124495487 109 .tip .tip) .tip) (.node 738509291647 29 .tip .tip))))) (.node 886103750143 541 (.node 807447690733 553873 (.node 801143326303 16693 (.node 738732921853 78437 (.node 738732261031 1543 (.node 738594324001 167 .tip .tip) .tip) (.node 781924204927 239 (.node 775815662527 24443 .tip .tip) .tip)) (.node 807447498751 53 (.node 807352205311 2029 (.node 801145618243 2311 .tip .tip) .tip) (.node 807447690463 401 .tip .tip))) (.node 865108754143 137 (.node 857809092607 29 (.node 856245903361 43 (.node 807451262977 79 .tip .tip) .tip) (.node 864563055583 154733 (.node 858144636871 149 .tip .tip) .tip)) (.node 874687857991 5839 (.node 874373295511 61 (.node 865108754431 42221 .tip .tip) .tip) (.node 881415421951 127 .tip .tip)))) (.node 986788020223 53 (.node 893350641247 173 (.node 892652847103 379 (.node 886373875711 59 (.node 886260603391 227 .tip .tip) .tip) (.node 893244145663 3463 (.node 893243285503 37 .tip .tip) .tip)) (.node 903202658881 257 (.node 893353197151 47 (.node 893351493631 37 .tip .tip) .tip) (.node 911873450407 29 .tip .tip))) (.node 1056430874623 297601 (.node 1056295879021 107 (.node 995206925737 2857 (.node 986794563583 43 .tip .tip) .tip) (.node 1056429838327 53 (.node 1056428867833 40013 .tip .tip) .tip)) (.node 1064747141911 1789 (.node 1064740064263 2927 (.node 1057063423441 31 .tip .tip) .tip) (.node 1064747205373 47 .tip .tip)))))))) (.node 7090936692703 31 (.node 2519814207871 29 (.node 1612479049351 151 (.node 1301228285311 677 (.node 1091765469181 131 (.node 1085015588863 569 (.node 1076342434813 71 (.node 1065147695071 269 (.node 1065011577367 4217 .tip .tip) .tip) (.node 1084818980863 31 (.node 1082908172287 4093 .tip .tip) .tip)) (.node 1090787483647 61 (.node 1085212224133 29 (.node 1085016111103 31 .tip .tip) .tip) (.node 1090913337343 163 .tip .tip))) (.node 1188894982111 1367 (.node 1099369006081 1171 (.node 1099368760351 43 (.node 1092263870437 43 .tip .tip) .tip) (.node 1099375247623 61 (.node 1099371118591 1423 .tip .tip) .tip)) (.node 1292842315873 1851337 (.node 1200225255007 1061 (.node 1200077587921 53 .tip .tip) .tip) (.node 1301001136543 79 .tip .tip)))) (.node 1430496837631 43 (.node 1343547319423 1531 (.node 1312102146367 9697 (.node 1301859540991 59 (.node 1301774016511 67 .tip .tip) .tip) (.node 1333212531421 238109 (.node 1326071873407 28433 .tip .tip) .tip)) (.node 1357209664903 46643 (.node 1357209124351 25939 (.node 1343720751103 1531 .tip .tip) .tip) (.node 1429854306301 449 .tip .tip))) (.node 1465659686401 457 (.node 1465479724927 5743 (.node 1430937138493 30689 (.node 1430937138151 31 .tip .tip) .tip) (.node 1465657851871 331 (.node 1465648460791 275897 .tip .tip) .tip)) (.node 1551632847103 2213 (.node 1477188648007 257 (.node 1467715518463 29 .tip .tip) .tip) (.node 1563658001083 122041 .tip .tip))))) (.node 1805296042111 29 (.node 1729126989823 138799 (.node 1614904623103 373 (.node 1614710554591 109 (.node 1614710546431 847727 (.node 1614709030723 281 .tip .tip) .tip) (.node 1614710571007 83 (.node 1614710570911 29 .tip .tip) .tip)) (.node 1729126105087 191 (.node 1699354771327 1667 (.node 1614907702543 61 .tip .tip) .tip) (.node 1729126111231 41 .tip .tip))) (.node 1772747735167 929 (.node 1748747423473 15889 (.node 1730217508351 71 (.node 1729996400287 137 .tip .tip) .tip) (.node 1772529644671 146203 (.node 1764976409311 31 .tip .tip) .tip)) (.node 1786702986751 29 (.node 1786701283327 85363 (.node 1786692737023 233341 .tip .tip) .tip) (.node 1805284056577 31 .tip .tip)))) (.node 2183530938367 277 (.node 2128151187457 37 (.node 1973335125403 29 (.node 1806419615743 977 (.node 1806419099647 604529 .tip .tip) .tip) (.node 2127883284613 887 (.node 2112859676671 6911 .tip .tip) .tip)) (.node 2181574967287 4969 (.node 2169633823471 179 (.node 2169373113343 109 .tip .tip) .tip) (.node 2181826703647 180751 .tip .tip))) (.node 2199006478303 26627 (.node 2198729132161 137 (.node 2198725462111 6337 (.node 2183546220511 29 .tip .tip) .tip) (.node 2198746431487 61 (.node 2198740140823 24169 .tip .tip) .tip)) (.node 2400428002591 43 (.node 2382129471487 31 (.node 2199023255551 13367 .tip .tip) .tip) (.node 2400450510847 1303 .tip .tip)))))) (.node 4225183516087 389 (.node 3127696819711 53419 (.node 2860990857727 29 (.node 2687575752703 3593 (.node 2624201588761 173743 (.node 2602473832831 31 (.node 2541256950277 151 .tip .tip) .tip) (.node 2687417567521 67 (.node 2666445865471 353 .tip .tip) .tip)) (.node 2838642140161 241711 (.node 2838640067863 1613 (.node 2688305936383 227 .tip .tip) .tip) (.node 2840832185143 1213 .tip .tip))) (.node 2954394817567 1627 (.node 2931829420033 149 (.node 2931297009631 163 (.node 2861874276991 115067 .tip .tip) .tip) (.node 2954377296007 20509 (.node 2933586609823 33623 .tip .tip) .tip)) (.node 2954931863551 421 (.node 2954929044127 211969 (.node 2954914162687 59 .tip .tip) .tip) (.node 3125723959297 193 .tip .tip)))) (.node 3572973174271 241 (.node 3432578547487 61 (.node 3229805051911 50549 (.node 3229789995007 67 (.node 3229421141887 1447 .tip .tip) .tip) (.node 3431236370431 101 (.node 3229815406591 31 .tip .tip) .tip)) (.node 3544220432383 79 (.node 3543362699263 47 (.node 3457831829503 7699 .tip .tip) .tip) (.node 3544411620223 3767 .tip .tip))) (.node 3612397179007 97 (.node 3584612900863 53101 (.node 3573385527241 47 (.node 3573385467391 3469 .tip .tip) .tip) (.node 3611429912191 37 (.node 3610592084191 37 .tip .tip) .tip)) (.node 3948949274623 701 (.node 3822358187617 1301 (.node 3646833096223 29 .tip .tip) .tip) (.node 4200185221303 41 .tip .tip))))) (.node 5204913141247 4583 (.node 4397484474367 41 (.node 4363129124863 107 (.node 4258964387863 237361 (.node 4256298315781 3169 (.node 4225719353311 29 .tip .tip) .tip) (.node 4334908604287 3491 (.node 4258992226303 29 .tip .tip) .tip)) (.node 4397459312767 211 (.node 4369022147551 47 (.node 4367092441087 79 .tip .tip) .tip) (.node 4397476024327 151 .tip .tip))) (.node 4410931372543 449 (.node 4398011908063 31 (.node 4397509640191 503 (.node 4397492862967 41 .tip .tip) .tip) (.node 4398012956671 311 (.node 4398012882943 2297 .tip .tip) .tip)) (.node 4800288272671 37 (.node 4763357497573 137 (.node 4649114722303 206251 .tip .tip) .tip) (.node 4800898924543 67 .tip .tip)))) (.node 5862634553311 863 (.node 5377288797823 2789 (.node 5248443219967 43 (.node 5248439712127 1985779 (.node 5240598250567 2455679 .tip .tip) .tip) (.node 5374839008977 311677 (.node 5306356104703 1439401 .tip .tip) .tip)) (.node 5677278733303 2213 (.node 5428823127583 1193 (.node 5428795787263 97 .tip .tip) .tip) (.node 5681664370303 123791 .tip .tip))) (.node 6458791467067 101 (.node 5908754592031 107 (.node 5908046157823 1657 (.node 5867214283033 122173 .tip .tip) .tip) (.node 6255397044223 37 (.node 5908789987327 113 .tip .tip) .tip)) (.node 7051314218623 89137 (.node 6920856834943 2308181 (.node 6458842216447 40771 .tip .tip) .tip) (.node 7078016860423 157 .tip .tip))))))) (.node 55332036411391 1825379 (.node 17023172083711 43 (.node 10496866418713 463 (.node 8612311217143 29 (.node 8458043050573 97 (.node 7145953099783 3320081 (.node 7145946348511 53 (.node 7145912270821 215447 .tip .tip) .tip) (.node 7221186809887 173 (.node 7146770934271 109 .tip .tip) .tip)) (.node 8517985501183 103 (.node 8516905355263 847129 (.node 8512625180671 291103 .tip .tip) .tip) (.node 8519067613183 42293 .tip .tip))) (.node 8796075720703 47 (.node 8738110910461 241141 (.node 8727373541407 24023 (.node 8727306814591 39503 .tip .tip) .tip) (.node 8796023816191 20333 (.node 8794952173663 37 .tip .tip) .tip)) (.node 10165027801111 5839 (.node 9601802043391 277 (.node 8796093022207 431 .tip .tip) .tip) (.node 10409816030791 1109 .tip .tip)))) (.node 12919159980031 73 (.node 12413062773823 43 (.node 11725277487103 61 (.node 10857677324287 1001401 (.node 10665783461887 389 .tip .tip) .tip) (.node 11817602514943 31 (.node 11727406628863 2281 .tip .tip) .tip)) (.node 12899832394783 13697 (.node 12510698638663 191 (.node 12502895837191 4357 .tip .tip) .tip) (.node 12899897366527 37 .tip .tip))) (.node 13841740070911 661 (.node 12919261626367 787 (.node 12919244849143 173 (.node 12919244849023 41 .tip .tip) .tip) (.node 13841740066303 97 (.node 13733601460741 643 .tip .tip) .tip)) (.node 14293541869567 29 (.node 14291906330623 199 (.node 14181873809791 47 .tip .tip) .tip) (.node 14293623898111 7927 .tip .tip))))) (.node 23635159949311 67 (.node 17589832533073 958289 (.node 17322337570807 79 (.node 17035987779583 41 (.node 17035955285983 751 (.node 17025241710583 7639 .tip .tip) .tip) (.node 17245657340287 739 (.node 17224622434303 241 .tip .tip) .tip)) (.node 17468247506911 863 (.node 17360257777663 83 (.node 17357103693823 73 .tip .tip) .tip) (.node 17476221820927 4049 .tip .tip))) (.node 19203570532351 3511 (.node 17590038560767 587 (.node 17590021781503 6947 (.node 17589837251071 281 .tip .tip) .tip) (.node 19057035771901 1301 (.node 17592152489983 67 .tip .tip) .tip)) (.node 21715354638463 446279 (.node 21500605988863 2029 (.node 20819798278303 16381 .tip .tip) .tip) (.node 23454768521221 1049 .tip .tip)))) (.node 34050418999327 6781 (.node 28587083737087 41 (.node 25835369136127 71 (.node 24810478354303 92041 (.node 23635205018881 31 .tip .tip) .tip) (.node 27665965436953 1063 (.node 25838473969663 199 .tip .tip) .tip)) (.node 28884545081341 61 (.node 28587083792383 397 (.node 28587083739007 2003 .tip .tip) .tip) (.node 33801468112837 157 .tip .tip))) (.node 47270342918143 31 (.node 34071975543301 37 (.node 34071910572031 953 (.node 34071715039447 113 .tip .tip) .tip) (.node 41982180072247 193 (.node 38107151833087 221581 .tip .tip) .tip)) (.node 51670737731551 59 (.node 50043149115391 163 (.node 50011583348767 79 .tip .tip) .tip) (.node 55324965399961 61 .tip .tip)))))) (.node 505238346301453 1741 (.node 136287902173207 2083 (.node 83964360144487 29 (.node 57174604120063 21841 (.node 57167189128813 31 (.node 55366960283647 137 (.node 55359884809213 61 .tip .tip) .tip) (.node 57174495592447 5387 (.node 57174167478271 37 .tip .tip) .tip)) (.node 69904887283711 47 (.node 69810065997823 31 (.node 63154793287681 8117 .tip .tip) .tip) (.node 70368188432383 73523 .tip .tip))) (.node 114348991184863 29 (.node 93807263647303 471749 (.node 86861170041343 1039 (.node 86036784349183 43 .tip .tip) .tip) (.node 110719769618431 3083 (.node 93819074084887 669701 .tip .tip) .tip)) (.node 135328688809183 491 (.node 114349209288703 3326593 (.node 114349209235453 8652781 .tip .tip) .tip) (.node 136201675997311 97 .tip .tip)))) (.node 221467841134591 683 (.node 187638506061823 157 (.node 167950183037311 293 (.node 140737488355327 2351 (.node 140719503179263 3623821 .tip .tip) .tip) (.node 172073240494081 171449 (.node 171974276334103 83 .tip .tip) .tip)) (.node 206707523322367 16544579 (.node 206397318316543 29 (.node 200046333395071 1289 .tip .tip) .tip) (.node 206707917584383 389927 .tip .tip))) (.node 304912572350431 525299 (.node 254771689796983 14207 (.node 228698418470911 479 (.node 228696669913087 283 .tip .tip) .tip) (.node 281439006359551 5779 (.node 272575284575743 2333 .tip .tip) .tip)) (.node 457337513030527 43 (.node 413415835172863 7052429 (.node 330967632863743 7603 .tip .tip) .tip) (.node 466794636316663 73 .tip .tip))))) (.node 1125753878228983 31 (.node 688206316044823 5503 (.node 562948342546423 316321 (.node 562873708864693 37 (.node 551187395772511 53 (.node 544738120861183 547 .tip .tip) .tip) (.node 562945649016823 43 (.node 562944575283217 251677 .tip .tip) .tip)) (.node 666233544906751 1401167 (.node 666112588124161 5179 (.node 562949953421311 127 .tip .tip) .tip) (.node 687983712337951 179 .tip .tip))) (.node 914791048675351 1049 (.node 800185333580287 151 (.node 726692393009311 101 (.node 688294274793343 1123 .tip .tip) .tip) (.node 885871364538367 72089 (.node 826825348259857 41 .tip .tip) .tip)) (.node 1089615486255103 293 (.node 1010476692602911 29 (.node 914791929479167 479 .tip .tip) .tip) (.node 1117975664918527 18539 .tip .tip)))) (.node 2179214309765137 41 (.node 1601380771676677 3449 (.node 1453384786018687 61 (.node 1452731780366431 311 (.node 1125756025438207 2617067 .tip .tip) .tip) (.node 1500832655732737 431 (.node 1500643723038853 947 .tip .tip) .tip)) (.node 1829583858957823 4665149 (.node 1829573359296511 571 (.node 1829353541337061 61 .tip .tip) .tip) (.node 1829587348619263 67 .tip .tip))) (.node 4290010836107263 83 (.node 3307301393039431 211 (.node 3002216096989183 29 (.node 2751588421345663 29 .tip .tip) .tip) (.node 3307326681350143 449117 .tip .tip)) (.node 7468714181066623 67 (.node 5503880196521983 12097 (.node 4503586740371461 3546451 .tip .tip) .tip) (.node 9007199254740991 6361 .tip .tip)))))))))))

set_option maxRecDepth 20000 in
private def compTreeB : DivTree :=
  (.node 22898120701 29 (.node 715441681 101 (.node 53576671 71 (.node 3966463 41 (.node 704383 43 (.node 131407 331 (.node 30287 31 (.node 12191 73 (.node 7571 67 (.node 3901 47 (.node 3071 37 .tip .tip) (.node 6583 29 .tip .tip)) (.node 8251 37 (.node 7807 37 .tip .tip) (.node 10921 67 .tip .tip))) (.node 20221 73 (.node 16441 41 (.node 12247 37 .tip .tip) (.node 20191 61 .tip .tip)) (.node 24487 47 (.node 24383 37 .tip .tip) (.node 24511 127 .tip .tip)))) (.node 78943 89 (.node 48703 113 (.node 33017 137 (.node 32761 181 .tip .tip) (.node 46603 29 .tip .tip)) (.node 62431 149 (.node 54343 31 .tip .tip) (.node 62707 73 .tip .tip))) (.node 104641 269 (.node 88063 83 (.node 80887 47 .tip .tip) (.node 93451 113 .tip .tip)) (.node 105463 263 (.node 104647 227 .tip .tip) (.node 123943 41 .tip .tip))))) (.node 389887 31 (.node 196093 157 (.node 174751 37 (.node 160273 83 (.node 141727 239 .tip .tip) (.node 167527 233 .tip .tip)) (.node 195583 131 (.node 194563 53 .tip .tip) (.node 195847 151 .tip .tip))) (.node 308257 281 (.node 247903 157 (.node 241897 71 .tip .tip) (.node 307927 71 .tip .tip)) (.node 315871 73 (.node 314767 53 .tip .tip) (.node 389821 457 .tip .tip)))) (.node 501541 263 (.node 401623 223 (.node 391933 31 (.node 391927 349 .tip .tip) (.node 392191 173 .tip .tip)) (.node 424321 211 (.node 418567 89 .tip .tip) (.node 495553 277 .tip .tip))) (.node 566221 137 (.node 526333 107 (.node 525631 59 .tip .tip) (.node 526663 283 .tip .tip)) (.node 648667 53 (.node 647167 37 .tip .tip) (.node 699781 37 .tip .tip)))))) (.node 1934551 59 (.node 1233031 283 (.node 998911 967 (.node 862837 29 (.node 777493 199 (.node 746761 479 .tip .tip) (.node 836167 71 .tip .tip)) (.node 967117 439 (.node 869503 43 .tip .tip) (.node 967591 157 .tip .tip))) (.node 1052383 59 (.node 999391 97 (.node 999301 181 .tip .tip) (.node 999421 53 .tip .tip)) (.node 1052983 37 (.node 1052671 29 .tip .tip) (.node 1133617 53 .tip .tip)))) (.node 1566973 373 (.node 1398013 173 (.node 1294207 53 (.node 1292287 653 .tip .tip) (.node 1340137 571 .tip .tip)) (.node 1559287 113 (.node 1490563 739 .tip .tip) (.node 1566841 29 .tip .tip))) (.node 1674367 547 (.node 1567711 29 (.node 1567231 661 .tip .tip) (.node 1607623 593 .tip .tip)) (.node 1725421 37 (.node 1687423 29 .tip .tip) (.node 1739263 1069 .tip .tip))))) (.node 2799127 599 (.node 2104831 829 (.node 2006167 1277 (.node 1998481 37 (.node 1979167 37 .tip .tip) (.node 1998847 991 .tip .tip)) (.node 2082943 719 (.node 2080513 71 .tip .tip) (.node 2096767 233 .tip .tip))) (.node 2564383 29 (.node 2462113 31 (.node 2264887 179 .tip .tip) (.node 2518111 227 .tip .tip)) (.node 2588197 313 (.node 2568193 397 .tip .tip) (.node 2798953 127 .tip .tip)))) (.node 3348607 709 (.node 3133687 577 (.node 2986681 29 (.node 2981413 769 .tip .tip) (.node 3133567 37 .tip .tip)) (.node 3133951 379 (.node 3133693 79 .tip .tip) (.node 3215041 31 .tip .tip))) (.node 3864241 151 (.node 3844051 149 (.node 3451351 47 .tip .tip) (.node 3862981 307 .tip .tip)) (.node 3870367 409 (.node 3868471 881 .tip .tip) (.node 3958081 1249 .tip .tip))))))) (.node 16775071 1447 (.node 8388607 47 (.node 5973607 31 (.node 4210903 53 (.node 4154503 73 (.node 3997687 317 (.node 3997207 53 .tip .tip) (.node 4133341 29 .tip .tip)) (.node 4193767 41 (.node 4160773 113 .tip .tip) (.node 4209133 463 .tip .tip))) (.node 5043343 71 (.node 4926847 41 (.node 4535287 1091 .tip .tip) (.node 4932127 53 .tip .tip)) (.node 5197567 149 (.node 5188081 83 .tip .tip) (.node 5368807 71 .tip .tip)))) (.node 6902617 97 (.node 6383161 29 (.node 6237151 313 (.node 6209767 103 .tip .tip) (.node 6238207 107 .tip .tip)) (.node 6433663 811 (.node 6420607 431 .tip .tip) (.node 6696961 31 .tip .tip))) (.node 7991293 2647 (.node 7724701 29 (.node 7665211 157 .tip .tip) (.node 7990783 59 .tip .tip)) (.node 8267191 211 (.node 8024671 37 .tip .tip) (.node 8387551 137 .tip .tip))))) (.node 12541951 563 (.node 10721791 419 (.node 9776713 59 (.node 9069901 89 (.node 8418301 449 .tip .tip) (.node 9070591 29 .tip .tip)) (.node 10313923 181 (.node 9833503 1109 .tip .tip) (.node 10352791 31 .tip .tip))) (.node 11947093 89 (.node 11270143 31 (.node 11182081 29 .tip .tip) (.node 11944021 31 .tip .tip)) (.node 12534733 449 (.node 12419551 907 .tip .tip) (.node 12534751 113 .tip .tip)))) (.node 15467071 907 (.node 13497943 101 (.node 12860167 347 (.node 12841183 37 .tip .tip) (.node 13394167 41 .tip .tip)) (.node 15451927 1103 (.node 15448141 433 .tip .tip) (.node 15456967 67 .tip .tip))) (.node 16508221 29 (.node 15988831 29 (.node 15481471 47 .tip .tip) (.node 15990661 223 .tip .tip)) (.node 16646143 113 (.node 16514317 577 .tip .tip) (.node 16710151 227 .tip .tip)))))) (.node 31977541 79 (.node 24839071 41 (.node 21308821 2819 (.node 17255383 41 (.node 16777087 71 (.node 16775167 1531 .tip .tip) (.node 16836607 43 .tip .tip)) (.node 19544281 59 (.node 17998423 1619 .tip .tip) (.node 20054863 29 .tip .tip))) (.node 22364191 29 (.node 22357591 337 (.node 21439687 37 .tip .tip) (.node 22362553 47 .tip .tip)) (.node 22544383 41 (.node 22391647 179 .tip .tip) (.node 23884141 2027 .tip .tip)))) (.node 26789887 37 (.node 25075711 83 (.node 25068541 89 (.node 24839167 29 .tip .tip) (.node 25069567 1307 .tip .tip)) (.node 25682431 137 (.node 25080841 59 .tip .tip) (.node 25734343 2803 .tip .tip))) (.node 27828223 3049 (.node 27000703 157 (.node 26968063 643 .tip .tip) (.node 27071761 29 .tip .tip)) (.node 30945247 191 (.node 30895021 479 .tip .tip) (.node 31913983 139 .tip .tip))))) (.node 42950461 1109 (.node 35955223 2251 (.node 33550207 761 (.node 33288223 887 (.node 31981561 467 .tip .tip) (.node 33432241 53 .tip .tip)) (.node 33554431 31 (.node 33550303 29 .tip .tip) (.node 33673183 83 .tip .tip))) (.node 40368583 383 (.node 36238207 37 (.node 36231751 5927 .tip .tip) (.node 39394591 5801 .tip .tip)) (.node 42887167 31 (.node 41091103 107 .tip .tip) (.node 42950377 37 .tip .tip)))) (.node 50139007 53 (.node 47845891 1129 (.node 44736511 2731 (.node 44725111 3643 .tip .tip) (.node 45088423 1213 .tip .tip)) (.node 49775617 3947 (.node 49678207 311 .tip .tip) (.node 49899571 47 .tip .tip))) (.node 51443761 53 (.node 50158621 41 (.node 50143231 233 .tip .tip) (.node 51066271 4003 .tip .tip)) (.node 53514751 61 (.node 51466423 271 .tip .tip) .tip))))))) (.node 211755391 1931 (.node 123595231 397 (.node 72551551 229 (.node 63963127 619 (.node 61827901 1973 (.node 55221631 113 (.node 53579521 443 (.node 53576701 3389 .tip .tip) (.node 54127063 71 .tip .tip)) (.node 61804543 139 (.node 61792567 6983 .tip .tip) (.node 61826641 4447 .tip .tip))) (.node 63832063 47 (.node 63430657 2143 (.node 63329311 31 .tip .tip) (.node 63430903 71 .tip .tip)) (.node 63955327 5821 (.node 63930367 3109 .tip .tip) (.node 63963013 31 .tip .tip)))) (.node 67096573 397 (.node 66135007 73 (.node 64176193 41 (.node 64175983 31 .tip .tip) (.node 66029101 31 .tip .tip)) (.node 66576193 61 (.node 66547783 79 .tip .tip) (.node 66853561 37 .tip .tip))) (.node 67379881 4703 (.node 67346413 109 (.node 67100287 29 .tip .tip) (.node 67358671 89 .tip .tip)) (.node 72476407 139 (.node 71997823 1031 .tip .tip) (.node 72476671 103 .tip .tip))))) (.node 95552173 83 (.node 85263481 859 (.node 82826917 4813 (.node 80594743 83 (.node 72564607 43 .tip .tip) (.node 82511137 103 .tip .tip)) (.node 83165353 71 (.node 82829311 463 .tip .tip) (.node 85235287 71 .tip .tip))) (.node 89463391 97 (.node 89456767 1033 (.node 89456701 7951 .tip .tip) (.node 89462101 211 .tip .tip)) (.node 90177277 113 (.node 90166441 2137 .tip .tip) (.node 95389663 37 .tip .tip)))) (.node 102881137 1493 (.node 100302847 887 (.node 100277887 1777 (.node 99493831 199 .tip .tip) (.node 100290601 379 .tip .tip)) (.node 102729343 1013 (.node 102130591 2053 .tip .tip) (.node 102756487 107 .tip .tip))) (.node 110441887 2333 (.node 106033957 5897 (.node 102881341 41 .tip .tip) (.node 108293623 719 .tip .tip)) (.node 123009661 53 (.node 111292513 127 .tip .tip) (.node 123580087 307 .tip .tip)))))) (.node 166099711 4751 (.node 143995393 263 (.node 133510183 101 (.node 127837321 47 (.node 126666751 29 (.node 123851773 2953 .tip .tip) (.node 127663153 349 .tip .tip)) (.node 127926247 43 (.node 127845127 97 .tip .tip) (.node 133168897 109 .tip .tip))) (.node 134200831 41 (.node 133728967 719 (.node 133696201 61 .tip .tip) (.node 134193151 1381 .tip .tip)) (.node 134216701 31 (.node 134216671 229 .tip .tip) (.node 134748841 71 .tip .tip)))) (.node 161148991 53 (.node 156427423 41 (.node 144927007 29 (.node 143995441 61 .tip .tip) (.node 145092097 6229 .tip .tip)) (.node 157654087 223 (.node 157569823 4057 .tip .tip) (.node 157827463 14653 .tip .tip))) (.node 165412861 3089 (.node 164380543 61 (.node 164378623 7907 .tip .tip) (.node 165392671 47 .tip .tip)) (.node 165674941 29 (.node 165644671 37 .tip .tip) (.node 165675007 173 .tip .tip))))) (.node 191104351 347 (.node 178913407 89 (.node 171506497 211 (.node 166330621 109 (.node 166321543 41 .tip .tip) (.node 170526841 1657 .tip .tip)) (.node 178913311 59 (.node 178860391 337 .tip .tip) (.node 178913341 617 .tip .tip))) (.node 179100637 83 (.node 178945783 113 (.node 178926697 47 .tip .tip) (.node 178946023 37 .tip .tip)) (.node 180332797 31 (.node 180332023 53 .tip .tip) (.node 190860583 31 .tip .tip)))) (.node 200671231 67 (.node 200556541 331 (.node 198712573 31 (.node 191153503 457 .tip .tip) (.node 200536201 677 .tip .tip)) (.node 200634487 2027 (.node 200572927 11813 .tip .tip) (.node 200667127 15649 .tip .tip))) (.node 205760263 41 (.node 205443871 6043 (.node 204257401 2029 .tip .tip) (.node 205458943 199 .tip .tip)) (.node 211710637 1429 (.node 205775047 269 .tip .tip) .tip)))))) (.node 401113087 47 (.node 287974783 523 (.node 253722631 31 (.node 220886527 3967 (.node 215980081 29 (.node 214318087 13963 (.node 214310911 1531 .tip .tip) (.node 215744383 101 .tip .tip)) (.node 220846237 43 (.node 216914617 227 .tip .tip) (.node 220854013 31 .tip .tip))) (.node 247170271 6257 (.node 222593023 71 (.node 222585343 5437 .tip .tip) (.node 245379493 8147 .tip .tip)) (.node 247598167 101 (.node 247582207 37 .tip .tip) (.node 253317247 137 .tip .tip)))) (.node 264533887 383 (.node 256377007 59 (.node 255852031 9013 (.node 255821311 491 .tip .tip) (.node 256359721 73 .tip .tip)) (.node 264131551 8287 (.node 264116407 1033 .tip .tip) (.node 264531853 431 .tip .tip))) (.node 267020023 29 (.node 266309473 41 (.node 266305537 41 .tip .tip) (.node 266337541 131 .tip .tip)) (.node 269519527 41 (.node 269410303 41 .tip .tip) (.node 287641537 6421 .tip .tip))))) (.node 331317247 9067 (.node 322849663 29 (.node 315156733 1297 (.node 313170061 107 (.node 290206141 137 .tip .tip) (.node 315156703 563 .tip .tip)) (.node 315656191 349 (.node 315318271 191 .tip .tip) (.node 322318327 61 .tip .tip))) (.node 330823201 11161 (.node 330765151 59 (.node 322849783 191 .tip .tip) (.node 330784081 167 .tip .tip)) (.node 331307671 97 (.node 330825727 89 .tip .tip) (.node 331309567 17327 .tip .tip)))) (.node 382295293 1531 (.node 357826561 491 (.node 340941151 13147 (.node 332639623 7727 .tip .tip) (.node 355468873 107 .tip .tip)) (.node 360710143 139 (.node 357892063 61 .tip .tip) (.node 382090573 29 .tip .tip))) (.node 401039641 3463 (.node 397975327 2423 (.node 382329901 79 .tip .tip) (.node 397979137 73 .tip .tip)) (.node 401096671 1009 (.node 401047741 1607 .tip .tip) (.node 401111551 2269 .tip .tip)))))) (.node 536870911 233 (.node 495122071 15809 (.node 432012487 53 (.node 428117761 43 (.node 401339401 7019 (.node 401145343 97 .tip .tip) (.node 423491863 3137 .tip .tip)) (.node 431980543 71 (.node 428613631 41 .tip .tip) (.node 432011263 47 .tip .tip))) (.node 441772711 37 (.node 433172881 6449 (.node 432013303 31 .tip .tip) (.node 441772423 3461 .tip .tip)) (.node 490571671 967 (.node 444466303 2087 .tip .tip) (.node 494623231 149 .tip .tip)))) (.node 511705087 29 (.node 511349287 37 (.node 495164407 227 (.node 495163783 109 .tip .tip) (.node 506634241 83 .tip .tip)) (.node 511439041 29 (.node 511380511 1429 .tip .tip) (.node 511701061 53 .tip .tip))) (.node 533225983 311 (.node 528458173 113 (.node 528262087 509 .tip .tip) (.node 529069951 241 .tip .tip)) (.node 534040477 103 (.node 533233663 1951 .tip .tip) (.node 536803327 5197 .tip .tip))))) (.node 657522433 47 (.node 580368391 31 (.node 538995367 4211 (.node 538897783 263 (.node 538247167 131 .tip .tip) (.node 538993561 107 .tip .tip)) (.node 575981767 31 (.node 539205943 5281 .tip .tip) (.node 579811261 127 .tip .tip))) (.node 630616351 7883 (.node 580515127 29 (.node 580473853 31 .tip .tip) (.node 630559561 31 .tip .tip)) (.node 645545143 251 (.node 644595967 61 .tip .tip) (.node 645699583 47 .tip .tip)))) (.node 662699767 73 (.node 661651447 2221 (.node 661570687 71 (.node 661566901 2459 .tip .tip) (.node 661646407 9791 .tip .tip)) (.node 662634463 2003 (.node 662513161 20117 .tip .tip) (.node 662694973 43 .tip .tip))) (.node 687478783 1321 (.node 682107001 2153 (.node 664432903 67 .tip .tip) (.node 686194687 7127 .tip .tip)) (.node 715441567 47 (.node 710115673 149 .tip .tip) .tip)))))))) (.node 5725224991 139 (.node 2045767873 307 (.node 1253197783 71 (.node 883384951 4079 (.node 798490591 31 (.node 757206511 367 (.node 715784191 41 (.node 715706503 37 (.node 715653247 10333 .tip .tip) (.node 715707133 26879 .tip .tip)) (.node 721414783 167 (.node 721332223 113 .tip .tip) (.node 721418911 487 .tip .tip))) (.node 795673147 727 (.node 764597341 37 (.node 764590591 41 .tip .tip) (.node 794850943 31 .tip .tip)) (.node 796022791 4789 (.node 795958783 311 .tip .tip) (.node 796409881 107 .tip .tip)))) (.node 821833927 73 (.node 802416661 53 (.node 802225663 71 (.node 802144807 89 .tip .tip) (.node 802226167 191 .tip .tip)) (.node 815370463 31 (.node 802537951 31 .tip .tip) (.node 817029361 4339 .tip .tip))) (.node 864026623 6091 (.node 863855623 181 (.node 862971463 3257 .tip .tip) (.node 864024151 271 .tip .tip)) (.node 882146833 2339 (.node 867658471 257 .tip .tip) (.node 883384477 281 .tip .tip))))) (.node 1023285247 2797 (.node 990247303 33469 (.node 988677301 2711 (.node 981144133 37 (.node 883416031 53 .tip .tip) (.node 982511623 6163 .tip .tip)) (.node 989246431 53 (.node 988923391 15443 .tip .tip) (.node 990245407 41 .tip .tip))) (.node 1014829567 29 (.node 990696001 1123 (.node 990328831 163 .tip .tip) (.node 1014410743 13913 .tip .tip)) (.node 1022885887 7417 (.node 1014894337 31 .tip .tip) (.node 1023283783 2423 .tip .tip)))) (.node 1068084223 15259 (.node 1056915841 37 (.node 1025508031 41 (.node 1023408103 97 .tip .tip) (.node 1056903181 31 .tip .tip)) (.node 1064840263 127 (.node 1064764543 1489 .tip .tip) (.node 1065133183 503 .tip .tip))) (.node 1073733613 29 (.node 1073545183 1483 (.node 1069569271 29 .tip .tip) (.node 1073604607 43 .tip .tip)) (.node 1077991423 863 (.node 1073733631 8941 .tip .tip) (.node 1159626751 1201 .tip .tip)))))) (.node 1604643541 709 (.node 1372140031 163 (.node 1323136327 31 (.node 1289191711 3767 (.node 1261273087 349 (.node 1261273063 83 .tip .tip) (.node 1279120123 109 .tip .tip)) (.node 1312804333 73 (.node 1289273311 131 .tip .tip) (.node 1314804583 37 .tip .tip))) (.node 1325389633 107 (.node 1325026327 29 (.node 1323292807 9649 .tip .tip) (.node 1325268991 4397 .tip .tip)) (.node 1325396263 71 (.node 1325389951 20549 .tip .tip) (.node 1363764607 4057 .tip .tip)))) (.node 1591548583 271 (.node 1431393631 53 (.node 1374502567 23761 (.node 1372221847 89 .tip .tip) (.node 1374502783 43 .tip .tip)) (.node 1529319607 269 (.node 1442663071 233 .tip .tip) (.node 1589706751 53 .tip .tip))) (.node 1604386687 1693 (.node 1591916551 109 (.node 1591913503 4451 .tip .tip) (.node 1604190967 2719 .tip .tip)) (.node 1604386813 103 (.node 1604386807 29 .tip .tip) (.node 1604571181 619 .tip .tip))))) (.node 1766769271 12347 (.node 1683396937 31 (.node 1634059093 823 (.node 1605337087 53 (.node 1605337021 29 .tip .tip) (.node 1605369343 461 .tip .tip)) (.node 1644209143 29 (.node 1644103807 4799 .tip .tip) (.node 1646925823 59 .tip .tip))) (.node 1727605783 457 (.node 1714454263 181 (.node 1714245241 47 .tip .tip) (.node 1714454527 827 .tip .tip)) (.node 1728049951 131 (.node 1727839831 9007 .tip .tip) (.node 1732064401 1361 .tip .tip)))) (.node 1978492927 7069 (.node 1884596341 929 (.node 1766832127 197 (.node 1766771143 43 .tip .tip) (.node 1767090847 929 .tip .tip)) (.node 1977523711 40699 (.node 1962286687 67 .tip .tip) (.node 1978482823 3697 .tip .tip))) (.node 2042376703 14923 (.node 2029655071 701 (.node 2028657271 29 .tip .tip) (.node 2029789183 353 .tip .tip)) (.node 2045522047 29 (.node 2045397181 71 .tip .tip) (.node 2045640703 89 .tip .tip))))))) (.node 3534184447 349 (.node 2728428007 7753 (.node 2303927071 9041 (.node 2147090431 7247 (.node 2051212831 2239 (.node 2046819967 47 (.node 2045771263 659 .tip .tip) (.node 2046820081 41 .tip .tip)) (.node 2130086953 47 (.node 2116279807 45707 .tip .tip) (.node 2130702367 61 .tip .tip))) (.node 2155085311 31 (.node 2147466751 31 (.node 2147213311 71 .tip .tip) (.node 2152988671 37 .tip .tip)) (.node 2191308121 29 (.node 2155864063 367 .tip .tip) (.node 2211922837 103 .tip .tip)))) (.node 2562619207 36787 (.node 2522238247 1907 (.node 2319245311 2129 (.node 2318832127 683 .tip .tip) (.node 2501556583 4021 .tip .tip)) (.node 2559090517 31 (.node 2522541127 17749 .tip .tip) (.node 2562473293 4481 .tip .tip))) (.node 2650517761 691 (.node 2646267607 4547 (.node 2578546687 29 .tip .tip) (.node 2646585631 223 .tip .tip)) (.node 2727354463 733 (.node 2650800127 67 .tip .tip) (.node 2727525313 29 .tip .tip))))) (.node 3209685013 3463 (.node 2885675647 179 (.node 2862616573 11393 (.node 2862613471 1123 (.node 2748330271 59 .tip .tip) (.node 2862614527 61 .tip .tip)) (.node 2863136767 149 (.node 2863136383 743 .tip .tip) (.node 2885152681 2927 .tip .tip))) (.node 3185590783 31 (.node 3057669631 59 (.node 3052675063 47123 .tip .tip) (.node 3183490741 43271 .tip .tip)) (.node 3208896511 44699 (.node 3185639551 179 .tip .tip) (.node 3208904701 89 .tip .tip)))) (.node 3429089407 41 (.node 3388086271 479 (.node 3288201031 31 (.node 3287101693 61 .tip .tip) (.node 3288418303 23447 .tip .tip)) (.node 3428844541 113 (.node 3393304063 5641 .tip .tip) (.node 3428908543 31 .tip .tip))) (.node 3533537911 61 (.node 3456099697 31 (.node 3451471063 691 .tip .tip) (.node 3470635177 29389 .tip .tip)) (.node 3533664223 1483 (.node 3533542303 61 .tip .tip) (.node 3534183973 25033 .tip .tip)))))) (.node 4305944491 607 (.node 4093640701 241 (.node 4059318271 103 (.node 3960981631 31 (.node 3954709207 29 (.node 3561365503 29 .tip .tip) (.node 3956905087 29 .tip .tip)) (.node 4053075967 71 (.node 3960989623 41 .tip .tip) (.node 4059082813 103 .tip .tip))) (.node 4093608373 31 (.node 4091250193 83 (.node 4061394943 3217 .tip .tip) (.node 4093509631 149 .tip .tip)) (.node 4093640167 3833 (.node 4093632511 76831 .tip .tip) (.node 4093640191 101 .tip .tip)))) (.node 4278042751 317 (.node 4227665401 139 (.node 4225783021 373 (.node 4102032127 31 .tip .tip) (.node 4227663367 49009 .tip .tip)) (.node 4265836543 43 (.node 4261404481 3931 .tip .tip) (.node 4272320383 1607 .tip .tip))) (.node 4294436863 21407 (.node 4279947241 14557 (.node 4279320853 101111 .tip .tip) (.node 4294418431 37 .tip .tip)) (.node 4294959103 59 (.node 4294443007 33601 .tip .tip) (.node 4294967293 9241 .tip .tip))))) (.node 5165572183 37 (.node 4644121087 2953 (.node 4638502783 4517 (.node 4637657671 617 (.node 4313022463 12007 .tip .tip) (.node 4638490111 157 .tip .tip)) (.node 4643790847 269 (.node 4638507007 191 .tip .tip) (.node 4644121021 11593 .tip .tip))) (.node 5042507263 1987 (.node 5010720991 31 (.node 5003113183 12697 .tip .tip) (.node 5042184703 6577 .tip .tip)) (.node 5125238407 1151 (.node 5050499071 27031 .tip .tip) (.node 5157093247 67 .tip .tip)))) (.node 5446662541 397 (.node 5300105311 53 (.node 5292545311 41 (.node 5165596543 27791 .tip .tip) (.node 5293171231 179 .tip .tip)) (.node 5301559807 331 (.node 5300953087 811 .tip .tip) (.node 5301598207 31 .tip .tip))) (.node 5496649537 43 (.node 5455058431 47 (.node 5454708673 15173 .tip .tip) (.node 5456856991 5431 .tip .tip)) (.node 5687501983 503 (.node 5497648381 103 .tip .tip) .tip))))))) (.node 11539207681 43 (.node 8187279871 71 (.node 6587992063 31 (.node 6358802413 347 (.node 5770657663 43 (.node 5726265343 73 (.node 5725651873 59 (.node 5725574527 2111 .tip .tip) (.node 5726262613 2339 .tip .tip)) (.node 5731220413 37 (.node 5726273023 11351 .tip .tip) (.node 5770652287 293 .tip .tip))) (.node 6059823541 113 (.node 5771350951 149 (.node 5771345791 677 .tip .tip) (.node 6057652063 13337 .tip .tip)) (.node 6113449183 739 (.node 6105350143 67 .tip .tip) (.node 6116724703 21617 .tip .tip)))) (.node 6418284727 29 (.node 6371279071 101 (.node 6368182333 27647 (.node 6358802431 1447 .tip .tip) (.node 6368453353 379 .tip .tip)) (.node 6417547231 2879 (.node 6416634271 131 .tip .tip) (.node 6417743743 163 .tip .tip))) (.node 6532888381 41 (.node 6418598503 41 (.node 6418592533 29 .tip .tip) (.node 6418598623 29 .tip .tip)) (.node 6584826253 349 (.node 6584405887 151 .tip .tip) (.node 6584827903 157 .tip .tip))))) (.node 7536291583 73 (.node 6911368063 53 (.node 6849888223 2383 (.node 6786173311 353 (.node 6786172993 151 .tip .tip) (.node 6849884191 563 .tip .tip)) (.node 6903804631 6581 (.node 6857689087 31 .tip .tip) (.node 6903824383 113 .tip .tip))) (.node 7067079457 563 (.node 6912199807 37 (.node 6911688703 25097 .tip .tip) (.node 7057184767 12037 .tip .tip)) (.node 7123970647 73 (.node 7068363391 53 .tip .tip) (.node 7124025343 665113 .tip .tip)))) (.node 8122793983 79 (.node 7913810143 587 (.node 7860090463 739 (.node 7851983533 1993 .tip .tip) (.node 7909428511 47 .tip .tip)) (.node 8106147871 31 (.node 7913971423 54673 .tip .tip) (.node 8118620287 31 .tip .tip))) (.node 8186265601 31643 (.node 8181064543 367 (.node 8169979903 89 .tip .tip) (.node 8181555973 47 .tip .tip)) (.node 8187216991 1523 (.node 8186281981 1249 .tip .tip) (.node 8187257983 79 .tip .tip)))))) (.node 9276981247 479 (.node 8558653951 211 (.node 8465019391 53 (.node 8451723793 211 (.node 8187280351 14303 (.node 8187280327 31 .tip .tip) (.node 8187281407 103 .tip .tip)) (.node 8455326751 53 (.node 8452193401 63977 .tip .tip) (.node 8464962487 173 .tip .tip))) (.node 8521785343 29 (.node 8521265023 191 (.node 8521264897 3079 .tip .tip) (.node 8521777213 821 .tip .tip)) (.node 8544647647 97 (.node 8531738623 1801 .tip .tip) (.node 8556524161 101 .tip .tip)))) (.node 8623925887 10607 (.node 8589867007 43 (.node 8588296201 61 (.node 8559894487 46309 .tip .tip) (.node 8588869633 1447 .tip .tip)) (.node 8623057921 277 (.node 8589868927 761 .tip .tip) (.node 8623896991 41 .tip .tip))) (.node 9204528961 37 (.node 8847691351 17359 (.node 8624991943 163 .tip .tip) (.node 9204504823 67 .tip .tip)) (.node 9214040503 31 (.node 9204537343 2371 .tip .tip) (.node 9276980191 79 .tip .tip))))) (.node 10602071047 12479 (.node 10249893151 47 (.node 9286596607 283 (.node 9285894271 449 (.node 9277005823 107 .tip .tip) (.node 9286596601 29 .tip .tip)) (.node 10090107721 29 (.node 9287581663 307 .tip .tip) (.node 10090184581 63689 .tip .tip))) (.node 10520282743 59 (.node 10328722303 47 (.node 10313535487 84869 .tip .tip) (.node 10331193343 101 .tip .tip)) (.node 10586423167 1879 (.node 10586403103 43 .tip .tip) (.node 10600210591 359 .tip .tip)))) (.node 11447065087 251 (.node 10893325087 1801 (.node 10603196287 47 (.node 10603119103 53 .tip .tip) (.node 10603200511 53 .tip .tip)) (.node 10999308343 101 (.node 10976415871 29 .tip .tip) (.node 11447032837 73 .tip .tip))) (.node 11452459351 173 (.node 11450454013 139 (.node 11450453983 277 .tip .tip) (.node 11451307381 101 .tip .tip)) (.node 11538514303 66697 (.node 11452459687 29 .tip .tip) .tip)))))) (.node 16371040351 223 (.node 13551739561 103 (.node 12833235781 107 (.node 12233557471 863 (.node 11542636543 5527 (.node 11540611063 58099 (.node 11540594437 194309 .tip .tip) (.node 11542633447 29 .tip .tip)) (.node 12226867153 37 (.node 12115257367 7523 .tip .tip) (.node 12230678527 31 .tip .tip))) (.node 12742558111 15241 (.node 12736364671 7873 (.node 12717615103 809 .tip .tip) (.node 12736906453 1987 .tip .tip)) (.node 12742619167 109 (.node 12742558207 5333 .tip .tip) (.node 12755883961 41 .tip .tip)))) (.node 12837123847 29 (.node 12835594333 184879 (.node 12835567543 41 (.node 12835520881 1471 .tip .tip) (.node 12835586047 37 .tip .tip)) (.node 12835618813 131 (.node 12835618687 74713 .tip .tip) (.node 12836667391 21227 .tip .tip))) (.node 13045927423 43 (.node 12841317613 347 (.node 12837197311 2659 .tip .tip) (.node 12842958847 547 .tip .tip)) (.node 13167786817 199 (.node 13149342847 283 .tip .tip) (.node 13169652511 2633 .tip .tip))))) (.node 14243345023 7433 (.node 13807543423 29 (.node 13572346537 991 (.node 13572319447 53 (.node 13552345087 27337 .tip .tip) (.node 13572345991 173 .tip .tip)) (.node 13715382271 229 (.node 13697268007 53 .tip .tip) (.node 13716357631 24821 .tip .tip))) (.node 13823351041 647 (.node 13821689983 29311 (.node 13807622431 97 .tip .tip) (.node 13822718653 59 .tip .tip)) (.node 14111805151 31 (.node 13824425983 19571 .tip .tip) (.node 14114349343 41 .tip .tip)))) (.node 16238311423 113 (.node 15827943421 227 (.node 15822774271 2447 (.node 15821963263 41 .tip .tip) (.node 15827620351 37 .tip .tip)) (.node 16235525101 197 (.node 16229133511 47 .tip .tip) (.node 16237240321 37 .tip .tip))) (.node 16255170103 29 (.node 16246116343 35081 (.node 16245464023 3271 .tip .tip) (.node 16246603777 62143 .tip .tip)) (.node 16366108663 3109 (.node 16366045441 231607 .tip .tip) (.node 16366127383 31 .tip .tip)))))) (.node 18409074601 281 (.node 17060352823 4831 (.node 17037524863 47 (.node 16903132087 3863 (.node 16374531583 47 (.node 16374437887 10267 .tip .tip) (.node 16374562807 10289 .tip .tip)) (.node 16930238461 8171 (.node 16910653471 67 .tip .tip) (.node 17037444223 431 .tip .tip))) (.node 17043809863 151 (.node 17043473143 193 (.node 17042130943 59 .tip .tip) (.node 17043554431 331 .tip .tip)) (.node 17045517343 131 (.node 17045516833 41 .tip .tip) (.node 17045521153 61 .tip .tip)))) (.node 17179738111 61 (.node 17176690693 263 (.node 17110004641 6047 (.node 17089298047 61 .tip .tip) (.node 17113089373 37 .tip .tip)) (.node 17177673727 73 (.node 17177640967 67 .tip .tip) (.node 17179737823 59 .tip .tip))) (.node 17249983801 4283 (.node 17244552991 859 (.node 17179820023 29 .tip .tip) (.node 17247793897 16631 .tip .tip)) (.node 18409058431 135743 (.node 18409048351 947 .tip .tip) (.node 18409073041 151 .tip .tip))))) (.node 21172680007 1847 (.node 20169950263 439 (.node 18573193087 47 (.node 18550630687 41 (.node 18428090143 73 .tip .tip) (.node 18550646017 53 .tip .tip)) (.node 18576484351 103 (.node 18575163391 37 .tip .tip) (.node 20042843581 3907 .tip .tip))) (.node 21094663423 29 (.node 20200701943 47 (.node 20200701823 503 .tip .tip) (.node 20632254463 37 .tip .tip)) (.node 21170181247 131 (.node 21168969727 127 .tip .tip) (.node 21170241823 88883 .tip .tip)))) (.node 21206392567 41 (.node 21206234143 41 (.node 21202517383 359 (.node 21172684927 36389 .tip .tip) (.node 21204303871 331 .tip .tip)) (.node 21206239231 97 (.node 21206234173 193 .tip .tip) (.node 21206340223 239 .tip .tip))) (.node 21986642143 137 (.node 21842884837 971 (.node 21827424061 857 .tip .tip) (.node 21952820737 14821 .tip .tip)) (.node 21996635623 149 (.node 21990637567 479 .tip .tip) .tip))))))))) (.node 645398349823 263 (.node 102722761087 1319 (.node 45801815551 31 (.node 32679826117 173 (.node 25671172063 5059 (.node 25435113973 1597 (.node 23078404357 557 (.node 22902297601 3697 (.node 22900915711 79 (.node 22900903933 27793 .tip .tip) (.node 22900916221 43 .tip .tip)) (.node 22930347871 31 (.node 22904919391 48487 .tip .tip) (.node 23078305303 59 .tip .tip))) (.node 24461350933 61 (.node 24419722783 31 (.node 24270252703 41 .tip .tip) (.node 24453703093 1217 .tip .tip)) (.node 24467052481 61 (.node 24466898821 43 .tip .tip) (.node 24467281183 173 .tip .tip)))) (.node 25668079453 31 (.node 25470579487 2377 (.node 25435209727 269 (.node 25435209661 491 .tip .tip) (.node 25435234303 101 .tip .tip)) (.node 25485116287 2417 (.node 25472745343 67 .tip .tip) (.node 25666438801 46141 .tip .tip))) (.node 25670188927 461 (.node 25668633853 1213 (.node 25668601093 251 .tip .tip) (.node 25670187007 503 .tip .tip)) (.node 25671135103 348731 (.node 25670779633 61 .tip .tip) (.node 25671139327 4909 .tip .tip))))) (.node 28273453567 38629 (.node 26350813183 271 (.node 25685393407 244877 (.node 25677333181 113 (.node 25677327061 101 .tip .tip) (.node 25680690271 6997 .tip .tip)) (.node 26307330823 211 (.node 25685909503 107 .tip .tip) (.node 26337208327 53 .tip .tip))) (.node 27645437311 107 (.node 27615243217 188311 (.node 27610241023 101 .tip .tip) (.node 27641692543 41 .tip .tip)) (.node 28268308351 61 (.node 27648799231 4733 .tip .tip) (.node 28268338303 73 .tip .tip)))) (.node 31682131717 881 (.node 31637471743 3167 (.node 28496019847 877 (.node 28495883881 77359 .tip .tip) (.node 30146711527 41 .tip .tip)) (.node 31643685103 877 (.node 31640379391 163 .tip .tip) (.node 31655725183 73 .tip .tip))) (.node 32471050207 2203 (.node 31687933951 73 (.node 31687852543 89 .tip .tip) (.node 32458516351 641 .tip .tip)) (.node 32476626943 110321 (.node 32476618807 61 .tip .tip) (.node 32493208063 193 .tip .tip)))))) (.node 34509169921 50857 (.node 34126856857 199 (.node 32749125631 353 (.node 32745062407 29 (.node 32732098687 263 (.node 32730251263 16661 .tip .tip) (.node 32732285983 31 .tip .tip)) (.node 32749059583 67931 (.node 32745127927 251 .tip .tip) (.node 32749121407 2953 .tip .tip))) (.node 34086946303 31 (.node 33808678381 9227 (.node 32816256937 1381 .tip .tip) (.node 33860077567 73 .tip .tip)) (.node 34087616383 71 (.node 34087371181 827 .tip .tip) (.node 34091033671 74887 .tip .tip)))) (.node 34359670783 33773 (.node 34239541207 317 (.node 34226096647 59 (.node 34219998277 18199 .tip .tip) (.node 34226216701 29 .tip .tip)) (.node 34355281951 53 (.node 34353184807 89519 .tip .tip) (.node 34355412991 131 .tip .tip))) (.node 34495703551 29 (.node 34447818751 29 (.node 34359738367 31 .tip .tip) (.node 34495593343 43 .tip .tip)) (.node 34499967001 81839 (.node 34495725223 79273 .tip .tip) (.node 34508476543 29 .tip .tip))))) (.node 40360738303 43 (.node 40024905343 433 (.node 36862833151 761 (.node 36818144437 4327 (.node 36818115847 541 .tip .tip) (.node 36856180033 13901 .tip .tip)) (.node 37143577087 29 (.node 37101228613 2699 .tip .tip) (.node 39300394663 3469 .tip .tip))) (.node 40339900543 523 (.node 40337396863 51907 (.node 40085767681 32251 .tip .tip) (.node 40337477503 61 .tip .tip)) (.node 40360658047 103 (.node 40355811967 29 .tip .tip) (.node 40360661833 34483 .tip .tip)))) (.node 42412477831 73 (.node 42014546653 2089 (.node 41335138303 3547 (.node 41264482591 199 .tip .tip) (.node 42007174303 1523 .tip .tip)) (.node 42345692671 29 (.node 42340281727 1039 .tip .tip) (.node 42405036031 89 .tip .tip))) (.node 43973284351 2999 (.node 43637671423 53 (.node 42412680703 24371 .tip .tip) (.node 43640456533 167 .tip .tip)) (.node 43998641143 47279 (.node 43981187071 653 .tip .tip) (.node 45788131351 22447 .tip .tip))))))) (.node 67612528351 47 (.node 54861529087 157 (.node 50941167103 193 (.node 46170545401 7253 (.node 45849763327 107 (.node 45810120703 2111 (.node 45801865183 41 .tip .tip) (.node 45810188287 2053 .tip .tip)) (.node 46162509823 857 (.node 45857434621 29 .tip .tip) (.node 46170533791 53 .tip .tip))) (.node 48907562257 47 (.node 48839504071 8237 (.node 48525502897 2663 .tip .tip) (.node 48907495543 373 .tip .tip)) (.node 48935297023 53 (.node 48922714111 137 .tip .tip) (.node 50941158721 787 .tip .tip)))) (.node 51370784701 29 (.node 51342475231 263 (.node 51332943127 401 (.node 50970476671 53 .tip .tip) (.node 51337267711 95929 .tip .tip)) (.node 51348715783 43 (.node 51346522663 29 .tip .tip) (.node 51370688833 67 .tip .tip))) (.node 52701520903 59 (.node 52227026911 893671 (.node 51370784767 613 .tip .tip) (.node 52671147271 16361 .tip .tip)) (.node 54799073533 149 (.node 54789072031 1579 .tip .tip) (.node 54851483641 137 .tip .tip))))) (.node 63310481407 40169 (.node 56538626047 9221 (.node 55293404167 27617 (.node 55230158881 347 (.node 54865430527 1291 .tip .tip) (.node 55286680837 79 .tip .tip)) (.node 56447178961 33889 (.node 55297595167 2081 .tip .tip) (.node 56447220607 29 .tip .tip))) (.node 60290332513 691 (.node 56546867743 1721 (.node 56538627583 42043 .tip .tip) (.node 56983814143 31 .tip .tip)) (.node 60370279477 11311 (.node 60293416933 37 .tip .tip) (.node 63275347327 4789 .tip .tip)))) (.node 64953237631 1511 (.node 64849182721 277 (.node 63375706111 1061 (.node 63311450623 2579 .tip .tip) (.node 63375867871 71129 .tip .tip)) (.node 64942100407 54773 (.node 64941970381 29 .tip .tip) (.node 64950637183 757433 .tip .tip))) (.node 65464696831 29 (.node 65463935233 29 (.node 64953253633 172001 .tip .tip) (.node 65464696447 23039 .tip .tip)) (.node 65497751551 74381 (.node 65496154111 1571 .tip .tip) (.node 65498242687 2143 .tip .tip)))))) (.node 84690739711 143333 (.node 80170376497 787 (.node 68895111871 661 (.node 68445523921 47 (.node 68182471711 43 (.node 68175225343 877 .tip .tip) (.node 68357192191 10099 .tip .tip)) (.node 68710563871 373 (.node 68706369631 139 .tip .tip) (.node 68719345663 20897 .tip .tip))) (.node 74292772831 701 (.node 73636190113 211 (.node 68999933917 19979 .tip .tip) (.node 73706785783 251 .tip .tip)) (.node 74305936381 13297 (.node 74305936351 41 .tip .tip) (.node 78734993023 97 .tip .tip)))) (.node 82649154943 139 (.node 80721462487 953 (.node 80718893053 73 (.node 80679801343 421 .tip .tip) (.node 80721314833 131 .tip .tip)) (.node 80802644983 1013 (.node 80721477631 107 .tip .tip) (.node 82622184991 97 .tip .tip))) (.node 84029734903 71 (.node 82668589183 101 (.node 82649513983 877 .tip .tip) (.node 84018996553 101 .tip .tip)) (.node 84680724991 37 (.node 84162261697 919 .tip .tip) (.node 84690738961 29 .tip .tip))))) (.node 97876454911 101 (.node 91603730431 80527 (.node 84824956927 3607 (.node 84691219783 16063 (.node 84691144063 113 .tip .tip) (.node 84824952703 233 .tip .tip)) (.node 87946392607 1747 (.node 87309696247 89 .tip .tip) (.node 91553113837 263 .tip .tip))) (.node 91699526647 29 (.node 91620245503 59 (.node 91619674813 193 .tip .tip) (.node 91620368383 421559 .tip .tip)) (.node 92330522623 103 (.node 92324843551 349 .tip .tip) (.node 97867595263 1049 .tip .tip)))) (.node 102684656743 41 (.node 101895251377 61 (.node 101882317951 191953 (.node 101740838623 593 .tip .tip) (.node 101882691583 37 .tip .tip)) (.node 102680755711 3259 (.node 101940952327 31 .tip .tip) (.node 102684167071 829 .tip .tip))) (.node 102697576441 251 (.node 102684950527 29 (.node 102684949501 81049 .tip .tip) (.node 102697576063 181 .tip .tip)) (.node 102710116351 43 (.node 102697576447 61 .tip .tip) .tip))))))) (.node 261841485823 41 (.node 168059149273 101 (.node 135285292423 67 (.node 125631736543 37 (.node 110581749247 53 (.node 108578767903 98297 (.node 105222643711 155863 (.node 102741569407 73 .tip .tip) (.node 105349228801 137 .tip .tip)) (.node 109723049983 21433 (.node 109723025407 40177 .tip .tip) (.node 110460972871 193 .tip .tip))) (.node 110595196927 67 (.node 110594534431 43 (.node 110586702871 114769 .tip .tip) (.node 110594883583 97 .tip .tip)) (.node 113983535527 8861 (.node 112894299871 1039 .tip .tip) (.node 120586846111 1699 .tip .tip)))) (.node 130919974993 59 (.node 126751670263 4649 (.node 126620957767 29 (.node 126550674463 37 .tip .tip) (.node 126728526871 347 .tip .tip)) (.node 129906507013 1637 (.node 126751735807 53353 .tip .tip) (.node 130897032703 47 .tip .tip))) (.node 130980511741 277 (.node 130928359633 182603 (.node 130920630487 67 .tip .tip) (.node 130929393151 199 .tip .tip)) (.node 135227580703 239 (.node 130996237303 15641 .tip .tip) (.node 135234713527 41 .tip .tip))))) (.node 137791275007 103 (.node 136879993111 1429 (.node 136350271513 126041 (.node 136340238367 210437 (.node 135439399807 31 .tip .tip) (.node 136340240383 34883 .tip .tip)) (.node 136507427431 31 (.node 136364168977 569 .tip .tip) (.node 136879890241 37 .tip .tip))) (.node 137421914143 7817 (.node 137421127807 619 (.node 136958164831 29 .tip .tip) (.node 137421651967 28627 .tip .tip)) (.node 137437904893 31 (.node 137437642753 89 .tip .tip) (.node 137438953471 223 .tip .tip)))) (.node 148585545631 104087 (.node 147272380231 29 (.node 137999868007 157 (.node 137957832703 919 .tip .tip) (.node 138036019327 31 .tip .tip)) (.node 147450844543 1753 (.node 147413560561 71999 .tip .tip) (.node 148585544671 89527 .tip .tip))) (.node 161423247871 37 (.node 157498540201 31 (.node 148611872767 73 .tip .tip) (.node 160099620871 43 .tip .tip)) (.node 165245398321 1877 (.node 165057937783 29 .tip .tip) (.node 165259556863 227 .tip .tip)))))) (.node 205361496061 16189 (.node 183207264223 73 (.node 175924748287 61 (.node 169381440061 97 (.node 168325325527 167 (.node 168323229397 739 .tip .tip) (.node 169361853823 45823 .tip .tip)) (.node 169651208191 5689 (.node 169381480447 1447 .tip .tip) (.node 175622653951 79 .tip .tip))) (.node 183152525407 1579 (.node 181722247801 89 (.node 175925092351 41 .tip .tip) (.node 183120076861 29 .tip .tip)) (.node 183173685241 211 (.node 183160514917 31 .tip .tip) (.node 183206063101 124693 .tip .tip)))) (.node 195690856447 61 (.node 184682135167 1429 (.node 184627322911 47 (.node 183429737863 61 .tip .tip) (.node 184649676097 99089 .tip .tip)) (.node 184683241471 97 (.node 184682184703 89 .tip .tip) (.node 194102011591 631 .tip .tip))) (.node 203790503263 4517 (.node 195740854081 47 (.node 195736919551 1997 .tip .tip) (.node 203765448703 149 .tip .tip)) (.node 203881906687 229 (.node 203881904647 439 .tip .tip) (.node 205349070847 29 .tip .tip))))) (.node 220920694783 55823 (.node 205487341561 1861 (.node 205395152887 173 (.node 205369900927 121421 (.node 205369509343 41 .tip .tip) (.node 205395152383 41 .tip .tip)) (.node 205483138807 229 (.node 205445522143 10321 .tip .tip) (.node 205485901057 92809 .tip .tip))) (.node 219196424191 179 (.node 210445162567 81547 (.node 210389485567 32831 .tip .tip) (.node 210699571777 37 .tip .tip)) (.node 219419312113 53 (.node 219405934567 107057 .tip .tip) (.node 219461722111 283 .tip .tip)))) (.node 253092018961 127 (.node 221190815743 47 (.node 221189068657 31 (.node 220921958911 632447 .tip .tip) (.node 221189345281 37 .tip .tip)) (.node 227934808237 47 (.node 227608098103 29 .tip .tip) (.node 251267318647 361241 .tip .tip))) (.node 259396861951 83 (.node 253123035103 12437 (.node 253099768903 2801 .tip .tip) (.node 253133479447 131 .tip .tip)) (.node 259796369407 881 (.node 259795845151 29 .tip .tip) .tip)))))) (.node 391505819647 9059 (.node 323210584063 31 (.node 274875736063 79 (.node 270450113407 947 (.node 261982555201 88721 (.node 261858785791 227 (.node 261857736703 853 .tip .tip) (.node 261936645631 61 .tip .tip)) (.node 261992505343 4451 (.node 261992480767 54493 .tip .tip) (.node 261992970487 47 .tip .tip))) (.node 273759780487 149 (.node 272599879921 10501 (.node 272579723263 127997 .tip .tip) (.node 272680484863 31 .tip .tip)) (.node 274827567103 677 (.node 273915225853 405991 .tip .tip) (.node 274841993473 4507 .tip .tip)))) (.node 294901688071 2897 (.node 275999736703 31 (.node 275580447487 3203 (.node 274877120383 1511 .tip .tip) (.node 275964702367 491 .tip .tip)) (.node 294832558087 401 (.node 282784824913 503 .tip .tip) (.node 294901267201 959737 .tip .tip))) (.node 297223745407 491 (.node 297171091303 131 (.node 296810336287 31 .tip .tip) (.node 297171091453 128291 .tip .tip)) (.node 322720496401 61 (.node 297223745527 41 .tip .tip) (.node 322885906621 263 .tip .tip))))) (.node 339299822023 1109 (.node 330681106303 107 (.node 330488739967 2659 (.node 327563584657 31 (.node 323211229183 379 .tip .tip) (.node 330116071423 346793 .tip .tip)) (.node 330597556441 37 (.node 330488740093 241 .tip .tip) (.node 330681000967 263 .tip .tip))) (.node 338762870023 137 (.node 336650651047 109 (.node 336118935583 1033 .tip .tip) (.node 338722899967 8623 .tip .tip)) (.node 338765545471 823 (.node 338762955847 431 .tip .tip) (.node 339299746783 71 .tip .tip)))) (.node 366414368773 587 (.node 351785570431 433 (.node 349101340177 349 (.node 339301443583 7703 .tip .tip) (.node 349238784991 1072301 .tip .tip)) (.node 351988433023 1531 (.node 351872657407 233 .tip .tip) (.node 366305049553 857 .tip .tip))) (.node 369252884863 37 (.node 366414921727 587 (.node 366414462943 659 .tip .tip) (.node 366481506217 2039 .tip .tip)) (.node 369364363903 1721 (.node 369364269991 487 .tip .tip) (.node 390742408183 174959 .tip .tip)))))) (.node 502534635541 65539 (.node 410974552063 251 (.node 410736570487 193 (.node 410689271263 359 (.node 407755620343 36277 (.node 407436437503 83 .tip .tip) (.node 407763809311 73 .tip .tip)) (.node 410723022847 236507 (.node 410698141663 163 .tip .tip) (.node 410732474143 41 .tip .tip))) (.node 410840465407 157 (.node 410739802111 53 (.node 410738161663 41 .tip .tip) (.node 410790305791 41 .tip .tip)) (.node 410966294527 193 (.node 410891044351 59 .tip .tip) (.node 410971410181 137573 .tip .tip)))) (.node 442380787711 863 (.node 440770047961 59 (.node 421613010943 421 (.node 410974683127 1009 .tip .tip) (.node 433549100407 12739 .tip .tip)) (.node 442292392063 317 (.node 442291548343 109 .tip .tip) (.node 442378137727 257 .tip .tip))) (.node 451577275207 1031 (.node 444296537521 50909 (.node 442381631281 303469 .tip .tip) (.node 451577199487 47 .tip .tip)) (.node 452293412863 1933 (.node 451659825151 19301 .tip .tip) (.node 455216196223 1187 .tip .tip))))) (.node 545360953471 109537 (.node 523717443583 643 (.node 522878449663 768983 (.node 519588774637 113 (.node 506266957633 367 .tip .tip) (.node 519605097343 31 .tip .tip)) (.node 523682990161 97 (.node 523678976263 449 .tip .tip) (.node 523715477503 59 .tip .tip))) (.node 523986010111 47 (.node 523717574623 73 (.node 523717572607 1879 .tip .tip) (.node 523918000261 37 .tip .tip)) (.node 541757599231 107 (.node 540938854111 797 .tip .tip) (.node 545199759847 71 .tip .tip)))) (.node 549751611391 18583 (.node 547832659327 491 (.node 545456538751 4093 (.node 545391140863 181 .tip .tip) (.node 547519560967 47 .tip .tip)) (.node 549655150591 18719 (.node 549650826007 43 .tip .tip) (.node 549684510853 1451 .tip .tip))) (.node 594297233407 31 (.node 552146718751 1613 (.node 552144077311 61 .tip .tip) (.node 589805330431 31 .tip .tip)) (.node 594342182911 31 (.node 594342182527 181 .tip .tip) .tip)))))))) (.node 8378911564831 23431 (.node 2094853754143 31 (.node 1099301619253 577007 (.node 821479596031 67 (.node 732828925951 53 (.node 678604562431 41 (.node 660981593287 1657 (.node 645440991541 153001 (.node 645399640063 79 .tip .tip) (.node 646417499437 3923 .tip .tip)) (.node 677444507647 211 (.node 677407011103 43 .tip .tip) (.node 677531082751 46817 .tip .tip))) (.node 732642059671 29 (.node 703571129857 43 (.node 678604832767 97 .tip .tip) (.node 726888991207 37 .tip .tip)) (.node 732736193401 257 (.node 732695658271 941 .tip .tip) (.node 732776235007 227 .tip .tip)))) (.node 782952966673 47 (.node 738594324001 167 (.node 738509291647 29 (.node 732960566017 17359 .tip .tip) (.node 738509995903 37 .tip .tip)) (.node 782521495543 631 (.node 738598044031 4991303 .tip .tip) (.node 782947678207 103 .tip .tip))) (.node 815523721213 67 (.node 808403917603 463 (.node 782963416327 8513 .tip .tip) (.node 815523719167 181 .tip .tip)) (.node 821476327423 1987 (.node 821468865367 31 .tip .tip) (.node 821476458493 97 .tip .tip))))) (.node 904586829823 641 (.node 841779464191 317 (.node 821932556287 967 (.node 821931021343 1858433 (.node 821579452543 83 .tip .tip) (.node 821932555231 221623 .tip .tip)) (.node 821949365983 367 (.node 821932589047 103 .tip .tip) (.node 841779451021 1068103 .tip .tip))) (.node 883688996863 31 (.node 843199023103 89 (.node 842738356351 61 .tip .tip) (.node 877784397823 67 .tip .tip)) (.node 884689167121 491 (.node 884534135041 10331 .tip .tip) (.node 884694466687 95189 .tip .tip)))) (.node 1047930220807 89 (.node 1039183380607 5171 (.node 911741026303 5981 (.node 911739232951 67 .tip .tip) (.node 1012967702521 229 .tip .tip)) (.node 1047426895873 31 (.node 1047362946757 269 .tip .tip) (.node 1047746582527 59 .tip .tip))) (.node 1090266933991 1499 (.node 1081800453631 59 (.node 1047969923071 29 .tip .tip) (.node 1081820640583 336551 .tip .tip)) (.node 1090919547391 353 (.node 1090399519711 69857 .tip .tip) (.node 1095039121951 89 .tip .tip)))))) (.node 1465657851871 331 (.node 1322717676031 3229 (.node 1187456712703 73 (.node 1179522875263 43 (.node 1104293426497 373 (.node 1099371118591 1423 .tip .tip) (.node 1179308572543 1039 .tip .tip)) (.node 1187241345151 37 (.node 1179606752287 277 .tip .tip) (.node 1187453464543 41 .tip .tip))) (.node 1290881982463 31 (.node 1188894994303 1373 (.node 1188684365311 241 .tip .tip) (.node 1188894998527 227 .tip .tip)) (.node 1292927754847 53 (.node 1292842319863 2999 .tip .tip) (.node 1322229431437 3541 .tip .tip)))) (.node 1357209664903 46643 (.node 1355051835391 883217 (.node 1344475756543 41 (.node 1322724003871 128237 .tip .tip) (.node 1344475758463 47287 .tip .tip)) (.node 1356960628831 587 (.node 1355058305023 613 .tip .tip) (.node 1357209141247 1889 .tip .tip))) (.node 1465391316511 557 (.node 1453777982431 263 (.node 1407490976383 37 .tip .tip) (.node 1464960614911 1801 .tip .tip)) (.node 1465473609661 647 (.node 1465391316607 6359 .tip .tip) (.node 1465646669821 7109 .tip .tip))))) (.node 1643564177407 59621 (.node 1642739526487 101 (.node 1477197408781 149 (.node 1465659686401 457 (.node 1465658114047 2801 .tip .tip) (.node 1467192426367 71563 .tip .tip)) (.node 1629206210941 1484039 (.node 1565335712113 83 .tip .tip) (.node 1631055237247 29 .tip .tip))) (.node 1642952916991 199 (.node 1642942398463 704303 (.node 1642939297567 31 .tip .tip) (.node 1642942431223 607 .tip .tip)) (.node 1643161223071 10903 (.node 1642959208447 37 .tip .tip) (.node 1643161223167 1439 .tip .tip)))) (.node 1755555536887 104681 (.node 1643865110527 37 (.node 1643597201503 329101 (.node 1643589338623 79 .tip .tip) (.node 1643852244487 103 .tip .tip)) (.node 1753571385343 97 (.node 1753570353151 73 .tip .tip) (.node 1755344582521 31 .tip .tip))) (.node 1769392308223 31 (.node 1769174630527 49921 (.node 1755568930813 59 .tip .tip) (.node 1769388827911 29 .tip .tip)) (.node 2078503603711 29 (.node 2078366760961 233 .tip .tip) (.node 2094731960647 239 .tip .tip))))))) (.node 3538757617663 29 (.node 2710103040991 372497 (.node 2207997888127 139 (.node 2198603304031 443867 (.node 2181826155007 179 (.node 2095685189503 4127 (.node 2094870298111 191089 .tip .tip) (.node 2181603295681 449693 .tip .tip)) (.node 2181837143047 2207017 (.node 2181826703647 180751 .tip .tip) (.node 2191330637311 47 .tip .tip))) (.node 2198740140823 24169 (.node 2198616277783 41 (.node 2198603795461 107 .tip .tip) (.node 2198725462111 6337 .tip .tip)) (.node 2199006478303 26627 (.node 2198746431487 61 .tip .tip) (.node 2199023255551 13367 .tip .tip)))) (.node 2581763966167 37 (.node 2359221321727 17341 (.node 2356359414271 119891 (.node 2208586875007 937 .tip .tip) (.node 2358660453697 29 .tip .tip)) (.node 2377789988863 1709 (.node 2376753657337 53 .tip .tip) (.node 2565483978493 193 .tip .tip))) (.node 2703693111277 1753 (.node 2643909920767 67 (.node 2585684639743 797 .tip .tip) (.node 2644785496063 67 .tip .tip)) (.node 2709772847581 53 (.node 2709628092421 22709 .tip .tip) (.node 2709778030591 79 .tip .tip))))) (.node 3285918384127 349 (.node 2935084527103 251 (.node 2809961043457 113 (.node 2710124362513 47 (.node 2710119194623 103 .tip .tip) (.node 2714398490623 31 .tip .tip)) (.node 2931297009631 163 (.node 2930944773607 37 .tip .tip) (.node 2931485770501 1496489 .tip .tip))) (.node 3260648052223 31 (.node 2954914162687 59 (.node 2954394817567 1627 .tip .tip) (.node 3255703781137 53 .tip .tip)) (.node 3281355014143 3209 (.node 3262094876671 809 .tip .tip) (.node 3285912149503 31 .tip .tip)))) (.node 3287730356191 89 (.node 3287128354303 367 (.node 3285918416383 137 (.node 3285918414847 330427 .tip .tip) (.node 3286322438143 67 .tip .tip)) (.node 3287730220927 239 (.node 3287383580671 37 .tip .tip) (.node 3287730225151 2113 .tip .tip))) (.node 3510708993823 1481 (.node 3287797465087 1598827 (.node 3287788058623 111581 .tip .tip) (.node 3470392820863 151 .tip .tip)) (.node 3538136540167 402559 (.node 3534745874437 67 .tip .tip) (.node 3538349261023 3511 .tip .tip)))))) (.node 4718427009151 557 (.node 4361598078751 73 (.node 4051870810087 761 (.node 3641729569663 43 (.node 3539053051903 2441 (.node 3538777866751 2472227 .tip .tip) (.node 3613273432063 47 .tip .tip)) (.node 4049596302463 131143 (.node 3646296326143 5273 .tip .tip) (.node 4050630213631 181 .tip .tip))) (.node 4191867699223 223 (.node 4189740572671 71 (.node 4154690092543 2423 .tip .tip) (.node 4191745618183 197 .tip .tip)) (.node 4361067735967 281 (.node 4327201814527 79 .tip .tip) (.node 4361275572223 626323 .tip .tip)))) (.node 4397492862967 41 (.node 4363678189567 42643 (.node 4363129124863 107 (.node 4361598078847 71 .tip .tip) (.node 4363652305951 145177 .tip .tip)) (.node 4397484474367 41 (.node 4397241073663 401 .tip .tip) (.node 4397490767377 37 .tip .tip))) (.node 4398012891133 4421 (.node 4398011908063 31 (.node 4397509640191 503 .tip .tip) (.node 4398012882943 2297 .tip .tip)) (.node 4417173705991 59 (.node 4398012956671 311 .tip .tip) (.node 4717229227903 218117 .tip .tip))))) (.node 6520494293503 41 (.node 5420205915463 281 (.node 5289560903071 53 (.node 5163186717823 447107 (.node 4754737461247 71 .tip .tip) (.node 5287819841503 479 .tip .tip)) (.node 5419256088703 1567 (.node 5377902969343 269 .tip .tip) (.node 5419256250367 5471 .tip .tip))) (.node 5859842455861 8807 (.node 5420206082047 1277 (.node 5420205920383 29 .tip .tip) (.node 5859399285631 11681 .tip .tip)) (.node 5908046157823 1657 (.node 5862631407487 31 .tip .tip) (.node 6202607920801 1301 .tip .tip)))) (.node 7013001187333 3307 (.node 6524077481917 193 (.node 6521022808063 47 (.node 6520584767197 29 .tip .tip) (.node 6522995154901 193 .tip .tip)) (.node 6575594927113 131 (.node 6524220948991 7321 .tip .tip) (.node 6742830120967 101 .tip .tip))) (.node 7225236482833 109 (.node 7077231951871 29 (.node 7052320767391 167 .tip .tip) (.node 7077513547903 29 .tip .tip)) (.node 8103865647103 626599 (.node 7293872439901 6473 .tip .tip) .tip))))))) (.node 93802119299071 29 (.node 23635205018881 31 (.node 11817602514943 31 (.node 9436885286911 67 (.node 8727348576223 137 (.node 8379481193983 337 (.node 8378944323583 5119 (.node 8378927842591 43 .tip .tip) (.node 8379479097343 9137 .tip .tip)) (.node 8725775255551 103 (.node 8722484596663 409 .tip .tip) (.node 8727306814591 39503 .tip .tip))) (.node 8796075720703 47 (.node 8794415181847 752299 (.node 8727373541407 24023 .tip .tip) (.node 8796023816191 20333 .tip .tip)) (.node 8834347500031 97 (.node 8796093022207 431 .tip .tip) (.node 9435182149663 34171 .tip .tip)))) (.node 11257138077727 173 (.node 10838512177663 541 (.node 10581791925511 103 (.node 9509474921983 43 .tip .tip) (.node 10581795405823 53 .tip .tip)) (.node 10840466435143 101 (.node 10840411841023 751 .tip .tip) (.node 10840497324031 37 .tip .tip))) (.node 11817512353663 2221 (.node 11725188038527 59 (.node 11723779094431 31 .tip .tip) (.node 11727369056287 151 .tip .tip)) (.node 11817579270253 29 (.node 11817568704511 71 .tip .tip) (.node 11817579270271 283 .tip .tip))))) (.node 16754819686687 29837 (.node 14139023949823 43 (.node 13150896341503 53 (.node 13146869817343 31 (.node 13048379539423 71 .tip .tip) (.node 13146894886933 33359 .tip .tip)) (.node 13485727546567 3061 (.node 13151189860351 331 .tip .tip) (.node 14044547252191 31 .tip .tip))) (.node 14155097967613 41 (.node 14153329547263 3917 (.node 14152546160671 10243 .tip .tip) (.node 14153397044221 419 .tip .tip)) (.node 16073975944693 37 (.node 14155110623293 49171 .tip .tip) (.node 16207813870207 16649 .tip .tip)))) (.node 21680829235201 461 (.node 17592152489983 67 (.node 17454712758271 521 (.node 16758962290687 29 .tip .tip) (.node 17592017223943 211 .tip .tip)) (.node 19018949840887 193 (.node 18873708036607 4921127 .tip .tip) (.node 21155670903007 71 .tip .tip))) (.node 23450529824767 15823 (.node 21680952264703 367 (.node 21680829497311 191 .tip .tip) (.node 21680994910207 37 .tip .tip)) (.node 23454782849023 139 (.node 23450554982431 181 .tip .tip) (.node 23635024707583 809 .tip .tip)))))) (.node 47270274818047 53 (.node 34909494165631 89 (.node 28209283069567 859 (.node 26971320483871 79 (.node 26096883795967 61 (.node 25040587848007 29 .tip .tip) (.node 26302371069823 37 .tip .tip)) (.node 28088888590207 541 (.node 28085513320351 53 .tip .tip) (.node 28089102893023 701 .tip .tip))) (.node 32401085368831 463 (.node 28312370413567 83 (.node 28308927807487 139 .tip .tip) (.node 28312424402047 1789 .tip .tip)) (.node 33515709661183 338777 (.node 33256065795583 22787 .tip .tip) (.node 34909218480127 116741 .tip .tip)))) (.node 42327167702047 53 (.node 35179974369601 29 (.node 35177929637887 559201 (.node 35061290196991 61 .tip .tip) (.node 35179842253183 349 .tip .tip)) (.node 38037899681791 61 (.node 35180043567103 149 .tip .tip) (.node 42327060524257 1605017 .tip .tip))) (.node 46900752154111 29 (.node 43430375849983 173 (.node 43361989296127 3224453 .tip .tip) (.node 46875194284927 30649 .tip .tip)) (.node 47261754589183 199 (.node 46901109964927 29 .tip .tip) (.node 47270048710783 31 .tip .tip))))) (.node 70368188432383 73523 (.node 56178205786111 167 (.node 52604742139903 1289 (.node 52193767591681 107 (.node 47270317081087 17359 .tip .tip) (.node 52604608937983 34757 .tip .tip)) (.node 53935253962783 83 (.node 52604759441407 47 .tip .tip) (.node 56171026614337 769 .tip .tip))) (.node 69810065997823 31 (.node 66475041480703 59 (.node 56620391844097 173 .tip .tip) (.node 67030907913223 223 .tip .tip)) (.node 70355859243013 53 (.node 69810066030337 79 .tip .tip) (.node 70359885807487 7129 .tip .tip)))) (.node 82610987485183 409 (.node 75494832146431 97 (.node 70368207306751 37 (.node 70368190529023 29 .tip .tip) (.node 70634410300423 43 .tip .tip)) (.node 76070045876191 37 (.node 76070045849857 79 .tip .tip) (.node 76070045876221 53 .tip .tip))) (.node 89309607731521 37 (.node 86723316940807 151 (.node 86713310511103 9337121 .tip .tip) (.node 86723317989247 149 .tip .tip)) (.node 93802035457783 151 (.node 93790232711431 37 .tip .tip) .tip)))))) (.node 756188073426943 701 (.node 208775070366727 37 (.node 139620132061183 41 (.node 113240884986367 37 (.node 100219827119143 71 (.node 94540097245471 93407 (.node 93802219929601 43 .tip .tip) (.node 94540634162047 521 .tip .tip)) (.node 112342053281407 1951 (.node 104387535183871 31 .tip .tip) (.node 113240783740927 400739 .tip .tip))) (.node 133015472701567 251 (.node 113248295079943 797 (.node 113241107673601 213481 .tip .tip) (.node 116698490252671 320941 .tip .tip)) (.node 134071665557503 5802047 (.node 134046345699841 421 .tip .tip) (.node 139560816623743 24001 .tip .tip)))) (.node 169308242097031 277 (.node 140719771615231 41 (.node 140718429575167 29 (.node 140710642909567 47 .tip .tip) (.node 140719503179263 3623821 .tip .tip)) (.node 140737488355327 2351 (.node 140736412516351 31 .tip .tip) (.node 152140091752447 137 .tip .tip))) (.node 173447618117503 41 (.node 169308726493183 409 (.node 169308670808191 37 .tip .tip) (.node 173446635978751 281 .tip .tip)) (.node 189081268324063 37 (.node 173447957184511 105337 .tip .tip) (.node 208774072107001 71 .tip .tip))))) (.node 378162536648191 211 (.node 259208682950653 31 (.node 226453272756223 179 (.node 210417375761023 35547781 (.node 210392549163007 379 .tip .tip) (.node 215495411609857 4337 .tip .tip)) (.node 226481769972727 293 (.node 226454352707581 2281 .tip .tip) (.node 226482215347207 761 .tip .tip))) (.node 281440348534783 62903 (.node 279273822715903 193 (.node 266030945403127 53 .tip .tip) (.node 281439006359551 5779 .tip .tip)) (.node 357238430926087 75979 (.node 346893271956991 398059 .tip .tip) (.node 378160388981887 181 .tip .tip)))) (.node 466793961010687 129959 (.node 420597557100541 61 (.node 417548144214007 4157 (.node 378163280302111 9689 .tip .tip) (.node 417550140735487 53 .tip .tip)) (.node 452908705415167 1907 (.node 449422217443321 1279 .tip .tip) (.node 452963539945471 59 .tip .tip))) (.node 562880697073663 308813 (.node 558547645497343 37 (.node 558489844790197 373 .tip .tip) (.node 562846874206207 5416303 .tip .tip)) (.node 608560367009773 499 (.node 562949953421311 127 .tip .tip) (.node 720456836974591 97 .tip .tip)))))) (.node 4467844225941631 5437 (.node 1712444313319153 29 (.node 1064123781742591 163 (.node 862964063404543 67 (.node 835100281466911 227 (.node 756326560692223 53 .tip .tip) (.node 841195114201087 59 .tip .tip)) (.node 905817410830327 479489 (.node 898844434886647 31 .tip .tip) (.node 1063600663691263 3301 .tip .tip))) (.node 1387583674253311 67 (.node 1125896685617023 2339 (.node 1117101616529407 43 .tip .tip) (.node 1215735137435647 67 .tip .tip)) (.node 1512653121208447 983 (.node 1500824068930567 3343 .tip .tip) (.node 1682390228402167 6832003 .tip .tip)))) (.node 3001671038091391 2371 (.node 2251795384500223 43 (.node 2145001199190337 313 (.node 1809781227597841 37 .tip .tip) (.node 2234207626600447 83 .tip .tip)) (.node 2775167314952191 7331 (.node 2753486320303111 2551 .tip .tip) (.node 3001671037398013 1723 .tip .tip))) (.node 3340401125867647 9391 (.node 3025283162568703 433 (.node 3024919632794881 59 .tip .tip) (.node 3340385153712031 227 .tip .tip)) (.node 3623708319563263 37 (.node 3447926585757727 773 .tip .tip) (.node 4256495126970367 337 .tip .tip))))) (.node 17016572625253303 73 (.node 7456892519530273 6563 (.node 5718626143485823 29 (.node 4862940549742591 191 (.node 4468381163974687 41 .tip .tip) (.node 5550334697013247 389 .tip .tip)) (.node 6733406993874943 571 (.node 6003296275722271 239 .tip .tip) (.node 7190796196633351 43 .tip .tip))) (.node 9046371749827591 149 (.node 9007130384269183 25793 (.node 7468703376171007 21163 .tip .tip) (.node 9007199254740991 6361 .tip .tip)) (.node 13361604503470591 613441 (.node 12099678531179527 137 .tip .tip) (.node 13791706343030911 947 .tip .tip)))) (.node 35747322033864703 65537 (.node 29827628387063041 2077021 (.node 22236459406721023 47 (.node 21634474007740423 16253 .tip .tip) (.node 24202449939335167 31 .tip .tip)) (.node 35743350066572671 345551 (.node 35742753807533053 37 .tip .tip) (.node 35747322025607167 401 .tip .tip))) (.node 53836487308869631 300569 (.node 48026736609462271 47 (.node 36185486999310367 29 .tip .tip) (.node 48404899901210623 107 .tip .tip)) (.node 84727471104129751 263 (.node 72057594004373503 31 .tip .tip) .tip))))))))))

private def notPrimeFast (ct : DivTree) (p : ℕ) : Bool :=
  match Nat.blt p 2 with
  | true => true
  | false =>
    match Nat.beq (Nat.mod p 3) 0 with
    | true => match Nat.beq p 3 with | true => false | false => true
    | false =>
    match Nat.beq (Nat.mod p 5) 0 with
    | true => match Nat.beq p 5 with | true => false | false => true
    | false =>
    match Nat.beq (Nat.mod p 7) 0 with
    | true => match Nat.beq p 7 with | true => false | false => true
    | false =>
    match Nat.beq (Nat.mod p 11) 0 with
    | true => match Nat.beq p 11 with | true => false | false => true
    | false =>
    match Nat.beq (Nat.mod p 13) 0 with
    | true => match Nat.beq p 13 with | true => false | false => true
    | false =>
    match Nat.beq (Nat.mod p 17) 0 with
    | true => match Nat.beq p 17 with | true => false | false => true
    | false =>
    match Nat.beq (Nat.mod p 19) 0 with
    | true => match Nat.beq p 19 with | true => false | false => true
    | false =>
    match Nat.beq (Nat.mod p 23) 0 with
    | true => match Nat.beq p 23 with | true => false | false => true
    | false =>
      forceNat (ct.lookup p) fun d =>
      match Nat.blt 1 d with
      | false => false
      | true =>
        match Nat.blt d p with
        | false => false
        | true => Nat.beq (Nat.mod p d) 0

private lemma mod_step_eq_false {p d : ℕ} (hp : p.Prime) (hd : 1 < d) {rest : Bool}
    (hrest : rest = false) :
    (match Nat.beq (Nat.mod p d) 0 with
     | true => match Nat.beq p d with | true => false | false => true
     | false => rest) = false := by
  cases hm : Nat.beq (Nat.mod p d) 0
  · exact hrest
  · have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hm)
    rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself
    · omega
    · simp [hself]

private lemma notPrimeFast_false_of_prime (ct : DivTree) {p : ℕ} (hp : p.Prime) :
    notPrimeFast ct p = false := by
  unfold notPrimeFast
  rw [blt_false_of_le hp.two_le]
  apply mod_step_eq_false hp (by decide)
  apply mod_step_eq_false hp (by decide)
  apply mod_step_eq_false hp (by decide)
  apply mod_step_eq_false hp (by decide)
  apply mod_step_eq_false hp (by decide)
  apply mod_step_eq_false hp (by decide)
  apply mod_step_eq_false hp (by decide)
  apply mod_step_eq_false hp (by decide)
  rw [forceNat_eq]
  set d := ct.lookup p
  cases h1 : Nat.blt 1 d
  · rfl
  · cases h2 : Nat.blt d p
    · rfl
    · cases hm : Nat.beq (Nat.mod p d) 0
      · rfl
      · exfalso
        have hd1 : 1 < d := Nat.blt_eq.mp h1
        have hdp : d < p := Nat.blt_eq.mp h2
        have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hm)
        rcases hp.eq_one_or_self_of_dvd d hdvd with h1' | hself <;> omega

private def jumpToH (H : ℕ) : ℕ → ℕ → ℕ
  | 0, v => v
  | Nat.succ f, v =>
    forceNat (Nat.mul v 256) fun v256 =>
    match Nat.ble v256 H with
    | true => jumpToH H f v256
    | false =>
      forceNat (Nat.mul v 16) fun v16 =>
      match Nat.ble v16 H with
      | true => jumpToH H f v16
      | false =>
        forceNat (Nat.mul v 2) fun v2 =>
        match Nat.ble v2 H with
        | true => jumpToH H f v2
        | false => v

private lemma jumpToH_spec (H : ℕ) : ∀ f v : ℕ, 0 < v →
    (∃ k : ℕ, jumpToH H f v = v * 2 ^ k) ∧
    (∀ j : ℕ, v * 2 ^ j < jumpToH H f v → v * 2 ^ j ≤ H)
  | 0, v, _ => ⟨⟨0, by simp [jumpToH]⟩, fun j hj => by
      simp only [jumpToH] at hj
      have : 1 ≤ 2 ^ j := Nat.one_le_pow _ _ (by decide)
      nlinarith⟩
  | f + 1, v, hv => by
    unfold jumpToH
    simp only [forceNat_eq, nat_mul_eq]
    by_cases h256 : v * 256 ≤ H
    · have hb : Nat.ble (v * 256) H = true := Nat.ble_eq.mpr h256
      rw [hb]
      obtain ⟨⟨k, hk⟩, hlt⟩ := jumpToH_spec H f (v * 256) (by omega)
      refine ⟨⟨8 + k, by rw [hk, pow_add]; ring⟩, fun j hj => ?_⟩
      by_cases hj8 : j < 8
      · have hp : 2 ^ j ≤ 256 := by
          have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : j ≤ 8)
          simpa using this
        nlinarith
      · have heq : v * 2 ^ j = (v * 256) * 2 ^ (j - 8) := by
          have : j = 8 + (j - 8) := by omega
          conv_lhs => rw [this, pow_add]
          ring
        rw [heq] at hj ⊢
        exact hlt (j - 8) hj
    · have hb256 : Nat.ble (v * 256) H = false := ble_false_of_lt (by omega)
      rw [hb256]
      by_cases h16 : v * 16 ≤ H
      · have hb : Nat.ble (v * 16) H = true := Nat.ble_eq.mpr h16
        rw [hb]
        obtain ⟨⟨k, hk⟩, hlt⟩ := jumpToH_spec H f (v * 16) (by omega)
        refine ⟨⟨4 + k, by rw [hk, pow_add]; ring⟩, fun j hj => ?_⟩
        by_cases hj4 : j < 4
        · have hp : 2 ^ j ≤ 16 := by
            have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : j ≤ 4)
            simpa using this
          nlinarith
        · have heq : v * 2 ^ j = (v * 16) * 2 ^ (j - 4) := by
            have : j = 4 + (j - 4) := by omega
            conv_lhs => rw [this, pow_add]
            ring
          rw [heq] at hj ⊢
          exact hlt (j - 4) hj
      · have hb16 : Nat.ble (v * 16) H = false := ble_false_of_lt (by omega)
        rw [hb16]
        by_cases h2 : v * 2 ≤ H
        · have hb : Nat.ble (v * 2) H = true := Nat.ble_eq.mpr h2
          rw [hb]
          obtain ⟨⟨k, hk⟩, hlt⟩ := jumpToH_spec H f (v * 2) (by omega)
          refine ⟨⟨1 + k, by rw [hk, pow_add]; ring⟩, fun j hj => ?_⟩
          by_cases hj1 : j < 1
          · have : j = 0 := by omega
            subst this; simp; omega
          · have heq : v * 2 ^ j = (v * 2) * 2 ^ (j - 1) := by
              have : j = 1 + (j - 1) := by omega
              conv_lhs => rw [this, pow_add]
              ring
            rw [heq] at hj ⊢
            exact hlt (j - 1) hj
        · have hb2 : Nat.ble (v * 2) H = false := ble_false_of_lt (by omega)
          rw [hb2]
          refine ⟨⟨0, by simp⟩, fun j hj => ?_⟩
          have : 1 ≤ 2 ^ j := Nat.one_le_pow _ _ (by decide)
          nlinarith

private def checkPow2 (ct : DivTree) (step : ℕ → ℕ → ℕ → List ℕ → ℕ → Bool)
    (n d v3Next H hMax1 : ℕ) (kept : List ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | Nat.succ kf, val2 =>
    match Nat.blt hMax1 val2 with
    | true => true
    | false =>
      forceNat (Nat.sub val2 1) fun p =>
      let okThis :=
        match Nat.blt p H with
        | true => true
        | false =>
          match notPrimeFast ct p with
          | true => true
          | false =>
            forceNat (Nat.mul n val2) fun nn =>
            forceNat (Nat.mul d p) fun dd =>
            step nn dd v3Next (p :: kept) val2
      match okThis with
      | false => false
      | true =>
        forceNat (Nat.mul val2 2) fun v2 =>
        checkPow2 ct step n d v3Next H hMax1 kept kf v2

private def checkPow3 (ct : DivTree) (step : ℕ → ℕ → ℕ → List ℕ → ℕ → Bool)
    (n d v3 H hMax1 kFuel : ℕ) (kept : List ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, j, val3 =>
    match Nat.blt hMax1 val3 with
    | true => true
    | false =>
      forceNat (jumpToH H 12 (Nat.mul val3 2)) fun v0 =>
      checkPow2 ct step n d (Nat.sub v3 j) H hMax1 kept kFuel v0
  | Nat.succ rem, j, val3 =>
    match Nat.blt hMax1 val3 with
    | true => true
    | false =>
      match (forceNat (jumpToH H 12 (Nat.mul val3 2)) fun v0 =>
          checkPow2 ct step n d (Nat.sub v3 j) H hMax1 kept kFuel v0) with
      | false => false
      | true =>
        forceNat (Nat.mul val3 3) fun v3n =>
        checkPow3 ct step n d v3 H hMax1 kFuel kept rem (Nat.add j 1) v3n

private def checkSubs (ct : DivTree) (step : ℕ → ℕ → ℕ → List ℕ → ℕ → Bool)
    (n d v3 H hMax1 kFuel : ℕ) : List ℕ → ℕ → List ℕ → Bool
  | [], prodVal, kept =>
    match Nat.blt hMax1 prodVal with
    | true => true
    | false => checkPow3 ct step n d v3 H hMax1 kFuel kept v3 0 prodVal
  | q :: qs, prodVal, kept =>
    match Nat.blt hMax1 prodVal with
    | true => true
    | false =>
      match checkSubs ct step n d v3 H hMax1 kFuel qs prodVal (q :: kept) with
      | false => false
      | true =>
        forceNat (Nat.mul prodVal q) fun pvn =>
        checkSubs ct step n d v3 H hMax1 kFuel qs pvn kept

private def nextMers (H : ℕ) : ℕ :=
  match Nat.ble H 7 with
  | true => 7
  | false =>
    match Nat.ble H 31 with
    | true => 31
    | false =>
      match Nat.ble H 127 with
      | true => 127
      | false =>
        match Nat.ble H 8191 with
        | true => 8191
        | false =>
          match Nat.ble H 131071 with
          | true => 131071
          | false =>
            match Nat.ble H 524287 with
            | true => 524287
            | false =>
              match Nat.ble H 2147483647 with
              | true => 2147483647
              | false => H

private def listEq : List ℕ → List ℕ → Bool
  | [], [] => true
  | a :: as, b :: bs =>
    match Nat.beq a b with
    | true => listEq as bs
    | false => false
  | _, _ => false

private lemma listEq_eq : ∀ {l1 l2 : List ℕ}, listEq l1 l2 = true → l1 = l2
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
      unfold listEq at h
      cases hab : Nat.beq a b
      · rw [hab] at h; exact Bool.noConfusion h
      · rw [hab] at h; rw [Nat.eq_of_beq_eq_true hab, listEq_eq h]
  | [], _ :: _, h => Bool.noConfusion h
  | _ :: _, [], h => Bool.noConfusion h

private def matchState (n0 d0 v30 : ℕ) (tops0 : List ℕ) (H0 : ℕ)
    (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match Nat.beq H H0 with
  | false => false
  | true =>
    match Nat.beq n n0 with
    | false => false
    | true =>
      match Nat.beq d d0 with
      | false => false
      | true =>
        match Nat.beq v3 v30 with
        | false => false
        | true => listEq tops tops0

private lemma matchState_eq {n0 d0 v30 : ℕ} {tops0 : List ℕ} {H0 n d v3 : ℕ} {tops : List ℕ} {H : ℕ}
    (h : matchState n0 d0 v30 tops0 H0 n d v3 tops H = true) :
    n = n0 ∧ d = d0 ∧ v3 = v30 ∧ tops = tops0 ∧ H = H0 := by
  unfold matchState at h
  cases hH : Nat.beq H H0
  · rw [hH] at h; exact Bool.noConfusion h
  · rw [hH] at h
    cases hn : Nat.beq n n0
    · rw [hn] at h; exact Bool.noConfusion h
    · rw [hn] at h
      cases hd : Nat.beq d d0
      · rw [hd] at h; exact Bool.noConfusion h
      · rw [hd] at h
        cases hv : Nat.beq v3 v30
        · rw [hv] at h; exact Bool.noConfusion h
        · rw [hv] at h
          exact ⟨Nat.eq_of_beq_eq_true hn, Nat.eq_of_beq_eq_true hd,
            Nat.eq_of_beq_eq_true hv, listEq_eq h, Nat.eq_of_beq_eq_true hH⟩

private def checkGrahamMersCut (ct : DivTree)
    (skip : ℕ → ℕ → ℕ → List ℕ → ℕ → Bool)
    (tgtNum tgtDen loNum loDen limVal kFuel : ℕ) :
    ℕ → ℕ → ℕ → ℕ → List ℕ → ℕ → Bool
  | 0, _, _, _, _, _ => false
  | Nat.succ fuel, n, d, v3, tops, H =>
    match skip n d v3 tops H with
    | true => true
    | false =>
      match Nat.ble (Nat.mul tgtNum d) (Nat.mul tgtDen n) with
      | true => true
      | false =>
        match Nat.ble (Nat.mul loNum d) (Nat.mul loDen n) with
        | true => false
        | false =>
          forceNat (Nat.sub (Nat.mul tgtNum d) (Nat.mul tgtDen n)) fun gapTgt =>
          forceNat (Nat.add (Nat.div (Nat.mul n tgtDen) gapTgt) 1) fun hTgt =>
          forceNat (match Nat.blt H hTgt with | true => hTgt | false => H) fun Heff =>
          forceNat (Nat.add tops.length v3) fun m =>
          forceNat (nextMers Heff) fun M =>
          forceNat (Nat.mul n (Nat.sub M 1)) fun nM =>
          forceNat (Nat.mul d (Nat.sub M 5)) fun dM =>
          let pruned :=
            match Nat.beq m 0 with
            | true => Nat.blt (Nat.mul nM loDen) (Nat.mul loNum dM)
            | false =>
              match Nat.blt (Nat.add (Nat.mul 2 m) 1) Heff with
              | false => false
              | true => Nat.blt (Nat.mul (Nat.mul nM (Nat.sub Heff 1)) loDen)
                  (Nat.mul (Nat.mul loNum dM) (Nat.sub (Nat.sub Heff (Nat.mul 2 m)) 1))
          match pruned with
          | true => true
          | false =>
            let useTight :=
              match Nat.blt 0 m with
              | false => false
              | true => Nat.blt (Nat.mul nM loDen) (Nat.mul loNum dM)
            forceNat (match useTight with
              | true =>
                forceNat (Nat.sub (Nat.mul loNum dM) (Nat.mul nM loDen)) fun diff =>
                forceNat (Nat.add (Nat.div (Nat.mul (Nat.mul (Nat.mul 2 m) loNum) dM) diff) 2) fun hRaw =>
                forceNat (Nat.add (Nat.mul 2 m) 2) fun hMin =>
                Nat.add (match Nat.ble hRaw hMin with | true => hMin | false => hRaw) 1
              | false =>
                forceNat (Nat.add m 2) fun m2 =>
                forceNat (Nat.sub (Nat.mul loNum d) (Nat.mul n loDen)) fun diff =>
                forceNat (Nat.add (Nat.div (Nat.mul (Nat.mul (Nat.mul 2 m2) loNum) d) diff) 2) fun hRaw =>
                forceNat (Nat.add (Nat.mul 2 m2) 2) fun hMin =>
                Nat.add (match Nat.ble hRaw hMin with | true => hMin | false => hRaw) 1) fun hMax1 =>
            match Nat.ble limVal hMax1 with
            | true => false
            | false => checkSubs ct (checkGrahamMersCut ct skip tgtNum tgtDen loNum loDen limVal kFuel fuel) n d v3 Heff hMax1 kFuel tops 1 []


private def skip_A_0 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_A_0 :
    checkGrahamMersCut compTreeA skip_A_0 69229355 67108864 4988500758097596545761280 4835703278458516765933568
      72057594037927936 58 12 324831669125120 314893157551663 0 [16381, 487, 47, 43, 13, 79] 16382 = true := by
  decide +kernel

private def skip_A_1 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 324831669125120 314893157551663 0 [16381, 487, 47, 43, 13, 79] 16382 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_A_1 :
    checkGrahamMersCut compTreeA skip_A_1 69229355 67108864 4988500758097596545761280 4835703278458516765933568
      72057594037927936 58 19 2420480 2346853 0 [487, 47, 43, 13, 79] 488 = true := by
  decide +kernel

private def skip_A_2 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_A_2 :
    checkGrahamMersCut compTreeA skip_A_2 69229355 67108864 4988500758097596545761280 4835703278458516765933568
      72057594037927936 58 12 464050002532766506886187247331489639941279804926977699888496640 449836190469624858356616157654795397540156875755273860868708931 0 [33554167, 1048573, 499423, 16381, 79, 13, 43, 6007] 33554168 = true := by
  decide +kernel

private def skip_A_3 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 464050002532766506886187247331489639941279804926977699888496640 449836190469624858356616157654795397540156875755273860868708931 0 [33554167, 1048573, 499423, 16381, 79, 13, 43, 6007] 33554168 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_A_3 :
    checkGrahamMersCut compTreeA skip_A_3 69229355 67108864 4988500758097596545761280 4835703278458516765933568
      72057594037927936 58 19 5593021057425389649920 5422107465020730343021 0 [15607, 6007, 43, 13, 79, 8191] 15608 = true := by
  decide +kernel

private def skip_A_4 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 5593021057425389649920 5422107465020730343021 0 [15607, 6007, 43, 13, 79, 8191] 15608 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_A_4 :
    checkGrahamMersCut compTreeA skip_A_4 69229355 67108864 4988500758097596545761280 4835703278458516765933568
      72057594037927936 58 18 7280803840 7060803619 0 [1951, 79, 13, 43, 751] 1952 = true := by
  decide +kernel

private def skip_A_5 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_A_5 :
    checkGrahamMersCut compTreeA skip_A_5 69229355 67108864 4988500758097596545761280 4835703278458516765933568
      72057594037927936 58 12 3134720 3040789 0 [631, 61, 47, 43, 13] 632 = true := by
  decide +kernel

private def skip_A_6 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 2420480 2346853 0 [487, 47, 43, 13, 79] 488 n d v3 tops H with | true => true | false => match matchState 7280803840 7060803619 0 [1951, 79, 13, 43, 751] 1952 n d v3 tops H with | true => true | false => match matchState 3134720 3040789 0 [631, 61, 47, 43, 13] 632 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_A_6 :
    checkGrahamMersCut compTreeA skip_A_6 69229355 67108864 4988500758097596545761280 4835703278458516765933568
      72057594037927936 58 22 4960 4819 0 [79, 13, 43, 47, 61] 80 = true := by
  decide +kernel

private def skip_A_7 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_A_7 :
    checkGrahamMersCut compTreeA skip_A_7 69229355 67108864 4988500758097596545761280 4835703278458516765933568
      72057594037927936 58 17 1949799268352 1891192744933 0 [823, 487, 43, 5, 751] 824 = true := by
  decide +kernel

private def skip_A_8 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_A_8 :
    checkGrahamMersCut compTreeA skip_A_8 69229355 67108864 4988500758097596545761280 4835703278458516765933568
      72057594037927936 58 14 4848896 4718533 0 [751, 61, 43, 5, 103] 752 = true := by
  decide +kernel

private def skip_A_9 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 1949799268352 1891192744933 0 [823, 487, 43, 5, 751] 824 n d v3 tops H with | true => true | false => match matchState 4848896 4718533 0 [751, 61, 43, 5, 103] 752 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_A_9 :
    checkGrahamMersCut compTreeA skip_A_9 69229355 67108864 4988500758097596545761280 4835703278458516765933568
      72057594037927936 58 26 6448 6283 0 [103, 5, 43, 47, 61] 104 = true := by
  decide +kernel

private def skip_A_10 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_A_10 :
    checkGrahamMersCut compTreeA skip_A_10 69229355 67108864 4988500758097596545761280 4835703278458516765933568
      72057594037927936 58 17 74362683841493528450762528522240 72085237239581691737259606660571 0 [524287, 131071, 991, 47, 43, 13, 127, 313, 262111] 524288 = true := by
  decide +kernel

private def skip_A_11 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_A_11 :
    checkGrahamMersCut compTreeA skip_A_11 69229355 67108864 4988500758097596545761280 4835703278458516765933568
      72057594037927936 58 12 29051047315047699508828539126245005155368960 28161232552953085992207076086761138477229121 0 [745231, 524221, 131071, 43, 13, 127, 313, 524287] 745232 = true := by
  decide +kernel

private def skip_A_12 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_A_12 :
    checkGrahamMersCut compTreeA skip_A_12 69229355 67108864 4988500758097596545761280 4835703278458516765933568
      72057594037927936 58 13 24389981196891711393890357772992779302993920 23642925807941814875041773417465502888471633 0 [625663, 524221, 131071, 991, 43, 127, 313, 524287] 625664 = true := by
  decide +kernel

private def skip_A_13 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_A_13 :
    checkGrahamMersCut compTreeA skip_A_13 69229355 67108864 4988500758097596545761280 4835703278458516765933568
      72057594037927936 58 13 27249117699718828952953200449736818284298240 26414492530694613858192549201762464421840337 0 [699007, 524221, 131071, 991, 47, 13, 313, 524287] 699008 = true := by
  decide +kernel

private def skip_A_14 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_A_14 :
    checkGrahamMersCut compTreeA skip_A_14 69229355 67108864 4988500758097596545761280 4835703278458516765933568
      72057594037927936 58 12 40022141621462030024650013160550951855063040 38796303617861691121761255482886242999823397 0 [1026667, 524221, 131071, 991, 13, 313, 524287] 1026668 = true := by
  decide +kernel

private def skip_A_15 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_A_15 :
    checkGrahamMersCut compTreeA skip_A_15 69229355 67108864 4988500758097596545761280 4835703278458516765933568
      72057594037927936 58 14 36702231320322623395613855687243941931909120 35578075700424417826044459713718125198397073 0 [941503, 524221, 131071, 991, 43, 13, 127, 524287] 941504 = true := by
  decide +kernel

private def skip_A_16 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_A_16 :
    checkGrahamMersCut compTreeA skip_A_16 69229355 67108864 4988500758097596545761280 4835703278458516765933568
      72057594037927936 58 16 40876093467978866265499034643927300539678720 39624100583238856459415336175660147332147443 0 [1048573, 524221, 131071, 991, 47, 43, 13, 127, 313] 1048574 = true := by
  decide +kernel

private def skip_A_17 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 29051047315047699508828539126245005155368960 28161232552953085992207076086761138477229121 0 [745231, 524221, 131071, 43, 13, 127, 313, 524287] 745232 n d v3 tops H with | true => true | false => match matchState 24389981196891711393890357772992779302993920 23642925807941814875041773417465502888471633 0 [625663, 524221, 131071, 991, 43, 127, 313, 524287] 625664 n d v3 tops H with | true => true | false => match matchState 27249117699718828952953200449736818284298240 26414492530694613858192549201762464421840337 0 [699007, 524221, 131071, 991, 47, 13, 313, 524287] 699008 n d v3 tops H with | true => true | false => match matchState 40022141621462030024650013160550951855063040 38796303617861691121761255482886242999823397 0 [1026667, 524221, 131071, 991, 13, 313, 524287] 1026668 n d v3 tops H with | true => true | false => match matchState 36702231320322623395613855687243941931909120 35578075700424417826044459713718125198397073 0 [941503, 524221, 131071, 991, 43, 13, 127, 524287] 941504 n d v3 tops H with | true => true | false => match matchState 40876093467978866265499034643927300539678720 39624100583238856459415336175660147332147443 0 [1048573, 524221, 131071, 991, 47, 43, 13, 127, 313] 1048574 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_A_17 :
    checkGrahamMersCut compTreeA skip_A_17 69229355 67108864 4988500758097596545761280 4835703278458516765933568
      72057594037927936 58 15 38982554848755420471515634226985697280 37788595150970754024197968263211190191 0 [524287, 313, 127, 13, 43, 47, 991, 131071, 524221] 524288 = true := by
  decide +kernel

private def skip_A_18 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 74362683841493528450762528522240 72085237239581691737259606660571 0 [524287, 131071, 991, 47, 43, 13, 127, 313, 262111] 524288 n d v3 tops H with | true => true | false => match matchState 38982554848755420471515634226985697280 37788595150970754024197968263211190191 0 [524287, 313, 127, 13, 43, 47, 991, 131071, 524221] 524288 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_A_18 :
    checkGrahamMersCut compTreeA skip_A_18 69229355 67108864 4988500758097596545761280 4835703278458516765933568
      72057594037927936 58 16 141835563357340866948628480 137491940939946425788279333 0 [262111, 313, 127, 13, 43, 47, 991, 131071] 262112 = true := by
  decide +kernel

private def skip_A_19 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_A_19 :
    checkGrahamMersCut compTreeA skip_A_19 69229355 67108864 4988500758097596545761280 4835703278458516765933568
      72057594037927936 58 17 172082330576781125689016320 166812532333589750241895021 0 [318007, 8191, 13, 43, 47, 991, 131071] 318008 = true := by
  decide +kernel

private def skip_A_20 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_A_20 :
    checkGrahamMersCut compTreeA skip_A_20 69229355 67108864 4988500758097596545761280 4835703278458516765933568
      72057594037927936 58 11 184471946689853691957084160 178822770285301099116411709 0 [340903, 8191, 313, 127, 13, 47, 131071] 340904 = true := by
  decide +kernel

private def skip_A_21 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_A_21 :
    checkGrahamMersCut compTreeA skip_A_21 69229355 67108864 4988500758097596545761280 4835703278458516765933568
      72057594037927936 58 13 444519776760406999040 430907575525515026803 0 [107671, 991, 47, 13, 127, 8191] 107672 = true := by
  decide +kernel

private def skip_A_22 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_A_22 :
    checkGrahamMersCut compTreeA skip_A_22 69229355 67108864 4988500758097596545761280 4835703278458516765933568
      72057594037927936 58 10 1082119471415259299840 1048988265443510965723 0 [262111, 991, 47, 43, 13, 127, 313] 262112 = true := by
  decide +kernel

private def skip_A_23 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 141835563357340866948628480 137491940939946425788279333 0 [262111, 313, 127, 13, 43, 47, 991, 131071] 262112 n d v3 tops H with | true => true | false => match matchState 172082330576781125689016320 166812532333589750241895021 0 [318007, 8191, 13, 43, 47, 991, 131071] 318008 n d v3 tops H with | true => true | false => match matchState 184471946689853691957084160 178822770285301099116411709 0 [340903, 8191, 313, 127, 13, 47, 131071] 340904 n d v3 tops H with | true => true | false => match matchState 444519776760406999040 430907575525515026803 0 [107671, 991, 47, 13, 127, 8191] 107672 n d v3 tops H with | true => true | false => match matchState 1082119471415259299840 1048988265443510965723 0 [262111, 991, 47, 43, 13, 127, 313] 262112 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_A_23 :
    checkGrahamMersCut compTreeA skip_A_23 69229355 67108864 4988500758097596545761280 4835703278458516765933568
      72057594037927936 58 19 4128462151352320 4002076469295493 0 [8191, 313, 127, 13, 43, 47, 991] 8192 = true := by
  decide +kernel

private def skip_A_24 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_A_24 :
    checkGrahamMersCut compTreeA skip_A_24 69229355 67108864 4988500758097596545761280 4835703278458516765933568
      72057594037927936 58 17 3995416007802880 3873087556111021 0 [7927, 313, 127, 13, 43, 47] 7928 = true := by
  decide +kernel

private def skip_A_25 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_A_25 :
    checkGrahamMersCut compTreeA skip_A_25 69229355 67108864 4988500758097596545761280 4835703278458516765933568
      72057594037927936 58 21 577199366208027803507952189440 559527410835626492281576921987 0 [253951, 8191, 1663, 47, 43, 127, 2503, 131071] 253952 = true := by
  decide +kernel

private def skip_A_26 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_A_26 :
    checkGrahamMersCut compTreeA skip_A_26 69229355 67108864 4988500758097596545761280 4835703278458516765933568
      72057594037927936 58 13 288564453650509993806984642560 279727316993829577951640798179 0 [262111, 1663, 47, 43, 127, 2503, 63487] 262112 = true := by
  decide +kernel

private def skip_A_27 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 288564453650509993806984642560 279727316993829577951640798179 0 [262111, 1663, 47, 43, 127, 2503, 63487] 262112 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_A_27 :
    checkGrahamMersCut compTreeA skip_A_27 69229355 67108864 4988500758097596545761280 4835703278458516765933568
      72057594037927936 58 15 1100920421997123343482880 1067209376919814803467389 0 [63487, 2503, 127, 43, 47, 1663, 8191] 63488 = true := by
  decide +kernel

private def skip_A_28 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_A_28 :
    checkGrahamMersCut compTreeA skip_A_28 69229355 67108864 4988500758097596545761280 4835703278458516765933568
      72057594037927936 58 14 554339167591336208198907335802880 537362922459888620812834622307991 0 [63463, 8191, 127, 43, 47, 1663, 40063] 63464 = true := by
  decide +kernel

private def skip_A_29 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 554339167591336208198907335802880 537362922459888620812834622307991 0 [63463, 8191, 127, 43, 47, 1663, 40063] 63464 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_A_29 :
    checkGrahamMersCut compTreeA skip_A_29 69229355 67108864 4988500758097596545761280 4835703278458516765933568
      72057594037927936 58 17 8734702628125176607193169920 8467341954522928648390946257 0 [40063, 7933, 1663, 47, 43, 127, 8191] 40064 = true := by
  decide +kernel

private def skip_A_30 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 8734702628125176607193169920 8467341954522928648390946257 0 [40063, 7933, 1663, 47, 43, 127, 8191] 40064 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_A_30 :
    checkGrahamMersCut compTreeA skip_A_30 69229355 67108864 4988500758097596545761280 4835703278458516765933568
      72057594037927936 58 16 3354375497973760 3252589471671013 0 [3967, 313, 127, 43, 47, 1663] 3968 = true := by
  decide +kernel

private def skip_A_31 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_A_31 :
    checkGrahamMersCut compTreeA skip_A_31 69229355 67108864 4988500758097596545761280 4835703278458516765933568
      72057594037927936 58 17 4652843432673280 4511973749081317 0 [5503, 313, 127, 31, 47, 1663] 5504 = true := by
  decide +kernel

private def skip_A_32 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_A_32 :
    checkGrahamMersCut compTreeA skip_A_32 69229355 67108864 4988500758097596545761280 4835703278458516765933568
      72057594037927936 58 13 567974051840 550716356401 0 [1117, 47, 31, 127, 313] 1118 = true := by
  decide +kernel

private def skip_A_33 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_A_33 :
    checkGrahamMersCut compTreeA skip_A_33 69229355 67108864 4988500758097596545761280 4835703278458516765933568
      72057594037927936 58 19 23119397411524444160 22417165027258400977 0 [5503, 2503, 47, 31, 3301] 5504 = true := by
  decide +kernel

private def skip_A_34 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_A_34 :
    checkGrahamMersCut compTreeA skip_A_34 69229355 67108864 4988500758097596545761280 4835703278458516765933568
      72057594037927936 58 19 347074500766382408133896505917440 336448198738887021483507464303047 0 [126943, 8191, 3301, 43, 47, 20023] 126944 = true := by
  decide +kernel

private def skip_A_35 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_A_35 :
    checkGrahamMersCut compTreeA skip_A_35 69229355 67108864 4988500758097596545761280 4835703278458516765933568
      72057594037927936 58 12 506189536530164055359908730480088751851790779317380139280331586928640 490684992644583371966167538000107304772828039136770284077242238824631 0 [33554167, 1048573, 262111, 52813, 43, 47, 2503, 3967] 33554168 = true := by
  decide +kernel

private def skip_A_36 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 506189536530164055359908730480088751851790779317380139280331586928640 490684992644583371966167538000107304772828039136770284077242238824631 0 [33554167, 1048573, 262111, 52813, 43, 47, 2503, 3967] 33554168 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_A_36 :
    checkGrahamMersCut compTreeA skip_A_36 69229355 67108864 4988500758097596545761280 4835703278458516765933568
      72057594037927936 58 17 190433901325446750831851213946880 184603616949807391782145570430293 0 [52813, 8191, 43, 47, 2503, 3967] 52814 = true := by
  decide +kernel

private def skip_A_37 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_A_37 :
    checkGrahamMersCut compTreeA skip_A_37 69229355 67108864 4988500758097596545761280 4835703278458516765933568
      72057594037927936 58 15 2236797217627854566252871680 2168306705491857559225832563 0 [16381, 3967, 2503, 47, 43, 3301] 16382 = true := by
  decide +kernel

private def skip_A_38 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_A_38 :
    checkGrahamMersCut compTreeA skip_A_38 69229355 67108864 4988500758097596545761280 4835703278458516765933568
      72057594037927936 58 16 132239727231490305556480 128197876327392809425549 0 [7933, 3301, 43, 47, 2503] 7934 = true := by
  decide +kernel

private def skip_A_39 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_A_39 :
    checkGrahamMersCut compTreeA skip_A_39 69229355 67108864 4988500758097596545761280 4835703278458516765933568
      72057594037927936 58 16 1422056256137704311543492727168109529679014133760 1378506086806596503746354859128590238771081977337 0 [572311, 131071, 8191, 47, 127, 7933, 20023, 524287] 572312 = true := by
  decide +kernel

private def skip_A_40 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_A_40 :
    checkGrahamMersCut compTreeA skip_A_40 69229355 67108864 4988500758097596545761280 4835703278458516765933568
      72057594037927936 58 12 2523081906079852008772731585205186071696527851520 2445814926121312785572241124355342612711704605841 0 [1015423, 131071, 8191, 5503, 47, 13, 127, 20023, 524287] 1015424 = true := by
  decide +kernel

private def skip_A_41 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_A_41 :
    checkGrahamMersCut compTreeA skip_A_41 69229355 67108864 4988500758097596545761280 4835703278458516765933568
      72057594037927936 58 11 556334879525222643940690779886624038972444353851555840 539294432325486286053403752286392918125948126755740121 0 [1397761, 160183, 7933, 13, 47, 8191, 131071, 524287] 1397762 = true := by
  decide +kernel

private def skip_A_42 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 556334879525222643940690779886624038972444353851555840 539294432325486286053403752286392918125948126755740121 0 [1397761, 160183, 7933, 13, 47, 8191, 131071, 524287] 1397762 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_A_42 :
    checkGrahamMersCut compTreeA skip_A_42 69229355 67108864 4988500758097596545761280 4835703278458516765933568
      72057594037927936 58 14 398018317514156661821319208768462756157660856320 385827356984124099937974912940333088507941004761 0 [524287, 131071, 8191, 5503, 47, 13, 127, 7933, 160183] 524288 = true := by
  decide +kernel

private def skip_A_43 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_A_43 :
    checkGrahamMersCut compTreeA skip_A_43 69229355 67108864 4988500758097596545761280 4835703278458516765933568
      72057594037927936 58 13 770868972861280468317511055459036876122735247360 747258605135908855133387438602543732215368641369 0 [1015423, 131071, 8191, 5503, 47, 13, 127, 160183] 1015424 = true := by
  decide +kernel

private def skip_A_44 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 398018317514156661821319208768462756157660856320 385827356984124099937974912940333088507941004761 0 [524287, 131071, 8191, 5503, 47, 13, 127, 7933, 160183] 524288 n d v3 tops H with | true => true | false => match matchState 770868972861280468317511055459036876122735247360 747258605135908855133387438602543732215368641369 0 [1015423, 131071, 8191, 5503, 47, 13, 127, 160183] 1015424 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_A_44 :
    checkGrahamMersCut compTreeA skip_A_44 69229355 67108864 4988500758097596545761280 4835703278458516765933568
      72057594037927936 58 15 759159693744958232538832109009671699824640 735908685479754599938535407020073144113703 0 [160183, 7933, 127, 13, 47, 5503, 8191, 131071] 160184 = true := by
  decide +kernel

private def skip_A_45 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_A_45 :
    checkGrahamMersCut compTreeA skip_A_45 69229355 67108864 4988500758097596545761280 4835703278458516765933568
      72057594037927936 58 16 501520427090820049546981512556156714666975188987412480 486159834396370731592308941971900111847302157842105039 0 [770047, 262111, 20023, 7933, 127, 13, 5503, 131071, 524287] 770048 = true := by
  decide +kernel

private def skip_A_46 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_A_46 :
    checkGrahamMersCut compTreeA skip_A_46 69229355 67108864 4988500758097596545761280 4835703278458516765933568
      72057594037927936 58 15 372738009408765952507287965703487525043225752628101120 361321608918963816193460818481053916074527068161778407 0 [572311, 262111, 20023, 7933, 127, 47, 131071, 524287] 572312 = true := by
  decide +kernel

private def skip_A_47 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_A_47 :
    checkGrahamMersCut compTreeA skip_A_47 69229355 67108864 4988500758097596545761280 4835703278458516765933568
      72057594037927936 58 13 682920130065047299173138028469731069914094760089354240 662003846560671812419166835544195634786008082045601901 0 [1048573, 262111, 20023, 7933, 127, 13, 47, 5503, 131071] 1048574 = true := by
  decide +kernel

private def skip_A_48 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 501520427090820049546981512556156714666975188987412480 486159834396370731592308941971900111847302157842105039 0 [770047, 262111, 20023, 7933, 127, 13, 5503, 131071, 524287] 770048 n d v3 tops H with | true => true | false => match matchState 372738009408765952507287965703487525043225752628101120 361321608918963816193460818481053916074527068161778407 0 [572311, 262111, 20023, 7933, 127, 47, 131071, 524287] 572312 n d v3 tops H with | true => true | false => match matchState 682920130065047299173138028469731069914094760089354240 662003846560671812419166835544195634786008082045601901 0 [1048573, 262111, 20023, 7933, 127, 13, 47, 5503, 131071] 1048574 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_A_48 :
    checkGrahamMersCut compTreeA skip_A_48 69229355 67108864 4988500758097596545761280 4835703278458516765933568
      72057594037927936 58 17 651284630426700737547505496483539616578414837760 631337872099197492610592524835367337120074693937 0 [524287, 131071, 5503, 47, 13, 127, 7933, 20023, 262111] 524288 = true := by
  decide +kernel

private def skip_A_49 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_A_49 :
    checkGrahamMersCut compTreeA skip_A_49 69229355 67108864 4988500758097596545761280 4835703278458516765933568
      72057594037927936 58 12 477220731260996679898461346510398691228031847937778269552640 462603778191914063961099816334159247620627952210631458455597 0 [1397761, 524221, 131071, 47, 13, 7933, 20023, 524287] 1397762 = true := by
  decide +kernel

private def skip_A_50 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_A_50 :
    checkGrahamMersCut compTreeA skip_A_50 69229355 67108864 4988500758097596545761280 4835703278458516765933568
      72057594037927936 58 14 346683758622688478216760231226042116355669285014452075233280 336064975530843938677336010091482725370561131064306435391571 0 [1015423, 524221, 131071, 5503, 47, 13, 127, 20023, 524287] 1015424 = true := by
  decide +kernel

private def skip_A_51 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_A_51 :
    checkGrahamMersCut compTreeA skip_A_51 69229355 67108864 4988500758097596545761280 4835703278458516765933568
      72057594037927936 58 11 509191770477073702380866589613249358397389262364976485498880 493595587948694526985497627548782734944777676448829513082031 0 [1491403, 524221, 131071, 5503, 13, 127, 20023, 524287] 1491404 = true := by
  decide +kernel

private def skip_A_52 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_A_52 :
    checkGrahamMersCut compTreeA skip_A_52 69229355 67108864 4988500758097596545761280 4835703278458516765933568
      72057594037927936 58 15 358001756422959225267140763560459360932506583323561458401280 347036318447881938178188057695813779863155942778027474144121 0 [1048573, 524221, 131071, 5503, 47, 13, 127, 7933, 20023] 1048574 = true := by
  decide +kernel

private def skip_A_53 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_A_53 :
    checkGrahamMersCut compTreeA skip_A_53 69229355 67108864 4988500758097596545761280 4835703278458516765933568
      72057594037927936 58 12 501457293186958061244235501242091341545393118899077120 486098634044139681674448891293225749508770166885973037 0 [770047, 20023, 7933, 127, 13, 5503, 131071, 524221] 770048 = true := by
  decide +kernel

private def skip_A_54 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_A_54 :
    checkGrahamMersCut compTreeA skip_A_54 69229355 67108864 4988500758097596545761280 4835703278458516765933568
      72057594037927936 58 12 407434050714403424760941344759199215005631909105500160 394955021799914246345327904235966768411416016067043373 0 [625663, 20023, 7933, 127, 5503, 131071, 524221] 625664 = true := by
  decide +kernel

private def skip_A_55 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_A_55 :
    checkGrahamMersCut compTreeA skip_A_55 69229355 67108864 4988500758097596545761280 4835703278458516765933568
      72057594037927936 58 12 372691087280811510382224105752970957476062565792481280 361276123857940652140434959716637194777869094978200181 0 [572311, 20023, 7933, 127, 47, 131071, 524221] 572312 = true := by
  decide +kernel

private def skip_A_56 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 477220731260996679898461346510398691228031847937778269552640 462603778191914063961099816334159247620627952210631458455597 0 [1397761, 524221, 131071, 47, 13, 7933, 20023, 524287] 1397762 n d v3 tops H with | true => true | false => match matchState 346683758622688478216760231226042116355669285014452075233280 336064975530843938677336010091482725370561131064306435391571 0 [1015423, 524221, 131071, 5503, 47, 13, 127, 20023, 524287] 1015424 n d v3 tops H with | true => true | false => match matchState 509191770477073702380866589613249358397389262364976485498880 493595587948694526985497627548782734944777676448829513082031 0 [1491403, 524221, 131071, 5503, 13, 127, 20023, 524287] 1491404 n d v3 tops H with | true => true | false => match matchState 358001756422959225267140763560459360932506583323561458401280 347036318447881938178188057695813779863155942778027474144121 0 [1048573, 524221, 131071, 5503, 47, 13, 127, 7933, 20023] 1048574 n d v3 tops H with | true => true | false => match matchState 501457293186958061244235501242091341545393118899077120 486098634044139681674448891293225749508770166885973037 0 [770047, 20023, 7933, 127, 13, 5503, 131071, 524221] 770048 n d v3 tops H with | true => true | false => match matchState 407434050714403424760941344759199215005631909105500160 394955021799914246345327904235966768411416016067043373 0 [625663, 20023, 7933, 127, 5503, 131071, 524221] 625664 n d v3 tops H with | true => true | false => match matchState 372691087280811510382224105752970957476062565792481280 361276123857940652140434959716637194777869094978200181 0 [572311, 20023, 7933, 127, 47, 131071, 524221] 572312 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_A_56 :
    checkGrahamMersCut compTreeA skip_A_56 69229355 67108864 4988500758097596545761280 4835703278458516765933568
      72057594037927936 58 18 651202643454639270856148579364002427829684797440 631258395973414196373012155483010451970814985171 0 [524221, 131071, 5503, 47, 13, 127, 7933, 20023] 524222 = true := by
  decide +kernel

private def skip_A_57 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 651284630426700737547505496483539616578414837760 631337872099197492610592524835367337120074693937 0 [524287, 131071, 5503, 47, 13, 127, 7933, 20023, 262111] 524288 n d v3 tops H with | true => true | false => match matchState 651202643454639270856148579364002427829684797440 631258395973414196373012155483010451970814985171 0 [524221, 131071, 5503, 47, 13, 127, 7933, 20023] 524222 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_A_57 :
    checkGrahamMersCut compTreeA skip_A_57 69229355 67108864 4988500758097596545761280 4835703278458516765933568
      72057594037927936 58 11 1242226849416161990256319992987708314091520 1204183723989336933035899278134623473631951 0 [262111, 20023, 7933, 127, 13, 47, 5503, 131071] 262112 = true := by
  decide +kernel

private def skip_A_58 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 1422056256137704311543492727168109529679014133760 1378506086806596503746354859128590238771081977337 0 [572311, 131071, 8191, 47, 127, 7933, 20023, 524287] 572312 n d v3 tops H with | true => true | false => match matchState 2523081906079852008772731585205186071696527851520 2445814926121312785572241124355342612711704605841 0 [1015423, 131071, 8191, 5503, 47, 13, 127, 20023, 524287] 1015424 n d v3 tops H with | true => true | false => match matchState 759159693744958232538832109009671699824640 735908685479754599938535407020073144113703 0 [160183, 7933, 127, 13, 47, 5503, 8191, 131071] 160184 n d v3 tops H with | true => true | false => match matchState 1242226849416161990256319992987708314091520 1204183723989336933035899278134623473631951 0 [262111, 20023, 7933, 127, 13, 47, 5503, 131071] 262112 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_A_58 :
    checkGrahamMersCut compTreeA skip_A_58 69229355 67108864 4988500758097596545761280 4835703278458516765933568
      72057594037927936 58 17 4739297893328660993225491366239272960 4594174696938842448565299732306631441 0 [131071, 8191, 5503, 47, 13, 127, 7933, 20023] 131072 = true := by
  decide +kernel

private def skip_A_59 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_A_59 :
    checkGrahamMersCut compTreeA skip_A_59 69229355 67108864 4988500758097596545761280 4835703278458516765933568
      72057594037927936 58 15 795839265740493293478556091589686316676866375680 771466332310041170187289378289133852858687709483 0 [524221, 160183, 5503, 47, 13, 127, 7933] 524222 = true := by
  decide +kernel

private def skip_A_60 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 795839265740493293478556091589686316676866375680 771466332310041170187289378289133852858687709483 0 [524221, 160183, 5503, 47, 13, 127, 7933] 524222 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_A_60 :
    checkGrahamMersCut compTreeA skip_A_60 69229355 67108864 4988500758097596545761280 4835703278458516765933568
      72057594037927936 58 16 5791928815803209171591431495740293120 5614580536348655308485747472896927193 0 [160183, 8191, 5503, 47, 13, 127, 7933] 160184 = true := by
  decide +kernel

private def skip_A_61 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_A_61 :
    checkGrahamMersCut compTreeA skip_A_61 69229355 67108864 4988500758097596545761280 4835703278458516765933568
      72057594037927936 58 17 29581498238075507964897384202240 28675576356241134145232938219237 0 [16381, 7933, 127, 13, 47, 2503, 5503] 16382 = true := by
  decide +kernel

private def skip_A_62 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 4739297893328660993225491366239272960 4594174696938842448565299732306631441 0 [131071, 8191, 5503, 47, 13, 127, 7933, 20023] 131072 n d v3 tops H with | true => true | false => match matchState 5791928815803209171591431495740293120 5614580536348655308485747472896927193 0 [160183, 8191, 5503, 47, 13, 127, 7933] 160184 n d v3 tops H with | true => true | false => match matchState 29581498238075507964897384202240 28675576356241134145232938219237 0 [16381, 7933, 127, 13, 47, 2503, 5503] 16382 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_A_62 :
    checkGrahamMersCut compTreeA skip_A_62 69229355 67108864 4988500758097596545761280 4835703278458516765933568
      72057594037927936 58 16 5047690052239360 4895508988329853 0 [3967, 127, 13, 43, 47, 2503] 3968 = true := by
  decide +kernel

private def skip_A_63 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 23119397411524444160 22417165027258400977 0 [5503, 2503, 47, 31, 3301] 5504 n d v3 tops H with | true => true | false => match matchState 347074500766382408133896505917440 336448198738887021483507464303047 0 [126943, 8191, 3301, 43, 47, 20023] 126944 n d v3 tops H with | true => true | false => match matchState 190433901325446750831851213946880 184603616949807391782145570430293 0 [52813, 8191, 43, 47, 2503, 3967] 52814 n d v3 tops H with | true => true | false => match matchState 2236797217627854566252871680 2168306705491857559225832563 0 [16381, 3967, 2503, 47, 43, 3301] 16382 n d v3 tops H with | true => true | false => match matchState 132239727231490305556480 128197876327392809425549 0 [7933, 3301, 43, 47, 2503] 7934 n d v3 tops H with | true => true | false => match matchState 5047690052239360 4895508988329853 0 [3967, 127, 13, 43, 47, 2503] 3968 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_A_63 :
    checkGrahamMersCut compTreeA skip_A_63 69229355 67108864 4988500758097596545761280 4835703278458516765933568
      72057594037927936 58 20 1272099307520 1234058227459 0 [2503, 47, 43, 31, 13, 127] 2504 = true := by
  decide +kernel

private def skip_A_64 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 4128462151352320 4002076469295493 0 [8191, 313, 127, 13, 43, 47, 991] 8192 n d v3 tops H with | true => true | false => match matchState 3995416007802880 3873087556111021 0 [7927, 313, 127, 13, 43, 47] 7928 n d v3 tops H with | true => true | false => match matchState 577199366208027803507952189440 559527410835626492281576921987 0 [253951, 8191, 1663, 47, 43, 127, 2503, 131071] 253952 n d v3 tops H with | true => true | false => match matchState 1100920421997123343482880 1067209376919814803467389 0 [63487, 2503, 127, 43, 47, 1663, 8191] 63488 n d v3 tops H with | true => true | false => match matchState 3354375497973760 3252589471671013 0 [3967, 313, 127, 43, 47, 1663] 3968 n d v3 tops H with | true => true | false => match matchState 4652843432673280 4511973749081317 0 [5503, 313, 127, 31, 47, 1663] 5504 n d v3 tops H with | true => true | false => match matchState 567974051840 550716356401 0 [1117, 47, 31, 127, 313] 1118 n d v3 tops H with | true => true | false => match matchState 1272099307520 1234058227459 0 [2503, 47, 43, 31, 13, 127] 2504 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_A_64 :
    checkGrahamMersCut compTreeA skip_A_64 69229355 67108864 4988500758097596545761280 4835703278458516765933568
      72057594037927936 58 18 508026880 493031653 0 [313, 127, 13, 31, 43, 47] 314 = true := by
  decide +kernel

private def skip_A_65 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_A_65 :
    checkGrahamMersCut compTreeA skip_A_65 69229355 67108864 4988500758097596545761280 4835703278458516765933568
      72057594037927936 58 15 16057985962606775347730049925120 15566148974580643854332990298427 0 [1048573, 210943, 991, 43, 47, 79, 127, 131071] 1048574 = true := by
  decide +kernel

private def skip_A_66 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 16057985962606775347730049925120 15566148974580643854332990298427 0 [1048573, 210943, 991, 43, 47, 79, 127, 131071] 1048574 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_A_66 :
    checkGrahamMersCut compTreeA skip_A_66 69229355 67108864 4988500758097596545761280 4835703278458516765933568
      72057594037927936 58 17 29209362020706549760 28314795054087964777 0 [210943, 991, 43, 47, 79, 127, 131071] 210944 = true := by
  decide +kernel

private def skip_A_67 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 29209362020706549760 28314795054087964777 0 [210943, 991, 43, 47, 79, 127, 131071] 210944 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_A_67 :
    checkGrahamMersCut compTreeA skip_A_67 69229355 67108864 4988500758097596545761280 4835703278458516765933568
      72057594037927936 58 17 1056440320 1024098409 0 [991, 103, 43, 47, 79, 127] 992 = true := by
  decide +kernel

private def skip_A_68 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_A_68 :
    checkGrahamMersCut compTreeA skip_A_68 69229355 67108864 4988500758097596545761280 4835703278458516765933568
      72057594037927936 58 19 1314560 1277509 0 [157, 47, 43, 31, 103] 158 = true := by
  decide +kernel

private def skip_A_69 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 4960 4819 0 [79, 13, 43, 47, 61] 80 n d v3 tops H with | true => true | false => match matchState 6448 6283 0 [103, 5, 43, 47, 61] 104 n d v3 tops H with | true => true | false => match matchState 508026880 493031653 0 [313, 127, 13, 31, 43, 47] 314 n d v3 tops H with | true => true | false => match matchState 1056440320 1024098409 0 [991, 103, 43, 47, 79, 127] 992 n d v3 tops H with | true => true | false => match matchState 1314560 1277509 0 [157, 47, 43, 31, 103] 158 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_A_69 :
    checkGrahamMersCut compTreeA skip_A_69 69229355 67108864 4988500758097596545761280 4835703278458516765933568
      72057594037927936 58 16 1 1 0 [5, 13, 31, 43, 47] 37 = true := by
  decide +kernel


private def skip_B_0 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_B_0 :
    checkGrahamMersCut compTreeB skip_B_0 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144
      1152921504606846976 62 18 5849628672 5815808087 0 [15607, 191, 127, 103, 79, 43] 15608 = true := by
  decide +kernel

private def skip_B_1 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_B_1 :
    checkGrahamMersCut compTreeB skip_B_1 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144
      1152921504606846976 62 20 130892644308907720704 130146794217777069053 0 [10111, 5503, 487, 103, 127, 1531, 8191] 10112 = true := by
  decide +kernel

private def skip_B_2 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 130892644308907720704 130146794217777069053 0 [10111, 5503, 487, 103, 127, 1531, 8191] 10112 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_B_2 :
    checkGrahamMersCut compTreeB skip_B_2 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144
      1152921504606846976 62 20 1580113330176 1571456771453 0 [5503, 487, 79, 103, 127, 1531] 5504 = true := by
  decide +kernel

private def skip_B_3 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_B_3 :
    checkGrahamMersCut compTreeB skip_B_3 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144
      1152921504606846976 62 18 5381561692962816 5350429364887031 0 [6121, 127, 103, 79, 43, 487] 6122 = true := by
  decide +kernel

private def skip_B_4 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_B_4 :
    checkGrahamMersCut compTreeB skip_B_4 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144
      1152921504606846976 62 13 1311622175834052929650526835110313984 1304016336877124669503880422949434097 0 [1048447, 131071, 3061, 127, 103, 43, 631, 1951, 524287] 1048448 = true := by
  decide +kernel

private def skip_B_5 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_B_5 :
    checkGrahamMersCut compTreeB skip_B_5 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144
      1152921504606846976 62 12 2011158673394430154835050048039944192 1999492101514804296874244347066206833 0 [3995647, 131071, 3061, 127, 43, 631, 8191, 210943] 3995648 = true := by
  decide +kernel

private def skip_B_6 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 2011158673394430154835050048039944192 1999492101514804296874244347066206833 0 [3995647, 131071, 3061, 127, 43, 631, 8191, 210943] 3995648 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_B_6 :
    checkGrahamMersCut compTreeB skip_B_6 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144
      1152921504606846976 62 15 503337299330278882132522696704 500417604837165119159486397839 0 [210943, 8191, 1951, 631, 43, 127, 3061, 131071] 210944 = true := by
  decide +kernel

private def skip_B_7 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_B_7 :
    checkGrahamMersCut compTreeB skip_B_7 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144
      1152921504606846976 62 13 1240647796396117088381335240704 1233454680704503792736145954839 0 [519943, 8191, 1951, 43, 127, 3061, 131071] 519944 = true := by
  decide +kernel

private def skip_B_8 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_B_8 :
    checkGrahamMersCut compTreeB skip_B_8 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144
      1152921504606846976 62 12 3840158838884573990879232 3817912466046380352324209 0 [210943, 3061, 127, 43, 631, 1951, 8191] 210944 = true := by
  decide +kernel

private def skip_B_9 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 1311622175834052929650526835110313984 1304016336877124669503880422949434097 0 [1048447, 131071, 3061, 127, 103, 43, 631, 1951, 524287] 1048448 n d v3 tops H with | true => true | false => match matchState 503337299330278882132522696704 500417604837165119159486397839 0 [210943, 8191, 1951, 631, 43, 127, 3061, 131071] 210944 n d v3 tops H with | true => true | false => match matchState 1240647796396117088381335240704 1233454680704503792736145954839 0 [519943, 8191, 1951, 43, 127, 3061, 131071] 519944 n d v3 tops H with | true => true | false => match matchState 3840158838884573990879232 3817912466046380352324209 0 [210943, 3061, 127, 43, 631, 1951, 8191] 210944 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_B_9 :
    checkGrahamMersCut compTreeB skip_B_9 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144
      1152921504606846976 62 18 18204636485913673728 18099261250889483663 0 [8191, 1951, 631, 43, 103, 127, 3061] 8192 = true := by
  decide +kernel

private def skip_B_10 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_B_10 :
    checkGrahamMersCut compTreeB skip_B_10 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144
      1152921504606846976 62 14 133185728919970322827909246241244648984037431311518938288881664 132413146368558049900293163822770964665233777831349300211751999 0 [4194271, 524221, 631, 127, 1531, 5503, 13183, 499423, 524287] 4194272 = true := by
  decide +kernel

private def skip_B_11 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 133185728919970322827909246241244648984037431311518938288881664 132413146368558049900293163822770964665233777831349300211751999 0 [4194271, 524221, 631, 127, 1531, 5503, 13183, 499423, 524287] 4194272 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_B_11 :
    checkGrahamMersCut compTreeB skip_B_11 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144
      1152921504606846976 62 17 60566319486585905128205075764296017470501498650624 60215116145239474842749360379185904803365066248287 0 [524221, 631, 127, 1531, 5503, 13183, 131071, 499423] 524222 = true := by
  decide +kernel

private def skip_B_12 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_B_12 :
    checkGrahamMersCut compTreeB skip_B_12 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144
      1152921504606846976 62 20 86380198199915230165757243026537893580505088 85879362252114932027394781326242146957681259 0 [499423, 131071, 13183, 5503, 127, 631, 8191, 195967] 499424 = true := by
  decide +kernel

private def skip_B_13 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 86380198199915230165757243026537893580505088 85879362252114932027394781326242146957681259 0 [499423, 131071, 13183, 5503, 127, 631, 8191, 195967] 499424 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_B_13 :
    checkGrahamMersCut compTreeB skip_B_13 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144
      1152921504606846976 62 14 172959645911920993315814304131435200512 171957163070413120796188364024568646133 0 [195967, 15607, 8191, 631, 127, 5503, 13183, 131071] 195968 = true := by
  decide +kernel

private def skip_B_14 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 60566319486585905128205075764296017470501498650624 60215116145239474842749360379185904803365066248287 0 [524221, 631, 127, 1531, 5503, 13183, 131071, 499423] 524222 n d v3 tops H with | true => true | false => match matchState 172959645911920993315814304131435200512 171957163070413120796188364024568646133 0 [195967, 15607, 8191, 631, 127, 5503, 13183, 131071] 195968 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_B_14 :
    checkGrahamMersCut compTreeB skip_B_14 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144
      1152921504606846976 62 23 6733637005262830898849513472 6694693743534773049552004469 0 [15607, 8191, 631, 127, 1531, 5503, 13183] 15608 = true := by
  decide +kernel

private def skip_B_15 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_B_15 :
    checkGrahamMersCut compTreeB skip_B_15 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144
      1152921504606846976 62 14 267563683044478180776741150491200913792932878217782501102845952 266011575077653309196980831415541670831728376461527814304086983 0 [4534471, 524287, 16381, 631, 127, 48991, 499423, 4194271] 4534472 = true := by
  decide +kernel

private def skip_B_16 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_B_16 :
    checkGrahamMersCut compTreeB skip_B_16 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144
      1152921504606846976 62 21 13362060932318430064904503296 13285282790306697849452324123 0 [26161, 8191, 631, 1531, 5503, 15607] 26162 = true := by
  decide +kernel

private def skip_B_17 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 267563683044478180776741150491200913792932878217782501102845952 266011575077653309196980831415541670831728376461527814304086983 0 [4534471, 524287, 16381, 631, 127, 48991, 499423, 4194271] 4534472 n d v3 tops H with | true => true | false => match matchState 13362060932318430064904503296 13285282790306697849452324123 0 [26161, 8191, 631, 1531, 5503, 15607] 26162 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_B_17 :
    checkGrahamMersCut compTreeB skip_B_17 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144
      1152921504606846976 62 22 510743098093357926187008 507827789087064632447243 0 [15607, 5503, 1531, 127, 103, 631, 8191] 15608 = true := by
  decide +kernel

private def skip_B_18 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_B_18 :
    checkGrahamMersCut compTreeB skip_B_18 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144
      1152921504606846976 62 22 1742490217010011457599451094200045895942144 1732401224317166649427589876604359928509417 0 [262111, 13183, 5503, 127, 61, 631, 12241, 131071] 262112 = true := by
  decide +kernel

private def skip_B_19 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_B_19 :
    checkGrahamMersCut compTreeB skip_B_19 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144
      1152921504606846976 62 17 500196181254491743872610950577794562548228554599871721504768 497295093164801210234712932033126136896783812225969371203201 0 [1397761, 524287, 97927, 631, 61, 13183, 131071, 1048447] 1397762 = true := by
  decide +kernel

private def skip_B_20 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 500196181254491743872610950577794562548228554599871721504768 497295093164801210234712932033126136896783812225969371203201 0 [1397761, 524287, 97927, 631, 61, 13183, 131071, 1048447] 1397762 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_B_20 :
    checkGrahamMersCut compTreeB skip_B_20 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144
      1152921504606846976 62 18 651014001538870414249630107560211262734336 647240499993160067599206419594122927763969 0 [131071, 13183, 8191, 5503, 127, 61, 631, 97927] 131072 = true := by
  decide +kernel

private def skip_B_21 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_B_21 :
    checkGrahamMersCut compTreeB skip_B_21 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144
      1152921504606846976 62 12 59605985830870139941990994804736 59262216475460193422992659401747 0 [15493, 8191, 5503, 103, 631, 12241] 15494 = true := by
  decide +kernel

private def skip_B_22 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_B_22 :
    checkGrahamMersCut compTreeB skip_B_22 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144
      1152921504606846976 62 13 94183151227014506651595684446208 93642181729538565493337849016599 0 [24481, 8191, 5503, 127, 103, 61, 631] 24482 = true := by
  decide +kernel

private def skip_B_23 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_B_23 :
    checkGrahamMersCut compTreeB skip_B_23 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144
      1152921504606846976 62 18 4143059236479543298372927488 4119454627650973375308902777 0 [13183, 6121, 631, 61, 127, 5503, 8191] 13184 = true := by
  decide +kernel

private def skip_B_24 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 1742490217010011457599451094200045895942144 1732401224317166649427589876604359928509417 0 [262111, 13183, 5503, 127, 61, 631, 12241, 131071] 262112 n d v3 tops H with | true => true | false => match matchState 651014001538870414249630107560211262734336 647240499993160067599206419594122927763969 0 [131071, 13183, 8191, 5503, 127, 61, 631, 97927] 131072 n d v3 tops H with | true => true | false => match matchState 59605985830870139941990994804736 59262216475460193422992659401747 0 [15493, 8191, 5503, 103, 631, 12241] 15494 n d v3 tops H with | true => true | false => match matchState 94183151227014506651595684446208 93642181729538565493337849016599 0 [24481, 8191, 5503, 127, 103, 61, 631] 24482 n d v3 tops H with | true => true | false => match matchState 4143059236479543298372927488 4119454627650973375308902777 0 [13183, 6121, 631, 61, 127, 5503, 8191] 13184 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_B_24 :
    checkGrahamMersCut compTreeB skip_B_24 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144
      1152921504606846976 62 19 314249031893169242898432 312482335405520243898119 0 [8191, 5503, 127, 103, 61, 631, 6121] 8192 = true := by
  decide +kernel

private def skip_B_25 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_B_25 :
    checkGrahamMersCut compTreeB skip_B_25 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144
      1152921504606846976 62 16 199974912 198896879 0 [823, 383, 127, 61, 43, 631] 824 = true := by
  decide +kernel

private def skip_B_26 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 18204636485913673728 18099261250889483663 0 [8191, 1951, 631, 43, 103, 127, 3061] 8192 n d v3 tops H with | true => true | false => match matchState 6733637005262830898849513472 6694693743534773049552004469 0 [15607, 8191, 631, 127, 1531, 5503, 13183] 15608 n d v3 tops H with | true => true | false => match matchState 510743098093357926187008 507827789087064632447243 0 [15607, 5503, 1531, 127, 103, 631, 8191] 15608 n d v3 tops H with | true => true | false => match matchState 314249031893169242898432 312482335405520243898119 0 [8191, 5503, 127, 103, 61, 631, 6121] 8192 n d v3 tops H with | true => true | false => match matchState 199974912 198896879 0 [823, 383, 127, 61, 43, 631] 824 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_B_26 :
    checkGrahamMersCut compTreeB skip_B_26 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144
      1152921504606846976 62 24 242688 241673 0 [631, 43, 61, 103, 127, 383] 632 = true := by
  decide +kernel

private def skip_B_27 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_B_27 :
    checkGrahamMersCut compTreeB skip_B_27 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144
      1152921504606846976 62 15 671308151328959209861823954213932153643824862749261824 667414336699283169701965586438682969365231635777862387 0 [1048573, 499423, 127, 79, 823, 5503, 12241, 131071] 1048574 = true := by
  decide +kernel

private def skip_B_28 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 671308151328959209861823954213932153643824862749261824 667414336699283169701965586438682969365231635777862387 0 [1048573, 499423, 127, 79, 823, 5503, 12241, 131071] 1048574 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_B_28 :
    checkGrahamMersCut compTreeB skip_B_28 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144
      1152921504606846976 62 17 1221104742853796874487189445959470758756352 1214025395148151711850631991226433736326737 0 [499423, 127, 79, 823, 5503, 12241, 131071] 499424 = true := by
  decide +kernel

private def skip_B_29 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 1221104742853796874487189445959470758756352 1214025395148151711850631991226433736326737 0 [499423, 127, 79, 823, 5503, 12241, 131071] 499424 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_B_29 :
    checkGrahamMersCut compTreeB skip_B_29 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144
      1152921504606846976 62 20 1195160762565491770521550848 1188319404999034262307035927 0 [12241, 5503, 1951, 823, 79, 127] 12242 = true := by
  decide +kernel

private def skip_B_30 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_B_30 :
    checkGrahamMersCut compTreeB skip_B_30 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144
      1152921504606846976 62 14 32774113389999447999500522329523086811055679850151936 32584031417073261375266081132300078005125565477055033 0 [1048573, 131071, 15607, 127, 79, 43, 823, 12241, 16381] 1048574 = true := by
  decide +kernel

private def skip_B_31 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_B_31 :
    checkGrahamMersCut compTreeB skip_B_31 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144
      1152921504606846976 62 13 23352255067652865534821975678333030854752731136 23216824760050499751866973276841639343515009613 0 [391711, 16381, 823, 43, 79, 127, 15607, 131071] 391712 = true := by
  decide +kernel

private def skip_B_32 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_B_32 :
    checkGrahamMersCut compTreeB skip_B_32 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144
      1152921504606846976 62 11 33717054442671372344176312659049933056544804077305856 33521502823088080840636273175143068212492949056370323 0 [1132447, 131071, 127, 79, 12241, 16381, 499423] 1132448 = true := by
  decide +kernel

private def skip_B_33 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 33717054442671372344176312659049933056544804077305856 33521502823088080840636273175143068212492949056370323 0 [1132447, 131071, 127, 79, 12241, 16381, 499423] 1132448 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_B_33 :
    checkGrahamMersCut compTreeB skip_B_33 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144
      1152921504606846976 62 15 29773600591525061057263832563658492978525110272 29600946289837918101806330163922080426274208909 0 [499423, 16381, 12241, 823, 43, 79, 127, 131071] 499424 = true := by
  decide +kernel

private def skip_B_34 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 32774113389999447999500522329523086811055679850151936 32584031417073261375266081132300078005125565477055033 0 [1048573, 131071, 15607, 127, 79, 43, 823, 12241, 16381] 1048574 n d v3 tops H with | true => true | false => match matchState 23352255067652865534821975678333030854752731136 23216824760050499751866973276841639343515009613 0 [391711, 16381, 823, 43, 79, 127, 15607, 131071] 391712 n d v3 tops H with | true => true | false => match matchState 29773600591525061057263832563658492978525110272 29600946289837918101806330163922080426274208909 0 [499423, 16381, 12241, 823, 43, 79, 127, 131071] 499424 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_B_34 :
    checkGrahamMersCut compTreeB skip_B_34 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144
      1152921504606846976 62 15 59615878675284049339366615468336509616128 59270290494906958834107220059793162161683 0 [131071, 15607, 127, 79, 43, 823, 12241, 16381] 131072 = true := by
  decide +kernel

private def skip_B_35 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 59615878675284049339366615468336509616128 59270290494906958834107220059793162161683 0 [131071, 15607, 127, 79, 43, 823, 12241, 16381] 131072 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_B_35 :
    checkGrahamMersCut compTreeB skip_B_35 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144
      1152921504606846976 62 19 27764195991995825941284265132032 27605144995954757050951485818033 0 [15607, 8191, 127, 79, 43, 823, 12241] 15608 = true := by
  decide +kernel

private def skip_B_36 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_B_36 :
    checkGrahamMersCut compTreeB skip_B_36 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144
      1152921504606846976 62 18 120509440147996969795584 119833541095554992949857 0 [6793, 127, 823, 1951, 6121] 6794 = true := by
  decide +kernel

private def skip_B_37 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 1195160762565491770521550848 1188319404999034262307035927 0 [12241, 5503, 1951, 823, 79, 127] 12242 n d v3 tops H with | true => true | false => match matchState 27764195991995825941284265132032 27605144995954757050951485818033 0 [15607, 8191, 127, 79, 43, 823, 12241] 15608 n d v3 tops H with | true => true | false => match matchState 120509440147996969795584 119833541095554992949857 0 [6793, 127, 823, 1951, 6121] 6794 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_B_37 :
    checkGrahamMersCut compTreeB skip_B_37 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144
      1152921504606846976 62 19 316416 315209 0 [823, 43, 61, 79, 127, 383] 824 = true := by
  decide +kernel

private def skip_B_38 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 1580113330176 1571456771453 0 [5503, 487, 79, 103, 127, 1531] 5504 n d v3 tops H with | true => true | false => match matchState 5381561692962816 5350429364887031 0 [6121, 127, 103, 79, 43, 487] 6122 n d v3 tops H with | true => true | false => match matchState 242688 241673 0 [631, 43, 61, 103, 127, 383] 632 n d v3 tops H with | true => true | false => match matchState 316416 315209 0 [823, 43, 61, 79, 127, 383] 824 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_B_38 :
    checkGrahamMersCut compTreeB skip_B_38 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144
      1152921504606846976 62 18 384 383 0 [383, 127, 103, 79, 61, 43] 384 = true := by
  decide +kernel

private def skip_B_39 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_B_39 :
    checkGrahamMersCut compTreeB skip_B_39 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144
      1152921504606846976 62 17 488 487 1 [487, 127, 103, 79, 43] 488 = true := by
  decide +kernel

private def skip_B_40 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_B_40 :
    checkGrahamMersCut compTreeB skip_B_40 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144
      1152921504606846976 62 15 55690817905360896 55369112734423931 0 [16381, 1951, 257, 127, 79, 823] 16382 = true := by
  decide +kernel

private def skip_B_41 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 55690817905360896 55369112734423931 0 [16381, 1951, 257, 127, 79, 823] 16382 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_B_41 :
    checkGrahamMersCut compTreeB skip_B_41 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144
      1152921504606846976 62 17 414979584 412657961 0 [1951, 257, 127, 79, 823] 1952 = true := by
  decide +kernel

private def skip_B_42 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 414979584 412657961 0 [1951, 257, 127, 79, 823] 1952 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_B_42 :
    checkGrahamMersCut compTreeB skip_B_42 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144
      1152921504606846976 62 18 258 257 0 [257, 127, 103, 79, 61] 258 = true := by
  decide +kernel

private def skip_B_43 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 5849628672 5815808087 0 [15607, 191, 127, 103, 79, 43] 15608 n d v3 tops H with | true => true | false => match matchState 384 383 0 [383, 127, 103, 79, 61, 43] 384 n d v3 tops H with | true => true | false => match matchState 488 487 1 [487, 127, 103, 79, 43] 488 n d v3 tops H with | true => true | false => match matchState 258 257 0 [257, 127, 103, 79, 61] 258 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_B_43 :
    checkGrahamMersCut compTreeB skip_B_43 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144
      1152921504606846976 62 17 1 1 1 [43, 61, 79, 103, 127] 37 = true := by
  decide +kernel


/- ### Universal Forest-Peeling and Bernoulli Envelope Soundness -/

private lemma ratio_nonneg {a : ℕ} (ha : 2 ≤ a) :
    (0 : ℚ) ≤ ((a : ℚ) + 1) / ((a : ℚ) - 1) := by
  have haQ : (2 : ℚ) ≤ a := by exact_mod_cast ha
  exact div_nonneg (by linarith) (by linarith)

private lemma ratio_anti {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ((b : ℚ) + 1) / ((b : ℚ) - 1) ≤ ((a : ℚ) + 1) / ((a : ℚ) - 1) := by
  have haQ : (2 : ℚ) ≤ a := by exact_mod_cast ha
  have habQ : (a : ℚ) ≤ b := by exact_mod_cast hab
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private lemma two_mul_dvd_succ {p q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hq : q.Prime) (hq2 : q ≠ 2) (hd : q ∣ p + 1) : 2 * q ∣ p + 1 := by
  have h2dvd : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with rfl | h
    · exact absurd rfl hp2
    · omega
  have hcop : Nat.Coprime 2 q :=
    Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr
      (fun h => hq2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h).symm)
  exact hcop.mul_dvd_of_dvd_of_dvd h2dvd hd

private lemma forest_peel_aux :
    ∀ n : ℕ, ∀ (rem S : Finset ℕ),
      rem.card = n →
      (∀ p ∈ rem, p.Prime ∧ 5 ≤ p) →
      (∀ q ∈ S, q.Prime ∧ 5 ≤ q) →
      Disjoint S rem →
      (∀ q ∈ S ∪ rem, (∑ p ∈ rem, (p + 1).factorization q) ≤ 1) →
      (∏ p ∈ rem, (((p : ℚ) + 1) / (p : ℚ))) ≤
        (∏ q ∈ S, ((q : ℚ) / ((q : ℚ) - 1))) *
        (∏ p ∈ rem.filter (fun p => ∀ q ∈ S ∪ rem, ¬ q ∣ p + 1), (((p : ℚ) + 1) / ((p : ℚ) - 1)))
  | 0, rem, S, hcard, _, hS, _, _ => by
    have hrem : rem = ∅ := Finset.card_eq_zero.mp hcard
    subst hrem
    simp only [Finset.prod_empty, Finset.filter_empty, mul_one]
    apply Finset.one_le_prod
    intro q hq
    have hq5 : (5 : ℚ) ≤ q := by exact_mod_cast (hS q hq).2
    rw [one_le_div (by linarith)]
    linarith
  | n + 1, rem, S, hcard, hrem, hS, hdisj, huniq => by
    classical
    have hne : rem.Nonempty := Finset.card_pos.mp (by omega)
    let p := rem.min' hne
    have hp_mem : p ∈ rem := rem.min'_mem hne
    have hp_pr := (hrem p hp_mem).1
    have hp5 := (hrem p hp_mem).2
    have hrem'_card : (rem.erase p).card = n := by
      rw [Finset.card_erase_of_mem hp_mem]; omega
    have hdisj' : Disjoint (insert p S) (rem.erase p) := by
      rw [Finset.disjoint_insert_left]
      exact ⟨Finset.notMem_erase p rem, Disjoint.mono_right (Finset.erase_subset p rem) hdisj⟩
    have hunion_eq : insert p S ∪ rem.erase p = S ∪ rem := by
      ext x
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
      by_cases hx : x = p
      · subst hx; simp [hp_mem]
      · simp [hx]
    have hih := forest_peel_aux n (rem.erase p) (insert p S) hrem'_card
      (fun x hx => hrem x (Finset.mem_of_mem_erase hx))
      (fun q hq => by
        rcases Finset.mem_insert.mp hq with rfl | hqS
        · exact ⟨hp_pr, hp5⟩
        · exact hS q hqS)
      hdisj'
      (fun q hq => by
        rw [hunion_eq] at hq
        exact (Finset.sum_le_sum_of_subset (Finset.erase_subset p rem)).trans (huniq q hq))
    rw [hunion_eq] at hih
    have hp_notS : p ∉ S := fun hm => Finset.disjoint_left.mp hdisj hm hp_mem
    have hprod_S : ∏ q ∈ insert p S, ((q : ℚ) / ((q : ℚ) - 1)) =
        ((p : ℚ) / ((p : ℚ) - 1)) * ∏ q ∈ S, ((q : ℚ) / ((q : ℚ) - 1)) :=
      Finset.prod_insert hp_notS
    rw [hprod_S] at hih
    have hprod_rem : ∏ x ∈ rem, (((x : ℚ) + 1) / (x : ℚ)) =
        (((p : ℚ) + 1) / (p : ℚ)) * ∏ x ∈ rem.erase p, (((x : ℚ) + 1) / (x : ℚ)) :=
      (Finset.mul_prod_erase rem _ hp_mem).symm
    have hpQ : (5 : ℚ) ≤ p := by exact_mod_cast hp5
    have hmul_p : (((p : ℚ) + 1) / (p : ℚ)) * ((p : ℚ) / ((p : ℚ) - 1)) =
        ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
      field_simp [(by linarith : (p : ℚ) ≠ 0), (by linarith : (p : ℚ) - 1 ≠ 0)]
    have hstep1 : ∏ x ∈ rem, (((x : ℚ) + 1) / (x : ℚ)) ≤
        (((p : ℚ) + 1) / ((p : ℚ) - 1)) *
        (∏ q ∈ S, ((q : ℚ) / ((q : ℚ) - 1))) *
        (∏ x ∈ (rem.erase p).filter (fun x => ∀ q ∈ S ∪ rem, ¬ q ∣ x + 1),
          (((x : ℚ) + 1) / ((x : ℚ) - 1))) := by
      rw [hprod_rem]
      have h1 := mul_le_mul_of_nonneg_left hih (by positivity : (0 : ℚ) ≤ ((p : ℚ) + 1) / (p : ℚ))
      calc _ ≤ (((p : ℚ) + 1) / (p : ℚ)) *
            (((p : ℚ) / ((p : ℚ) - 1)) * (∏ q ∈ S, ((q : ℚ) / ((q : ℚ) - 1))) *
             ∏ x ∈ (rem.erase p).filter (fun x => ∀ q ∈ S ∪ rem, ¬ q ∣ x + 1),
               (((x : ℚ) + 1) / ((x : ℚ) - 1))) := h1
        _ = ((((p : ℚ) + 1) / (p : ℚ)) * ((p : ℚ) / ((p : ℚ) - 1))) *
            (∏ q ∈ S, ((q : ℚ) / ((q : ℚ) - 1))) *
            ∏ x ∈ (rem.erase p).filter (fun x => ∀ q ∈ S ∪ rem, ¬ q ∣ x + 1),
              (((x : ℚ) + 1) / ((x : ℚ) - 1)) := by ring
        _ = _ := by rw [hmul_p]
    let roots := rem.filter (fun x => ∀ q ∈ S ∪ rem, ¬ q ∣ x + 1)
    let roots' := (rem.erase p).filter (fun x => ∀ q ∈ S ∪ rem, ¬ q ∣ x + 1)
    by_cases hp_root : ∀ q ∈ S ∪ rem, ¬ q ∣ p + 1
    · have hp_in_roots : p ∈ roots := Finset.mem_filter.mpr ⟨hp_mem, hp_root⟩
      have hroots_eq : roots.erase p = roots' := by
        ext x; simp only [roots, roots', Finset.mem_erase, Finset.mem_filter]; tauto
      have hpr : ∏ x ∈ roots, (((x : ℚ) + 1) / ((x : ℚ) - 1)) =
          (((p : ℚ) + 1) / ((p : ℚ) - 1)) * ∏ x ∈ roots', (((x : ℚ) + 1) / ((x : ℚ) - 1)) := by
        rw [← hroots_eq]
        exact (Finset.mul_prod_erase roots (fun x => (((x : ℚ) + 1) / ((x : ℚ) - 1))) hp_in_roots).symm
      calc ∏ x ∈ rem, (((x : ℚ) + 1) / (x : ℚ))
          ≤ (((p : ℚ) + 1) / ((p : ℚ) - 1)) * (∏ q ∈ S, ((q : ℚ) / ((q : ℚ) - 1))) *
              ∏ x ∈ roots', (((x : ℚ) + 1) / ((x : ℚ) - 1)) := hstep1
        _ = (∏ q ∈ S, ((q : ℚ) / ((q : ℚ) - 1))) * ∏ x ∈ roots, (((x : ℚ) + 1) / ((x : ℚ) - 1)) := by
            rw [hpr]; ring
    · push Not at hp_root
      obtain ⟨q0, hq0_mem, hq0_dvd⟩ := hp_root
      have hq0_in_S : q0 ∈ S := by
        rcases Finset.mem_union.mp hq0_mem with hqS | hqR
        · exact hqS
        · exfalso
          have hq_le : p ≤ q0 := rem.min'_le q0 hqR
          have hq_pr := (hrem q0 hqR).1
          have hq5 := (hrem q0 hqR).2
          have h2q : 2 * q0 ∣ p + 1 := two_mul_dvd_succ hp_pr (by omega) hq_pr (by omega) hq0_dvd
          have := Nat.le_of_dvd (by omega) h2q
          omega
      have hq0_pr := (hS q0 hq0_in_S).1
      have hq05 := (hS q0 hq0_in_S).2
      have h2q0 : 2 * q0 ∣ p + 1 := two_mul_dvd_succ hp_pr (by omega) hq0_pr (by omega) hq0_dvd
      have h2q0_le : 2 * q0 ≤ p + 1 := Nat.le_of_dvd (by omega) h2q0
      have hq0_ndvd_rem' : ∀ x ∈ rem.erase p, ¬ q0 ∣ x + 1 := by
        intro x hx hxd
        have hsum_le := huniq q0 (Finset.mem_union_left rem hq0_in_S)
        have hv_p : 1 ≤ (p + 1).factorization q0 :=
          hq0_pr.factorization_pos_of_dvd (by omega) hq0_dvd
        have hv_x : 1 ≤ (x + 1).factorization q0 :=
          hq0_pr.factorization_pos_of_dvd (by omega) hxd
        have hx_ne : x ≠ p := Finset.ne_of_mem_erase hx
        have hsub : ({p, x} : Finset ℕ) ⊆ rem := by
          intro y hy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl
          · exact hp_mem
          · exact Finset.mem_of_mem_erase hx
        have h2le : (p + 1).factorization q0 + (x + 1).factorization q0 ≤
            ∑ y ∈ rem, (y + 1).factorization q0 := by
          have := Finset.sum_le_sum_of_subset (f := fun y => (y + 1).factorization q0) hsub
          rwa [Finset.sum_pair hx_ne.symm] at this
        omega
      let S' := insert p (S.erase q0)
      have hdisj_S' : Disjoint S' (rem.erase p) := by
        rw [Finset.disjoint_insert_left]
        exact ⟨Finset.notMem_erase p rem,
          Disjoint.mono (Finset.erase_subset q0 S) (Finset.erase_subset p rem) hdisj⟩
      have hih2 := forest_peel_aux n (rem.erase p) S' hrem'_card
        (fun x hx => hrem x (Finset.mem_of_mem_erase hx))
        (fun q hq => by
          rcases Finset.mem_insert.mp hq with rfl | hqS
          · exact ⟨hp_pr, hp5⟩
          · exact hS q (Finset.mem_of_mem_erase hqS))
        hdisj_S'
        (fun q hq => by
          have hqU : q ∈ S ∪ rem := by
            rcases Finset.mem_union.mp hq with hq1 | hq2
            · rcases Finset.mem_insert.mp hq1 with rfl | hq3
              · exact Finset.mem_union_right S hp_mem
              · exact Finset.mem_union_left rem (Finset.mem_of_mem_erase hq3)
            · exact Finset.mem_union_right S (Finset.mem_of_mem_erase hq2)
          exact (Finset.sum_le_sum_of_subset (Finset.erase_subset p rem)).trans (huniq q hqU))
      have hroots_eq2 : (rem.erase p).filter (fun x => ∀ q ∈ S' ∪ rem.erase p, ¬ q ∣ x + 1) = roots := by
        ext x
        simp only [roots, Finset.mem_filter, Finset.mem_erase, S', Finset.mem_union, Finset.mem_insert]
        constructor
        · rintro ⟨⟨hxp, hxR⟩, hnd⟩
          refine ⟨hxR, fun q hq => ?_⟩
          rcases hq with hqS | hqR
          · by_cases hqq0 : q = q0
            · subst hqq0; exact hq0_ndvd_rem' x (Finset.mem_erase.mpr ⟨hxp, hxR⟩)
            · exact hnd q (Or.inl (Or.inr ⟨hqq0, hqS⟩))
          · by_cases hqp : q = p
            · subst hqp; exact hnd p (Or.inl (Or.inl rfl))
            · exact hnd q (Or.inr ⟨hqp, hqR⟩)
        · rintro ⟨hxR, hnd⟩
          have hxp : x ≠ p := fun h => by
            subst h; exact hnd q0 (Or.inl hq0_in_S) hq0_dvd
          refine ⟨⟨hxp, hxR⟩, fun q hq => ?_⟩
          rcases hq with (rfl | ⟨_, hqS⟩) | ⟨_, hqR⟩
          · exact hnd p (Or.inr hp_mem)
          · exact hnd q (Or.inl hqS)
          · exact hnd q (Or.inr hqR)
      rw [hroots_eq2] at hih2
      have hp_notS' : p ∉ S.erase q0 := fun hm => hp_notS (Finset.mem_of_mem_erase hm)
      have hprod_S' : ∏ q ∈ S', ((q : ℚ) / ((q : ℚ) - 1)) =
          ((p : ℚ) / ((p : ℚ) - 1)) * ∏ q ∈ S.erase q0, ((q : ℚ) / ((q : ℚ) - 1)) :=
        Finset.prod_insert hp_notS'
      rw [hprod_S'] at hih2
      have hq0Q : (5 : ℚ) ≤ q0 := by exact_mod_cast hq05
      have h2q0Q : 2 * (q0 : ℚ) ≤ (p : ℚ) + 1 := by exact_mod_cast h2q0_le
      have hkey : ((p : ℚ) + 1) / ((p : ℚ) - 1) ≤ (q0 : ℚ) / ((q0 : ℚ) - 1) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith
      have hprod_S_q0 : ∏ q ∈ S, ((q : ℚ) / ((q : ℚ) - 1)) =
          ((q0 : ℚ) / ((q0 : ℚ) - 1)) * ∏ q ∈ S.erase q0, ((q : ℚ) / ((q : ℚ) - 1)) :=
        (Finset.mul_prod_erase S _ hq0_in_S).symm
      have hnn1 : 0 ≤ ∏ q ∈ S.erase q0, ((q : ℚ) / ((q : ℚ) - 1)) :=
        Finset.prod_nonneg fun q hq => by
          have : (5 : ℚ) ≤ q := by exact_mod_cast (hS q (Finset.mem_of_mem_erase hq)).2
          exact div_nonneg (by linarith) (by linarith)
      have hnn2 : 0 ≤ ∏ x ∈ roots, (((x : ℚ) + 1) / ((x : ℚ) - 1)) :=
        Finset.prod_nonneg fun x hx =>
          ratio_nonneg (by have := (hrem x (Finset.mem_filter.mp hx).1).2; omega)
      rw [hprod_rem, hprod_S_q0]
      have h1 := mul_le_mul_of_nonneg_left hih2 (by positivity : (0 : ℚ) ≤ ((p : ℚ) + 1) / (p : ℚ))
      calc _ ≤ (((p : ℚ) + 1) / (p : ℚ)) *
            (((p : ℚ) / ((p : ℚ) - 1)) * (∏ q ∈ S.erase q0, ((q : ℚ) / ((q : ℚ) - 1))) *
             ∏ x ∈ roots, (((x : ℚ) + 1) / ((x : ℚ) - 1))) := h1
        _ = (((p : ℚ) + 1) / ((p : ℚ) - 1)) *
            ((∏ q ∈ S.erase q0, ((q : ℚ) / ((q : ℚ) - 1))) *
             ∏ x ∈ roots, (((x : ℚ) + 1) / ((x : ℚ) - 1))) := by
            calc _ = ((((p : ℚ) + 1) / (p : ℚ)) * ((p : ℚ) / ((p : ℚ) - 1))) *
                    ((∏ q ∈ S.erase q0, ((q : ℚ) / ((q : ℚ) - 1))) *
                     ∏ x ∈ roots, (((x : ℚ) + 1) / ((x : ℚ) - 1))) := by ring
              _ = _ := by rw [hmul_p]
        _ ≤ ((q0 : ℚ) / ((q0 : ℚ) - 1)) *
            ((∏ q ∈ S.erase q0, ((q : ℚ) / ((q : ℚ) - 1))) *
             ∏ x ∈ roots, (((x : ℚ) + 1) / ((x : ℚ) - 1))) :=
            mul_le_mul_of_nonneg_right hkey (mul_nonneg hnn1 hnn2)
        _ = _ := by ring

private lemma forest_peel {rem : Finset ℕ}
    (hrem : ∀ p ∈ rem, p.Prime ∧ 5 ≤ p)
    (huniq : ∀ q ∈ rem, (∑ p ∈ rem, (p + 1).factorization q) ≤ 1) :
    (∏ p ∈ rem, (((p : ℚ) + 1) / (p : ℚ))) ≤
      ∏ p ∈ rem.filter (fun p => ∀ q ∈ rem, ¬ q ∣ p + 1), (((p : ℚ) + 1) / ((p : ℚ) - 1)) := by
  have h := forest_peel_aux rem.card rem ∅ rfl hrem (by simp) (Finset.disjoint_empty_left rem)
    (by simpa using huniq)
  simpa using h

private lemma prod_mersenne_le {S : Finset ℕ} {H : ℕ} (hH : 5 ≤ H)
    (hS : ∀ p ∈ S, H ≤ p ∧ ∃ k : ℕ, 2 ≤ k ∧ p + 1 = 2 ^ k) :
    (∏ p ∈ S, (((p : ℚ) + 1) / ((p : ℚ) - 1))) ≤ (((H : ℚ) + 1) / ((H : ℚ) - 1)) ^ 2 := by
  classical
  have hstep : ∀ n : ℕ, ∀ (T : Finset ℕ) (U : ℕ), T.card = n → 5 ≤ U →
      (∀ p ∈ T, U ≤ p + 1 ∧ ∃ k : ℕ, p + 1 = 2 ^ k) →
      (∏ p ∈ T, (((p : ℚ) + 1) / ((p : ℚ) - 1))) ≤ ((U : ℚ) / ((U : ℚ) - 2)) ^ 2 := by
    intro n
    induction n with
    | zero =>
      intro T U hcard hU _
      rw [Finset.card_eq_zero.mp hcard, Finset.prod_empty]
      have hUQ : (5 : ℚ) ≤ U := by exact_mod_cast hU
      have h1 : (1 : ℚ) ≤ (U : ℚ) / ((U : ℚ) - 2) := by rw [one_le_div (by linarith)]; linarith
      nlinarith
    | succ n ih =>
      intro T U hcard hU hT
      have hne : T.Nonempty := Finset.card_pos.mp (by omega)
      let p := T.min' hne
      have hp : p ∈ T := T.min'_mem hne
      obtain ⟨hUp, k, hk⟩ := hT p hp
      have hT'_card : (T.erase p).card = n := by rw [Finset.card_erase_of_mem hp]; omega
      have hih := ih (T.erase p) (2 * (p + 1)) hT'_card (by omega) (fun q hq => by
        obtain ⟨hUq, kq, hkq⟩ := hT q (Finset.mem_of_mem_erase hq)
        have hlt : p < q := lt_of_le_of_ne (T.min'_le q (Finset.mem_of_mem_erase hq))
          (Finset.ne_of_mem_erase hq).symm
        have hklt : k < kq := by
          by_contra hle; push Not at hle
          have := Nat.pow_le_pow_right (by decide : 0 < 2) hle
          omega
        refine ⟨?_, kq, hkq⟩
        have hpow : 2 ^ (k + 1) ≤ 2 ^ kq := Nat.pow_le_pow_right (by decide) hklt
        rw [pow_succ'] at hpow; omega)
      rw [← Finset.mul_prod_erase T _ hp]
      have hUQ : (5 : ℚ) ≤ U := by exact_mod_cast hU
      have hUpQ : (U : ℚ) ≤ (p : ℚ) + 1 := by exact_mod_cast hUp
      have hpQ : (5 : ℚ) ≤ (p : ℚ) + 1 := hUQ.trans hUpQ
      have h2 : (((p : ℚ) + 1) / ((p : ℚ) - 1)) *
          ((((2 * (p + 1) : ℕ) : ℚ) / (((2 * (p + 1) : ℕ) : ℚ) - 2)) ^ 2) ≤
          ((U : ℚ) / ((U : ℚ) - 2)) ^ 2 := by
        push_cast
        have hsq : (((2 * ((p : ℚ) + 1)) / (2 * ((p : ℚ) + 1) - 2)) ^ 2) ≤
            ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
          rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos (by linarith)) (by linarith)]
          nlinarith
        have h3 : (((p : ℚ) + 1) / ((p : ℚ) - 1)) *
            (((2 * ((p : ℚ) + 1)) / (2 * ((p : ℚ) + 1) - 2)) ^ 2) ≤
            (((p : ℚ) + 1) / ((p : ℚ) - 1)) ^ 2 := by
          conv_rhs => rw [sq]
          exact mul_le_mul_of_nonneg_left hsq (div_nonneg (by linarith : (0 : ℚ) ≤ (p : ℚ) + 1) (by linarith : (0 : ℚ) ≤ (p : ℚ) - 1))
        have h4 : ((p : ℚ) + 1) / ((p : ℚ) - 1) ≤ (U : ℚ) / ((U : ℚ) - 2) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith
        have h5 : (((p : ℚ) + 1) / ((p : ℚ) - 1)) ^ 2 ≤ ((U : ℚ) / ((U : ℚ) - 2)) ^ 2 := by
          have hnn : (0 : ℚ) ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := div_nonneg (by linarith) (by linarith)
          nlinarith
        exact h3.trans h5
      exact (mul_le_mul_of_nonneg_left hih (div_nonneg (by linarith) (by linarith))).trans h2
  have hbound := hstep S.card S (H + 1) rfl (by omega) (fun p hp => by
    obtain ⟨hHp, k, _, hk⟩ := hS p hp
    exact ⟨by omega, k, hk⟩)
  have heq : (((H + 1 : ℕ) : ℚ) / (((H + 1 : ℕ) : ℚ) - 2)) ^ 2 =
      (((H : ℚ) + 1) / ((H : ℚ) - 1)) ^ 2 := by
    push_cast; ring_nf
  rwa [heq] at hbound

private lemma bernoulli_sub (x : ℚ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ m : ℕ, 1 - (m : ℚ) * x ≤ (1 - x) ^ m
  | 0 => by simp
  | m + 1 => by
    have ih := bernoulli_sub x hx0 hx1 m
    have hmul := mul_le_mul_of_nonneg_right ih (by linarith : (0 : ℚ) ≤ 1 - x)
    rw [← pow_succ] at hmul
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℚ) m) (sq_nonneg x)]

private lemma pow_ratio_le_bernoulli {H m : ℕ} (hH : 2 * m + 1 < H) :
    (((H : ℚ) + 1) / ((H : ℚ) - 1)) ^ m ≤ ((H : ℚ) - 1) / ((H : ℚ) - 2 * (m : ℚ) - 1) := by
  cases m with
  | zero =>
    have hHQ : (1 : ℚ) < (H : ℚ) := by exact_mod_cast hH
    have hH1 : (H : ℚ) - 1 ≠ 0 := by linarith
    simp [div_self hH1]
  | succ m' =>
    have hHQ : 2 * ((m' + 1 : ℕ) : ℚ) + 1 < (H : ℚ) := by exact_mod_cast hH
    have hm1 : (1 : ℚ) ≤ ((m' + 1 : ℕ) : ℚ) := by exact_mod_cast Nat.succ_pos m'
    have hH1 : (0 : ℚ) < (H : ℚ) - 1 := by linarith
    have hden : (0 : ℚ) < (H : ℚ) - 2 * ((m' + 1 : ℕ) : ℚ) - 1 := by linarith
    set x : ℚ := 2 / ((H : ℚ) - 1)
    have hx0 : 0 ≤ x := by positivity
    have hx1 : x ≤ 1 := by
      dsimp [x]; rw [div_le_one hH1]; linarith
    have h1x : 1 + x = ((H : ℚ) + 1) / ((H : ℚ) - 1) := by
      dsimp [x]; field_simp [hH1.ne']; ring
    have hmx : 1 - ((m' + 1 : ℕ) : ℚ) * x = ((H : ℚ) - 2 * ((m' + 1 : ℕ) : ℚ) - 1) / ((H : ℚ) - 1) := by
      dsimp [x]; field_simp [hH1.ne']; ring
    have hprod1 : (1 + x) ^ (m' + 1) * (1 - x) ^ (m' + 1) ≤ 1 := by
      rw [← mul_pow]
      have hsq : (1 + x) * (1 - x) ≤ 1 := by nlinarith [sq_nonneg x]
      have hnn : 0 ≤ (1 + x) * (1 - x) := by nlinarith
      exact pow_le_one₀ hnn hsq
    have hbern := bernoulli_sub x hx0 hx1 (m' + 1)
    have hprod2 : (1 + x) ^ (m' + 1) * (1 - ((m' + 1 : ℕ) : ℚ) * x) ≤ 1 :=
      (mul_le_mul_of_nonneg_left hbern (pow_nonneg (by linarith) (m' + 1))).trans hprod1
    rw [← h1x, le_div_iff₀ hden]
    have hmul := mul_le_mul_of_nonneg_right hprod2 hH1.le
    rw [mul_assoc, hmx, div_mul_cancel₀ _ hH1.ne', one_mul] at hmul
    exact hmul

private lemma nextMers_eq (H : ℕ) : nextMers H =
    if H ≤ 7 then 7 else if H ≤ 31 then 31 else if H ≤ 127 then 127
    else if H ≤ 8191 then 8191 else if H ≤ 131071 then 131071
    else if H ≤ 524287 then 524287 else if H ≤ 2147483647 then 2147483647 else H := by
  have hb : ∀ (a b : ℕ), Nat.ble a b = decide (a ≤ b) := fun a b => by
    cases h : Nat.ble a b
    · have : ¬ a ≤ b := fun hm => by rw [Nat.ble_eq.mpr hm] at h; exact Bool.noConfusion h
      simp [this]
    · simp [Nat.ble_eq.mp h]
  unfold nextMers
  simp only [hb]
  by_cases h1 : H ≤ 7; · simp [h1]
  simp only [h1, decide_false, ite_false]
  by_cases h2 : H ≤ 31; · simp [h2]
  simp only [h2, decide_false, ite_false]
  by_cases h3 : H ≤ 127; · simp [h3]
  simp only [h3, decide_false, ite_false]
  by_cases h4 : H ≤ 8191; · simp [h4]
  simp only [h4, decide_false, ite_false]
  by_cases h5 : H ≤ 131071; · simp [h5]
  simp only [h5, decide_false, ite_false]
  by_cases h6 : H ≤ 524287; · simp [h6]
  simp only [h6, decide_false, ite_false]
  by_cases h7 : H ≤ 2147483647 <;> simp [h7]

private lemma nextMers_ge7 (H : ℕ) : 7 ≤ nextMers H := by
  rw [nextMers_eq]; split_ifs <;> omega

private lemma nextMers_geH (H : ℕ) : H ≤ nextMers H := by
  rw [nextMers_eq]; split_ifs <;> omega

private lemma nextMers_mono {A B : ℕ} (h : A ≤ B) : nextMers A ≤ nextMers B := by
  rw [nextMers_eq, nextMers_eq]; split_ifs <;> omega

private lemma not_prime_mersenne_exp {k : ℕ} (hk : k ≤ 30)
    (hne : k ≠ 2 ∧ k ≠ 3 ∧ k ≠ 5 ∧ k ≠ 7 ∧ k ≠ 13 ∧ k ≠ 17 ∧ k ≠ 19) (hge : 2 ≤ k) :
    ¬ (2 ^ k - 1).Prime := by
  have hcomp : ∀ e ∈ ([4, 6, 8, 9, 10, 11, 12, 14, 15, 16, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30] : List ℕ),
      ∃ d ∈ ([3, 7, 23, 31, 47, 233] : List ℕ), d ∣ 2 ^ e - 1 ∧ 1 < d ∧ d < 2 ^ e - 1 := by
    decide
  have hmem : k ∈ ([4, 6, 8, 9, 10, 11, 12, 14, 15, 16, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30] : List ℕ) := by
    interval_cases k <;> first | omega | decide
  obtain ⟨d, _, hdvd, hd1, hdlt⟩ := hcomp k hmem
  intro hpr
  rcases hpr.eq_one_or_self_of_dvd d hdvd with rfl | rfl <;> omega

private lemma nextMers_le_of_mersenne {H p k : ℕ} (hH : 5 ≤ H) (hHp : H ≤ p)
    (hp : p.Prime) (hk : p + 1 = 2 ^ k) : nextMers H ≤ p := by
  have hk_ge3 : 3 ≤ k := by
    by_contra hlt; push Not at hlt
    have : 2 ^ k ≤ 4 := Nat.pow_le_pow_right (by decide) (by omega : k ≤ 2)
    omega
  by_cases hk31 : 31 ≤ k
  · have hp_big : 2147483647 ≤ p := by
      have : 2 ^ 31 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk31
      norm_num at this; omega
    rw [nextMers_eq]; split_ifs <;> omega
  · have hpeq : p = 2 ^ k - 1 := by omega
    have hprime_k : k = 3 ∨ k = 5 ∨ k = 7 ∨ k = 13 ∨ k = 17 ∨ k = 19 := by
      by_contra hnot
      push Not at hnot
      exact not_prime_mersenne_exp (by omega) ⟨by omega, hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2.1, hnot.2.2.2.2.1, hnot.2.2.2.2.2⟩ (by omega) (hpeq ▸ hp)
    rcases hprime_k with rfl | rfl | rfl | rfl | rfl | rfl
    · have : p = 7 := by norm_num at hpeq; exact hpeq
      subst this; have : H ≤ 7 := hHp; unfold nextMers; rw [Nat.ble_eq.mpr this]
    · have : p = 31 := by norm_num at hpeq; exact hpeq
      subst this; exact (nextMers_mono hHp).trans (by decide)
    · have : p = 127 := by norm_num at hpeq; exact hpeq
      subst this; exact (nextMers_mono hHp).trans (by decide)
    · have : p = 8191 := by norm_num at hpeq; exact hpeq
      subst this; exact (nextMers_mono hHp).trans (by decide)
    · have : p = 131071 := by norm_num at hpeq; exact hpeq
      subst this; exact (nextMers_mono hHp).trans (by decide)
    · have : p = 524287 := by norm_num at hpeq; exact hpeq
      subst this; exact (nextMers_mono hHp).trans (by decide)

/-- Tight envelope bound using `nextMers H` for the Mersenne tail. -/
private lemma rem_envelope_bound_mers {rem : Finset ℕ} {tops : List ℕ} {v3 H : ℕ}
    (hH : 5 ≤ H)
    (htops_nd : tops.Nodup)
    (hrem : ∀ p ∈ rem, p.Prime ∧ 5 ≤ p ∧ H ≤ p)
    (htops : ∀ t ∈ tops, t.Prime ∧ 5 ≤ t)
    (huniq : ∀ q ∈ tops.toFinset ∪ rem, (∑ p ∈ rem, (p + 1).factorization q) ≤ 1)
    (hclosed : ∀ p ∈ rem, ∀ l : ℕ, l.Prime → 3 < l → l ∣ p + 1 → l ∈ tops.toFinset ∪ rem)
    (hv3 : (∑ p ∈ rem, (p + 1).factorization 3) ≤ v3) :
    (∏ p ∈ rem, (((p : ℚ) + 1) / (p : ℚ))) ≤
      ((((nextMers H : ℚ) - 1) / ((nextMers H : ℚ) - 5))) *
      (((H : ℚ) + 1) / ((H : ℚ) - 1)) ^ (tops.length + v3) := by
  classical
  have hpeel := forest_peel (fun p hp => ⟨(hrem p hp).1, (hrem p hp).2.1⟩)
    (fun q hq => huniq q (Finset.mem_union_right _ hq))
  let roots := rem.filter (fun p => ∀ q ∈ rem, ¬ q ∣ p + 1)
  let R_mers := roots.filter (fun p => ∀ l : ℕ, l.Prime → l ∣ p + 1 → l = 2)
  let R_top := roots.filter (fun p => ∃ t ∈ tops.toFinset, t ∣ p + 1)
  let R_3 := roots.filter (fun p => 3 ∣ p + 1)
  have hcover : roots ⊆ R_mers ∪ (R_top ∪ R_3) := by
    intro p hp
    by_cases hm : ∀ l : ℕ, l.Prime → l ∣ p + 1 → l = 2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hm⟩)
    · apply Finset.mem_union_right
      push Not at hm
      obtain ⟨l, hlpr, hld, hl2⟩ := hm
      by_cases hl3 : l = 3
      · subst hl3
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, hld⟩)
      · have hlgt3 : 3 < l := by have := hlpr.two_le; omega
        have hpR := (Finset.mem_filter.mp hp).1
        have hlU := hclosed p hpR l hlpr hlgt3 hld
        rcases Finset.mem_union.mp hlU with hlt | hlR
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, l, hlt, hld⟩)
        · exfalso; exact (Finset.mem_filter.mp hp).2 l hlR hld
  have hge1 : ∀ p ∈ R_mers ∪ (R_top ∪ R_3), (1 : ℚ) ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    have hp_roots : p ∈ roots := by
      rcases Finset.mem_union.mp hp with h3 | h4
      · exact (Finset.mem_filter.mp h3).1
      · rcases Finset.mem_union.mp h4 with h5 | h6
        · exact (Finset.mem_filter.mp h5).1
        · exact (Finset.mem_filter.mp h6).1
    have hp5 : (5 : ℚ) ≤ p := by exact_mod_cast (hrem p (Finset.mem_filter.mp hp_roots).1).2.1
    rw [one_le_div (by linarith)]; linarith
  have hsub_prod : ∏ p ∈ roots, (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤
      (∏ p ∈ R_mers, (((p : ℚ) + 1) / ((p : ℚ) - 1))) *
      (∏ p ∈ R_top, (((p : ℚ) + 1) / ((p : ℚ) - 1))) *
      (∏ p ∈ R_3, (((p : ℚ) + 1) / ((p : ℚ) - 1))) := by
    have h1 := Finset.prod_le_prod_of_subset_of_one_le hcover
      (fun p hp => zero_le_one.trans (hge1 p (hcover hp)))
      (fun p hp _ => hge1 p hp)
    have hprod_union_le : ∀ A B : Finset ℕ,
        (∀ x ∈ A ∪ B, (1 : ℚ) ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1)) →
        (∏ x ∈ A ∪ B, (((x : ℚ) + 1) / ((x : ℚ) - 1))) ≤
          (∏ x ∈ A, (((x : ℚ) + 1) / ((x : ℚ) - 1))) * (∏ x ∈ B, (((x : ℚ) + 1) / ((x : ℚ) - 1))) := by
      intro A B hAB
      have hui := Finset.prod_union_inter (s₁ := A) (s₂ := B) (f := fun x => (((x : ℚ) + 1) / ((x : ℚ) - 1)))
      have hI : 1 ≤ ∏ x ∈ A ∩ B, (((x : ℚ) + 1) / ((x : ℚ) - 1)) :=
        Finset.one_le_prod fun x hx => hAB x (Finset.mem_union_left _ (Finset.mem_inter.mp hx).1)
      have hU : 0 ≤ ∏ x ∈ A ∪ B, (((x : ℚ) + 1) / ((x : ℚ) - 1)) :=
        Finset.prod_nonneg fun x hx => zero_le_one.trans (hAB x hx)
      nlinarith
    have hb := hprod_union_le R_mers (R_top ∪ R_3) hge1
    have hc := hprod_union_le R_top R_3 (fun x hx => hge1 x (Finset.mem_union_right _ hx))
    have hnn_m : 0 ≤ ∏ p ∈ R_mers, (((p : ℚ) + 1) / ((p : ℚ) - 1)) :=
      Finset.prod_nonneg fun x hx => zero_le_one.trans (hge1 x (Finset.mem_union_left _ hx))
    calc _ ≤ _ := h1
      _ ≤ _ := hb
      _ ≤ (∏ p ∈ R_mers, _) * ((∏ p ∈ R_top, _) * (∏ p ∈ R_3, _)) :=
          mul_le_mul_of_nonneg_left hc hnn_m
      _ = _ := by ring
  have hM7 : 7 ≤ nextMers H := nextMers_ge7 H
  have hmers : ∏ p ∈ R_mers, (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤
      ((nextMers H : ℚ) - 1) / ((nextMers H : ℚ) - 5) := by
    have hm1 : ∏ p ∈ R_mers, (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤
        (((nextMers H : ℚ) + 1) / ((nextMers H : ℚ) - 1)) ^ 2 := by
      apply prod_mersenne_le (by omega)
      intro p hp
      have hpR := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
      have hpr := (hrem p hpR).1
      have hp5 := (hrem p hpR).2.1
      have hHp := (hrem p hpR).2.2
      have hm := (Finset.mem_filter.mp hp).2
      have h2d : 2 ∣ p + 1 := by rcases hpr.eq_two_or_odd with rfl | _ <;> omega
      have hpos : p + 1 ≠ 0 := by omega
      have hsupp : (p + 1).factorization.support = {2} := by
        apply Finset.Subset.antisymm
        · intro q hq
          rw [Nat.support_factorization] at hq
          rw [Finset.mem_singleton]
          exact hm q (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq)
        · rw [Finset.singleton_subset_iff, Nat.support_factorization]
          exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2d, hpos⟩
      have hrec := Nat.prod_factorization_pow_eq_self hpos
      rw [Finsupp.prod, hsupp, Finset.prod_singleton] at hrec
      have hk2 : 2 ≤ (p + 1).factorization 2 := by
        by_contra hlt
        have hle1 : (p + 1).factorization 2 ≤ 1 := by omega
        have := Nat.pow_le_pow_right (by decide : 0 < 2) hle1
        omega
      exact ⟨nextMers_le_of_mersenne hH hHp hpr hrec.symm, (p + 1).factorization 2, hk2, hrec.symm⟩
    have hm2 := pow_ratio_le_bernoulli (H := nextMers H) (m := 2) (by omega)
    have hsimp : ((nextMers H : ℚ) - 2 * ((2 : ℕ) : ℚ) - 1) = (nextMers H : ℚ) - 5 := by ring
    rw [hsimp] at hm2
    exact hm1.trans hm2
  have htop_card : R_top.card ≤ tops.length := by
    have hchoose : ∀ p ∈ R_top, ∃ t ∈ tops.toFinset, t ∣ p + 1 := fun p hp => (Finset.mem_filter.mp hp).2
    choose f hf using hchoose
    have hinj : Set.InjOn (fun p : ℕ => if hp : p ∈ R_top then f p hp else 0) (R_top : Set ℕ) := by
      intro p1 hp1 p2 hp2 heq
      have hp1' : p1 ∈ R_top := hp1
      have hp2' : p2 ∈ R_top := hp2
      simp only [dif_pos hp1', dif_pos hp2'] at heq
      set t := f p1 hp1'
      have ht_mem : t ∈ tops.toFinset := (hf p1 hp1').1
      have ht_pr := (htops t (List.mem_toFinset.mp ht_mem)).1
      have hd1 : t ∣ p1 + 1 := (hf p1 hp1').2
      have hd2 : t ∣ p2 + 1 := heq ▸ (hf p2 hp2').2
      by_contra hne
      have hp1R := (Finset.mem_filter.mp (Finset.mem_filter.mp hp1').1).1
      have hp2R := (Finset.mem_filter.mp (Finset.mem_filter.mp hp2').1).1
      have hv1 : 1 ≤ (p1 + 1).factorization t := ht_pr.factorization_pos_of_dvd (by omega) hd1
      have hv2 : 1 ≤ (p2 + 1).factorization t := ht_pr.factorization_pos_of_dvd (by omega) hd2
      have hsub : ({p1, p2} : Finset ℕ) ⊆ rem := by
        intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl; exact hp1R; exact hp2R
      have hsum := Finset.sum_le_sum_of_subset (f := fun y => (y + 1).factorization t) hsub
      rw [Finset.sum_pair hne] at hsum
      have hu := huniq t (Finset.mem_union_left rem ht_mem)
      omega
    have hmap : (R_top.image (fun p => if hp : p ∈ R_top then f p hp else 0)) ⊆ tops.toFinset := by
      intro x hx
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      simp only [dif_pos hp]
      exact (hf p hp).1
    calc R_top.card = (R_top.image (fun p => if hp : p ∈ R_top then f p hp else 0)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ tops.toFinset.card := Finset.card_le_card hmap
      _ = tops.length := List.toFinset_card_of_nodup htops_nd
  have htop_prod : ∏ p ∈ R_top, (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤
      (((H : ℚ) + 1) / ((H : ℚ) - 1)) ^ tops.length := by
    have h1 : ∏ p ∈ R_top, (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤
        (((H : ℚ) + 1) / ((H : ℚ) - 1)) ^ R_top.card := by
      rw [← Finset.prod_const]
      apply Finset.prod_le_prod (fun p hp => ratio_nonneg (by
        have := (hrem p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2.1; omega))
      intro p hp
      exact ratio_anti (by omega) (hrem p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2.2
    have hge : (1 : ℚ) ≤ ((H : ℚ) + 1) / ((H : ℚ) - 1) := by
      have : (5 : ℚ) ≤ H := by exact_mod_cast hH
      rw [one_le_div (by linarith)]; linarith
    exact h1.trans (pow_le_pow_right₀ hge htop_card)
  have h3_card : R_3.card ≤ v3 := by
    have hsub : R_3 ⊆ rem := fun p hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
    have h1 : R_3.card ≤ ∑ p ∈ R_3, (p + 1).factorization 3 := by
      calc R_3.card = ∑ _p ∈ R_3, (1 : ℕ) := by simp
        _ ≤ ∑ p ∈ R_3, (p + 1).factorization 3 :=
          Finset.sum_le_sum fun p hp =>
            Nat.prime_three.factorization_pos_of_dvd (by omega) (Finset.mem_filter.mp hp).2
    exact (h1.trans (Finset.sum_le_sum_of_subset hsub)).trans hv3
  have h3_prod : ∏ p ∈ R_3, (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤
      (((H : ℚ) + 1) / ((H : ℚ) - 1)) ^ v3 := by
    have h1 : ∏ p ∈ R_3, (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤
        (((H : ℚ) + 1) / ((H : ℚ) - 1)) ^ R_3.card := by
      rw [← Finset.prod_const]
      apply Finset.prod_le_prod (fun p hp => ratio_nonneg (by
        have := (hrem p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2.1; omega))
      intro p hp
      exact ratio_anti (by omega) (hrem p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2.2
    have hge : (1 : ℚ) ≤ ((H : ℚ) + 1) / ((H : ℚ) - 1) := by
      have : (5 : ℚ) ≤ H := by exact_mod_cast hH
      rw [one_le_div (by linarith)]; linarith
    exact h1.trans (pow_le_pow_right₀ hge h3_card)
  have hMnn : (0 : ℚ) ≤ ((nextMers H : ℚ) - 1) / ((nextMers H : ℚ) - 5) := by
    have : (7 : ℚ) ≤ nextMers H := by exact_mod_cast hM7
    exact div_nonneg (by linarith) (by linarith)
  have hnn_t : 0 ≤ ∏ p ∈ R_top, (((p : ℚ) + 1) / ((p : ℚ) - 1)) :=
    Finset.prod_nonneg fun x hx => zero_le_one.trans (hge1 x (Finset.mem_union_right _ (Finset.mem_union_left _ hx)))
  have hnn_3 : 0 ≤ ∏ p ∈ R_3, (((p : ℚ) + 1) / ((p : ℚ) - 1)) :=
    Finset.prod_nonneg fun x hx => zero_le_one.trans (hge1 x (Finset.mem_union_right _ (Finset.mem_union_right _ hx)))
  have hHnn : 0 ≤ ((H : ℚ) + 1) / ((H : ℚ) - 1) := ratio_nonneg (by omega)
  have hcomb : (∏ p ∈ R_mers, (((p : ℚ) + 1) / ((p : ℚ) - 1))) *
      (∏ p ∈ R_top, (((p : ℚ) + 1) / ((p : ℚ) - 1))) *
      (∏ p ∈ R_3, (((p : ℚ) + 1) / ((p : ℚ) - 1))) ≤
      (((nextMers H : ℚ) - 1) / ((nextMers H : ℚ) - 5)) *
      ((((H : ℚ) + 1) / ((H : ℚ) - 1)) ^ tops.length) *
      ((((H : ℚ) + 1) / ((H : ℚ) - 1)) ^ v3) := by
    have h1 := mul_le_mul hmers htop_prod hnn_t hMnn
    exact mul_le_mul h1 h3_prod hnn_3 (mul_nonneg hMnn (pow_nonneg hHnn tops.length))
  calc ∏ p ∈ rem, (((p : ℚ) + 1) / (p : ℚ))
      ≤ ∏ p ∈ roots, (((p : ℚ) + 1) / ((p : ℚ) - 1)) := hpeel
    _ ≤ _ := hsub_prod.trans hcomb
    _ = _ := by rw [mul_assoc, ← pow_add]

private lemma mers_ratio_anti {A B : ℕ} (hA : 7 ≤ A) (hAB : A ≤ B) :
    ((B : ℚ) - 1) / ((B : ℚ) - 5) ≤ ((A : ℚ) - 1) / ((A : ℚ) - 5) := by
  have hAQ : (7 : ℚ) ≤ A := by exact_mod_cast hA
  have hABQ : (A : ℚ) ≤ B := by exact_mod_cast hAB
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/- ### Search Engine Soundness -/

private lemma checkPow2_sound (ct : DivTree) (step : ℕ → ℕ → ℕ → List ℕ → ℕ → Bool)
    (n d v3Next H hMax1 : ℕ) (kept : List ℕ) :
    ∀ (kf val2 : ℕ),
      checkPow2 ct step n d v3Next H hMax1 kept kf val2 = true →
      ∀ (k p : ℕ), k < kf → p + 1 = val2 * 2 ^ k →
        H ≤ p → p + 1 ≤ hMax1 → p.Prime →
        step (n * (p + 1)) (d * p) v3Next (p :: kept) (p + 1) = true
  | 0, _, _, _, _, hk, _, _, _, _ => by omega
  | kf + 1, val2, hchk, k, p, hk, hp1, hHp, hple, hppr => by
    unfold checkPow2 at hchk
    have hval_le : val2 ≤ hMax1 := by
      have : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by decide)
      nlinarith
    rw [blt_false_of_le hval_le] at hchk
    simp only [forceNat_eq, nat_sub_eq, nat_mul_eq] at hchk
    cases k with
    | zero =>
      simp only [pow_zero, mul_one] at hp1
      have hpeq : val2 - 1 = p := by omega
      have hveq : val2 = p + 1 := hp1.symm
      rw [hpeq, hveq, blt_false_of_le hHp, notPrimeFast_false_of_prime ct hppr] at hchk
      cases hs : step (n * (p + 1)) (d * p) v3Next (p :: kept) (p + 1)
      · rw [hs] at hchk; exact Bool.noConfusion hchk
      · rfl
    | succ k' =>
      have hnext : checkPow2 ct step n d v3Next H hMax1 kept kf (val2 * 2) = true := by
        cases hok : (match Nat.blt (val2 - 1) H with
          | true => true
          | false =>
            match notPrimeFast ct (val2 - 1) with
            | true => true
            | false => step (n * val2) (d * (val2 - 1)) v3Next ((val2 - 1) :: kept) val2)
        · rw [hok] at hchk; exact Bool.noConfusion hchk
        · rw [hok] at hchk; exact hchk
      have hp1' : p + 1 = (val2 * 2) * 2 ^ k' := by
        rw [hp1, pow_succ']; ring
      exact checkPow2_sound ct step n d v3Next H hMax1 kept kf (val2 * 2) hnext
        k' p (by omega) hp1' hHp hple hppr

private lemma checkPow3_sound (ct : DivTree) (step : ℕ → ℕ → ℕ → List ℕ → ℕ → Bool)
    (n d v3 H hMax1 kFuel : ℕ) (kept : List ℕ) :
    ∀ (rem j val3 : ℕ),
      checkPow3 ct step n d v3 H hMax1 kFuel kept rem j val3 = true →
      ∀ (jOff k p : ℕ), jOff ≤ rem → 1 ≤ k → k < kFuel → 0 < val3 →
        p + 1 = val3 * 3 ^ jOff * 2 ^ k →
        H ≤ p → p + 1 ≤ hMax1 → p.Prime →
        step (n * (p + 1)) (d * p) (v3 - (j + jOff)) (p :: kept) (p + 1) = true
  | 0, j, val3, hchk, jOff, k, p, hjOff, hk1, hkf, hval3, hp1, hHp, hple, hppr => by
    have hj0 : jOff = 0 := by omega
    subst hj0
    simp only [pow_zero, mul_one, Nat.add_zero] at hp1 ⊢
    unfold checkPow3 at hchk
    have hvle : val3 ≤ hMax1 := by
      have : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by decide)
      nlinarith
    rw [blt_false_of_le hvle] at hchk
    simp only [forceNat_eq, nat_sub_eq, nat_mul_eq] at hchk
    obtain ⟨⟨kj, hkj⟩, hskip⟩ := jumpToH_spec H 12 (val3 * 2) (by omega)
    have hp1' : p + 1 = (val3 * 2) * 2 ^ (k - 1) := by
      have hk_eq : k = (k - 1) + 1 := by omega
      rw [hp1]; conv_lhs => rw [hk_eq, pow_succ]
      ring
    have hge_jump : jumpToH H 12 (val3 * 2) ≤ p + 1 := by
      by_contra hlt; push Not at hlt
      rw [hp1'] at hlt
      have := hskip (k - 1) hlt
      omega
    have hkj_le : kj ≤ k - 1 := by
      by_contra hlt; push Not at hlt
      have : (val3 * 2) * 2 ^ (k - 1) < (val3 * 2) * 2 ^ kj := by
        apply Nat.mul_lt_mul_of_pos_left _ (by omega)
        exact Nat.pow_lt_pow_right (by decide) hlt
      rw [← hkj, ← hp1'] at this; omega
    have hp1'' : p + 1 = jumpToH H 12 (val3 * 2) * 2 ^ (k - 1 - kj) := by
      rw [hkj, hp1', mul_assoc (val3 * 2), ← pow_add, Nat.add_sub_of_le hkj_le]
    exact checkPow2_sound ct step n d (v3 - j) H hMax1 kept kFuel (jumpToH H 12 (val3 * 2)) hchk
      (k - 1 - kj) p (by omega) hp1'' hHp hple hppr
  | rem + 1, j, val3, hchk, jOff, k, p, hjOff, hk1, hkf, hval3, hp1, hHp, hple, hppr => by
    unfold checkPow3 at hchk
    have hvle : val3 ≤ hMax1 := by
      have h1 : 1 ≤ 3 ^ jOff := Nat.one_le_pow _ _ (by decide)
      have h2 : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by decide)
      have h3 : 1 ≤ 3 ^ jOff * 2 ^ k := Nat.mul_pos h1 h2
      nlinarith
    rw [blt_false_of_le hvle] at hchk
    simp only [forceNat_eq, nat_sub_eq, nat_mul_eq, nat_add_eq] at hchk
    cases jOff with
    | zero =>
      simp only [pow_zero, mul_one, Nat.add_zero] at hp1 ⊢
      have h0 : checkPow2 ct step n d (v3 - j) H hMax1 kept kFuel (jumpToH H 12 (val3 * 2)) = true := by
        cases h : checkPow2 ct step n d (v3 - j) H hMax1 kept kFuel (jumpToH H 12 (val3 * 2))
        · rw [h] at hchk; exact Bool.noConfusion hchk
        · rfl
      obtain ⟨⟨kj, hkj⟩, hskip⟩ := jumpToH_spec H 12 (val3 * 2) (by omega)
      have hp1' : p + 1 = (val3 * 2) * 2 ^ (k - 1) := by
        have hk_eq : k = (k - 1) + 1 := by omega
        rw [hp1]; conv_lhs => rw [hk_eq, pow_succ]
        ring
      have hge_jump : jumpToH H 12 (val3 * 2) ≤ p + 1 := by
        by_contra hlt; push Not at hlt
        rw [hp1'] at hlt
        have := hskip (k - 1) hlt
        omega
      have hkj_le : kj ≤ k - 1 := by
        by_contra hlt; push Not at hlt
        have : (val3 * 2) * 2 ^ (k - 1) < (val3 * 2) * 2 ^ kj := by
          apply Nat.mul_lt_mul_of_pos_left _ (by omega)
          exact Nat.pow_lt_pow_right (by decide) hlt
        rw [← hkj, ← hp1'] at this; omega
      have hp1'' : p + 1 = jumpToH H 12 (val3 * 2) * 2 ^ (k - 1 - kj) := by
        rw [hkj, hp1', mul_assoc (val3 * 2), ← pow_add, Nat.add_sub_of_le hkj_le]
      exact checkPow2_sound ct step n d (v3 - j) H hMax1 kept kFuel (jumpToH H 12 (val3 * 2)) h0
        (k - 1 - kj) p (by omega) hp1'' hHp hple hppr
    | succ jOff' =>
      have hnext : checkPow3 ct step n d v3 H hMax1 kFuel kept rem (j + 1) (val3 * 3) = true := by
        cases h : checkPow2 ct step n d (v3 - j) H hMax1 kept kFuel (jumpToH H 12 (val3 * 2))
        · rw [h] at hchk; exact Bool.noConfusion hchk
        · rw [h] at hchk; exact hchk
      have hp1' : p + 1 = (val3 * 3) * 3 ^ jOff' * 2 ^ k := by
        rw [hp1, pow_succ']; ring
      have heq : j + (jOff' + 1) = (j + 1) + jOff' := by omega
      rw [heq]
      exact checkPow3_sound ct step n d v3 H hMax1 kFuel kept rem (j + 1) (val3 * 3) hnext
        jOff' k p (by omega) hk1 hkf (by omega) hp1' hHp hple hppr

private lemma checkSubs_sound (ct : DivTree) (step : ℕ → ℕ → ℕ → List ℕ → ℕ → Bool)
    (n d v3 H hMax1 kFuel : ℕ) :
    ∀ (qs : List ℕ) (prodVal : ℕ) (kept : List ℕ),
      checkSubs ct step n d v3 H hMax1 kFuel qs prodVal kept = true →
      qs.Nodup → kept.Nodup → Disjoint qs.toFinset kept.toFinset →
      (∀ x ∈ qs, 0 < x) → 0 < prodVal →
      ∀ (U : Finset ℕ) (j k p : ℕ),
        U ⊆ qs.toFinset → j ≤ v3 → 1 ≤ k → k < kFuel →
        p + 1 = prodVal * (∏ x ∈ U, x) * 3 ^ j * 2 ^ k →
        H ≤ p → p + 1 ≤ hMax1 → p.Prime →
        ∃ kept' : List ℕ,
          kept'.Nodup ∧ kept'.toFinset = (qs.toFinset \ U) ∪ kept.toFinset ∧
          step (n * (p + 1)) (d * p) (v3 - j) (p :: kept') (p + 1) = true
  | [], prodVal, kept, hchk, _, hkept_nd, _, _, hprod, U, j, k, p, hUsub, hj, hk1, hkf, hp1, hHp, hple, hppr => by
    have hU0 : U = ∅ := Finset.subset_empty.mp (by simpa using hUsub)
    subst hU0
    simp only [Finset.prod_empty, mul_one] at hp1
    unfold checkSubs at hchk
    have hvle : prodVal ≤ hMax1 := by
      have h1 : 1 ≤ 3 ^ j := Nat.one_le_pow _ _ (by decide)
      have h2 : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by decide)
      have h3 : 1 ≤ 3 ^ j * 2 ^ k := Nat.mul_pos h1 h2
      nlinarith
    rw [blt_false_of_le hvle] at hchk
    refine ⟨kept, hkept_nd, by simp, ?_⟩
    simpa using checkPow3_sound ct step n d v3 H hMax1 kFuel kept v3 0 prodVal hchk
      j k p hj hk1 hkf hprod hp1 hHp hple hppr
  | q :: qs, prodVal, kept, hchk, hqs_nd, hkept_nd, hdisj, hpos, hprod, U, j, k, p, hUsub, hj, hk1, hkf, hp1, hHp, hple, hppr => by
    unfold checkSubs at hchk
    have hUpos : 1 ≤ ∏ x ∈ U, x := Finset.one_le_prod' fun x hx =>
      hpos x (List.mem_toFinset.mp (hUsub hx))
    have hvle : prodVal ≤ hMax1 := by
      have h1 : 1 ≤ 3 ^ j := Nat.one_le_pow _ _ (by decide)
      have h2 : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by decide)
      have h3 : 1 ≤ (∏ x ∈ U, x) * 3 ^ j * 2 ^ k := Nat.mul_pos (Nat.mul_pos hUpos h1) h2
      nlinarith
    rw [blt_false_of_le hvle] at hchk
    simp only [forceNat_eq, nat_mul_eq] at hchk
    have hbranch1 : checkSubs ct step n d v3 H hMax1 kFuel qs prodVal (q :: kept) = true := by
      cases h1 : checkSubs ct step n d v3 H hMax1 kFuel qs prodVal (q :: kept)
      · rw [h1] at hchk; exact Bool.noConfusion hchk
      · rfl
    have hbranch2 : checkSubs ct step n d v3 H hMax1 kFuel qs (prodVal * q) kept = true := by
      rw [hbranch1] at hchk; exact hchk
    obtain ⟨hq_not_qs, hqs_nd'⟩ := List.nodup_cons.mp hqs_nd
    have hq_not_kept : q ∉ kept := fun hm =>
      Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr (List.mem_cons_self ..)) (List.mem_toFinset.mpr hm)
    have hpos' : ∀ x ∈ qs, 0 < x := fun x hx => hpos x (List.mem_cons_of_mem _ hx)
    have hqpos : 0 < q := hpos q (List.mem_cons_self ..)
    by_cases hqU : q ∈ U
    · have hUsub' : U.erase q ⊆ qs.toFinset := by
        intro x hx
        have hxm := hUsub (Finset.mem_of_mem_erase hx)
        rw [List.toFinset_cons] at hxm
        exact (Finset.mem_insert.mp hxm).resolve_left (Finset.ne_of_mem_erase hx)
      have hp1' : p + 1 = (prodVal * q) * (∏ x ∈ U.erase q, x) * 3 ^ j * 2 ^ k := by
        rw [hp1, ← Finset.mul_prod_erase U _ hqU]; ring
      have hdisj' : Disjoint qs.toFinset kept.toFinset :=
        Disjoint.mono_left (by rw [List.toFinset_cons]; exact Finset.subset_insert _ _) hdisj
      obtain ⟨kept', hnd', hfin', hstep'⟩ :=
        checkSubs_sound ct step n d v3 H hMax1 kFuel qs (prodVal * q) kept hbranch2
          hqs_nd' hkept_nd hdisj' hpos' (Nat.mul_pos hprod hqpos) (U.erase q) j k p
          hUsub' hj hk1 hkf hp1' hHp hple hppr
      refine ⟨kept', hnd', ?_, hstep'⟩
      rw [hfin']
      ext x
      simp only [Finset.mem_union, Finset.mem_sdiff, List.toFinset_cons, Finset.mem_insert, Finset.mem_erase]
      by_cases hxq : x = q
      · subst hxq; simp [hqU, hq_not_kept, hq_not_qs]
      · simp [hxq]
    · have hUsub' : U ⊆ qs.toFinset := by
        intro x hx
        have hxm := hUsub hx
        rw [List.toFinset_cons] at hxm
        exact (Finset.mem_insert.mp hxm).resolve_left (fun h => hqU (h ▸ hx))
      have hkept_nd' : (q :: kept).Nodup := List.nodup_cons.mpr ⟨hq_not_kept, hkept_nd⟩
      have hdisj' : Disjoint qs.toFinset (q :: kept).toFinset := by
        rw [List.toFinset_cons, Finset.disjoint_insert_right]
        exact ⟨by simpa [List.mem_toFinset] using hq_not_qs,
          Disjoint.mono_left (by rw [List.toFinset_cons]; exact Finset.subset_insert _ _) hdisj⟩
      obtain ⟨kept', hnd', hfin', hstep'⟩ :=
        checkSubs_sound ct step n d v3 H hMax1 kFuel qs prodVal (q :: kept) hbranch1
          hqs_nd' hkept_nd' hdisj' hpos' hprod U j k p
          hUsub' hj hk1 hkf hp1 hHp hple hppr
      refine ⟨kept', hnd', ?_, hstep'⟩
      rw [hfin']
      ext x
      simp only [Finset.mem_union, Finset.mem_sdiff, List.toFinset_cons, Finset.mem_insert]
      by_cases hxq : x = q
      · subst hxq; simp [hqU]
      · simp [hxq]

set_option maxHeartbeats 1200000 in
private def StateValid (tgtNum tgtDen loNum loDen n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Prop :=
  ∀ (rem : Finset ℕ),
    0 < n → 0 < d → 5 ≤ H →
    tops.Nodup → Disjoint tops.toFinset rem →
    (∀ t ∈ tops, t.Prime ∧ 5 ≤ t) →
    (∀ p ∈ rem, p.Prime ∧ 5 ≤ p ∧ H ≤ p) →
    (∀ q ∈ tops.toFinset ∪ rem, (∑ p ∈ rem, (p + 1).factorization q) ≤ 1) →
    (∀ p ∈ rem, ∀ l : ℕ, l.Prime → 3 < l → l ∣ p + 1 → l ∈ tops.toFinset ∪ rem) →
    (∑ p ∈ rem, (p + 1).factorization 3) ≤ v3 →
    ((loNum : ℚ) / (loDen : ℚ)) ≤
      ((n : ℚ) / (d : ℚ)) * (∏ p ∈ rem, (((p : ℚ) + 1) / (p : ℚ))) →
    ((n : ℚ) / (d : ℚ)) * (∏ p ∈ rem, (((p : ℚ) + 1) / (p : ℚ))) <
      (tgtNum : ℚ) / (tgtDen : ℚ) →
    False

set_option maxHeartbeats 1200000 in
private lemma checkGrahamMersCut_sound (ct : DivTree)
    (skip : ℕ → ℕ → ℕ → List ℕ → ℕ → Bool)
    (tgtNum tgtDen loNum loDen limVal kFuel : ℕ)
    (htgtN : 0 < tgtNum) (htgtD : 0 < tgtDen) (hloN : 0 < loNum) (hloD : 0 < loDen)
    (hlim_pow : limVal ≤ 2 ^ (kFuel - 1)) (hkf1 : 1 ≤ kFuel)
    (hskip : ∀ n d v3 tops H, skip n d v3 tops H = true → StateValid tgtNum tgtDen loNum loDen n d v3 tops H) :
    ∀ (fuel num den v3 : ℕ) (tops : List ℕ) (H : ℕ),
      checkGrahamMersCut ct skip tgtNum tgtDen loNum loDen limVal kFuel fuel num den v3 tops H = true →
      ∀ (rem : Finset ℕ),
        0 < num → 0 < den → 5 ≤ H →
        tops.Nodup → Disjoint tops.toFinset rem →
        (∀ t ∈ tops, t.Prime ∧ 5 ≤ t) →
        (∀ p ∈ rem, p.Prime ∧ 5 ≤ p ∧ H ≤ p) →
        (∀ q ∈ tops.toFinset ∪ rem, (∑ p ∈ rem, (p + 1).factorization q) ≤ 1) →
        (∀ p ∈ rem, ∀ l : ℕ, l.Prime → 3 < l → l ∣ p + 1 → l ∈ tops.toFinset ∪ rem) →
        (∑ p ∈ rem, (p + 1).factorization 3) ≤ v3 →
        ((loNum : ℚ) / (loDen : ℚ)) ≤
          ((num : ℚ) / (den : ℚ)) * (∏ p ∈ rem, (((p : ℚ) + 1) / (p : ℚ))) →
        ((num : ℚ) / (den : ℚ)) * (∏ p ∈ rem, (((p : ℚ) + 1) / (p : ℚ))) <
          (tgtNum : ℚ) / (tgtDen : ℚ) →
        False
  | 0, _, _, _, _, _, hchk, _, _, _, _, _, _, _, _, _, _, _, _, _ => by
      simp [checkGrahamMersCut] at hchk
  | fuel + 1, n, d, v3, tops, H, hchk, rem, hn_pos, hd_pos, hH5, htops_nd, hdisj, htops,
      hrem, huniq, hclosed, hv3, hlow, hhigh => by
    classical
    unfold checkGrahamMersCut at hchk
    cases hsk : skip n d v3 tops H
    swap
    · exact hskip n d v3 tops H hsk rem hn_pos hd_pos hH5 htops_nd hdisj htops hrem huniq hclosed hv3 hlow hhigh
    rw [hsk] at hchk
    simp only [forceNat_eq, nat_add_eq, nat_sub_eq, nat_mul_eq, nat_div_eq] at hchk
    have hprod_ge1 : (1 : ℚ) ≤ ∏ p ∈ rem, (((p : ℚ) + 1) / (p : ℚ)) := by
      apply Finset.one_le_prod
      intro p hp
      have hp5 : (5 : ℚ) ≤ p := by exact_mod_cast (hrem p hp).2.1
      rw [one_le_div (by linarith)]; linarith
    have hnd_lt_tgt : (n : ℚ) / (d : ℚ) < (tgtNum : ℚ) / (tgtDen : ℚ) := by
      have : (n : ℚ) / (d : ℚ) ≤ ((n : ℚ) / (d : ℚ)) * ∏ p ∈ rem, (((p : ℚ) + 1) / (p : ℚ)) := by
        have hpos : (0 : ℚ) ≤ (n : ℚ) / (d : ℚ) := by positivity
        nlinarith
      linarith
    have htgt_gt : tgtDen * n < tgtNum * d := by
      have hdQ : (0 : ℚ) < d := Nat.cast_pos.mpr hd_pos
      have htDQ : (0 : ℚ) < tgtDen := Nat.cast_pos.mpr htgtD
      have hq : (n : ℚ) * (tgtDen : ℚ) < (tgtNum : ℚ) * (d : ℚ) := by
        rwa [div_lt_div_iff₀ hdQ htDQ] at hnd_lt_tgt
      exact_mod_cast (show (tgtDen : ℚ) * (n : ℚ) < (tgtNum : ℚ) * (d : ℚ) by linarith)
    have hble1 : Nat.ble (tgtNum * d) (tgtDen * n) = false := ble_false_of_lt htgt_gt
    rw [hble1] at hchk
    have hlo_gt : loDen * n < loNum * d := by
      by_contra hle; push Not at hle
      have hble2 : Nat.ble (loNum * d) (loDen * n) = true := Nat.ble_eq.mpr hle
      rw [hble2] at hchk
      exact Bool.noConfusion hchk
    have hble2 : Nat.ble (loNum * d) (loDen * n) = false := ble_false_of_lt hlo_gt
    rw [hble2] at hchk
    have hrem_ne : rem.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.prod_empty, mul_one] at hlow
      have hloDQ : (0 : ℚ) < loDen := Nat.cast_pos.mpr hloD
      have hdQ : (0 : ℚ) < d := Nat.cast_pos.mpr hd_pos
      have hq : (loNum : ℚ) * (d : ℚ) ≤ (n : ℚ) * (loDen : ℚ) := by
        rwa [div_le_div_iff₀ hloDQ hdQ] at hlow
      have hnat : loNum * d ≤ loDen * n := by
        exact_mod_cast (show (loNum : ℚ) * (d : ℚ) ≤ (loDen : ℚ) * (n : ℚ) by linarith)
      omega
    set gapTgt := tgtNum * d - tgtDen * n
    set hTgt := (n * tgtDen) / gapTgt + 1
    set Heff := match Nat.blt H hTgt with | true => hTgt | false => H
    set m := tops.length + v3
    set M := nextMers Heff
    set nM := n * (M - 1)
    set dM := d * (M - 5)
    have hM7 : 7 ≤ M := nextMers_ge7 Heff
    have hHeff_geH : H ≤ Heff := by
      dsimp [Heff]; cases h : Nat.blt H hTgt
      · exact le_rfl
      · exact le_of_lt (Nat.blt_eq.mp h)
    have hHeff_ge5 : 5 ≤ Heff := hH5.trans hHeff_geH
    have hrem_Heff : ∀ p ∈ rem, p.Prime ∧ 5 ≤ p ∧ Heff ≤ p := by
      intro p hp
      refine ⟨(hrem p hp).1, (hrem p hp).2.1, ?_⟩
      dsimp [Heff]; cases h : Nat.blt H hTgt
      · exact (hrem p hp).2.2
      · have hpe := Finset.mul_prod_erase rem (fun x => (((x : ℚ) + 1) / (x : ℚ))) hp
        have her_ge1 : (1 : ℚ) ≤ ∏ x ∈ rem.erase p, (((x : ℚ) + 1) / (x : ℚ)) := by
          apply Finset.one_le_prod
          intro x hx
          have hx5 : (5 : ℚ) ≤ x := by exact_mod_cast (hrem x (Finset.mem_of_mem_erase hx)).2.1
          rw [one_le_div (by linarith)]; linarith
        have hfac_lt : ((n : ℚ) / (d : ℚ)) * (((p : ℚ) + 1) / (p : ℚ)) < (tgtNum : ℚ) / (tgtDen : ℚ) := by
          have h1 : ((n : ℚ) / (d : ℚ)) * (((p : ℚ) + 1) / (p : ℚ)) ≤
              ((n : ℚ) / (d : ℚ)) * ∏ x ∈ rem, (((x : ℚ) + 1) / (x : ℚ)) := by
            rw [← hpe]
            have hpos : (0 : ℚ) ≤ ((n : ℚ) / (d : ℚ)) * (((p : ℚ) + 1) / (p : ℚ)) := by positivity
            nlinarith
          exact h1.trans_lt hhigh
        have hp_pos : (0 : ℚ) < p := Nat.cast_pos.mpr (by have := (hrem p hp).2.1; omega)
        have hdQ : (0 : ℚ) < d := Nat.cast_pos.mpr hd_pos
        have htDQ : (0 : ℚ) < tgtDen := Nat.cast_pos.mpr htgtD
        have hcross : (n : ℚ) * ((p : ℚ) + 1) * (tgtDen : ℚ) < (tgtNum : ℚ) * ((d : ℚ) * (p : ℚ)) := by
          rw [div_mul_div_comm, div_lt_div_iff₀ (mul_pos hdQ hp_pos) htDQ] at hfac_lt
          linarith
        have hnat : n * (p + 1) * tgtDen < tgtNum * d * p := by
          have : ((n * (p + 1) * tgtDen : ℕ) : ℚ) < ((tgtNum * d * p : ℕ) : ℚ) := by
            push_cast; linarith
          exact_mod_cast this
        have hmul_lt : n * tgtDen < gapTgt * p := by
          have hgap_eq : gapTgt + tgtDen * n = tgtNum * d := Nat.sub_add_cancel (le_of_lt htgt_gt)
          have : n * (p + 1) * tgtDen = n * tgtDen + tgtDen * n * p := by ring
          have : tgtNum * d * p = gapTgt * p + tgtDen * n * p := by rw [← hgap_eq]; ring
          omega
        have hdiv_lt : (n * tgtDen) / gapTgt < p := Nat.div_lt_of_lt_mul (by linarith)
        change hTgt ≤ p
        dsimp [hTgt]; omega
    -- Tight Mersenne contradiction helper: for any B ≥ Heff, if nM/dM * ((B-1)/(B-2m-1)) < loNum/loDen
    have hcontra_mers : ∀ B : ℕ, Heff ≤ B → 2 * m + 1 < B →
        (∀ p ∈ rem, B ≤ p) →
        nM * (B - 1) * loDen < loNum * dM * (B - 2 * m - 1) → False := by
      intro B hBeff hBm hBrem hBineq
      have hB5 : 5 ≤ B := hHeff_ge5.trans hBeff
      have henv := rem_envelope_bound_mers hB5 htops_nd
        (fun p hp => ⟨(hrem p hp).1, (hrem p hp).2.1, hBrem p hp⟩)
        htops huniq hclosed hv3
      have hMle : M ≤ nextMers B := nextMers_mono hBeff
      have hManti := mers_ratio_anti hM7 hMle
      have hbern := pow_ratio_le_bernoulli hBm
      have hnd_pos : (0 : ℚ) < (n : ℚ) / (d : ℚ) := by positivity
      have hM_eq : ((nM : ℚ) / (dM : ℚ)) = ((n : ℚ) / (d : ℚ)) * (((M : ℚ) - 1) / ((M : ℚ) - 5)) := by
        dsimp [nM, dM]
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_sub (by omega : 5 ≤ M)]
        push_cast; rw [div_mul_div_comm]
      have hstep1 : ((loNum : ℚ) / (loDen : ℚ)) ≤
          ((nM : ℚ) / (dM : ℚ)) * (((B : ℚ) - 1) / ((B : ℚ) - 2 * (m : ℚ) - 1)) := by
        have hMnn : (0 : ℚ) ≤ ((M : ℚ) - 1) / ((M : ℚ) - 5) := by
          have : (7 : ℚ) ≤ M := by exact_mod_cast hM7
          exact div_nonneg (by linarith) (by linarith)
        have hpow_nn : (0 : ℚ) ≤ (((B : ℚ) + 1) / ((B : ℚ) - 1)) ^ m :=
          pow_nonneg (ratio_nonneg (by omega)) m
        rw [hM_eq, mul_assoc]
        calc _ ≤ ((n : ℚ) / (d : ℚ)) * ∏ p ∈ rem, (((p : ℚ) + 1) / (p : ℚ)) := hlow
          _ ≤ ((n : ℚ) / (d : ℚ)) *
              ((((nextMers B : ℚ) - 1) / ((nextMers B : ℚ) - 5)) * (((B : ℚ) + 1) / ((B : ℚ) - 1)) ^ m) :=
              mul_le_mul_of_nonneg_left henv hnd_pos.le
          _ ≤ ((n : ℚ) / (d : ℚ)) *
              ((((M : ℚ) - 1) / ((M : ℚ) - 5)) * (((B : ℚ) - 1) / ((B : ℚ) - 2 * (m : ℚ) - 1))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hManti hbern hpow_nn hMnn) hnd_pos.le
      have hB1Q : ((B - 1 : ℕ) : ℚ) = (B : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      have hB2Q : ((B - 2 * m - 1 : ℕ) : ℚ) = (B : ℚ) - 2 * (m : ℚ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      have hden_pos : (0 : ℚ) < (B : ℚ) - 2 * (m : ℚ) - 1 := by
        have : 2 * (m : ℚ) + 1 < B := by exact_mod_cast hBm
        linarith
      have hloDQ : (0 : ℚ) < loDen := Nat.cast_pos.mpr hloD
      have hdMQ : (0 : ℚ) < dM := Nat.cast_pos.mpr (Nat.mul_pos hd_pos (by omega))
      have hcross_le : (loNum : ℚ) * ((dM : ℚ) * ((B : ℚ) - 2 * (m : ℚ) - 1)) ≤
          ((nM : ℚ) * ((B : ℚ) - 1)) * (loDen : ℚ) := by
        rw [div_mul_div_comm, div_le_div_iff₀ hloDQ (mul_pos hdMQ hden_pos)] at hstep1
        exact hstep1
      have hstrictQ : ((nM * (B - 1) * loDen : ℕ) : ℚ) < ((loNum * dM * (B - 2 * m - 1) : ℕ) : ℚ) := by
        exact_mod_cast hBineq
      push_cast at hstrictQ
      rw [hB1Q, hB2Q] at hstrictQ
      linarith
    -- Fallback coarse contradiction helper (using m + 2)
    have hcontra_coarse : ∀ B : ℕ, 7 ≤ B → 2 * (m + 2) + 1 < B →
        (∀ p ∈ rem, B ≤ p) →
        n * (B - 1) * loDen < loNum * d * (B - 2 * (m + 2) - 1) → False := by
      intro B hB7 hBm hBrem hBineq
      have hB5 : 5 ≤ B := by omega
      have henv := rem_envelope_bound_mers hB5 htops_nd
        (fun p hp => ⟨(hrem p hp).1, (hrem p hp).2.1, hBrem p hp⟩)
        htops huniq hclosed hv3
      have hMleB : B ≤ nextMers B := nextMers_geH B
      have hMantiB := mers_ratio_anti hB7 hMleB
      have hbern := pow_ratio_le_bernoulli (H := B) (m := m) (by omega)
      have hnd_pos : (0 : ℚ) < (n : ℚ) / (d : ℚ) := by positivity
      have hBnn : (0 : ℚ) ≤ ((B : ℚ) - 1) / ((B : ℚ) - 5) := by
        have : (7 : ℚ) ≤ B := by exact_mod_cast hB7
        exact div_nonneg (by linarith) (by linarith)
      have hpow_nn : (0 : ℚ) ≤ (((B : ℚ) + 1) / ((B : ℚ) - 1)) ^ m :=
        pow_nonneg (ratio_nonneg (by omega)) m
      -- Key algebra: ((B-1)/(B-5)) * ((B-1)/(B-2m-1)) ≤ (B-1)/(B-2m-5) when 2m+5 < B!
      have hprod_le : (((B : ℚ) - 1) / ((B : ℚ) - 5)) * (((B : ℚ) - 1) / ((B : ℚ) - 2 * (m : ℚ) - 1)) ≤
          ((B : ℚ) - 1) / ((B : ℚ) - 2 * ((m + 2 : ℕ) : ℚ) - 1) := by
        have hBQ : 2 * ((m + 2 : ℕ) : ℚ) + 1 < B := by exact_mod_cast hBm
        push_cast at hBQ ⊢
        rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
        have hm0 : (0 : ℚ) ≤ m := Nat.cast_nonneg m
        nlinarith
      have hstep1 : ((loNum : ℚ) / (loDen : ℚ)) ≤
          ((n : ℚ) / (d : ℚ)) * (((B : ℚ) - 1) / ((B : ℚ) - 2 * ((m + 2 : ℕ) : ℚ) - 1)) := by
        calc _ ≤ ((n : ℚ) / (d : ℚ)) * ∏ p ∈ rem, (((p : ℚ) + 1) / (p : ℚ)) := hlow
          _ ≤ ((n : ℚ) / (d : ℚ)) *
              ((((nextMers B : ℚ) - 1) / ((nextMers B : ℚ) - 5)) * (((B : ℚ) + 1) / ((B : ℚ) - 1)) ^ m) :=
              mul_le_mul_of_nonneg_left henv hnd_pos.le
          _ ≤ ((n : ℚ) / (d : ℚ)) *
              ((((B : ℚ) - 1) / ((B : ℚ) - 5)) * (((B : ℚ) - 1) / ((B : ℚ) - 2 * (m : ℚ) - 1))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hMantiB hbern hpow_nn hBnn) hnd_pos.le
          _ ≤ ((n : ℚ) / (d : ℚ)) * (((B : ℚ) - 1) / ((B : ℚ) - 2 * ((m + 2 : ℕ) : ℚ) - 1)) :=
              mul_le_mul_of_nonneg_left hprod_le hnd_pos.le
      have hB1Q : ((B - 1 : ℕ) : ℚ) = (B : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      have hB2Q : ((B - 2 * (m + 2) - 1 : ℕ) : ℚ) = (B : ℚ) - 2 * ((m + 2 : ℕ) : ℚ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      have hden_pos : (0 : ℚ) < (B : ℚ) - 2 * ((m + 2 : ℕ) : ℚ) - 1 := by
        have : 2 * ((m + 2 : ℕ) : ℚ) + 1 < B := by exact_mod_cast hBm
        linarith
      have hloDQ : (0 : ℚ) < loDen := Nat.cast_pos.mpr hloD
      have hdQ : (0 : ℚ) < d := Nat.cast_pos.mpr hd_pos
      have hcross_le : (loNum : ℚ) * ((d : ℚ) * ((B : ℚ) - 2 * ((m + 2 : ℕ) : ℚ) - 1)) ≤
          ((n : ℚ) * ((B : ℚ) - 1)) * (loDen : ℚ) := by
        rw [div_mul_div_comm, div_le_div_iff₀ hloDQ (mul_pos hdQ hden_pos)] at hstep1
        exact hstep1
      have hstrictQ : ((n * (B - 1) * loDen : ℕ) : ℚ) < ((loNum * d * (B - 2 * (m + 2) - 1) : ℕ) : ℚ) := by
        exact_mod_cast hBineq
      push_cast at hstrictQ hcross_le
      rw [hB1Q, hB2Q] at hstrictQ
      push_cast at hstrictQ
      linarith
    -- Check the early pruned branch
    cases hpr : (match Nat.beq m 0 with
      | true => Nat.blt (nM * loDen) (loNum * dM)
      | false =>
        match Nat.blt (2 * m + 1) Heff with
        | false => false
        | true => Nat.blt (nM * (Heff - 1) * loDen) (loNum * dM * (Heff - 2 * m - 1)))
    · rw [hpr] at hchk
      set useTight := match Nat.blt 0 m with | false => false | true => Nat.blt (nM * loDen) (loNum * dM)
      set hMax1 := match useTight with
        | true => (match Nat.ble ((2 * m * loNum * dM) / (loNum * dM - nM * loDen) + 2) (2 * m + 2) with
            | true => 2 * m + 2 | false => (2 * m * loNum * dM) / (loNum * dM - nM * loDen) + 2) + 1
        | false => (match Nat.ble ((2 * (m + 2) * loNum * d) / (loNum * d - n * loDen) + 2) (2 * (m + 2) + 2) with
            | true => 2 * (m + 2) + 2 | false => (2 * (m + 2) * loNum * d) / (loNum * d - n * loDen) + 2) + 1
      have hlim_gt : hMax1 < limVal := by
        by_contra hle; push Not at hle
        have hb : Nat.ble limVal hMax1 = true := Nat.ble_eq.mpr hle
        rw [hb] at hchk
        exact Bool.noConfusion hchk
      have hble3 : Nat.ble limVal hMax1 = false := ble_false_of_lt hlim_gt
      rw [hble3] at hchk
      let p0 := rem.min' hrem_ne
      have hp0_mem : p0 ∈ rem := rem.min'_mem hrem_ne
      have hp0_pr := (hrem p0 hp0_mem).1
      have hp0_5 := (hrem p0 hp0_mem).2.1
      have hp0_Heff := (hrem_Heff p0 hp0_mem).2.2
      have hp0_le_hMax : p0 + 1 ≤ hMax1 := by
        by_contra hgt; push Not at hgt
        have hall_ge : ∀ p ∈ rem, hMax1 ≤ p := fun p hp => by
          have := rem.min'_le p hp; omega
        -- Split on useTight!
        cases hut : useTight
        · -- Coarse branch (m2 = m + 2)
          have hMax1_eq : hMax1 = (match Nat.ble ((2 * (m + 2) * loNum * d) / (loNum * d - n * loDen) + 2) (2 * (m + 2) + 2) with
              | true => 2 * (m + 2) + 2 | false => (2 * (m + 2) * loNum * d) / (loNum * d - n * loDen) + 2) + 1 := by
            dsimp [hMax1]; rw [hut]
          set m2 := m + 2
          set diff := loNum * d - n * loDen
          set hRaw := (2 * m2 * loNum * d) / diff + 2
          set hMin := 2 * m2 + 2
          set hMax := match Nat.ble hRaw hMin with | true => hMin | false => hRaw
          have hMax_ge_min : hMin ≤ hMax := by
            dsimp [hMax]; cases h : Nat.ble hRaw hMin
            · change hMin ≤ hRaw
              have : ¬ hRaw ≤ hMin := fun hm => by rw [Nat.ble_eq.mpr hm] at h; exact Bool.noConfusion h
              omega
            · exact le_rfl
          have hMax_ge_raw : hRaw ≤ hMax := by
            dsimp [hMax]; cases h : Nat.ble hRaw hMin
            · exact le_rfl
            · exact Nat.ble_eq.mp h
          have hnlo_lt : n * loDen < loNum * d := by linarith
          have hdiff_pos : 0 < diff := by dsimp [diff]; omega
          have hdiff_mul : 2 * m2 * loNum * d < diff * hMax := by
            have hstep : (2 * m2 * loNum * d) / diff + 1 ≤ hMax := by dsimp [hRaw] at hMax_ge_raw; omega
            have hle : ((2 * m2 * loNum * d) / diff + 1) * diff ≤ hMax * diff := Nat.mul_le_mul_right diff hstep
            have hlt2 : 2 * m2 * loNum * d < ((2 * m2 * loNum * d) / diff + 1) * diff := by
              have : ((2 * m2 * loNum * d) / diff + 1) * diff = diff * ((2 * m2 * loNum * d) / diff) + diff := by ring
              rw [this]; have := Nat.div_add_mod (2 * m2 * loNum * d) diff; have := Nat.mod_lt (2 * m2 * loNum * d) hdiff_pos; omega
            nlinarith
          have hineq : n * (hMax1 - 1) * loDen < loNum * d * (hMax1 - 2 * m2 - 1) := by
            have hs1 : hMax1 - 1 = hMax := by rw [hMax1_eq]; exact Nat.add_sub_cancel hMax 1
            have hs2 : hMax1 - 2 * m2 - 1 = hMax - 2 * m2 := by rw [hMax1_eq]; omega
            rw [hs1, hs2]
            have hdiff_eq : diff + n * loDen = loNum * d := by dsimp [diff]; omega
            have h2m_le : 2 * m2 ≤ hMax := by dsimp [hMin] at hMax_ge_min; omega
            have hmul_sub : loNum * d * (hMax - 2 * m2) + loNum * d * (2 * m2) = loNum * d * hMax := by
              rw [← Nat.mul_add, Nat.sub_add_cancel h2m_le]
            have hmul_diff : diff * hMax + n * loDen * hMax = loNum * d * hMax := by
              rw [← Nat.add_mul, hdiff_eq]
            have : n * hMax * loDen = n * loDen * hMax := by ring
            have : loNum * d * (2 * m2) = 2 * m2 * loNum * d := by ring
            omega
          exact hcontra_coarse hMax1 (by rw [hMax1_eq]; dsimp [hMin] at hMax_ge_min; omega)
            (by rw [hMax1_eq]; dsimp [hMin] at hMax_ge_min; omega) hall_ge hineq
        · -- Tight branch (using M, nM, dM, m)
          have hMax1_eq : hMax1 = (match Nat.ble ((2 * m * loNum * dM) / (loNum * dM - nM * loDen) + 2) (2 * m + 2) with
              | true => 2 * m + 2 | false => (2 * m * loNum * dM) / (loNum * dM - nM * loDen) + 2) + 1 := by
            dsimp [hMax1]; rw [hut]
          have hnM_lt : nM * loDen < loNum * dM := by
            dsimp [useTight] at hut
            cases hm0 : Nat.blt 0 m
            · rw [hm0] at hut; exact Bool.noConfusion hut
            · rw [hm0] at hut; exact Nat.blt_eq.mp hut
          set diff := loNum * dM - nM * loDen
          set hRaw := (2 * m * loNum * dM) / diff + 2
          set hMin := 2 * m + 2
          set hMax := match Nat.ble hRaw hMin with | true => hMin | false => hRaw
          have hMax_ge_min : hMin ≤ hMax := by
            dsimp [hMax]; cases h : Nat.ble hRaw hMin
            · change hMin ≤ hRaw
              have : ¬ hRaw ≤ hMin := fun hm => by rw [Nat.ble_eq.mpr hm] at h; exact Bool.noConfusion h
              omega
            · exact le_rfl
          have hMax_ge_raw : hRaw ≤ hMax := by
            dsimp [hMax]; cases h : Nat.ble hRaw hMin
            · exact le_rfl
            · exact Nat.ble_eq.mp h
          have hdiff_pos : 0 < diff := by dsimp [diff]; omega
          have hdiff_mul : 2 * m * loNum * dM < diff * hMax := by
            have hstep : (2 * m * loNum * dM) / diff + 1 ≤ hMax := by dsimp [hRaw] at hMax_ge_raw; omega
            have hle : ((2 * m * loNum * dM) / diff + 1) * diff ≤ hMax * diff := Nat.mul_le_mul_right diff hstep
            have hlt2 : 2 * m * loNum * dM < ((2 * m * loNum * dM) / diff + 1) * diff := by
              have : ((2 * m * loNum * dM) / diff + 1) * diff = diff * ((2 * m * loNum * dM) / diff) + diff := by ring
              rw [this]; have := Nat.div_add_mod (2 * m * loNum * dM) diff; have := Nat.mod_lt (2 * m * loNum * dM) hdiff_pos; omega
            nlinarith
          have hineq : nM * (hMax1 - 1) * loDen < loNum * dM * (hMax1 - 2 * m - 1) := by
            have hs1 : hMax1 - 1 = hMax := by rw [hMax1_eq]; exact Nat.add_sub_cancel hMax 1
            have hs2 : hMax1 - 2 * m - 1 = hMax - 2 * m := by rw [hMax1_eq]; omega
            rw [hs1, hs2]
            have hdiff_eq : diff + nM * loDen = loNum * dM := by dsimp [diff]; omega
            have h2m_le : 2 * m ≤ hMax := by dsimp [hMin] at hMax_ge_min; omega
            have hmul_sub : loNum * dM * (hMax - 2 * m) + loNum * dM * (2 * m) = loNum * dM * hMax := by
              rw [← Nat.mul_add, Nat.sub_add_cancel h2m_le]
            have hmul_diff : diff * hMax + nM * loDen * hMax = loNum * dM * hMax := by
              rw [← Nat.add_mul, hdiff_eq]
            have : nM * hMax * loDen = nM * loDen * hMax := by ring
            have : loNum * dM * (2 * m) = 2 * m * loNum * dM := by ring
            omega
          have hMax1_gt_2m : 2 * m + 1 < hMax1 := by
            rw [hMax1_eq]; dsimp [hMin] at hMax_ge_min; omega
          by_cases hle : Heff ≤ hMax1
          · exact hcontra_mers hMax1 hle hMax1_gt_2m hall_ge hineq
          · have hlt : hMax1 < Heff := by omega
            have hineq_eff : nM * (Heff - 1) * loDen < loNum * dM * (Heff - 2 * m - 1) := by
              have h1 : nM * (Heff - 1) * loDen = nM * (hMax1 - 1) * loDen + (Heff - hMax1) * (nM * loDen) := by
                zify [show 1 ≤ hMax1 by omega, show 1 ≤ Heff by omega, show hMax1 ≤ Heff by omega]; ring
              have h2 : loNum * dM * (Heff - 2 * m - 1) = loNum * dM * (hMax1 - 2 * m - 1) + (Heff - hMax1) * (loNum * dM) := by
                have hsub : (Heff - 2 * m - 1) = (hMax1 - 2 * m - 1) + (Heff - hMax1) := by omega
                rw [hsub, Nat.mul_add, Nat.mul_comm (Heff - hMax1)]
              have h3 : (Heff - hMax1) * (nM * loDen) < (Heff - hMax1) * (loNum * dM) :=
                Nat.mul_lt_mul_of_pos_left hnM_lt (by omega)
              omega
            exact hcontra_mers Heff le_rfl (by omega) (fun p hp => (hrem_Heff p hp).2.2) hineq_eff
      -- Exact same branching step as checkGraham_sound_noq!
      let U := (p0 + 1).primeFactors.filter (fun l => 3 < l)
      have hU_sub : U ⊆ tops.toFinset := by
        intro l hl
        obtain ⟨hlpf, hl3⟩ := Finset.mem_filter.mp hl
        have hlpr := Nat.prime_of_mem_primeFactors hlpf
        have hld := Nat.dvd_of_mem_primeFactors hlpf
        have hlU := hclosed p0 hp0_mem l hlpr hl3 hld
        rcases Finset.mem_union.mp hlU with hlt | hlR
        · exact hlt
        · exfalso
          have h2l : 2 * l ∣ p0 + 1 := two_mul_dvd_succ hp0_pr (by omega) hlpr (by omega) hld
          have hle1 : 2 * l ≤ p0 + 1 := Nat.le_of_dvd (by omega) h2l
          have hle2 : p0 ≤ l := rem.min'_le l hlR
          omega
      have hU_fac1 : ∀ x ∈ U, (p0 + 1).factorization x = 1 := by
        intro x hx
        have hxpf := (Finset.mem_filter.mp hx).1
        have hxpr := Nat.prime_of_mem_primeFactors hxpf
        have hxd := Nat.dvd_of_mem_primeFactors hxpf
        have hge1 : 1 ≤ (p0 + 1).factorization x := hxpr.factorization_pos_of_dvd (by omega) hxd
        have hle1 : (p0 + 1).factorization x ≤ 1 := by
          have hs := Finset.single_le_sum (f := fun y => (y + 1).factorization x)
            (fun _ _ => Nat.zero_le _) hp0_mem
          exact hs.trans (huniq x (Finset.mem_union_left rem (hU_sub hx)))
        omega
      let j := (p0 + 1).factorization 3
      let k := (p0 + 1).factorization 2
      have hj_le : j ≤ v3 := by
        have hs := Finset.single_le_sum (f := fun y => (y + 1).factorization 3) (fun _ _ => Nat.zero_le _) hp0_mem
        dsimp [j]; omega
      have hk_ge1 : 1 ≤ k := by
        have h2d : 2 ∣ p0 + 1 := by rcases hp0_pr.eq_two_or_odd with h2 | _ <;> omega
        exact Nat.prime_two.factorization_pos_of_dvd (by omega) h2d
      have hk_lt : k < kFuel := by
        have h2k_dvd : 2 ^ k ∣ p0 + 1 := Nat.ordProj_dvd (p0 + 1) 2
        have h2k_le : 2 ^ k ≤ p0 + 1 := Nat.le_of_dvd (by omega) h2k_dvd
        have h2k_lt : 2 ^ k < 2 ^ (kFuel - 1) := by omega
        have hklt' : k < kFuel - 1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2k_lt
        omega
      have hp0_fac : p0 + 1 = 1 * (∏ x ∈ U, x) * 3 ^ j * 2 ^ k := by
        have hrec := Nat.prod_factorization_pow_eq_self (by omega : p0 + 1 ≠ 0)
        rw [Finsupp.prod] at hrec
        have hsupp_eq : (p0 + 1).factorization.support = (p0 + 1).primeFactors :=
          Nat.support_factorization (p0 + 1)
        rw [hsupp_eq] at hrec
        have hpart : (p0 + 1).primeFactors = U ∪ ((p0 + 1).primeFactors.filter (fun l => l ≤ 3)) := by
          ext l; simp only [U, Finset.mem_union, Finset.mem_filter]
          have htri : 3 < l ∨ l ≤ 3 := by omega
          tauto
        have hdisjU : Disjoint U ((p0 + 1).primeFactors.filter (fun l => l ≤ 3)) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          have := (Finset.mem_filter.mp hx1).2; have := (Finset.mem_filter.mp hx2).2; omega
        rw [hpart, Finset.prod_union hdisjU] at hrec
        have hprodU : ∏ x ∈ U, x ^ (p0 + 1).factorization x = ∏ x ∈ U, x :=
          Finset.prod_congr rfl fun x hx => by rw [hU_fac1 x hx, pow_one]
        have hle3_sub : (p0 + 1).primeFactors.filter (fun l => l ≤ 3) ⊆ {2, 3} := by
          intro l hl
          have hlpr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hl).1
          have hll3 := (Finset.mem_filter.mp hl).2
          have := hlpr.two_le
          simp only [Finset.mem_insert, Finset.mem_singleton]; omega
        have hprod23 : ∏ l ∈ (p0 + 1).primeFactors.filter (fun l => l ≤ 3), l ^ (p0 + 1).factorization l =
            2 ^ k * 3 ^ j := by
          have h := Finset.prod_subset hle3_sub (f := fun l => l ^ (p0 + 1).factorization l) (by
            intro l hl hnot
            have : (p0 + 1).factorization l = 0 := by
              by_contra hne
              have hlpf : l ∈ (p0 + 1).primeFactors := by
                rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hne
              have hll3 : l ≤ 3 := by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hl; omega
              exact hnot (Finset.mem_filter.mpr ⟨hlpf, hll3⟩)
            rw [this, pow_zero])
          rw [h, Finset.prod_pair (by decide : (2 : ℕ) ≠ 3)]
        rw [hprodU, hprod23] at hrec
        rw [← hrec]; ring
      obtain ⟨kept', hkept'_nd, hkept'_fin, hstep_ok⟩ :=
        checkSubs_sound ct (checkGrahamMersCut ct skip tgtNum tgtDen loNum loDen limVal kFuel fuel)
          n d v3 Heff hMax1 kFuel tops 1 [] hchk htops_nd List.nodup_nil
          (Finset.disjoint_empty_right _) (fun t ht => by have := (htops t ht).2; omega)
          Nat.zero_lt_one U j k p0 hU_sub hj_le hk_ge1 hk_lt hp0_fac hp0_Heff hp0_le_hMax hp0_pr
      have hkept'_fin' : kept'.toFinset = tops.toFinset \ U := by simpa using hkept'_fin
      have hp0_not_kept' : p0 ∉ kept' := by
        intro hm
        have h1 : p0 ∈ tops.toFinset := (Finset.mem_sdiff.mp (hkept'_fin' ▸ List.mem_toFinset.mpr hm)).1
        exact Finset.disjoint_left.mp hdisj h1 hp0_mem
      have htops'_nd : (p0 :: kept').Nodup := List.nodup_cons.mpr ⟨hp0_not_kept', hkept'_nd⟩
      have hdisj' : Disjoint (p0 :: kept').toFinset (rem.erase p0) := by
        rw [List.toFinset_cons, Finset.disjoint_insert_left]
        refine ⟨Finset.notMem_erase p0 rem, ?_⟩
        rw [hkept'_fin']
        exact Disjoint.mono (Finset.sdiff_subset) (Finset.erase_subset p0 rem) hdisj
      have htops' : ∀ t ∈ p0 :: kept', t.Prime ∧ 5 ≤ t := by
        intro t ht
        rcases List.mem_cons.mp ht with rfl | htk
        · exact ⟨hp0_pr, hp0_5⟩
        · have htT : t ∈ tops := List.mem_toFinset.mp (Finset.mem_sdiff.mp (hkept'_fin' ▸ List.mem_toFinset.mpr htk)).1
          exact htops t htT
      have hrem' : ∀ p ∈ rem.erase p0, p.Prime ∧ 5 ≤ p ∧ p0 + 1 ≤ p := by
        intro p hp
        have hpm := Finset.mem_of_mem_erase hp
        have hne := Finset.ne_of_mem_erase hp
        have hle := rem.min'_le p hpm
        exact ⟨(hrem p hpm).1, (hrem p hpm).2.1, by omega⟩
      have hunion_sub : (p0 :: kept').toFinset ∪ rem.erase p0 ⊆ tops.toFinset ∪ rem := by
        intro x hx
        rcases Finset.mem_union.mp hx with hx1 | hx2
        · rw [List.toFinset_cons] at hx1
          rcases Finset.mem_insert.mp hx1 with rfl | hxk
          · exact Finset.mem_union_right _ hp0_mem
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mp (hkept'_fin' ▸ hxk)).1
        · exact Finset.mem_union_right _ (Finset.mem_of_mem_erase hx2)
      have huniq' : ∀ q ∈ (p0 :: kept').toFinset ∪ rem.erase p0,
          (∑ p ∈ rem.erase p0, (p + 1).factorization q) ≤ 1 := fun q hq =>
        (Finset.sum_le_sum_of_subset (Finset.erase_subset p0 rem)).trans (huniq q (hunion_sub hq))
      have hclosed' : ∀ p ∈ rem.erase p0, ∀ l : ℕ, l.Prime → 3 < l → l ∣ p + 1 →
          l ∈ (p0 :: kept').toFinset ∪ rem.erase p0 := by
        intro p hp l hlpr hl3 hld
        have hpm := Finset.mem_of_mem_erase hp
        have hlU := hclosed p hpm l hlpr hl3 hld
        have hl_not_U : l ∉ U := by
          intro hlInU
          have hld0 : l ∣ p0 + 1 := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hlInU).1
          have hv0 : 1 ≤ (p0 + 1).factorization l := hlpr.factorization_pos_of_dvd (by omega) hld0
          have hv1 : 1 ≤ (p + 1).factorization l := hlpr.factorization_pos_of_dvd (by omega) hld
          have hsub : ({p0, p} : Finset ℕ) ⊆ rem := by
            intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl; exact hp0_mem; exact hpm
          have hs := Finset.sum_le_sum_of_subset (f := fun y => (y + 1).factorization l) hsub
          rw [Finset.sum_pair (Finset.ne_of_mem_erase hp).symm] at hs
          have hu := huniq l hlU
          omega
        rcases Finset.mem_union.mp hlU with hlt | hlR
        · apply Finset.mem_union_left
          rw [List.toFinset_cons]
          exact Finset.mem_insert_of_mem (hkept'_fin' ▸ Finset.mem_sdiff.mpr ⟨hlt, hl_not_U⟩)
        · by_cases hlp0 : l = p0
          · subst hlp0
            apply Finset.mem_union_left
            rw [List.toFinset_cons]
            exact Finset.mem_insert_self ..
          · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hlp0, hlR⟩)
      have hv3' : (∑ p ∈ rem.erase p0, (p + 1).factorization 3) ≤ v3 - j := by
        have hs := Finset.sum_erase_add rem (fun y => (y + 1).factorization 3) hp0_mem
        change (∑ p ∈ rem.erase p0, (p + 1).factorization 3) + j = _ at hs
        omega
      have hprod_eq : (((n * (p0 + 1) : ℕ) : ℚ) / ((d * p0 : ℕ) : ℚ)) *
          (∏ p ∈ rem.erase p0, (((p : ℚ) + 1) / (p : ℚ))) =
          ((n : ℚ) / (d : ℚ)) * (∏ p ∈ rem, (((p : ℚ) + 1) / (p : ℚ))) := by
        rw [← Finset.mul_prod_erase rem (fun p => (((p : ℚ) + 1) / (p : ℚ))) hp0_mem]
        push_cast
        have hdQ : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
        have hpQ : (p0 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hdQ, hpQ]
      exact checkGrahamMersCut_sound ct skip tgtNum tgtDen loNum loDen limVal kFuel htgtN htgtD hloN hloD
        hlim_pow hkf1 hskip fuel (n * (p0 + 1)) (d * p0) (v3 - j) (p0 :: kept') (p0 + 1)
        hstep_ok (rem.erase p0) (Nat.mul_pos hn_pos (by omega)) (Nat.mul_pos hd_pos (by omega))
        (by omega) htops'_nd hdisj' htops' hrem' huniq' hclosed' hv3'
        (hprod_eq ▸ hlow) (hprod_eq ▸ hhigh)
    · -- Pruned branch!
      cases hm0 : Nat.beq m 0
      · rw [hm0] at hpr
        cases h1 : Nat.blt (2 * m + 1) Heff
        · rw [h1] at hpr; exact Bool.noConfusion hpr
        · rw [h1] at hpr
          exact hcontra_mers Heff le_rfl (Nat.blt_eq.mp h1) (fun p hp => (hrem_Heff p hp).2.2) (Nat.blt_eq.mp hpr)
      · rw [hm0] at hpr
        have hm_eq0 : m = 0 := Nat.eq_of_beq_eq_true hm0
        have hlt := Nat.blt_eq.mp hpr
        have h1 : nM * (Heff - 1) * loDen < loNum * dM * (Heff - 2 * m - 1) := by
          rw [hm_eq0]; simp only [mul_zero, Nat.sub_zero]
          have hH1 : 0 < Heff - 1 := by omega
          calc nM * (Heff - 1) * loDen = (nM * loDen) * (Heff - 1) := by ring
            _ < (loNum * dM) * (Heff - 1) := Nat.mul_lt_mul_of_pos_right hlt hH1
            _ = loNum * dM * (Heff - 1) := by ring
        exact hcontra_mers Heff le_rfl (by omega) (fun p hp => (hrem_Heff p hp).2.2) h1





private lemma hconst_A :
    0 < 69229355 ∧ 0 < 67108864 ∧ 0 < 4988500758097596545761280 ∧ 0 < 4835703278458516765933568 ∧ 72057594037927936 ≤ 2 ^ (58 - 1) ∧ 1 ≤ 58 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma valid_A_0 :
    StateValid 69229355 67108864 4988500758097596545761280 4835703278458516765933568 324831669125120 314893157551663 0 [16381, 487, 47, 43, 13, 79] 16382 :=
  checkGrahamMersCut_sound compTreeA skip_A_0 69229355 67108864 4988500758097596545761280 4835703278458516765933568
    72057594037927936 58 hconst_A.1 hconst_A.2.1 hconst_A.2.2.1 hconst_A.2.2.2.1 hconst_A.2.2.2.2.1 hconst_A.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 12 324831669125120 314893157551663 0 [16381, 487, 47, 43, 13, 79] 16382 kernel_A_0

private lemma valid_A_1 :
    StateValid 69229355 67108864 4988500758097596545761280 4835703278458516765933568 2420480 2346853 0 [487, 47, 43, 13, 79] 488 :=
  checkGrahamMersCut_sound compTreeA skip_A_1 69229355 67108864 4988500758097596545761280 4835703278458516765933568
    72057594037927936 58 hconst_A.1 hconst_A.2.1 hconst_A.2.2.1 hconst_A.2.2.2.1 hconst_A.2.2.2.2.1 hconst_A.2.2.2.2.2
    (by
      intro n d v3 tops H hs
      unfold skip_A_1 at hs
      cases hm0 : matchState 324831669125120 314893157551663 0 [16381, 487, 47, 43, 13, 79] 16382 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm0; exact valid_A_0
      rw [hm0] at hs
      exact Bool.noConfusion hs) 19 2420480 2346853 0 [487, 47, 43, 13, 79] 488 kernel_A_1

private lemma valid_A_2 :
    StateValid 69229355 67108864 4988500758097596545761280 4835703278458516765933568 464050002532766506886187247331489639941279804926977699888496640 449836190469624858356616157654795397540156875755273860868708931 0 [33554167, 1048573, 499423, 16381, 79, 13, 43, 6007] 33554168 :=
  checkGrahamMersCut_sound compTreeA skip_A_2 69229355 67108864 4988500758097596545761280 4835703278458516765933568
    72057594037927936 58 hconst_A.1 hconst_A.2.1 hconst_A.2.2.1 hconst_A.2.2.2.1 hconst_A.2.2.2.2.1 hconst_A.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 12 464050002532766506886187247331489639941279804926977699888496640 449836190469624858356616157654795397540156875755273860868708931 0 [33554167, 1048573, 499423, 16381, 79, 13, 43, 6007] 33554168 kernel_A_2

private lemma valid_A_3 :
    StateValid 69229355 67108864 4988500758097596545761280 4835703278458516765933568 5593021057425389649920 5422107465020730343021 0 [15607, 6007, 43, 13, 79, 8191] 15608 :=
  checkGrahamMersCut_sound compTreeA skip_A_3 69229355 67108864 4988500758097596545761280 4835703278458516765933568
    72057594037927936 58 hconst_A.1 hconst_A.2.1 hconst_A.2.2.1 hconst_A.2.2.2.1 hconst_A.2.2.2.2.1 hconst_A.2.2.2.2.2
    (by
      intro n d v3 tops H hs
      unfold skip_A_3 at hs
      cases hm2 : matchState 464050002532766506886187247331489639941279804926977699888496640 449836190469624858356616157654795397540156875755273860868708931 0 [33554167, 1048573, 499423, 16381, 79, 13, 43, 6007] 33554168 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm2; exact valid_A_2
      rw [hm2] at hs
      exact Bool.noConfusion hs) 19 5593021057425389649920 5422107465020730343021 0 [15607, 6007, 43, 13, 79, 8191] 15608 kernel_A_3

private lemma valid_A_4 :
    StateValid 69229355 67108864 4988500758097596545761280 4835703278458516765933568 7280803840 7060803619 0 [1951, 79, 13, 43, 751] 1952 :=
  checkGrahamMersCut_sound compTreeA skip_A_4 69229355 67108864 4988500758097596545761280 4835703278458516765933568
    72057594037927936 58 hconst_A.1 hconst_A.2.1 hconst_A.2.2.1 hconst_A.2.2.2.1 hconst_A.2.2.2.2.1 hconst_A.2.2.2.2.2
    (by
      intro n d v3 tops H hs
      unfold skip_A_4 at hs
      cases hm3 : matchState 5593021057425389649920 5422107465020730343021 0 [15607, 6007, 43, 13, 79, 8191] 15608 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm3; exact valid_A_3
      rw [hm3] at hs
      exact Bool.noConfusion hs) 18 7280803840 7060803619 0 [1951, 79, 13, 43, 751] 1952 kernel_A_4

private lemma valid_A_5 :
    StateValid 69229355 67108864 4988500758097596545761280 4835703278458516765933568 3134720 3040789 0 [631, 61, 47, 43, 13] 632 :=
  checkGrahamMersCut_sound compTreeA skip_A_5 69229355 67108864 4988500758097596545761280 4835703278458516765933568
    72057594037927936 58 hconst_A.1 hconst_A.2.1 hconst_A.2.2.1 hconst_A.2.2.2.1 hconst_A.2.2.2.2.1 hconst_A.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 12 3134720 3040789 0 [631, 61, 47, 43, 13] 632 kernel_A_5

private lemma valid_A_6 :
    StateValid 69229355 67108864 4988500758097596545761280 4835703278458516765933568 4960 4819 0 [79, 13, 43, 47, 61] 80 :=
  checkGrahamMersCut_sound compTreeA skip_A_6 69229355 67108864 4988500758097596545761280 4835703278458516765933568
    72057594037927936 58 hconst_A.1 hconst_A.2.1 hconst_A.2.2.1 hconst_A.2.2.2.1 hconst_A.2.2.2.2.1 hconst_A.2.2.2.2.2
    (by
      intro n d v3 tops H hs
      unfold skip_A_6 at hs
      cases hm1 : matchState 2420480 2346853 0 [487, 47, 43, 13, 79] 488 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm1; exact valid_A_1
      rw [hm1] at hs
      cases hm4 : matchState 7280803840 7060803619 0 [1951, 79, 13, 43, 751] 1952 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm4; exact valid_A_4
      rw [hm4] at hs
      cases hm5 : matchState 3134720 3040789 0 [631, 61, 47, 43, 13] 632 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm5; exact valid_A_5
      rw [hm5] at hs
      exact Bool.noConfusion hs) 22 4960 4819 0 [79, 13, 43, 47, 61] 80 kernel_A_6

private lemma valid_A_7 :
    StateValid 69229355 67108864 4988500758097596545761280 4835703278458516765933568 1949799268352 1891192744933 0 [823, 487, 43, 5, 751] 824 :=
  checkGrahamMersCut_sound compTreeA skip_A_7 69229355 67108864 4988500758097596545761280 4835703278458516765933568
    72057594037927936 58 hconst_A.1 hconst_A.2.1 hconst_A.2.2.1 hconst_A.2.2.2.1 hconst_A.2.2.2.2.1 hconst_A.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 17 1949799268352 1891192744933 0 [823, 487, 43, 5, 751] 824 kernel_A_7

private lemma valid_A_8 :
    StateValid 69229355 67108864 4988500758097596545761280 4835703278458516765933568 4848896 4718533 0 [751, 61, 43, 5, 103] 752 :=
  checkGrahamMersCut_sound compTreeA skip_A_8 69229355 67108864 4988500758097596545761280 4835703278458516765933568
    72057594037927936 58 hconst_A.1 hconst_A.2.1 hconst_A.2.2.1 hconst_A.2.2.2.1 hconst_A.2.2.2.2.1 hconst_A.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 14 4848896 4718533 0 [751, 61, 43, 5, 103] 752 kernel_A_8

private lemma valid_A_9 :
    StateValid 69229355 67108864 4988500758097596545761280 4835703278458516765933568 6448 6283 0 [103, 5, 43, 47, 61] 104 :=
  checkGrahamMersCut_sound compTreeA skip_A_9 69229355 67108864 4988500758097596545761280 4835703278458516765933568
    72057594037927936 58 hconst_A.1 hconst_A.2.1 hconst_A.2.2.1 hconst_A.2.2.2.1 hconst_A.2.2.2.2.1 hconst_A.2.2.2.2.2
    (by
      intro n d v3 tops H hs
      unfold skip_A_9 at hs
      cases hm7 : matchState 1949799268352 1891192744933 0 [823, 487, 43, 5, 751] 824 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm7; exact valid_A_7
      rw [hm7] at hs
      cases hm8 : matchState 4848896 4718533 0 [751, 61, 43, 5, 103] 752 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm8; exact valid_A_8
      rw [hm8] at hs
      exact Bool.noConfusion hs) 26 6448 6283 0 [103, 5, 43, 47, 61] 104 kernel_A_9

private lemma valid_A_10 :
    StateValid 69229355 67108864 4988500758097596545761280 4835703278458516765933568 74362683841493528450762528522240 72085237239581691737259606660571 0 [524287, 131071, 991, 47, 43, 13, 127, 313, 262111] 524288 :=
  checkGrahamMersCut_sound compTreeA skip_A_10 69229355 67108864 4988500758097596545761280 4835703278458516765933568
    72057594037927936 58 hconst_A.1 hconst_A.2.1 hconst_A.2.2.1 hconst_A.2.2.2.1 hconst_A.2.2.2.2.1 hconst_A.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 17 74362683841493528450762528522240 72085237239581691737259606660571 0 [524287, 131071, 991, 47, 43, 13, 127, 313, 262111] 524288 kernel_A_10

private lemma valid_A_11 :
    StateValid 69229355 67108864 4988500758097596545761280 4835703278458516765933568 29051047315047699508828539126245005155368960 28161232552953085992207076086761138477229121 0 [745231, 524221, 131071, 43, 13, 127, 313, 524287] 745232 :=
  checkGrahamMersCut_sound compTreeA skip_A_11 69229355 67108864 4988500758097596545761280 4835703278458516765933568
    72057594037927936 58 hconst_A.1 hconst_A.2.1 hconst_A.2.2.1 hconst_A.2.2.2.1 hconst_A.2.2.2.2.1 hconst_A.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 12 29051047315047699508828539126245005155368960 28161232552953085992207076086761138477229121 0 [745231, 524221, 131071, 43, 13, 127, 313, 524287] 745232 kernel_A_11

private lemma valid_A_12 :
    StateValid 69229355 67108864 4988500758097596545761280 4835703278458516765933568 24389981196891711393890357772992779302993920 23642925807941814875041773417465502888471633 0 [625663, 524221, 131071, 991, 43, 127, 313, 524287] 625664 :=
  checkGrahamMersCut_sound compTreeA skip_A_12 69229355 67108864 4988500758097596545761280 4835703278458516765933568
    72057594037927936 58 hconst_A.1 hconst_A.2.1 hconst_A.2.2.1 hconst_A.2.2.2.1 hconst_A.2.2.2.2.1 hconst_A.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 13 24389981196891711393890357772992779302993920 23642925807941814875041773417465502888471633 0 [625663, 524221, 131071, 991, 43, 127, 313, 524287] 625664 kernel_A_12

private lemma valid_A_13 :
    StateValid 69229355 67108864 4988500758097596545761280 4835703278458516765933568 27249117699718828952953200449736818284298240 26414492530694613858192549201762464421840337 0 [699007, 524221, 131071, 991, 47, 13, 313, 524287] 699008 :=
  checkGrahamMersCut_sound compTreeA skip_A_13 69229355 67108864 4988500758097596545761280 4835703278458516765933568
    72057594037927936 58 hconst_A.1 hconst_A.2.1 hconst_A.2.2.1 hconst_A.2.2.2.1 hconst_A.2.2.2.2.1 hconst_A.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 13 27249117699718828952953200449736818284298240 26414492530694613858192549201762464421840337 0 [699007, 524221, 131071, 991, 47, 13, 313, 524287] 699008 kernel_A_13

private lemma valid_A_14 :
    StateValid 69229355 67108864 4988500758097596545761280 4835703278458516765933568 40022141621462030024650013160550951855063040 38796303617861691121761255482886242999823397 0 [1026667, 524221, 131071, 991, 13, 313, 524287] 1026668 :=
  checkGrahamMersCut_sound compTreeA skip_A_14 69229355 67108864 4988500758097596545761280 4835703278458516765933568
    72057594037927936 58 hconst_A.1 hconst_A.2.1 hconst_A.2.2.1 hconst_A.2.2.2.1 hconst_A.2.2.2.2.1 hconst_A.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 12 40022141621462030024650013160550951855063040 38796303617861691121761255482886242999823397 0 [1026667, 524221, 131071, 991, 13, 313, 524287] 1026668 kernel_A_14

private lemma valid_A_15 :
    StateValid 69229355 67108864 4988500758097596545761280 4835703278458516765933568 36702231320322623395613855687243941931909120 35578075700424417826044459713718125198397073 0 [941503, 524221, 131071, 991, 43, 13, 127, 524287] 941504 :=
  checkGrahamMersCut_sound compTreeA skip_A_15 69229355 67108864 4988500758097596545761280 4835703278458516765933568
    72057594037927936 58 hconst_A.1 hconst_A.2.1 hconst_A.2.2.1 hconst_A.2.2.2.1 hconst_A.2.2.2.2.1 hconst_A.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 14 36702231320322623395613855687243941931909120 35578075700424417826044459713718125198397073 0 [941503, 524221, 131071, 991, 43, 13, 127, 524287] 941504 kernel_A_15

private lemma valid_A_16 :
    StateValid 69229355 67108864 4988500758097596545761280 4835703278458516765933568 40876093467978866265499034643927300539678720 39624100583238856459415336175660147332147443 0 [1048573, 524221, 131071, 991, 47, 43, 13, 127, 313] 1048574 :=
  checkGrahamMersCut_sound compTreeA skip_A_16 69229355 67108864 4988500758097596545761280 4835703278458516765933568
    72057594037927936 58 hconst_A.1 hconst_A.2.1 hconst_A.2.2.1 hconst_A.2.2.2.1 hconst_A.2.2.2.2.1 hconst_A.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 16 40876093467978866265499034643927300539678720 39624100583238856459415336175660147332147443 0 [1048573, 524221, 131071, 991, 47, 43, 13, 127, 313] 1048574 kernel_A_16

private lemma valid_A_17 :
    StateValid 69229355 67108864 4988500758097596545761280 4835703278458516765933568 38982554848755420471515634226985697280 37788595150970754024197968263211190191 0 [524287, 313, 127, 13, 43, 47, 991, 131071, 524221] 524288 :=
  checkGrahamMersCut_sound compTreeA skip_A_17 69229355 67108864 4988500758097596545761280 4835703278458516765933568
    72057594037927936 58 hconst_A.1 hconst_A.2.1 hconst_A.2.2.1 hconst_A.2.2.2.1 hconst_A.2.2.2.2.1 hconst_A.2.2.2.2.2
    (by
      intro n d v3 tops H hs
      unfold skip_A_17 at hs
      cases hm11 : matchState 29051047315047699508828539126245005155368960 28161232552953085992207076086761138477229121 0 [745231, 524221, 131071, 43, 13, 127, 313, 524287] 745232 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm11; exact valid_A_11
      rw [hm11] at hs
      cases hm12 : matchState 24389981196891711393890357772992779302993920 23642925807941814875041773417465502888471633 0 [625663, 524221, 131071, 991, 43, 127, 313, 524287] 625664 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm12; exact valid_A_12
      rw [hm12] at hs
      cases hm13 : matchState 27249117699718828952953200449736818284298240 26414492530694613858192549201762464421840337 0 [699007, 524221, 131071, 991, 47, 13, 313, 524287] 699008 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm13; exact valid_A_13
      rw [hm13] at hs
      cases hm14 : matchState 40022141621462030024650013160550951855063040 38796303617861691121761255482886242999823397 0 [1026667, 524221, 131071, 991, 13, 313, 524287] 1026668 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm14; exact valid_A_14
      rw [hm14] at hs
      cases hm15 : matchState 36702231320322623395613855687243941931909120 35578075700424417826044459713718125198397073 0 [941503, 524221, 131071, 991, 43, 13, 127, 524287] 941504 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm15; exact valid_A_15
      rw [hm15] at hs
      cases hm16 : matchState 40876093467978866265499034643927300539678720 39624100583238856459415336175660147332147443 0 [1048573, 524221, 131071, 991, 47, 43, 13, 127, 313] 1048574 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm16; exact valid_A_16
      rw [hm16] at hs
      exact Bool.noConfusion hs) 15 38982554848755420471515634226985697280 37788595150970754024197968263211190191 0 [524287, 313, 127, 13, 43, 47, 991, 131071, 524221] 524288 kernel_A_17

private lemma valid_A_18 :
    StateValid 69229355 67108864 4988500758097596545761280 4835703278458516765933568 141835563357340866948628480 137491940939946425788279333 0 [262111, 313, 127, 13, 43, 47, 991, 131071] 262112 :=
  checkGrahamMersCut_sound compTreeA skip_A_18 69229355 67108864 4988500758097596545761280 4835703278458516765933568
    72057594037927936 58 hconst_A.1 hconst_A.2.1 hconst_A.2.2.1 hconst_A.2.2.2.1 hconst_A.2.2.2.2.1 hconst_A.2.2.2.2.2
    (by
      intro n d v3 tops H hs
      unfold skip_A_18 at hs
      cases hm10 : matchState 74362683841493528450762528522240 72085237239581691737259606660571 0 [524287, 131071, 991, 47, 43, 13, 127, 313, 262111] 524288 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm10; exact valid_A_10
      rw [hm10] at hs
      cases hm17 : matchState 38982554848755420471515634226985697280 37788595150970754024197968263211190191 0 [524287, 313, 127, 13, 43, 47, 991, 131071, 524221] 524288 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm17; exact valid_A_17
      rw [hm17] at hs
      exact Bool.noConfusion hs) 16 141835563357340866948628480 137491940939946425788279333 0 [262111, 313, 127, 13, 43, 47, 991, 131071] 262112 kernel_A_18

private lemma valid_A_19 :
    StateValid 69229355 67108864 4988500758097596545761280 4835703278458516765933568 172082330576781125689016320 166812532333589750241895021 0 [318007, 8191, 13, 43, 47, 991, 131071] 318008 :=
  checkGrahamMersCut_sound compTreeA skip_A_19 69229355 67108864 4988500758097596545761280 4835703278458516765933568
    72057594037927936 58 hconst_A.1 hconst_A.2.1 hconst_A.2.2.1 hconst_A.2.2.2.1 hconst_A.2.2.2.2.1 hconst_A.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 17 172082330576781125689016320 166812532333589750241895021 0 [318007, 8191, 13, 43, 47, 991, 131071] 318008 kernel_A_19

private lemma valid_A_20 :
    StateValid 69229355 67108864 4988500758097596545761280 4835703278458516765933568 184471946689853691957084160 178822770285301099116411709 0 [340903, 8191, 313, 127, 13, 47, 131071] 340904 :=
  checkGrahamMersCut_sound compTreeA skip_A_20 69229355 67108864 4988500758097596545761280 4835703278458516765933568
    72057594037927936 58 hconst_A.1 hconst_A.2.1 hconst_A.2.2.1 hconst_A.2.2.2.1 hconst_A.2.2.2.2.1 hconst_A.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 11 184471946689853691957084160 178822770285301099116411709 0 [340903, 8191, 313, 127, 13, 47, 131071] 340904 kernel_A_20

private lemma valid_A_21 :
    StateValid 69229355 67108864 4988500758097596545761280 4835703278458516765933568 444519776760406999040 430907575525515026803 0 [107671, 991, 47, 13, 127, 8191] 107672 :=
  checkGrahamMersCut_sound compTreeA skip_A_21 69229355 67108864 4988500758097596545761280 4835703278458516765933568
    72057594037927936 58 hconst_A.1 hconst_A.2.1 hconst_A.2.2.1 hconst_A.2.2.2.1 hconst_A.2.2.2.2.1 hconst_A.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 13 444519776760406999040 430907575525515026803 0 [107671, 991, 47, 13, 127, 8191] 107672 kernel_A_21

private lemma valid_A_22 :
    StateValid 69229355 67108864 4988500758097596545761280 4835703278458516765933568 1082119471415259299840 1048988265443510965723 0 [262111, 991, 47, 43, 13, 127, 313] 262112 :=
  checkGrahamMersCut_sound compTreeA skip_A_22 69229355 67108864 4988500758097596545761280 4835703278458516765933568
    72057594037927936 58 hconst_A.1 hconst_A.2.1 hconst_A.2.2.1 hconst_A.2.2.2.1 hconst_A.2.2.2.2.1 hconst_A.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 10 1082119471415259299840 1048988265443510965723 0 [262111, 991, 47, 43, 13, 127, 313] 262112 kernel_A_22

private lemma valid_A_23 :
    StateValid 69229355 67108864 4988500758097596545761280 4835703278458516765933568 4128462151352320 4002076469295493 0 [8191, 313, 127, 13, 43, 47, 991] 8192 :=
  checkGrahamMersCut_sound compTreeA skip_A_23 69229355 67108864 4988500758097596545761280 4835703278458516765933568
    72057594037927936 58 hconst_A.1 hconst_A.2.1 hconst_A.2.2.1 hconst_A.2.2.2.1 hconst_A.2.2.2.2.1 hconst_A.2.2.2.2.2
    (by
      intro n d v3 tops H hs
      unfold skip_A_23 at hs
      cases hm18 : matchState 141835563357340866948628480 137491940939946425788279333 0 [262111, 313, 127, 13, 43, 47, 991, 131071] 262112 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm18; exact valid_A_18
      rw [hm18] at hs
      cases hm19 : matchState 172082330576781125689016320 166812532333589750241895021 0 [318007, 8191, 13, 43, 47, 991, 131071] 318008 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm19; exact valid_A_19
      rw [hm19] at hs
      cases hm20 : matchState 184471946689853691957084160 178822770285301099116411709 0 [340903, 8191, 313, 127, 13, 47, 131071] 340904 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm20; exact valid_A_20
      rw [hm20] at hs
      cases hm21 : matchState 444519776760406999040 430907575525515026803 0 [107671, 991, 47, 13, 127, 8191] 107672 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm21; exact valid_A_21
      rw [hm21] at hs
      cases hm22 : matchState 1082119471415259299840 1048988265443510965723 0 [262111, 991, 47, 43, 13, 127, 313] 262112 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm22; exact valid_A_22
      rw [hm22] at hs
      exact Bool.noConfusion hs) 19 4128462151352320 4002076469295493 0 [8191, 313, 127, 13, 43, 47, 991] 8192 kernel_A_23

private lemma valid_A_24 :
    StateValid 69229355 67108864 4988500758097596545761280 4835703278458516765933568 3995416007802880 3873087556111021 0 [7927, 313, 127, 13, 43, 47] 7928 :=
  checkGrahamMersCut_sound compTreeA skip_A_24 69229355 67108864 4988500758097596545761280 4835703278458516765933568
    72057594037927936 58 hconst_A.1 hconst_A.2.1 hconst_A.2.2.1 hconst_A.2.2.2.1 hconst_A.2.2.2.2.1 hconst_A.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 17 3995416007802880 3873087556111021 0 [7927, 313, 127, 13, 43, 47] 7928 kernel_A_24

private lemma valid_A_25 :
    StateValid 69229355 67108864 4988500758097596545761280 4835703278458516765933568 577199366208027803507952189440 559527410835626492281576921987 0 [253951, 8191, 1663, 47, 43, 127, 2503, 131071] 253952 :=
  checkGrahamMersCut_sound compTreeA skip_A_25 69229355 67108864 4988500758097596545761280 4835703278458516765933568
    72057594037927936 58 hconst_A.1 hconst_A.2.1 hconst_A.2.2.1 hconst_A.2.2.2.1 hconst_A.2.2.2.2.1 hconst_A.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 21 577199366208027803507952189440 559527410835626492281576921987 0 [253951, 8191, 1663, 47, 43, 127, 2503, 131071] 253952 kernel_A_25

private lemma valid_A_26 :
    StateValid 69229355 67108864 4988500758097596545761280 4835703278458516765933568 288564453650509993806984642560 279727316993829577951640798179 0 [262111, 1663, 47, 43, 127, 2503, 63487] 262112 :=
  checkGrahamMersCut_sound compTreeA skip_A_26 69229355 67108864 4988500758097596545761280 4835703278458516765933568
    72057594037927936 58 hconst_A.1 hconst_A.2.1 hconst_A.2.2.1 hconst_A.2.2.2.1 hconst_A.2.2.2.2.1 hconst_A.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 13 288564453650509993806984642560 279727316993829577951640798179 0 [262111, 1663, 47, 43, 127, 2503, 63487] 262112 kernel_A_26

private lemma valid_A_27 :
    StateValid 69229355 67108864 4988500758097596545761280 4835703278458516765933568 1100920421997123343482880 1067209376919814803467389 0 [63487, 2503, 127, 43, 47, 1663, 8191] 63488 :=
  checkGrahamMersCut_sound compTreeA skip_A_27 69229355 67108864 4988500758097596545761280 4835703278458516765933568
    72057594037927936 58 hconst_A.1 hconst_A.2.1 hconst_A.2.2.1 hconst_A.2.2.2.1 hconst_A.2.2.2.2.1 hconst_A.2.2.2.2.2
    (by
      intro n d v3 tops H hs
      unfold skip_A_27 at hs
      cases hm26 : matchState 288564453650509993806984642560 279727316993829577951640798179 0 [262111, 1663, 47, 43, 127, 2503, 63487] 262112 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm26; exact valid_A_26
      rw [hm26] at hs
      exact Bool.noConfusion hs) 15 1100920421997123343482880 1067209376919814803467389 0 [63487, 2503, 127, 43, 47, 1663, 8191] 63488 kernel_A_27

private lemma valid_A_28 :
    StateValid 69229355 67108864 4988500758097596545761280 4835703278458516765933568 554339167591336208198907335802880 537362922459888620812834622307991 0 [63463, 8191, 127, 43, 47, 1663, 40063] 63464 :=
  checkGrahamMersCut_sound compTreeA skip_A_28 69229355 67108864 4988500758097596545761280 4835703278458516765933568
    72057594037927936 58 hconst_A.1 hconst_A.2.1 hconst_A.2.2.1 hconst_A.2.2.2.1 hconst_A.2.2.2.2.1 hconst_A.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 14 554339167591336208198907335802880 537362922459888620812834622307991 0 [63463, 8191, 127, 43, 47, 1663, 40063] 63464 kernel_A_28

private lemma valid_A_29 :
    StateValid 69229355 67108864 4988500758097596545761280 4835703278458516765933568 8734702628125176607193169920 8467341954522928648390946257 0 [40063, 7933, 1663, 47, 43, 127, 8191] 40064 :=
  checkGrahamMersCut_sound compTreeA skip_A_29 69229355 67108864 4988500758097596545761280 4835703278458516765933568
    72057594037927936 58 hconst_A.1 hconst_A.2.1 hconst_A.2.2.1 hconst_A.2.2.2.1 hconst_A.2.2.2.2.1 hconst_A.2.2.2.2.2
    (by
      intro n d v3 tops H hs
      unfold skip_A_29 at hs
      cases hm28 : matchState 554339167591336208198907335802880 537362922459888620812834622307991 0 [63463, 8191, 127, 43, 47, 1663, 40063] 63464 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm28; exact valid_A_28
      rw [hm28] at hs
      exact Bool.noConfusion hs) 17 8734702628125176607193169920 8467341954522928648390946257 0 [40063, 7933, 1663, 47, 43, 127, 8191] 40064 kernel_A_29

private lemma valid_A_30 :
    StateValid 69229355 67108864 4988500758097596545761280 4835703278458516765933568 3354375497973760 3252589471671013 0 [3967, 313, 127, 43, 47, 1663] 3968 :=
  checkGrahamMersCut_sound compTreeA skip_A_30 69229355 67108864 4988500758097596545761280 4835703278458516765933568
    72057594037927936 58 hconst_A.1 hconst_A.2.1 hconst_A.2.2.1 hconst_A.2.2.2.1 hconst_A.2.2.2.2.1 hconst_A.2.2.2.2.2
    (by
      intro n d v3 tops H hs
      unfold skip_A_30 at hs
      cases hm29 : matchState 8734702628125176607193169920 8467341954522928648390946257 0 [40063, 7933, 1663, 47, 43, 127, 8191] 40064 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm29; exact valid_A_29
      rw [hm29] at hs
      exact Bool.noConfusion hs) 16 3354375497973760 3252589471671013 0 [3967, 313, 127, 43, 47, 1663] 3968 kernel_A_30

private lemma valid_A_31 :
    StateValid 69229355 67108864 4988500758097596545761280 4835703278458516765933568 4652843432673280 4511973749081317 0 [5503, 313, 127, 31, 47, 1663] 5504 :=
  checkGrahamMersCut_sound compTreeA skip_A_31 69229355 67108864 4988500758097596545761280 4835703278458516765933568
    72057594037927936 58 hconst_A.1 hconst_A.2.1 hconst_A.2.2.1 hconst_A.2.2.2.1 hconst_A.2.2.2.2.1 hconst_A.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 17 4652843432673280 4511973749081317 0 [5503, 313, 127, 31, 47, 1663] 5504 kernel_A_31

private lemma valid_A_32 :
    StateValid 69229355 67108864 4988500758097596545761280 4835703278458516765933568 567974051840 550716356401 0 [1117, 47, 31, 127, 313] 1118 :=
  checkGrahamMersCut_sound compTreeA skip_A_32 69229355 67108864 4988500758097596545761280 4835703278458516765933568
    72057594037927936 58 hconst_A.1 hconst_A.2.1 hconst_A.2.2.1 hconst_A.2.2.2.1 hconst_A.2.2.2.2.1 hconst_A.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 13 567974051840 550716356401 0 [1117, 47, 31, 127, 313] 1118 kernel_A_32

private lemma valid_A_33 :
    StateValid 69229355 67108864 4988500758097596545761280 4835703278458516765933568 23119397411524444160 22417165027258400977 0 [5503, 2503, 47, 31, 3301] 5504 :=
  checkGrahamMersCut_sound compTreeA skip_A_33 69229355 67108864 4988500758097596545761280 4835703278458516765933568
    72057594037927936 58 hconst_A.1 hconst_A.2.1 hconst_A.2.2.1 hconst_A.2.2.2.1 hconst_A.2.2.2.2.1 hconst_A.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 19 23119397411524444160 22417165027258400977 0 [5503, 2503, 47, 31, 3301] 5504 kernel_A_33

private lemma valid_A_34 :
    StateValid 69229355 67108864 4988500758097596545761280 4835703278458516765933568 347074500766382408133896505917440 336448198738887021483507464303047 0 [126943, 8191, 3301, 43, 47, 20023] 126944 :=
  checkGrahamMersCut_sound compTreeA skip_A_34 69229355 67108864 4988500758097596545761280 4835703278458516765933568
    72057594037927936 58 hconst_A.1 hconst_A.2.1 hconst_A.2.2.1 hconst_A.2.2.2.1 hconst_A.2.2.2.2.1 hconst_A.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 19 347074500766382408133896505917440 336448198738887021483507464303047 0 [126943, 8191, 3301, 43, 47, 20023] 126944 kernel_A_34

private lemma valid_A_35 :
    StateValid 69229355 67108864 4988500758097596545761280 4835703278458516765933568 506189536530164055359908730480088751851790779317380139280331586928640 490684992644583371966167538000107304772828039136770284077242238824631 0 [33554167, 1048573, 262111, 52813, 43, 47, 2503, 3967] 33554168 :=
  checkGrahamMersCut_sound compTreeA skip_A_35 69229355 67108864 4988500758097596545761280 4835703278458516765933568
    72057594037927936 58 hconst_A.1 hconst_A.2.1 hconst_A.2.2.1 hconst_A.2.2.2.1 hconst_A.2.2.2.2.1 hconst_A.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 12 506189536530164055359908730480088751851790779317380139280331586928640 490684992644583371966167538000107304772828039136770284077242238824631 0 [33554167, 1048573, 262111, 52813, 43, 47, 2503, 3967] 33554168 kernel_A_35

private lemma valid_A_36 :
    StateValid 69229355 67108864 4988500758097596545761280 4835703278458516765933568 190433901325446750831851213946880 184603616949807391782145570430293 0 [52813, 8191, 43, 47, 2503, 3967] 52814 :=
  checkGrahamMersCut_sound compTreeA skip_A_36 69229355 67108864 4988500758097596545761280 4835703278458516765933568
    72057594037927936 58 hconst_A.1 hconst_A.2.1 hconst_A.2.2.1 hconst_A.2.2.2.1 hconst_A.2.2.2.2.1 hconst_A.2.2.2.2.2
    (by
      intro n d v3 tops H hs
      unfold skip_A_36 at hs
      cases hm35 : matchState 506189536530164055359908730480088751851790779317380139280331586928640 490684992644583371966167538000107304772828039136770284077242238824631 0 [33554167, 1048573, 262111, 52813, 43, 47, 2503, 3967] 33554168 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm35; exact valid_A_35
      rw [hm35] at hs
      exact Bool.noConfusion hs) 17 190433901325446750831851213946880 184603616949807391782145570430293 0 [52813, 8191, 43, 47, 2503, 3967] 52814 kernel_A_36

private lemma valid_A_37 :
    StateValid 69229355 67108864 4988500758097596545761280 4835703278458516765933568 2236797217627854566252871680 2168306705491857559225832563 0 [16381, 3967, 2503, 47, 43, 3301] 16382 :=
  checkGrahamMersCut_sound compTreeA skip_A_37 69229355 67108864 4988500758097596545761280 4835703278458516765933568
    72057594037927936 58 hconst_A.1 hconst_A.2.1 hconst_A.2.2.1 hconst_A.2.2.2.1 hconst_A.2.2.2.2.1 hconst_A.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 15 2236797217627854566252871680 2168306705491857559225832563 0 [16381, 3967, 2503, 47, 43, 3301] 16382 kernel_A_37

private lemma valid_A_38 :
    StateValid 69229355 67108864 4988500758097596545761280 4835703278458516765933568 132239727231490305556480 128197876327392809425549 0 [7933, 3301, 43, 47, 2503] 7934 :=
  checkGrahamMersCut_sound compTreeA skip_A_38 69229355 67108864 4988500758097596545761280 4835703278458516765933568
    72057594037927936 58 hconst_A.1 hconst_A.2.1 hconst_A.2.2.1 hconst_A.2.2.2.1 hconst_A.2.2.2.2.1 hconst_A.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 16 132239727231490305556480 128197876327392809425549 0 [7933, 3301, 43, 47, 2503] 7934 kernel_A_38

private lemma valid_A_39 :
    StateValid 69229355 67108864 4988500758097596545761280 4835703278458516765933568 1422056256137704311543492727168109529679014133760 1378506086806596503746354859128590238771081977337 0 [572311, 131071, 8191, 47, 127, 7933, 20023, 524287] 572312 :=
  checkGrahamMersCut_sound compTreeA skip_A_39 69229355 67108864 4988500758097596545761280 4835703278458516765933568
    72057594037927936 58 hconst_A.1 hconst_A.2.1 hconst_A.2.2.1 hconst_A.2.2.2.1 hconst_A.2.2.2.2.1 hconst_A.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 16 1422056256137704311543492727168109529679014133760 1378506086806596503746354859128590238771081977337 0 [572311, 131071, 8191, 47, 127, 7933, 20023, 524287] 572312 kernel_A_39

private lemma valid_A_40 :
    StateValid 69229355 67108864 4988500758097596545761280 4835703278458516765933568 2523081906079852008772731585205186071696527851520 2445814926121312785572241124355342612711704605841 0 [1015423, 131071, 8191, 5503, 47, 13, 127, 20023, 524287] 1015424 :=
  checkGrahamMersCut_sound compTreeA skip_A_40 69229355 67108864 4988500758097596545761280 4835703278458516765933568
    72057594037927936 58 hconst_A.1 hconst_A.2.1 hconst_A.2.2.1 hconst_A.2.2.2.1 hconst_A.2.2.2.2.1 hconst_A.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 12 2523081906079852008772731585205186071696527851520 2445814926121312785572241124355342612711704605841 0 [1015423, 131071, 8191, 5503, 47, 13, 127, 20023, 524287] 1015424 kernel_A_40

private lemma valid_A_41 :
    StateValid 69229355 67108864 4988500758097596545761280 4835703278458516765933568 556334879525222643940690779886624038972444353851555840 539294432325486286053403752286392918125948126755740121 0 [1397761, 160183, 7933, 13, 47, 8191, 131071, 524287] 1397762 :=
  checkGrahamMersCut_sound compTreeA skip_A_41 69229355 67108864 4988500758097596545761280 4835703278458516765933568
    72057594037927936 58 hconst_A.1 hconst_A.2.1 hconst_A.2.2.1 hconst_A.2.2.2.1 hconst_A.2.2.2.2.1 hconst_A.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 11 556334879525222643940690779886624038972444353851555840 539294432325486286053403752286392918125948126755740121 0 [1397761, 160183, 7933, 13, 47, 8191, 131071, 524287] 1397762 kernel_A_41

private lemma valid_A_42 :
    StateValid 69229355 67108864 4988500758097596545761280 4835703278458516765933568 398018317514156661821319208768462756157660856320 385827356984124099937974912940333088507941004761 0 [524287, 131071, 8191, 5503, 47, 13, 127, 7933, 160183] 524288 :=
  checkGrahamMersCut_sound compTreeA skip_A_42 69229355 67108864 4988500758097596545761280 4835703278458516765933568
    72057594037927936 58 hconst_A.1 hconst_A.2.1 hconst_A.2.2.1 hconst_A.2.2.2.1 hconst_A.2.2.2.2.1 hconst_A.2.2.2.2.2
    (by
      intro n d v3 tops H hs
      unfold skip_A_42 at hs
      cases hm41 : matchState 556334879525222643940690779886624038972444353851555840 539294432325486286053403752286392918125948126755740121 0 [1397761, 160183, 7933, 13, 47, 8191, 131071, 524287] 1397762 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm41; exact valid_A_41
      rw [hm41] at hs
      exact Bool.noConfusion hs) 14 398018317514156661821319208768462756157660856320 385827356984124099937974912940333088507941004761 0 [524287, 131071, 8191, 5503, 47, 13, 127, 7933, 160183] 524288 kernel_A_42

private lemma valid_A_43 :
    StateValid 69229355 67108864 4988500758097596545761280 4835703278458516765933568 770868972861280468317511055459036876122735247360 747258605135908855133387438602543732215368641369 0 [1015423, 131071, 8191, 5503, 47, 13, 127, 160183] 1015424 :=
  checkGrahamMersCut_sound compTreeA skip_A_43 69229355 67108864 4988500758097596545761280 4835703278458516765933568
    72057594037927936 58 hconst_A.1 hconst_A.2.1 hconst_A.2.2.1 hconst_A.2.2.2.1 hconst_A.2.2.2.2.1 hconst_A.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 13 770868972861280468317511055459036876122735247360 747258605135908855133387438602543732215368641369 0 [1015423, 131071, 8191, 5503, 47, 13, 127, 160183] 1015424 kernel_A_43

private lemma valid_A_44 :
    StateValid 69229355 67108864 4988500758097596545761280 4835703278458516765933568 759159693744958232538832109009671699824640 735908685479754599938535407020073144113703 0 [160183, 7933, 127, 13, 47, 5503, 8191, 131071] 160184 :=
  checkGrahamMersCut_sound compTreeA skip_A_44 69229355 67108864 4988500758097596545761280 4835703278458516765933568
    72057594037927936 58 hconst_A.1 hconst_A.2.1 hconst_A.2.2.1 hconst_A.2.2.2.1 hconst_A.2.2.2.2.1 hconst_A.2.2.2.2.2
    (by
      intro n d v3 tops H hs
      unfold skip_A_44 at hs
      cases hm42 : matchState 398018317514156661821319208768462756157660856320 385827356984124099937974912940333088507941004761 0 [524287, 131071, 8191, 5503, 47, 13, 127, 7933, 160183] 524288 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm42; exact valid_A_42
      rw [hm42] at hs
      cases hm43 : matchState 770868972861280468317511055459036876122735247360 747258605135908855133387438602543732215368641369 0 [1015423, 131071, 8191, 5503, 47, 13, 127, 160183] 1015424 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm43; exact valid_A_43
      rw [hm43] at hs
      exact Bool.noConfusion hs) 15 759159693744958232538832109009671699824640 735908685479754599938535407020073144113703 0 [160183, 7933, 127, 13, 47, 5503, 8191, 131071] 160184 kernel_A_44

private lemma valid_A_45 :
    StateValid 69229355 67108864 4988500758097596545761280 4835703278458516765933568 501520427090820049546981512556156714666975188987412480 486159834396370731592308941971900111847302157842105039 0 [770047, 262111, 20023, 7933, 127, 13, 5503, 131071, 524287] 770048 :=
  checkGrahamMersCut_sound compTreeA skip_A_45 69229355 67108864 4988500758097596545761280 4835703278458516765933568
    72057594037927936 58 hconst_A.1 hconst_A.2.1 hconst_A.2.2.1 hconst_A.2.2.2.1 hconst_A.2.2.2.2.1 hconst_A.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 16 501520427090820049546981512556156714666975188987412480 486159834396370731592308941971900111847302157842105039 0 [770047, 262111, 20023, 7933, 127, 13, 5503, 131071, 524287] 770048 kernel_A_45

private lemma valid_A_46 :
    StateValid 69229355 67108864 4988500758097596545761280 4835703278458516765933568 372738009408765952507287965703487525043225752628101120 361321608918963816193460818481053916074527068161778407 0 [572311, 262111, 20023, 7933, 127, 47, 131071, 524287] 572312 :=
  checkGrahamMersCut_sound compTreeA skip_A_46 69229355 67108864 4988500758097596545761280 4835703278458516765933568
    72057594037927936 58 hconst_A.1 hconst_A.2.1 hconst_A.2.2.1 hconst_A.2.2.2.1 hconst_A.2.2.2.2.1 hconst_A.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 15 372738009408765952507287965703487525043225752628101120 361321608918963816193460818481053916074527068161778407 0 [572311, 262111, 20023, 7933, 127, 47, 131071, 524287] 572312 kernel_A_46

private lemma valid_A_47 :
    StateValid 69229355 67108864 4988500758097596545761280 4835703278458516765933568 682920130065047299173138028469731069914094760089354240 662003846560671812419166835544195634786008082045601901 0 [1048573, 262111, 20023, 7933, 127, 13, 47, 5503, 131071] 1048574 :=
  checkGrahamMersCut_sound compTreeA skip_A_47 69229355 67108864 4988500758097596545761280 4835703278458516765933568
    72057594037927936 58 hconst_A.1 hconst_A.2.1 hconst_A.2.2.1 hconst_A.2.2.2.1 hconst_A.2.2.2.2.1 hconst_A.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 13 682920130065047299173138028469731069914094760089354240 662003846560671812419166835544195634786008082045601901 0 [1048573, 262111, 20023, 7933, 127, 13, 47, 5503, 131071] 1048574 kernel_A_47

private lemma valid_A_48 :
    StateValid 69229355 67108864 4988500758097596545761280 4835703278458516765933568 651284630426700737547505496483539616578414837760 631337872099197492610592524835367337120074693937 0 [524287, 131071, 5503, 47, 13, 127, 7933, 20023, 262111] 524288 :=
  checkGrahamMersCut_sound compTreeA skip_A_48 69229355 67108864 4988500758097596545761280 4835703278458516765933568
    72057594037927936 58 hconst_A.1 hconst_A.2.1 hconst_A.2.2.1 hconst_A.2.2.2.1 hconst_A.2.2.2.2.1 hconst_A.2.2.2.2.2
    (by
      intro n d v3 tops H hs
      unfold skip_A_48 at hs
      cases hm45 : matchState 501520427090820049546981512556156714666975188987412480 486159834396370731592308941971900111847302157842105039 0 [770047, 262111, 20023, 7933, 127, 13, 5503, 131071, 524287] 770048 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm45; exact valid_A_45
      rw [hm45] at hs
      cases hm46 : matchState 372738009408765952507287965703487525043225752628101120 361321608918963816193460818481053916074527068161778407 0 [572311, 262111, 20023, 7933, 127, 47, 131071, 524287] 572312 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm46; exact valid_A_46
      rw [hm46] at hs
      cases hm47 : matchState 682920130065047299173138028469731069914094760089354240 662003846560671812419166835544195634786008082045601901 0 [1048573, 262111, 20023, 7933, 127, 13, 47, 5503, 131071] 1048574 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm47; exact valid_A_47
      rw [hm47] at hs
      exact Bool.noConfusion hs) 17 651284630426700737547505496483539616578414837760 631337872099197492610592524835367337120074693937 0 [524287, 131071, 5503, 47, 13, 127, 7933, 20023, 262111] 524288 kernel_A_48

private lemma valid_A_49 :
    StateValid 69229355 67108864 4988500758097596545761280 4835703278458516765933568 477220731260996679898461346510398691228031847937778269552640 462603778191914063961099816334159247620627952210631458455597 0 [1397761, 524221, 131071, 47, 13, 7933, 20023, 524287] 1397762 :=
  checkGrahamMersCut_sound compTreeA skip_A_49 69229355 67108864 4988500758097596545761280 4835703278458516765933568
    72057594037927936 58 hconst_A.1 hconst_A.2.1 hconst_A.2.2.1 hconst_A.2.2.2.1 hconst_A.2.2.2.2.1 hconst_A.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 12 477220731260996679898461346510398691228031847937778269552640 462603778191914063961099816334159247620627952210631458455597 0 [1397761, 524221, 131071, 47, 13, 7933, 20023, 524287] 1397762 kernel_A_49

private lemma valid_A_50 :
    StateValid 69229355 67108864 4988500758097596545761280 4835703278458516765933568 346683758622688478216760231226042116355669285014452075233280 336064975530843938677336010091482725370561131064306435391571 0 [1015423, 524221, 131071, 5503, 47, 13, 127, 20023, 524287] 1015424 :=
  checkGrahamMersCut_sound compTreeA skip_A_50 69229355 67108864 4988500758097596545761280 4835703278458516765933568
    72057594037927936 58 hconst_A.1 hconst_A.2.1 hconst_A.2.2.1 hconst_A.2.2.2.1 hconst_A.2.2.2.2.1 hconst_A.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 14 346683758622688478216760231226042116355669285014452075233280 336064975530843938677336010091482725370561131064306435391571 0 [1015423, 524221, 131071, 5503, 47, 13, 127, 20023, 524287] 1015424 kernel_A_50

private lemma valid_A_51 :
    StateValid 69229355 67108864 4988500758097596545761280 4835703278458516765933568 509191770477073702380866589613249358397389262364976485498880 493595587948694526985497627548782734944777676448829513082031 0 [1491403, 524221, 131071, 5503, 13, 127, 20023, 524287] 1491404 :=
  checkGrahamMersCut_sound compTreeA skip_A_51 69229355 67108864 4988500758097596545761280 4835703278458516765933568
    72057594037927936 58 hconst_A.1 hconst_A.2.1 hconst_A.2.2.1 hconst_A.2.2.2.1 hconst_A.2.2.2.2.1 hconst_A.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 11 509191770477073702380866589613249358397389262364976485498880 493595587948694526985497627548782734944777676448829513082031 0 [1491403, 524221, 131071, 5503, 13, 127, 20023, 524287] 1491404 kernel_A_51

private lemma valid_A_52 :
    StateValid 69229355 67108864 4988500758097596545761280 4835703278458516765933568 358001756422959225267140763560459360932506583323561458401280 347036318447881938178188057695813779863155942778027474144121 0 [1048573, 524221, 131071, 5503, 47, 13, 127, 7933, 20023] 1048574 :=
  checkGrahamMersCut_sound compTreeA skip_A_52 69229355 67108864 4988500758097596545761280 4835703278458516765933568
    72057594037927936 58 hconst_A.1 hconst_A.2.1 hconst_A.2.2.1 hconst_A.2.2.2.1 hconst_A.2.2.2.2.1 hconst_A.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 15 358001756422959225267140763560459360932506583323561458401280 347036318447881938178188057695813779863155942778027474144121 0 [1048573, 524221, 131071, 5503, 47, 13, 127, 7933, 20023] 1048574 kernel_A_52

private lemma valid_A_53 :
    StateValid 69229355 67108864 4988500758097596545761280 4835703278458516765933568 501457293186958061244235501242091341545393118899077120 486098634044139681674448891293225749508770166885973037 0 [770047, 20023, 7933, 127, 13, 5503, 131071, 524221] 770048 :=
  checkGrahamMersCut_sound compTreeA skip_A_53 69229355 67108864 4988500758097596545761280 4835703278458516765933568
    72057594037927936 58 hconst_A.1 hconst_A.2.1 hconst_A.2.2.1 hconst_A.2.2.2.1 hconst_A.2.2.2.2.1 hconst_A.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 12 501457293186958061244235501242091341545393118899077120 486098634044139681674448891293225749508770166885973037 0 [770047, 20023, 7933, 127, 13, 5503, 131071, 524221] 770048 kernel_A_53

private lemma valid_A_54 :
    StateValid 69229355 67108864 4988500758097596545761280 4835703278458516765933568 407434050714403424760941344759199215005631909105500160 394955021799914246345327904235966768411416016067043373 0 [625663, 20023, 7933, 127, 5503, 131071, 524221] 625664 :=
  checkGrahamMersCut_sound compTreeA skip_A_54 69229355 67108864 4988500758097596545761280 4835703278458516765933568
    72057594037927936 58 hconst_A.1 hconst_A.2.1 hconst_A.2.2.1 hconst_A.2.2.2.1 hconst_A.2.2.2.2.1 hconst_A.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 12 407434050714403424760941344759199215005631909105500160 394955021799914246345327904235966768411416016067043373 0 [625663, 20023, 7933, 127, 5503, 131071, 524221] 625664 kernel_A_54

private lemma valid_A_55 :
    StateValid 69229355 67108864 4988500758097596545761280 4835703278458516765933568 372691087280811510382224105752970957476062565792481280 361276123857940652140434959716637194777869094978200181 0 [572311, 20023, 7933, 127, 47, 131071, 524221] 572312 :=
  checkGrahamMersCut_sound compTreeA skip_A_55 69229355 67108864 4988500758097596545761280 4835703278458516765933568
    72057594037927936 58 hconst_A.1 hconst_A.2.1 hconst_A.2.2.1 hconst_A.2.2.2.1 hconst_A.2.2.2.2.1 hconst_A.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 12 372691087280811510382224105752970957476062565792481280 361276123857940652140434959716637194777869094978200181 0 [572311, 20023, 7933, 127, 47, 131071, 524221] 572312 kernel_A_55

private lemma valid_A_56 :
    StateValid 69229355 67108864 4988500758097596545761280 4835703278458516765933568 651202643454639270856148579364002427829684797440 631258395973414196373012155483010451970814985171 0 [524221, 131071, 5503, 47, 13, 127, 7933, 20023] 524222 :=
  checkGrahamMersCut_sound compTreeA skip_A_56 69229355 67108864 4988500758097596545761280 4835703278458516765933568
    72057594037927936 58 hconst_A.1 hconst_A.2.1 hconst_A.2.2.1 hconst_A.2.2.2.1 hconst_A.2.2.2.2.1 hconst_A.2.2.2.2.2
    (by
      intro n d v3 tops H hs
      unfold skip_A_56 at hs
      cases hm49 : matchState 477220731260996679898461346510398691228031847937778269552640 462603778191914063961099816334159247620627952210631458455597 0 [1397761, 524221, 131071, 47, 13, 7933, 20023, 524287] 1397762 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm49; exact valid_A_49
      rw [hm49] at hs
      cases hm50 : matchState 346683758622688478216760231226042116355669285014452075233280 336064975530843938677336010091482725370561131064306435391571 0 [1015423, 524221, 131071, 5503, 47, 13, 127, 20023, 524287] 1015424 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm50; exact valid_A_50
      rw [hm50] at hs
      cases hm51 : matchState 509191770477073702380866589613249358397389262364976485498880 493595587948694526985497627548782734944777676448829513082031 0 [1491403, 524221, 131071, 5503, 13, 127, 20023, 524287] 1491404 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm51; exact valid_A_51
      rw [hm51] at hs
      cases hm52 : matchState 358001756422959225267140763560459360932506583323561458401280 347036318447881938178188057695813779863155942778027474144121 0 [1048573, 524221, 131071, 5503, 47, 13, 127, 7933, 20023] 1048574 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm52; exact valid_A_52
      rw [hm52] at hs
      cases hm53 : matchState 501457293186958061244235501242091341545393118899077120 486098634044139681674448891293225749508770166885973037 0 [770047, 20023, 7933, 127, 13, 5503, 131071, 524221] 770048 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm53; exact valid_A_53
      rw [hm53] at hs
      cases hm54 : matchState 407434050714403424760941344759199215005631909105500160 394955021799914246345327904235966768411416016067043373 0 [625663, 20023, 7933, 127, 5503, 131071, 524221] 625664 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm54; exact valid_A_54
      rw [hm54] at hs
      cases hm55 : matchState 372691087280811510382224105752970957476062565792481280 361276123857940652140434959716637194777869094978200181 0 [572311, 20023, 7933, 127, 47, 131071, 524221] 572312 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm55; exact valid_A_55
      rw [hm55] at hs
      exact Bool.noConfusion hs) 18 651202643454639270856148579364002427829684797440 631258395973414196373012155483010451970814985171 0 [524221, 131071, 5503, 47, 13, 127, 7933, 20023] 524222 kernel_A_56

private lemma valid_A_57 :
    StateValid 69229355 67108864 4988500758097596545761280 4835703278458516765933568 1242226849416161990256319992987708314091520 1204183723989336933035899278134623473631951 0 [262111, 20023, 7933, 127, 13, 47, 5503, 131071] 262112 :=
  checkGrahamMersCut_sound compTreeA skip_A_57 69229355 67108864 4988500758097596545761280 4835703278458516765933568
    72057594037927936 58 hconst_A.1 hconst_A.2.1 hconst_A.2.2.1 hconst_A.2.2.2.1 hconst_A.2.2.2.2.1 hconst_A.2.2.2.2.2
    (by
      intro n d v3 tops H hs
      unfold skip_A_57 at hs
      cases hm48 : matchState 651284630426700737547505496483539616578414837760 631337872099197492610592524835367337120074693937 0 [524287, 131071, 5503, 47, 13, 127, 7933, 20023, 262111] 524288 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm48; exact valid_A_48
      rw [hm48] at hs
      cases hm56 : matchState 651202643454639270856148579364002427829684797440 631258395973414196373012155483010451970814985171 0 [524221, 131071, 5503, 47, 13, 127, 7933, 20023] 524222 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm56; exact valid_A_56
      rw [hm56] at hs
      exact Bool.noConfusion hs) 11 1242226849416161990256319992987708314091520 1204183723989336933035899278134623473631951 0 [262111, 20023, 7933, 127, 13, 47, 5503, 131071] 262112 kernel_A_57

private lemma valid_A_58 :
    StateValid 69229355 67108864 4988500758097596545761280 4835703278458516765933568 4739297893328660993225491366239272960 4594174696938842448565299732306631441 0 [131071, 8191, 5503, 47, 13, 127, 7933, 20023] 131072 :=
  checkGrahamMersCut_sound compTreeA skip_A_58 69229355 67108864 4988500758097596545761280 4835703278458516765933568
    72057594037927936 58 hconst_A.1 hconst_A.2.1 hconst_A.2.2.1 hconst_A.2.2.2.1 hconst_A.2.2.2.2.1 hconst_A.2.2.2.2.2
    (by
      intro n d v3 tops H hs
      unfold skip_A_58 at hs
      cases hm39 : matchState 1422056256137704311543492727168109529679014133760 1378506086806596503746354859128590238771081977337 0 [572311, 131071, 8191, 47, 127, 7933, 20023, 524287] 572312 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm39; exact valid_A_39
      rw [hm39] at hs
      cases hm40 : matchState 2523081906079852008772731585205186071696527851520 2445814926121312785572241124355342612711704605841 0 [1015423, 131071, 8191, 5503, 47, 13, 127, 20023, 524287] 1015424 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm40; exact valid_A_40
      rw [hm40] at hs
      cases hm44 : matchState 759159693744958232538832109009671699824640 735908685479754599938535407020073144113703 0 [160183, 7933, 127, 13, 47, 5503, 8191, 131071] 160184 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm44; exact valid_A_44
      rw [hm44] at hs
      cases hm57 : matchState 1242226849416161990256319992987708314091520 1204183723989336933035899278134623473631951 0 [262111, 20023, 7933, 127, 13, 47, 5503, 131071] 262112 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm57; exact valid_A_57
      rw [hm57] at hs
      exact Bool.noConfusion hs) 17 4739297893328660993225491366239272960 4594174696938842448565299732306631441 0 [131071, 8191, 5503, 47, 13, 127, 7933, 20023] 131072 kernel_A_58

private lemma valid_A_59 :
    StateValid 69229355 67108864 4988500758097596545761280 4835703278458516765933568 795839265740493293478556091589686316676866375680 771466332310041170187289378289133852858687709483 0 [524221, 160183, 5503, 47, 13, 127, 7933] 524222 :=
  checkGrahamMersCut_sound compTreeA skip_A_59 69229355 67108864 4988500758097596545761280 4835703278458516765933568
    72057594037927936 58 hconst_A.1 hconst_A.2.1 hconst_A.2.2.1 hconst_A.2.2.2.1 hconst_A.2.2.2.2.1 hconst_A.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 15 795839265740493293478556091589686316676866375680 771466332310041170187289378289133852858687709483 0 [524221, 160183, 5503, 47, 13, 127, 7933] 524222 kernel_A_59

private lemma valid_A_60 :
    StateValid 69229355 67108864 4988500758097596545761280 4835703278458516765933568 5791928815803209171591431495740293120 5614580536348655308485747472896927193 0 [160183, 8191, 5503, 47, 13, 127, 7933] 160184 :=
  checkGrahamMersCut_sound compTreeA skip_A_60 69229355 67108864 4988500758097596545761280 4835703278458516765933568
    72057594037927936 58 hconst_A.1 hconst_A.2.1 hconst_A.2.2.1 hconst_A.2.2.2.1 hconst_A.2.2.2.2.1 hconst_A.2.2.2.2.2
    (by
      intro n d v3 tops H hs
      unfold skip_A_60 at hs
      cases hm59 : matchState 795839265740493293478556091589686316676866375680 771466332310041170187289378289133852858687709483 0 [524221, 160183, 5503, 47, 13, 127, 7933] 524222 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm59; exact valid_A_59
      rw [hm59] at hs
      exact Bool.noConfusion hs) 16 5791928815803209171591431495740293120 5614580536348655308485747472896927193 0 [160183, 8191, 5503, 47, 13, 127, 7933] 160184 kernel_A_60

private lemma valid_A_61 :
    StateValid 69229355 67108864 4988500758097596545761280 4835703278458516765933568 29581498238075507964897384202240 28675576356241134145232938219237 0 [16381, 7933, 127, 13, 47, 2503, 5503] 16382 :=
  checkGrahamMersCut_sound compTreeA skip_A_61 69229355 67108864 4988500758097596545761280 4835703278458516765933568
    72057594037927936 58 hconst_A.1 hconst_A.2.1 hconst_A.2.2.1 hconst_A.2.2.2.1 hconst_A.2.2.2.2.1 hconst_A.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 17 29581498238075507964897384202240 28675576356241134145232938219237 0 [16381, 7933, 127, 13, 47, 2503, 5503] 16382 kernel_A_61

private lemma valid_A_62 :
    StateValid 69229355 67108864 4988500758097596545761280 4835703278458516765933568 5047690052239360 4895508988329853 0 [3967, 127, 13, 43, 47, 2503] 3968 :=
  checkGrahamMersCut_sound compTreeA skip_A_62 69229355 67108864 4988500758097596545761280 4835703278458516765933568
    72057594037927936 58 hconst_A.1 hconst_A.2.1 hconst_A.2.2.1 hconst_A.2.2.2.1 hconst_A.2.2.2.2.1 hconst_A.2.2.2.2.2
    (by
      intro n d v3 tops H hs
      unfold skip_A_62 at hs
      cases hm58 : matchState 4739297893328660993225491366239272960 4594174696938842448565299732306631441 0 [131071, 8191, 5503, 47, 13, 127, 7933, 20023] 131072 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm58; exact valid_A_58
      rw [hm58] at hs
      cases hm60 : matchState 5791928815803209171591431495740293120 5614580536348655308485747472896927193 0 [160183, 8191, 5503, 47, 13, 127, 7933] 160184 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm60; exact valid_A_60
      rw [hm60] at hs
      cases hm61 : matchState 29581498238075507964897384202240 28675576356241134145232938219237 0 [16381, 7933, 127, 13, 47, 2503, 5503] 16382 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm61; exact valid_A_61
      rw [hm61] at hs
      exact Bool.noConfusion hs) 16 5047690052239360 4895508988329853 0 [3967, 127, 13, 43, 47, 2503] 3968 kernel_A_62

private lemma valid_A_63 :
    StateValid 69229355 67108864 4988500758097596545761280 4835703278458516765933568 1272099307520 1234058227459 0 [2503, 47, 43, 31, 13, 127] 2504 :=
  checkGrahamMersCut_sound compTreeA skip_A_63 69229355 67108864 4988500758097596545761280 4835703278458516765933568
    72057594037927936 58 hconst_A.1 hconst_A.2.1 hconst_A.2.2.1 hconst_A.2.2.2.1 hconst_A.2.2.2.2.1 hconst_A.2.2.2.2.2
    (by
      intro n d v3 tops H hs
      unfold skip_A_63 at hs
      cases hm33 : matchState 23119397411524444160 22417165027258400977 0 [5503, 2503, 47, 31, 3301] 5504 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm33; exact valid_A_33
      rw [hm33] at hs
      cases hm34 : matchState 347074500766382408133896505917440 336448198738887021483507464303047 0 [126943, 8191, 3301, 43, 47, 20023] 126944 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm34; exact valid_A_34
      rw [hm34] at hs
      cases hm36 : matchState 190433901325446750831851213946880 184603616949807391782145570430293 0 [52813, 8191, 43, 47, 2503, 3967] 52814 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm36; exact valid_A_36
      rw [hm36] at hs
      cases hm37 : matchState 2236797217627854566252871680 2168306705491857559225832563 0 [16381, 3967, 2503, 47, 43, 3301] 16382 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm37; exact valid_A_37
      rw [hm37] at hs
      cases hm38 : matchState 132239727231490305556480 128197876327392809425549 0 [7933, 3301, 43, 47, 2503] 7934 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm38; exact valid_A_38
      rw [hm38] at hs
      cases hm62 : matchState 5047690052239360 4895508988329853 0 [3967, 127, 13, 43, 47, 2503] 3968 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm62; exact valid_A_62
      rw [hm62] at hs
      exact Bool.noConfusion hs) 20 1272099307520 1234058227459 0 [2503, 47, 43, 31, 13, 127] 2504 kernel_A_63

private lemma valid_A_64 :
    StateValid 69229355 67108864 4988500758097596545761280 4835703278458516765933568 508026880 493031653 0 [313, 127, 13, 31, 43, 47] 314 :=
  checkGrahamMersCut_sound compTreeA skip_A_64 69229355 67108864 4988500758097596545761280 4835703278458516765933568
    72057594037927936 58 hconst_A.1 hconst_A.2.1 hconst_A.2.2.1 hconst_A.2.2.2.1 hconst_A.2.2.2.2.1 hconst_A.2.2.2.2.2
    (by
      intro n d v3 tops H hs
      unfold skip_A_64 at hs
      cases hm23 : matchState 4128462151352320 4002076469295493 0 [8191, 313, 127, 13, 43, 47, 991] 8192 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm23; exact valid_A_23
      rw [hm23] at hs
      cases hm24 : matchState 3995416007802880 3873087556111021 0 [7927, 313, 127, 13, 43, 47] 7928 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm24; exact valid_A_24
      rw [hm24] at hs
      cases hm25 : matchState 577199366208027803507952189440 559527410835626492281576921987 0 [253951, 8191, 1663, 47, 43, 127, 2503, 131071] 253952 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm25; exact valid_A_25
      rw [hm25] at hs
      cases hm27 : matchState 1100920421997123343482880 1067209376919814803467389 0 [63487, 2503, 127, 43, 47, 1663, 8191] 63488 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm27; exact valid_A_27
      rw [hm27] at hs
      cases hm30 : matchState 3354375497973760 3252589471671013 0 [3967, 313, 127, 43, 47, 1663] 3968 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm30; exact valid_A_30
      rw [hm30] at hs
      cases hm31 : matchState 4652843432673280 4511973749081317 0 [5503, 313, 127, 31, 47, 1663] 5504 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm31; exact valid_A_31
      rw [hm31] at hs
      cases hm32 : matchState 567974051840 550716356401 0 [1117, 47, 31, 127, 313] 1118 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm32; exact valid_A_32
      rw [hm32] at hs
      cases hm63 : matchState 1272099307520 1234058227459 0 [2503, 47, 43, 31, 13, 127] 2504 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm63; exact valid_A_63
      rw [hm63] at hs
      exact Bool.noConfusion hs) 18 508026880 493031653 0 [313, 127, 13, 31, 43, 47] 314 kernel_A_64

private lemma valid_A_65 :
    StateValid 69229355 67108864 4988500758097596545761280 4835703278458516765933568 16057985962606775347730049925120 15566148974580643854332990298427 0 [1048573, 210943, 991, 43, 47, 79, 127, 131071] 1048574 :=
  checkGrahamMersCut_sound compTreeA skip_A_65 69229355 67108864 4988500758097596545761280 4835703278458516765933568
    72057594037927936 58 hconst_A.1 hconst_A.2.1 hconst_A.2.2.1 hconst_A.2.2.2.1 hconst_A.2.2.2.2.1 hconst_A.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 15 16057985962606775347730049925120 15566148974580643854332990298427 0 [1048573, 210943, 991, 43, 47, 79, 127, 131071] 1048574 kernel_A_65

private lemma valid_A_66 :
    StateValid 69229355 67108864 4988500758097596545761280 4835703278458516765933568 29209362020706549760 28314795054087964777 0 [210943, 991, 43, 47, 79, 127, 131071] 210944 :=
  checkGrahamMersCut_sound compTreeA skip_A_66 69229355 67108864 4988500758097596545761280 4835703278458516765933568
    72057594037927936 58 hconst_A.1 hconst_A.2.1 hconst_A.2.2.1 hconst_A.2.2.2.1 hconst_A.2.2.2.2.1 hconst_A.2.2.2.2.2
    (by
      intro n d v3 tops H hs
      unfold skip_A_66 at hs
      cases hm65 : matchState 16057985962606775347730049925120 15566148974580643854332990298427 0 [1048573, 210943, 991, 43, 47, 79, 127, 131071] 1048574 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm65; exact valid_A_65
      rw [hm65] at hs
      exact Bool.noConfusion hs) 17 29209362020706549760 28314795054087964777 0 [210943, 991, 43, 47, 79, 127, 131071] 210944 kernel_A_66

private lemma valid_A_67 :
    StateValid 69229355 67108864 4988500758097596545761280 4835703278458516765933568 1056440320 1024098409 0 [991, 103, 43, 47, 79, 127] 992 :=
  checkGrahamMersCut_sound compTreeA skip_A_67 69229355 67108864 4988500758097596545761280 4835703278458516765933568
    72057594037927936 58 hconst_A.1 hconst_A.2.1 hconst_A.2.2.1 hconst_A.2.2.2.1 hconst_A.2.2.2.2.1 hconst_A.2.2.2.2.2
    (by
      intro n d v3 tops H hs
      unfold skip_A_67 at hs
      cases hm66 : matchState 29209362020706549760 28314795054087964777 0 [210943, 991, 43, 47, 79, 127, 131071] 210944 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm66; exact valid_A_66
      rw [hm66] at hs
      exact Bool.noConfusion hs) 17 1056440320 1024098409 0 [991, 103, 43, 47, 79, 127] 992 kernel_A_67

private lemma valid_A_68 :
    StateValid 69229355 67108864 4988500758097596545761280 4835703278458516765933568 1314560 1277509 0 [157, 47, 43, 31, 103] 158 :=
  checkGrahamMersCut_sound compTreeA skip_A_68 69229355 67108864 4988500758097596545761280 4835703278458516765933568
    72057594037927936 58 hconst_A.1 hconst_A.2.1 hconst_A.2.2.1 hconst_A.2.2.2.1 hconst_A.2.2.2.2.1 hconst_A.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 19 1314560 1277509 0 [157, 47, 43, 31, 103] 158 kernel_A_68

private lemma valid_A_69 :
    StateValid 69229355 67108864 4988500758097596545761280 4835703278458516765933568 1 1 0 [5, 13, 31, 43, 47] 37 :=
  checkGrahamMersCut_sound compTreeA skip_A_69 69229355 67108864 4988500758097596545761280 4835703278458516765933568
    72057594037927936 58 hconst_A.1 hconst_A.2.1 hconst_A.2.2.1 hconst_A.2.2.2.1 hconst_A.2.2.2.2.1 hconst_A.2.2.2.2.2
    (by
      intro n d v3 tops H hs
      unfold skip_A_69 at hs
      cases hm6 : matchState 4960 4819 0 [79, 13, 43, 47, 61] 80 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm6; exact valid_A_6
      rw [hm6] at hs
      cases hm9 : matchState 6448 6283 0 [103, 5, 43, 47, 61] 104 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm9; exact valid_A_9
      rw [hm9] at hs
      cases hm64 : matchState 508026880 493031653 0 [313, 127, 13, 31, 43, 47] 314 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm64; exact valid_A_64
      rw [hm64] at hs
      cases hm67 : matchState 1056440320 1024098409 0 [991, 103, 43, 47, 79, 127] 992 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm67; exact valid_A_67
      rw [hm67] at hs
      cases hm68 : matchState 1314560 1277509 0 [157, 47, 43, 31, 103] 158 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm68; exact valid_A_68
      rw [hm68] at hs
      exact Bool.noConfusion hs) 16 1 1 0 [5, 13, 31, 43, 47] 37 kernel_A_69


private lemma hconst_B :
    0 < 138240884427 ∧ 0 < 137438953472 ∧ 0 < 159380888471758080882090442752 ∧ 0 < 158456325028528675324526854144 ∧ 1152921504606846976 ≤ 2 ^ (62 - 1) ∧ 1 ≤ 62 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma valid_B_0 :
    StateValid 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144 5849628672 5815808087 0 [15607, 191, 127, 103, 79, 43] 15608 :=
  checkGrahamMersCut_sound compTreeB skip_B_0 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144
    1152921504606846976 62 hconst_B.1 hconst_B.2.1 hconst_B.2.2.1 hconst_B.2.2.2.1 hconst_B.2.2.2.2.1 hconst_B.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 18 5849628672 5815808087 0 [15607, 191, 127, 103, 79, 43] 15608 kernel_B_0

private lemma valid_B_1 :
    StateValid 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144 130892644308907720704 130146794217777069053 0 [10111, 5503, 487, 103, 127, 1531, 8191] 10112 :=
  checkGrahamMersCut_sound compTreeB skip_B_1 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144
    1152921504606846976 62 hconst_B.1 hconst_B.2.1 hconst_B.2.2.1 hconst_B.2.2.2.1 hconst_B.2.2.2.2.1 hconst_B.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 20 130892644308907720704 130146794217777069053 0 [10111, 5503, 487, 103, 127, 1531, 8191] 10112 kernel_B_1

private lemma valid_B_2 :
    StateValid 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144 1580113330176 1571456771453 0 [5503, 487, 79, 103, 127, 1531] 5504 :=
  checkGrahamMersCut_sound compTreeB skip_B_2 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144
    1152921504606846976 62 hconst_B.1 hconst_B.2.1 hconst_B.2.2.1 hconst_B.2.2.2.1 hconst_B.2.2.2.2.1 hconst_B.2.2.2.2.2
    (by
      intro n d v3 tops H hs
      unfold skip_B_2 at hs
      cases hm1 : matchState 130892644308907720704 130146794217777069053 0 [10111, 5503, 487, 103, 127, 1531, 8191] 10112 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm1; exact valid_B_1
      rw [hm1] at hs
      exact Bool.noConfusion hs) 20 1580113330176 1571456771453 0 [5503, 487, 79, 103, 127, 1531] 5504 kernel_B_2

private lemma valid_B_3 :
    StateValid 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144 5381561692962816 5350429364887031 0 [6121, 127, 103, 79, 43, 487] 6122 :=
  checkGrahamMersCut_sound compTreeB skip_B_3 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144
    1152921504606846976 62 hconst_B.1 hconst_B.2.1 hconst_B.2.2.1 hconst_B.2.2.2.1 hconst_B.2.2.2.2.1 hconst_B.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 18 5381561692962816 5350429364887031 0 [6121, 127, 103, 79, 43, 487] 6122 kernel_B_3

private lemma valid_B_4 :
    StateValid 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144 1311622175834052929650526835110313984 1304016336877124669503880422949434097 0 [1048447, 131071, 3061, 127, 103, 43, 631, 1951, 524287] 1048448 :=
  checkGrahamMersCut_sound compTreeB skip_B_4 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144
    1152921504606846976 62 hconst_B.1 hconst_B.2.1 hconst_B.2.2.1 hconst_B.2.2.2.1 hconst_B.2.2.2.2.1 hconst_B.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 13 1311622175834052929650526835110313984 1304016336877124669503880422949434097 0 [1048447, 131071, 3061, 127, 103, 43, 631, 1951, 524287] 1048448 kernel_B_4

private lemma valid_B_5 :
    StateValid 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144 2011158673394430154835050048039944192 1999492101514804296874244347066206833 0 [3995647, 131071, 3061, 127, 43, 631, 8191, 210943] 3995648 :=
  checkGrahamMersCut_sound compTreeB skip_B_5 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144
    1152921504606846976 62 hconst_B.1 hconst_B.2.1 hconst_B.2.2.1 hconst_B.2.2.2.1 hconst_B.2.2.2.2.1 hconst_B.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 12 2011158673394430154835050048039944192 1999492101514804296874244347066206833 0 [3995647, 131071, 3061, 127, 43, 631, 8191, 210943] 3995648 kernel_B_5

private lemma valid_B_6 :
    StateValid 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144 503337299330278882132522696704 500417604837165119159486397839 0 [210943, 8191, 1951, 631, 43, 127, 3061, 131071] 210944 :=
  checkGrahamMersCut_sound compTreeB skip_B_6 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144
    1152921504606846976 62 hconst_B.1 hconst_B.2.1 hconst_B.2.2.1 hconst_B.2.2.2.1 hconst_B.2.2.2.2.1 hconst_B.2.2.2.2.2
    (by
      intro n d v3 tops H hs
      unfold skip_B_6 at hs
      cases hm5 : matchState 2011158673394430154835050048039944192 1999492101514804296874244347066206833 0 [3995647, 131071, 3061, 127, 43, 631, 8191, 210943] 3995648 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm5; exact valid_B_5
      rw [hm5] at hs
      exact Bool.noConfusion hs) 15 503337299330278882132522696704 500417604837165119159486397839 0 [210943, 8191, 1951, 631, 43, 127, 3061, 131071] 210944 kernel_B_6

private lemma valid_B_7 :
    StateValid 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144 1240647796396117088381335240704 1233454680704503792736145954839 0 [519943, 8191, 1951, 43, 127, 3061, 131071] 519944 :=
  checkGrahamMersCut_sound compTreeB skip_B_7 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144
    1152921504606846976 62 hconst_B.1 hconst_B.2.1 hconst_B.2.2.1 hconst_B.2.2.2.1 hconst_B.2.2.2.2.1 hconst_B.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 13 1240647796396117088381335240704 1233454680704503792736145954839 0 [519943, 8191, 1951, 43, 127, 3061, 131071] 519944 kernel_B_7

private lemma valid_B_8 :
    StateValid 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144 3840158838884573990879232 3817912466046380352324209 0 [210943, 3061, 127, 43, 631, 1951, 8191] 210944 :=
  checkGrahamMersCut_sound compTreeB skip_B_8 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144
    1152921504606846976 62 hconst_B.1 hconst_B.2.1 hconst_B.2.2.1 hconst_B.2.2.2.1 hconst_B.2.2.2.2.1 hconst_B.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 12 3840158838884573990879232 3817912466046380352324209 0 [210943, 3061, 127, 43, 631, 1951, 8191] 210944 kernel_B_8

private lemma valid_B_9 :
    StateValid 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144 18204636485913673728 18099261250889483663 0 [8191, 1951, 631, 43, 103, 127, 3061] 8192 :=
  checkGrahamMersCut_sound compTreeB skip_B_9 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144
    1152921504606846976 62 hconst_B.1 hconst_B.2.1 hconst_B.2.2.1 hconst_B.2.2.2.1 hconst_B.2.2.2.2.1 hconst_B.2.2.2.2.2
    (by
      intro n d v3 tops H hs
      unfold skip_B_9 at hs
      cases hm4 : matchState 1311622175834052929650526835110313984 1304016336877124669503880422949434097 0 [1048447, 131071, 3061, 127, 103, 43, 631, 1951, 524287] 1048448 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm4; exact valid_B_4
      rw [hm4] at hs
      cases hm6 : matchState 503337299330278882132522696704 500417604837165119159486397839 0 [210943, 8191, 1951, 631, 43, 127, 3061, 131071] 210944 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm6; exact valid_B_6
      rw [hm6] at hs
      cases hm7 : matchState 1240647796396117088381335240704 1233454680704503792736145954839 0 [519943, 8191, 1951, 43, 127, 3061, 131071] 519944 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm7; exact valid_B_7
      rw [hm7] at hs
      cases hm8 : matchState 3840158838884573990879232 3817912466046380352324209 0 [210943, 3061, 127, 43, 631, 1951, 8191] 210944 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm8; exact valid_B_8
      rw [hm8] at hs
      exact Bool.noConfusion hs) 18 18204636485913673728 18099261250889483663 0 [8191, 1951, 631, 43, 103, 127, 3061] 8192 kernel_B_9

private lemma valid_B_10 :
    StateValid 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144 133185728919970322827909246241244648984037431311518938288881664 132413146368558049900293163822770964665233777831349300211751999 0 [4194271, 524221, 631, 127, 1531, 5503, 13183, 499423, 524287] 4194272 :=
  checkGrahamMersCut_sound compTreeB skip_B_10 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144
    1152921504606846976 62 hconst_B.1 hconst_B.2.1 hconst_B.2.2.1 hconst_B.2.2.2.1 hconst_B.2.2.2.2.1 hconst_B.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 14 133185728919970322827909246241244648984037431311518938288881664 132413146368558049900293163822770964665233777831349300211751999 0 [4194271, 524221, 631, 127, 1531, 5503, 13183, 499423, 524287] 4194272 kernel_B_10

private lemma valid_B_11 :
    StateValid 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144 60566319486585905128205075764296017470501498650624 60215116145239474842749360379185904803365066248287 0 [524221, 631, 127, 1531, 5503, 13183, 131071, 499423] 524222 :=
  checkGrahamMersCut_sound compTreeB skip_B_11 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144
    1152921504606846976 62 hconst_B.1 hconst_B.2.1 hconst_B.2.2.1 hconst_B.2.2.2.1 hconst_B.2.2.2.2.1 hconst_B.2.2.2.2.2
    (by
      intro n d v3 tops H hs
      unfold skip_B_11 at hs
      cases hm10 : matchState 133185728919970322827909246241244648984037431311518938288881664 132413146368558049900293163822770964665233777831349300211751999 0 [4194271, 524221, 631, 127, 1531, 5503, 13183, 499423, 524287] 4194272 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm10; exact valid_B_10
      rw [hm10] at hs
      exact Bool.noConfusion hs) 17 60566319486585905128205075764296017470501498650624 60215116145239474842749360379185904803365066248287 0 [524221, 631, 127, 1531, 5503, 13183, 131071, 499423] 524222 kernel_B_11

private lemma valid_B_12 :
    StateValid 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144 86380198199915230165757243026537893580505088 85879362252114932027394781326242146957681259 0 [499423, 131071, 13183, 5503, 127, 631, 8191, 195967] 499424 :=
  checkGrahamMersCut_sound compTreeB skip_B_12 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144
    1152921504606846976 62 hconst_B.1 hconst_B.2.1 hconst_B.2.2.1 hconst_B.2.2.2.1 hconst_B.2.2.2.2.1 hconst_B.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 20 86380198199915230165757243026537893580505088 85879362252114932027394781326242146957681259 0 [499423, 131071, 13183, 5503, 127, 631, 8191, 195967] 499424 kernel_B_12

private lemma valid_B_13 :
    StateValid 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144 172959645911920993315814304131435200512 171957163070413120796188364024568646133 0 [195967, 15607, 8191, 631, 127, 5503, 13183, 131071] 195968 :=
  checkGrahamMersCut_sound compTreeB skip_B_13 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144
    1152921504606846976 62 hconst_B.1 hconst_B.2.1 hconst_B.2.2.1 hconst_B.2.2.2.1 hconst_B.2.2.2.2.1 hconst_B.2.2.2.2.2
    (by
      intro n d v3 tops H hs
      unfold skip_B_13 at hs
      cases hm12 : matchState 86380198199915230165757243026537893580505088 85879362252114932027394781326242146957681259 0 [499423, 131071, 13183, 5503, 127, 631, 8191, 195967] 499424 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm12; exact valid_B_12
      rw [hm12] at hs
      exact Bool.noConfusion hs) 14 172959645911920993315814304131435200512 171957163070413120796188364024568646133 0 [195967, 15607, 8191, 631, 127, 5503, 13183, 131071] 195968 kernel_B_13

private lemma valid_B_14 :
    StateValid 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144 6733637005262830898849513472 6694693743534773049552004469 0 [15607, 8191, 631, 127, 1531, 5503, 13183] 15608 :=
  checkGrahamMersCut_sound compTreeB skip_B_14 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144
    1152921504606846976 62 hconst_B.1 hconst_B.2.1 hconst_B.2.2.1 hconst_B.2.2.2.1 hconst_B.2.2.2.2.1 hconst_B.2.2.2.2.2
    (by
      intro n d v3 tops H hs
      unfold skip_B_14 at hs
      cases hm11 : matchState 60566319486585905128205075764296017470501498650624 60215116145239474842749360379185904803365066248287 0 [524221, 631, 127, 1531, 5503, 13183, 131071, 499423] 524222 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm11; exact valid_B_11
      rw [hm11] at hs
      cases hm13 : matchState 172959645911920993315814304131435200512 171957163070413120796188364024568646133 0 [195967, 15607, 8191, 631, 127, 5503, 13183, 131071] 195968 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm13; exact valid_B_13
      rw [hm13] at hs
      exact Bool.noConfusion hs) 23 6733637005262830898849513472 6694693743534773049552004469 0 [15607, 8191, 631, 127, 1531, 5503, 13183] 15608 kernel_B_14

private lemma valid_B_15 :
    StateValid 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144 267563683044478180776741150491200913792932878217782501102845952 266011575077653309196980831415541670831728376461527814304086983 0 [4534471, 524287, 16381, 631, 127, 48991, 499423, 4194271] 4534472 :=
  checkGrahamMersCut_sound compTreeB skip_B_15 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144
    1152921504606846976 62 hconst_B.1 hconst_B.2.1 hconst_B.2.2.1 hconst_B.2.2.2.1 hconst_B.2.2.2.2.1 hconst_B.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 14 267563683044478180776741150491200913792932878217782501102845952 266011575077653309196980831415541670831728376461527814304086983 0 [4534471, 524287, 16381, 631, 127, 48991, 499423, 4194271] 4534472 kernel_B_15

private lemma valid_B_16 :
    StateValid 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144 13362060932318430064904503296 13285282790306697849452324123 0 [26161, 8191, 631, 1531, 5503, 15607] 26162 :=
  checkGrahamMersCut_sound compTreeB skip_B_16 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144
    1152921504606846976 62 hconst_B.1 hconst_B.2.1 hconst_B.2.2.1 hconst_B.2.2.2.1 hconst_B.2.2.2.2.1 hconst_B.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 21 13362060932318430064904503296 13285282790306697849452324123 0 [26161, 8191, 631, 1531, 5503, 15607] 26162 kernel_B_16

private lemma valid_B_17 :
    StateValid 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144 510743098093357926187008 507827789087064632447243 0 [15607, 5503, 1531, 127, 103, 631, 8191] 15608 :=
  checkGrahamMersCut_sound compTreeB skip_B_17 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144
    1152921504606846976 62 hconst_B.1 hconst_B.2.1 hconst_B.2.2.1 hconst_B.2.2.2.1 hconst_B.2.2.2.2.1 hconst_B.2.2.2.2.2
    (by
      intro n d v3 tops H hs
      unfold skip_B_17 at hs
      cases hm15 : matchState 267563683044478180776741150491200913792932878217782501102845952 266011575077653309196980831415541670831728376461527814304086983 0 [4534471, 524287, 16381, 631, 127, 48991, 499423, 4194271] 4534472 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm15; exact valid_B_15
      rw [hm15] at hs
      cases hm16 : matchState 13362060932318430064904503296 13285282790306697849452324123 0 [26161, 8191, 631, 1531, 5503, 15607] 26162 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm16; exact valid_B_16
      rw [hm16] at hs
      exact Bool.noConfusion hs) 22 510743098093357926187008 507827789087064632447243 0 [15607, 5503, 1531, 127, 103, 631, 8191] 15608 kernel_B_17

private lemma valid_B_18 :
    StateValid 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144 1742490217010011457599451094200045895942144 1732401224317166649427589876604359928509417 0 [262111, 13183, 5503, 127, 61, 631, 12241, 131071] 262112 :=
  checkGrahamMersCut_sound compTreeB skip_B_18 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144
    1152921504606846976 62 hconst_B.1 hconst_B.2.1 hconst_B.2.2.1 hconst_B.2.2.2.1 hconst_B.2.2.2.2.1 hconst_B.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 22 1742490217010011457599451094200045895942144 1732401224317166649427589876604359928509417 0 [262111, 13183, 5503, 127, 61, 631, 12241, 131071] 262112 kernel_B_18

private lemma valid_B_19 :
    StateValid 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144 500196181254491743872610950577794562548228554599871721504768 497295093164801210234712932033126136896783812225969371203201 0 [1397761, 524287, 97927, 631, 61, 13183, 131071, 1048447] 1397762 :=
  checkGrahamMersCut_sound compTreeB skip_B_19 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144
    1152921504606846976 62 hconst_B.1 hconst_B.2.1 hconst_B.2.2.1 hconst_B.2.2.2.1 hconst_B.2.2.2.2.1 hconst_B.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 17 500196181254491743872610950577794562548228554599871721504768 497295093164801210234712932033126136896783812225969371203201 0 [1397761, 524287, 97927, 631, 61, 13183, 131071, 1048447] 1397762 kernel_B_19

private lemma valid_B_20 :
    StateValid 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144 651014001538870414249630107560211262734336 647240499993160067599206419594122927763969 0 [131071, 13183, 8191, 5503, 127, 61, 631, 97927] 131072 :=
  checkGrahamMersCut_sound compTreeB skip_B_20 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144
    1152921504606846976 62 hconst_B.1 hconst_B.2.1 hconst_B.2.2.1 hconst_B.2.2.2.1 hconst_B.2.2.2.2.1 hconst_B.2.2.2.2.2
    (by
      intro n d v3 tops H hs
      unfold skip_B_20 at hs
      cases hm19 : matchState 500196181254491743872610950577794562548228554599871721504768 497295093164801210234712932033126136896783812225969371203201 0 [1397761, 524287, 97927, 631, 61, 13183, 131071, 1048447] 1397762 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm19; exact valid_B_19
      rw [hm19] at hs
      exact Bool.noConfusion hs) 18 651014001538870414249630107560211262734336 647240499993160067599206419594122927763969 0 [131071, 13183, 8191, 5503, 127, 61, 631, 97927] 131072 kernel_B_20

private lemma valid_B_21 :
    StateValid 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144 59605985830870139941990994804736 59262216475460193422992659401747 0 [15493, 8191, 5503, 103, 631, 12241] 15494 :=
  checkGrahamMersCut_sound compTreeB skip_B_21 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144
    1152921504606846976 62 hconst_B.1 hconst_B.2.1 hconst_B.2.2.1 hconst_B.2.2.2.1 hconst_B.2.2.2.2.1 hconst_B.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 12 59605985830870139941990994804736 59262216475460193422992659401747 0 [15493, 8191, 5503, 103, 631, 12241] 15494 kernel_B_21

private lemma valid_B_22 :
    StateValid 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144 94183151227014506651595684446208 93642181729538565493337849016599 0 [24481, 8191, 5503, 127, 103, 61, 631] 24482 :=
  checkGrahamMersCut_sound compTreeB skip_B_22 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144
    1152921504606846976 62 hconst_B.1 hconst_B.2.1 hconst_B.2.2.1 hconst_B.2.2.2.1 hconst_B.2.2.2.2.1 hconst_B.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 13 94183151227014506651595684446208 93642181729538565493337849016599 0 [24481, 8191, 5503, 127, 103, 61, 631] 24482 kernel_B_22

private lemma valid_B_23 :
    StateValid 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144 4143059236479543298372927488 4119454627650973375308902777 0 [13183, 6121, 631, 61, 127, 5503, 8191] 13184 :=
  checkGrahamMersCut_sound compTreeB skip_B_23 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144
    1152921504606846976 62 hconst_B.1 hconst_B.2.1 hconst_B.2.2.1 hconst_B.2.2.2.1 hconst_B.2.2.2.2.1 hconst_B.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 18 4143059236479543298372927488 4119454627650973375308902777 0 [13183, 6121, 631, 61, 127, 5503, 8191] 13184 kernel_B_23

private lemma valid_B_24 :
    StateValid 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144 314249031893169242898432 312482335405520243898119 0 [8191, 5503, 127, 103, 61, 631, 6121] 8192 :=
  checkGrahamMersCut_sound compTreeB skip_B_24 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144
    1152921504606846976 62 hconst_B.1 hconst_B.2.1 hconst_B.2.2.1 hconst_B.2.2.2.1 hconst_B.2.2.2.2.1 hconst_B.2.2.2.2.2
    (by
      intro n d v3 tops H hs
      unfold skip_B_24 at hs
      cases hm18 : matchState 1742490217010011457599451094200045895942144 1732401224317166649427589876604359928509417 0 [262111, 13183, 5503, 127, 61, 631, 12241, 131071] 262112 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm18; exact valid_B_18
      rw [hm18] at hs
      cases hm20 : matchState 651014001538870414249630107560211262734336 647240499993160067599206419594122927763969 0 [131071, 13183, 8191, 5503, 127, 61, 631, 97927] 131072 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm20; exact valid_B_20
      rw [hm20] at hs
      cases hm21 : matchState 59605985830870139941990994804736 59262216475460193422992659401747 0 [15493, 8191, 5503, 103, 631, 12241] 15494 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm21; exact valid_B_21
      rw [hm21] at hs
      cases hm22 : matchState 94183151227014506651595684446208 93642181729538565493337849016599 0 [24481, 8191, 5503, 127, 103, 61, 631] 24482 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm22; exact valid_B_22
      rw [hm22] at hs
      cases hm23 : matchState 4143059236479543298372927488 4119454627650973375308902777 0 [13183, 6121, 631, 61, 127, 5503, 8191] 13184 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm23; exact valid_B_23
      rw [hm23] at hs
      exact Bool.noConfusion hs) 19 314249031893169242898432 312482335405520243898119 0 [8191, 5503, 127, 103, 61, 631, 6121] 8192 kernel_B_24

private lemma valid_B_25 :
    StateValid 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144 199974912 198896879 0 [823, 383, 127, 61, 43, 631] 824 :=
  checkGrahamMersCut_sound compTreeB skip_B_25 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144
    1152921504606846976 62 hconst_B.1 hconst_B.2.1 hconst_B.2.2.1 hconst_B.2.2.2.1 hconst_B.2.2.2.2.1 hconst_B.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 16 199974912 198896879 0 [823, 383, 127, 61, 43, 631] 824 kernel_B_25

private lemma valid_B_26 :
    StateValid 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144 242688 241673 0 [631, 43, 61, 103, 127, 383] 632 :=
  checkGrahamMersCut_sound compTreeB skip_B_26 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144
    1152921504606846976 62 hconst_B.1 hconst_B.2.1 hconst_B.2.2.1 hconst_B.2.2.2.1 hconst_B.2.2.2.2.1 hconst_B.2.2.2.2.2
    (by
      intro n d v3 tops H hs
      unfold skip_B_26 at hs
      cases hm9 : matchState 18204636485913673728 18099261250889483663 0 [8191, 1951, 631, 43, 103, 127, 3061] 8192 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm9; exact valid_B_9
      rw [hm9] at hs
      cases hm14 : matchState 6733637005262830898849513472 6694693743534773049552004469 0 [15607, 8191, 631, 127, 1531, 5503, 13183] 15608 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm14; exact valid_B_14
      rw [hm14] at hs
      cases hm17 : matchState 510743098093357926187008 507827789087064632447243 0 [15607, 5503, 1531, 127, 103, 631, 8191] 15608 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm17; exact valid_B_17
      rw [hm17] at hs
      cases hm24 : matchState 314249031893169242898432 312482335405520243898119 0 [8191, 5503, 127, 103, 61, 631, 6121] 8192 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm24; exact valid_B_24
      rw [hm24] at hs
      cases hm25 : matchState 199974912 198896879 0 [823, 383, 127, 61, 43, 631] 824 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm25; exact valid_B_25
      rw [hm25] at hs
      exact Bool.noConfusion hs) 24 242688 241673 0 [631, 43, 61, 103, 127, 383] 632 kernel_B_26

private lemma valid_B_27 :
    StateValid 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144 671308151328959209861823954213932153643824862749261824 667414336699283169701965586438682969365231635777862387 0 [1048573, 499423, 127, 79, 823, 5503, 12241, 131071] 1048574 :=
  checkGrahamMersCut_sound compTreeB skip_B_27 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144
    1152921504606846976 62 hconst_B.1 hconst_B.2.1 hconst_B.2.2.1 hconst_B.2.2.2.1 hconst_B.2.2.2.2.1 hconst_B.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 15 671308151328959209861823954213932153643824862749261824 667414336699283169701965586438682969365231635777862387 0 [1048573, 499423, 127, 79, 823, 5503, 12241, 131071] 1048574 kernel_B_27

private lemma valid_B_28 :
    StateValid 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144 1221104742853796874487189445959470758756352 1214025395148151711850631991226433736326737 0 [499423, 127, 79, 823, 5503, 12241, 131071] 499424 :=
  checkGrahamMersCut_sound compTreeB skip_B_28 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144
    1152921504606846976 62 hconst_B.1 hconst_B.2.1 hconst_B.2.2.1 hconst_B.2.2.2.1 hconst_B.2.2.2.2.1 hconst_B.2.2.2.2.2
    (by
      intro n d v3 tops H hs
      unfold skip_B_28 at hs
      cases hm27 : matchState 671308151328959209861823954213932153643824862749261824 667414336699283169701965586438682969365231635777862387 0 [1048573, 499423, 127, 79, 823, 5503, 12241, 131071] 1048574 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm27; exact valid_B_27
      rw [hm27] at hs
      exact Bool.noConfusion hs) 17 1221104742853796874487189445959470758756352 1214025395148151711850631991226433736326737 0 [499423, 127, 79, 823, 5503, 12241, 131071] 499424 kernel_B_28

private lemma valid_B_29 :
    StateValid 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144 1195160762565491770521550848 1188319404999034262307035927 0 [12241, 5503, 1951, 823, 79, 127] 12242 :=
  checkGrahamMersCut_sound compTreeB skip_B_29 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144
    1152921504606846976 62 hconst_B.1 hconst_B.2.1 hconst_B.2.2.1 hconst_B.2.2.2.1 hconst_B.2.2.2.2.1 hconst_B.2.2.2.2.2
    (by
      intro n d v3 tops H hs
      unfold skip_B_29 at hs
      cases hm28 : matchState 1221104742853796874487189445959470758756352 1214025395148151711850631991226433736326737 0 [499423, 127, 79, 823, 5503, 12241, 131071] 499424 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm28; exact valid_B_28
      rw [hm28] at hs
      exact Bool.noConfusion hs) 20 1195160762565491770521550848 1188319404999034262307035927 0 [12241, 5503, 1951, 823, 79, 127] 12242 kernel_B_29

private lemma valid_B_30 :
    StateValid 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144 32774113389999447999500522329523086811055679850151936 32584031417073261375266081132300078005125565477055033 0 [1048573, 131071, 15607, 127, 79, 43, 823, 12241, 16381] 1048574 :=
  checkGrahamMersCut_sound compTreeB skip_B_30 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144
    1152921504606846976 62 hconst_B.1 hconst_B.2.1 hconst_B.2.2.1 hconst_B.2.2.2.1 hconst_B.2.2.2.2.1 hconst_B.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 14 32774113389999447999500522329523086811055679850151936 32584031417073261375266081132300078005125565477055033 0 [1048573, 131071, 15607, 127, 79, 43, 823, 12241, 16381] 1048574 kernel_B_30

private lemma valid_B_31 :
    StateValid 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144 23352255067652865534821975678333030854752731136 23216824760050499751866973276841639343515009613 0 [391711, 16381, 823, 43, 79, 127, 15607, 131071] 391712 :=
  checkGrahamMersCut_sound compTreeB skip_B_31 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144
    1152921504606846976 62 hconst_B.1 hconst_B.2.1 hconst_B.2.2.1 hconst_B.2.2.2.1 hconst_B.2.2.2.2.1 hconst_B.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 13 23352255067652865534821975678333030854752731136 23216824760050499751866973276841639343515009613 0 [391711, 16381, 823, 43, 79, 127, 15607, 131071] 391712 kernel_B_31

private lemma valid_B_32 :
    StateValid 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144 33717054442671372344176312659049933056544804077305856 33521502823088080840636273175143068212492949056370323 0 [1132447, 131071, 127, 79, 12241, 16381, 499423] 1132448 :=
  checkGrahamMersCut_sound compTreeB skip_B_32 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144
    1152921504606846976 62 hconst_B.1 hconst_B.2.1 hconst_B.2.2.1 hconst_B.2.2.2.1 hconst_B.2.2.2.2.1 hconst_B.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 11 33717054442671372344176312659049933056544804077305856 33521502823088080840636273175143068212492949056370323 0 [1132447, 131071, 127, 79, 12241, 16381, 499423] 1132448 kernel_B_32

private lemma valid_B_33 :
    StateValid 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144 29773600591525061057263832563658492978525110272 29600946289837918101806330163922080426274208909 0 [499423, 16381, 12241, 823, 43, 79, 127, 131071] 499424 :=
  checkGrahamMersCut_sound compTreeB skip_B_33 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144
    1152921504606846976 62 hconst_B.1 hconst_B.2.1 hconst_B.2.2.1 hconst_B.2.2.2.1 hconst_B.2.2.2.2.1 hconst_B.2.2.2.2.2
    (by
      intro n d v3 tops H hs
      unfold skip_B_33 at hs
      cases hm32 : matchState 33717054442671372344176312659049933056544804077305856 33521502823088080840636273175143068212492949056370323 0 [1132447, 131071, 127, 79, 12241, 16381, 499423] 1132448 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm32; exact valid_B_32
      rw [hm32] at hs
      exact Bool.noConfusion hs) 15 29773600591525061057263832563658492978525110272 29600946289837918101806330163922080426274208909 0 [499423, 16381, 12241, 823, 43, 79, 127, 131071] 499424 kernel_B_33

private lemma valid_B_34 :
    StateValid 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144 59615878675284049339366615468336509616128 59270290494906958834107220059793162161683 0 [131071, 15607, 127, 79, 43, 823, 12241, 16381] 131072 :=
  checkGrahamMersCut_sound compTreeB skip_B_34 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144
    1152921504606846976 62 hconst_B.1 hconst_B.2.1 hconst_B.2.2.1 hconst_B.2.2.2.1 hconst_B.2.2.2.2.1 hconst_B.2.2.2.2.2
    (by
      intro n d v3 tops H hs
      unfold skip_B_34 at hs
      cases hm30 : matchState 32774113389999447999500522329523086811055679850151936 32584031417073261375266081132300078005125565477055033 0 [1048573, 131071, 15607, 127, 79, 43, 823, 12241, 16381] 1048574 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm30; exact valid_B_30
      rw [hm30] at hs
      cases hm31 : matchState 23352255067652865534821975678333030854752731136 23216824760050499751866973276841639343515009613 0 [391711, 16381, 823, 43, 79, 127, 15607, 131071] 391712 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm31; exact valid_B_31
      rw [hm31] at hs
      cases hm33 : matchState 29773600591525061057263832563658492978525110272 29600946289837918101806330163922080426274208909 0 [499423, 16381, 12241, 823, 43, 79, 127, 131071] 499424 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm33; exact valid_B_33
      rw [hm33] at hs
      exact Bool.noConfusion hs) 15 59615878675284049339366615468336509616128 59270290494906958834107220059793162161683 0 [131071, 15607, 127, 79, 43, 823, 12241, 16381] 131072 kernel_B_34

private lemma valid_B_35 :
    StateValid 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144 27764195991995825941284265132032 27605144995954757050951485818033 0 [15607, 8191, 127, 79, 43, 823, 12241] 15608 :=
  checkGrahamMersCut_sound compTreeB skip_B_35 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144
    1152921504606846976 62 hconst_B.1 hconst_B.2.1 hconst_B.2.2.1 hconst_B.2.2.2.1 hconst_B.2.2.2.2.1 hconst_B.2.2.2.2.2
    (by
      intro n d v3 tops H hs
      unfold skip_B_35 at hs
      cases hm34 : matchState 59615878675284049339366615468336509616128 59270290494906958834107220059793162161683 0 [131071, 15607, 127, 79, 43, 823, 12241, 16381] 131072 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm34; exact valid_B_34
      rw [hm34] at hs
      exact Bool.noConfusion hs) 19 27764195991995825941284265132032 27605144995954757050951485818033 0 [15607, 8191, 127, 79, 43, 823, 12241] 15608 kernel_B_35

private lemma valid_B_36 :
    StateValid 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144 120509440147996969795584 119833541095554992949857 0 [6793, 127, 823, 1951, 6121] 6794 :=
  checkGrahamMersCut_sound compTreeB skip_B_36 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144
    1152921504606846976 62 hconst_B.1 hconst_B.2.1 hconst_B.2.2.1 hconst_B.2.2.2.1 hconst_B.2.2.2.2.1 hconst_B.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 18 120509440147996969795584 119833541095554992949857 0 [6793, 127, 823, 1951, 6121] 6794 kernel_B_36

private lemma valid_B_37 :
    StateValid 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144 316416 315209 0 [823, 43, 61, 79, 127, 383] 824 :=
  checkGrahamMersCut_sound compTreeB skip_B_37 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144
    1152921504606846976 62 hconst_B.1 hconst_B.2.1 hconst_B.2.2.1 hconst_B.2.2.2.1 hconst_B.2.2.2.2.1 hconst_B.2.2.2.2.2
    (by
      intro n d v3 tops H hs
      unfold skip_B_37 at hs
      cases hm29 : matchState 1195160762565491770521550848 1188319404999034262307035927 0 [12241, 5503, 1951, 823, 79, 127] 12242 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm29; exact valid_B_29
      rw [hm29] at hs
      cases hm35 : matchState 27764195991995825941284265132032 27605144995954757050951485818033 0 [15607, 8191, 127, 79, 43, 823, 12241] 15608 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm35; exact valid_B_35
      rw [hm35] at hs
      cases hm36 : matchState 120509440147996969795584 119833541095554992949857 0 [6793, 127, 823, 1951, 6121] 6794 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm36; exact valid_B_36
      rw [hm36] at hs
      exact Bool.noConfusion hs) 19 316416 315209 0 [823, 43, 61, 79, 127, 383] 824 kernel_B_37

private lemma valid_B_38 :
    StateValid 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144 384 383 0 [383, 127, 103, 79, 61, 43] 384 :=
  checkGrahamMersCut_sound compTreeB skip_B_38 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144
    1152921504606846976 62 hconst_B.1 hconst_B.2.1 hconst_B.2.2.1 hconst_B.2.2.2.1 hconst_B.2.2.2.2.1 hconst_B.2.2.2.2.2
    (by
      intro n d v3 tops H hs
      unfold skip_B_38 at hs
      cases hm2 : matchState 1580113330176 1571456771453 0 [5503, 487, 79, 103, 127, 1531] 5504 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm2; exact valid_B_2
      rw [hm2] at hs
      cases hm3 : matchState 5381561692962816 5350429364887031 0 [6121, 127, 103, 79, 43, 487] 6122 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm3; exact valid_B_3
      rw [hm3] at hs
      cases hm26 : matchState 242688 241673 0 [631, 43, 61, 103, 127, 383] 632 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm26; exact valid_B_26
      rw [hm26] at hs
      cases hm37 : matchState 316416 315209 0 [823, 43, 61, 79, 127, 383] 824 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm37; exact valid_B_37
      rw [hm37] at hs
      exact Bool.noConfusion hs) 18 384 383 0 [383, 127, 103, 79, 61, 43] 384 kernel_B_38

private lemma valid_B_39 :
    StateValid 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144 488 487 1 [487, 127, 103, 79, 43] 488 :=
  checkGrahamMersCut_sound compTreeB skip_B_39 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144
    1152921504606846976 62 hconst_B.1 hconst_B.2.1 hconst_B.2.2.1 hconst_B.2.2.2.1 hconst_B.2.2.2.2.1 hconst_B.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 17 488 487 1 [487, 127, 103, 79, 43] 488 kernel_B_39

private lemma valid_B_40 :
    StateValid 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144 55690817905360896 55369112734423931 0 [16381, 1951, 257, 127, 79, 823] 16382 :=
  checkGrahamMersCut_sound compTreeB skip_B_40 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144
    1152921504606846976 62 hconst_B.1 hconst_B.2.1 hconst_B.2.2.1 hconst_B.2.2.2.1 hconst_B.2.2.2.2.1 hconst_B.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 15 55690817905360896 55369112734423931 0 [16381, 1951, 257, 127, 79, 823] 16382 kernel_B_40

private lemma valid_B_41 :
    StateValid 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144 414979584 412657961 0 [1951, 257, 127, 79, 823] 1952 :=
  checkGrahamMersCut_sound compTreeB skip_B_41 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144
    1152921504606846976 62 hconst_B.1 hconst_B.2.1 hconst_B.2.2.1 hconst_B.2.2.2.1 hconst_B.2.2.2.2.1 hconst_B.2.2.2.2.2
    (by
      intro n d v3 tops H hs
      unfold skip_B_41 at hs
      cases hm40 : matchState 55690817905360896 55369112734423931 0 [16381, 1951, 257, 127, 79, 823] 16382 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm40; exact valid_B_40
      rw [hm40] at hs
      exact Bool.noConfusion hs) 17 414979584 412657961 0 [1951, 257, 127, 79, 823] 1952 kernel_B_41

private lemma valid_B_42 :
    StateValid 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144 258 257 0 [257, 127, 103, 79, 61] 258 :=
  checkGrahamMersCut_sound compTreeB skip_B_42 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144
    1152921504606846976 62 hconst_B.1 hconst_B.2.1 hconst_B.2.2.1 hconst_B.2.2.2.1 hconst_B.2.2.2.2.1 hconst_B.2.2.2.2.2
    (by
      intro n d v3 tops H hs
      unfold skip_B_42 at hs
      cases hm41 : matchState 414979584 412657961 0 [1951, 257, 127, 79, 823] 1952 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm41; exact valid_B_41
      rw [hm41] at hs
      exact Bool.noConfusion hs) 18 258 257 0 [257, 127, 103, 79, 61] 258 kernel_B_42

private lemma valid_B_43 :
    StateValid 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144 1 1 1 [43, 61, 79, 103, 127] 37 :=
  checkGrahamMersCut_sound compTreeB skip_B_43 138240884427 137438953472 159380888471758080882090442752 158456325028528675324526854144
    1152921504606846976 62 hconst_B.1 hconst_B.2.1 hconst_B.2.2.1 hconst_B.2.2.2.1 hconst_B.2.2.2.2.1 hconst_B.2.2.2.2.2
    (by
      intro n d v3 tops H hs
      unfold skip_B_43 at hs
      cases hm0 : matchState 5849628672 5815808087 0 [15607, 191, 127, 103, 79, 43] 15608 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm0; exact valid_B_0
      rw [hm0] at hs
      cases hm38 : matchState 384 383 0 [383, 127, 103, 79, 61, 43] 384 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm38; exact valid_B_38
      rw [hm38] at hs
      cases hm39 : matchState 488 487 1 [487, 127, 103, 79, 43] 488 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm39; exact valid_B_39
      rw [hm39] at hs
      cases hm42 : matchState 258 257 0 [257, 127, 103, 79, 61] 258 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm42; exact valid_B_42
      rw [hm42] at hs
      exact Bool.noConfusion hs) 17 1 1 1 [43, 61, 79, 103, 127] 37 kernel_B_43


/- ### Reduction from `H3` to `checkGrahamMers_sound` -/

private lemma ledger_facts {U : Finset ℕ}
    (hU : ∀ p ∈ U, p.Prime ∧ 3 < p)
    (hdvd : ∃ a : ℕ, (∏ p ∈ U, (p + 1)) ∣ 2 ^ a * 3 ^ 3 * (∏ p ∈ U, p)) :
    (∀ p ∈ U, ∀ l : ℕ, l.Prime → 3 < l → l ∣ p + 1 → l ∈ U) ∧
    (∀ q : ℕ, q.Prime → 3 < q → (∑ p ∈ U, (p + 1).factorization q) ≤ if q ∈ U then 1 else 0) ∧
    (∑ p ∈ U, (p + 1).factorization 3) ≤ 3 := by
  classical
  obtain ⟨a, ha⟩ := hdvd
  have hLpos : 0 < ∏ p ∈ U, (p + 1) := Finset.prod_pos fun p _ => Nat.succ_pos p
  have hPpos : 0 < ∏ p ∈ U, p := Finset.prod_pos fun p hp => (hU p hp).1.pos
  have hRpos : 0 < 2 ^ a * 3 ^ 3 * (∏ p ∈ U, p) := Nat.mul_pos (by positivity) hPpos
  have hfac_le : ∀ q : ℕ, (∏ p ∈ U, (p + 1)).factorization q ≤ (2 ^ a * 3 ^ 3 * (∏ p ∈ U, p)).factorization q :=
    fun q => (Nat.factorization_le_iff_dvd hLpos.ne' hRpos.ne').mpr ha q
  have hsum_eq : ∀ q : ℕ, (∏ p ∈ U, (p + 1)).factorization q = ∑ p ∈ U, (p + 1).factorization q := by
    intro q
    rw [Nat.factorization_prod (fun p _ => Nat.succ_ne_zero p), Finsupp.finsetSum_apply]
  have hP_fac : ∀ q : ℕ, q.Prime → (∏ p ∈ U, p).factorization q = if q ∈ U then 1 else 0 := by
    intro q hq
    rw [Nat.factorization_prod (fun p hp => (hU p hp).1.ne_zero), Finsupp.finsetSum_apply]
    have hpt : ∀ p ∈ U, p.factorization q = if p = q then 1 else 0 := by
      intro p hp
      rw [(hU p hp).1.factorization, Finsupp.single_apply]
    rw [Finset.sum_congr rfl hpt]
    simp [eq_comm]
  have hR_fac : ∀ q : ℕ, q.Prime →
      (2 ^ a * 3 ^ 3 * (∏ p ∈ U, p)).factorization q =
      (if q = 2 then a else 0) + (if q = 3 then 3 else 0) + (if q ∈ U then 1 else 0) := by
    intro q hq
    rw [Nat.factorization_mul (by positivity) hPpos.ne',
        Nat.factorization_mul (by positivity) (by positivity),
        Finsupp.add_apply, Finsupp.add_apply,
        Nat.factorization_pow, Nat.factorization_pow,
        Nat.prime_two.factorization, Nat.prime_three.factorization,
        Finsupp.smul_apply, Finsupp.smul_apply,
        Finsupp.single_apply, Finsupp.single_apply,
        hP_fac q hq]
    simp [eq_comm]
  refine ⟨?_, ?_, ?_⟩
  · intro p hp l hl hl3 hld
    have h1 : 1 ≤ (p + 1).factorization l := hl.factorization_pos_of_dvd (by omega) hld
    have h2 : (p + 1).factorization l ≤ ∑ r ∈ U, (r + 1).factorization l :=
      Finset.single_le_sum (f := fun r => (r + 1).factorization l) (fun _ _ => Nat.zero_le _) hp
    have h3 := hfac_le l
    rw [hsum_eq l, hR_fac l hl] at h3
    have hne2 : l ≠ 2 := by omega
    have hne3 : l ≠ 3 := by omega
    simp only [hne2, hne3, ↓reduceIte, zero_add] at h3
    by_contra hnot
    simp only [hnot, ↓reduceIte] at h3
    omega
  · intro q hq hq3
    have h3 := hfac_le q
    rw [hsum_eq q, hR_fac q hq] at h3
    have hne2 : q ≠ 2 := by omega
    have hne3 : q ≠ 3 := by omega
    simp only [hne2, hne3, ↓reduceIte, zero_add] at h3
    exact h3
  · have h3 := hfac_le 3
    rw [hsum_eq 3, hR_fac 3 Nat.prime_three] at h3
    have h3not : 3 ∉ U := fun h => by have := (hU 3 h).2; omega
    simp only [show (3 : ℕ) ≠ 2 by decide, ↓reduceIte, h3not, zero_add, add_zero] at h3
    exact h3

private lemma ratio_bounds_sub {U K : Finset ℕ} (hsub : K ⊆ U)
    (hUpos : ∀ p ∈ U, 0 < p)
    (hhi : 256 * (∏ p ∈ U, (p + 1)) < 459 * (∏ p ∈ U, p))
    (hlo : (2 ^ 90 - 1) * 459 * (∏ p ∈ U, p) ≤ 2 ^ 90 * 256 * (∏ p ∈ U, (p + 1))) :
    let rem := U \ K
    (((459 * (∏ p ∈ K, p) : ℕ) : ℚ) / ((256 * (∏ p ∈ K, (p + 1)) : ℕ) : ℚ)) *
        (((2 : ℚ) ^ 90 - 1) / (2 : ℚ) ^ 90) ≤
      (∏ p ∈ rem, (((p : ℚ) + 1) / (p : ℚ))) ∧
    (∏ p ∈ rem, (((p : ℚ) + 1) / (p : ℚ))) <
      (((459 * (∏ p ∈ K, p) : ℕ) : ℚ) / ((256 * (∏ p ∈ K, (p + 1)) : ℕ) : ℚ)) := by
  intro rem
  have hU_succ : ∏ p ∈ U, (p + 1) = (∏ p ∈ rem, (p + 1)) * (∏ p ∈ K, (p + 1)) :=
    (Finset.prod_sdiff hsub).symm
  have hU_id : ∏ p ∈ U, p = (∏ p ∈ rem, p) * (∏ p ∈ K, p) :=
    (Finset.prod_sdiff hsub).symm
  have hrem_sub : rem ⊆ U := Finset.sdiff_subset
  have hP_pos : (0 : ℚ) < ∏ p ∈ rem, (p : ℚ) :=
    Finset.prod_pos fun p hp => Nat.cast_pos.mpr (hUpos p (hrem_sub hp))
  have hK_succ_pos : 0 < ∏ p ∈ K, (p + 1) := Finset.prod_pos fun p _ => Nat.succ_pos p
  have hD_pos : (0 : ℚ) < ((256 * (∏ p ∈ K, (p + 1)) : ℕ) : ℚ) := by positivity
  have hprod_div : ∏ p ∈ rem, (((p : ℚ) + 1) / (p : ℚ)) =
      (∏ p ∈ rem, ((p : ℚ) + 1)) / (∏ p ∈ rem, (p : ℚ)) := by
    rw [Finset.prod_div_distrib]
  rw [hprod_div]
  constructor
  · have hloQ : ((2 ^ 90 - 1 : ℕ) : ℚ) * 459 * ((∏ p ∈ rem, (p : ℚ)) * (∏ p ∈ K, (p : ℚ))) ≤
        (2 : ℚ) ^ 90 * 256 * ((∏ p ∈ rem, ((p : ℚ) + 1)) * (∏ p ∈ K, ((p : ℚ) + 1))) := by
      have h : (((2 ^ 90 - 1) * 459 * (∏ p ∈ U, p) : ℕ) : ℚ) ≤
          ((2 ^ 90 * 256 * (∏ p ∈ U, (p + 1)) : ℕ) : ℚ) := by exact_mod_cast hlo
      rw [hU_succ, hU_id] at h
      push_cast at h ⊢
      linarith
    have hsub90 : ((2 ^ 90 - 1 : ℕ) : ℚ) = (2 : ℚ) ^ 90 - 1 := by
      rw [Nat.cast_sub (by decide : 1 ≤ 2 ^ 90)]; push_cast; rfl
    rw [hsub90] at hloQ
    rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hD_pos (by positivity)) hP_pos]
    push_cast at hloQ ⊢
    linarith
  · have hhiQ : 256 * ((∏ p ∈ rem, ((p : ℚ) + 1)) * (∏ p ∈ K, ((p : ℚ) + 1))) <
        459 * ((∏ p ∈ rem, (p : ℚ)) * (∏ p ∈ K, (p : ℚ))) := by
      have h : ((256 * (∏ p ∈ U, (p + 1)) : ℕ) : ℚ) <
          ((459 * (∏ p ∈ U, p) : ℕ) : ℚ) := by exact_mod_cast hhi
      rw [hU_succ, hU_id] at h
      push_cast at h ⊢
      linarith
    rw [div_lt_div_iff₀ hP_pos hD_pos]
    push_cast at hhiQ ⊢
    linarith

private lemma ge37_of_rem {U K : Finset ℕ}
    (hU : ∀ p ∈ U, p.Prime ∧ 3 < p ∧ p ∉ ({17, 23, 137, 547} : Finset ℕ))
    (hbase : ({5, 7, 11, 13, 31, 43} : Finset ℕ) ⊆ K)
    (h19 : 19 ∉ U) (h29 : 29 ∉ U) :
    ∀ p ∈ U \ K, p.Prime ∧ 5 ≤ p ∧ 37 ≤ p := by
  intro p hp
  obtain ⟨hpU, hpK⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hpr, hgt3, hnex⟩ := hU p hpU
  have hne4 : p ≠ 4 := fun h => absurd (h ▸ hpr) (by decide)
  have hne4 : p ≠ 4 := fun h => absurd (h ▸ hpr) (by decide)
  have hne4 : p ≠ 4 := fun h => absurd (h ▸ hpr) (by decide)
  refine ⟨hpr, by omega, ?_⟩
  by_contra hlt; push Not at hlt
  have hnot5 : p ≠ 5 := fun h => hpK (hbase (by subst h; decide))
  have hnot7 : p ≠ 7 := fun h => hpK (hbase (by subst h; decide))
  have hnot11 : p ≠ 11 := fun h => hpK (hbase (by subst h; decide))
  have hnot13 : p ≠ 13 := fun h => hpK (hbase (by subst h; decide))
  have hnot31 : p ≠ 31 := fun h => hpK (hbase (by subst h; decide))
  have hnot17 : p ≠ 17 := fun h => hnex (by subst h; decide)
  have hnot23 : p ≠ 23 := fun h => hnex (by subst h; decide)
  have hnot19 : p ≠ 19 := fun h => h19 (h ▸ hpU)
  have hnot29 : p ≠ 29 := fun h => h29 (h ▸ hpU)
  interval_cases p <;> first | omega | exact absurd hpr (by decide)

private lemma not_dvd_rem_of_used {U K : Finset ℕ} (hsub : K ⊆ U)
    (huniq : ∀ q : ℕ, q.Prime → 3 < q → (∑ p ∈ U, (p + 1).factorization q) ≤ if q ∈ U then 1 else 0)
    {k q : ℕ} (hk : k ∈ K) (hq : q.Prime) (hq3 : 3 < q) (hd : q ∣ k + 1) :
    ∀ p ∈ U \ K, ¬ q ∣ p + 1 := by
  intro p hp hpd
  obtain ⟨hpU, hpK⟩ := Finset.mem_sdiff.mp hp
  have hne : p ≠ k := fun h => hpK (h ▸ hk)
  have h1 : 1 ≤ (p + 1).factorization q := hq.factorization_pos_of_dvd (by omega) hpd
  have h2 : 1 ≤ (k + 1).factorization q := hq.factorization_pos_of_dvd (by omega) hd
  have hsum : (p + 1).factorization q + (k + 1).factorization q ≤ ∑ r ∈ U, (r + 1).factorization q := by
    have hpair : ({p, k} : Finset ℕ) ⊆ U := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl; exact hpU; exact hsub hk
    have hle := Finset.sum_le_sum_of_subset (f := fun r => (r + 1).factorization q) hpair
    rw [Finset.sum_pair hne] at hle
    exact hle
  have hle1 := huniq q hq hq3
  split_ifs at hle1 <;> omega

private lemma fac3_eq {n k m : ℕ} (h : n = 3 ^ k * m) (h3 : ¬ 3 ∣ m) :
    n.factorization 3 = k := by
  have hm0 : m ≠ 0 := fun hm => h3 (hm ▸ dvd_zero 3)
  rw [h, Nat.factorization_mul (by positivity) hm0, Finsupp.add_apply,
      Nat.factorization_pow, Nat.prime_three.factorization, Finsupp.smul_apply,
      Finsupp.single_apply, Nat.factorization_eq_zero_of_not_dvd h3]
  simp

set_option maxHeartbeats 800000 in
theorem solve_H3 :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H4_R1_H3_R1_H1_R1.H3 := by
  classical
  intro U _ hU hbase hdvd hhi hlo h19 h29 hcases
  have hUpos : ∀ p ∈ U, 0 < p := fun p hp => (hU p hp).1.pos
  obtain ⟨hclU, huniqU, hv3U⟩ := ledger_facts (fun p hp => ⟨(hU p hp).1, (hU p hp).2.1⟩) hdvd
  rcases hcases with h47 | ⟨_, h61, h79, h103, h127⟩
  · -- Branch A: 47 ∈ U
    let K : Finset ℕ := {5, 7, 11, 13, 31, 43, 47}
    have hsub : K ⊆ U := by
      intro x hx
      simp only [K, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hbase (by decide)
      · exact hbase (by decide)
      · exact hbase (by decide)
      · exact hbase (by decide)
      · exact hbase (by decide)
      · exact hbase (by decide)
      · exact h47
    let rem := U \ K
    have hrem_spec : ∀ p ∈ rem, p.Prime ∧ 5 ≤ p ∧ 37 ≤ p :=
      ge37_of_rem hU (by decide) h19 h29
    have hno7 := not_dvd_rem_of_used hsub huniqU (k := 13) (q := 7) (by decide) (by norm_num) (by decide) (by decide)
    have hno11 := not_dvd_rem_of_used hsub huniqU (k := 43) (q := 11) (by decide) (by norm_num) (by decide) (by decide)
    have hdisj : Disjoint ([5, 13, 31, 43, 47] : List ℕ).toFinset rem := by
      rw [Finset.disjoint_left]; intro x hx hxr
      have hxK : x ∈ K := by
        simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide
      exact (Finset.mem_sdiff.mp hxr).2 hxK
    have huniq : ∀ x ∈ ([5, 13, 31, 43, 47] : List ℕ).toFinset ∪ rem,
        (∑ p ∈ rem, (p + 1).factorization x) ≤ 1 := by
      intro x hx
      have hleU : (∑ p ∈ rem, (p + 1).factorization x) ≤ ∑ p ∈ U, (p + 1).factorization x :=
        Finset.sum_le_sum_of_subset Finset.sdiff_subset
      rcases Finset.mem_union.mp hx with hxt | hxr
      · have hx_pr : x.Prime ∧ 3 < x := by
          simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hxt
          rcases hxt with rfl | rfl | rfl | rfl | rfl <;> norm_num
        have h1 := huniqU x hx_pr.1 hx_pr.2; split_ifs at h1 <;> omega
      · have h1 := huniqU x (hrem_spec x hxr).1 (by have := (hrem_spec x hxr).2.1; omega)
        split_ifs at h1 <;> omega
    have hclosed : ∀ p ∈ rem, ∀ l : ℕ, l.Prime → 3 < l → l ∣ p + 1 →
        l ∈ ([5, 13, 31, 43, 47] : List ℕ).toFinset ∪ rem := by
      intro p hp l hlpr hl3 hld
      have hlU := hclU p (Finset.mem_sdiff.mp hp).1 l hlpr hl3 hld
      by_cases hlK : l ∈ K
      · simp only [K, Finset.mem_insert, Finset.mem_singleton] at hlK
        rcases hlK with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Finset.mem_union_left _ (by decide)
        · exact absurd hld (hno7 p hp)
        · exact absurd hld (hno11 p hp)
        · exact Finset.mem_union_left _ (by decide)
        · exact Finset.mem_union_left _ (by decide)
        · exact Finset.mem_union_left _ (by decide)
        · exact Finset.mem_union_left _ (by decide)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hlU, hlK⟩)
    have hv3K : (∑ p ∈ K, (p + 1).factorization 3) = 3 := by
      have h5 : (5 + 1 : ℕ).factorization 3 = 1 := fac3_eq (k := 1) (m := 2) (by decide) (by decide)
      have h7 : (7 + 1 : ℕ).factorization 3 = 0 := fac3_eq (k := 0) (m := 8) (by decide) (by decide)
      have h11 : (11 + 1 : ℕ).factorization 3 = 1 := fac3_eq (k := 1) (m := 4) (by decide) (by decide)
      have h13 : (13 + 1 : ℕ).factorization 3 = 0 := fac3_eq (k := 0) (m := 14) (by decide) (by decide)
      have h31 : (31 + 1 : ℕ).factorization 3 = 0 := fac3_eq (k := 0) (m := 32) (by decide) (by decide)
      have h43 : (43 + 1 : ℕ).factorization 3 = 0 := fac3_eq (k := 0) (m := 44) (by decide) (by decide)
      have h47 : (47 + 1 : ℕ).factorization 3 = 1 := fac3_eq (k := 1) (m := 16) (by decide) (by decide)
      dsimp [K]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_singleton]
      omega
    have hv3' : (∑ p ∈ rem, (p + 1).factorization 3) ≤ 0 := by
      have hsplit := Finset.sum_sdiff (f := fun p => (p + 1).factorization 3) hsub
      dsimp only [rem]; omega
    obtain ⟨hlb, hub⟩ := ratio_bounds_sub hsub hUpos hhi hlo
    have hK_id : (∏ p ∈ K, p) = 313568255 := by decide
    have hK_succ : (∏ p ∈ K, (p + 1)) = 544997376 := by decide
    rw [hK_id, hK_succ] at hlb hub
    have hlo_cmp : ((4988500758097596545761280 : ℚ) / (4835703278458516765933568 : ℚ)) ≤
        (((459 * 313568255 : ℕ) : ℚ) / ((256 * 544997376 : ℕ) : ℚ)) *
          (((2 : ℚ) ^ 90 - 1) / (2 : ℚ) ^ 90) := by norm_num
    have hhi_eq : (((459 * 313568255 : ℕ) : ℚ) / ((256 * 544997376 : ℕ) : ℚ)) =
        (69229355 : ℚ) / (67108864 : ℚ) := by norm_num
    exact valid_A_69 rem Nat.zero_lt_one Nat.zero_lt_one (by norm_num)
      (by decide) hdisj
      (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl | rfl | rfl | rfl <;> norm_num)
      hrem_spec huniq hclosed hv3'
      (by simpa using hlo_cmp.trans hlb) (by rw [hhi_eq] at hub; simpa using hub)
  · -- Branch B: 61, 79, 103, 127 ∈ U
    let K : Finset ℕ := {5, 7, 11, 13, 31, 43, 61, 79, 103, 127}
    have hsub : K ⊆ U := by
      intro x hx
      simp only [K, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hbase (by decide)
      · exact hbase (by decide)
      · exact hbase (by decide)
      · exact hbase (by decide)
      · exact hbase (by decide)
      · exact hbase (by decide)
      · exact h61
      · exact h79
      · exact h103
      · exact h127
    let rem := U \ K
    have hrem_spec : ∀ p ∈ rem, p.Prime ∧ 5 ≤ p ∧ 37 ≤ p :=
      ge37_of_rem hU (by decide) h19 h29
    have hno5 := not_dvd_rem_of_used hsub huniqU (k := 79) (q := 5) (by decide) (by norm_num) (by decide) (by decide)
    have hno7 := not_dvd_rem_of_used hsub huniqU (k := 13) (q := 7) (by decide) (by norm_num) (by decide) (by decide)
    have hno11 := not_dvd_rem_of_used hsub huniqU (k := 43) (q := 11) (by decide) (by norm_num) (by decide) (by decide)
    have hno13 := not_dvd_rem_of_used hsub huniqU (k := 103) (q := 13) (by decide) (by norm_num) (by decide) (by decide)
    have hno31 := not_dvd_rem_of_used hsub huniqU (k := 61) (q := 31) (by decide) (by norm_num) (by decide) (by decide)
    have hdisj : Disjoint ([43, 61, 79, 103, 127] : List ℕ).toFinset rem := by
      rw [Finset.disjoint_left]; intro x hx hxr
      have hxK : x ∈ K := by
        simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide
      exact (Finset.mem_sdiff.mp hxr).2 hxK
    have huniq : ∀ x ∈ ([43, 61, 79, 103, 127] : List ℕ).toFinset ∪ rem,
        (∑ p ∈ rem, (p + 1).factorization x) ≤ 1 := by
      intro x hx
      have hleU : (∑ p ∈ rem, (p + 1).factorization x) ≤ ∑ p ∈ U, (p + 1).factorization x :=
        Finset.sum_le_sum_of_subset Finset.sdiff_subset
      rcases Finset.mem_union.mp hx with hxt | hxr
      · have hx_pr : x.Prime ∧ 3 < x := by
          simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hxt
          rcases hxt with rfl | rfl | rfl | rfl | rfl <;> norm_num
        have h1 := huniqU x hx_pr.1 hx_pr.2; split_ifs at h1 <;> omega
      · have h1 := huniqU x (hrem_spec x hxr).1 (by have := (hrem_spec x hxr).2.1; omega)
        split_ifs at h1 <;> omega
    have hclosed : ∀ p ∈ rem, ∀ l : ℕ, l.Prime → 3 < l → l ∣ p + 1 →
        l ∈ ([43, 61, 79, 103, 127] : List ℕ).toFinset ∪ rem := by
      intro p hp l hlpr hl3 hld
      have hlU := hclU p (Finset.mem_sdiff.mp hp).1 l hlpr hl3 hld
      by_cases hlK : l ∈ K
      · simp only [K, Finset.mem_insert, Finset.mem_singleton] at hlK
        rcases hlK with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd hld (hno5 p hp)
        · exact absurd hld (hno7 p hp)
        · exact absurd hld (hno11 p hp)
        · exact absurd hld (hno13 p hp)
        · exact absurd hld (hno31 p hp)
        · exact Finset.mem_union_left _ (by decide)
        · exact Finset.mem_union_left _ (by decide)
        · exact Finset.mem_union_left _ (by decide)
        · exact Finset.mem_union_left _ (by decide)
        · exact Finset.mem_union_left _ (by decide)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hlU, hlK⟩)
    have hv3K : (∑ p ∈ K, (p + 1).factorization 3) = 2 := by
      have h5 : (5 + 1 : ℕ).factorization 3 = 1 := fac3_eq (k := 1) (m := 2) (by decide) (by decide)
      have h7 : (7 + 1 : ℕ).factorization 3 = 0 := fac3_eq (k := 0) (m := 8) (by decide) (by decide)
      have h11 : (11 + 1 : ℕ).factorization 3 = 1 := fac3_eq (k := 1) (m := 4) (by decide) (by decide)
      have h13 : (13 + 1 : ℕ).factorization 3 = 0 := fac3_eq (k := 0) (m := 14) (by decide) (by decide)
      have h31 : (31 + 1 : ℕ).factorization 3 = 0 := fac3_eq (k := 0) (m := 32) (by decide) (by decide)
      have h43 : (43 + 1 : ℕ).factorization 3 = 0 := fac3_eq (k := 0) (m := 44) (by decide) (by decide)
      have h61 : (61 + 1 : ℕ).factorization 3 = 0 := fac3_eq (k := 0) (m := 62) (by decide) (by decide)
      have h79 : (79 + 1 : ℕ).factorization 3 = 0 := fac3_eq (k := 0) (m := 80) (by decide) (by decide)
      have h103 : (103 + 1 : ℕ).factorization 3 = 0 := fac3_eq (k := 0) (m := 104) (by decide) (by decide)
      have h127 : (127 + 1 : ℕ).factorization 3 = 0 := fac3_eq (k := 0) (m := 128) (by decide) (by decide)
      dsimp [K]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_singleton]
      omega
    have hv3' : (∑ p ∈ rem, (p + 1).factorization 3) ≤ 1 := by
      have hsplit := Finset.sum_sdiff (f := fun p => (p + 1).factorization 3) hsub
      dsimp only [rem]; omega
    obtain ⟨hlb, hub⟩ := ratio_bounds_sub hsub hUpos hhi hlo
    have hK_id : (∏ p ∈ K, p) = 420564008299435 := by decide
    have hK_succ : (∏ p ∈ K, (p + 1)) = 749683857162240 := by decide
    rw [hK_id, hK_succ] at hlb hub
    have hlo_cmp : ((159380888471758080882090442752 : ℚ) / (158456325028528675324526854144 : ℚ)) ≤
        (((459 * 420564008299435 : ℕ) : ℚ) / ((256 * 749683857162240 : ℕ) : ℚ)) *
          (((2 : ℚ) ^ 90 - 1) / (2 : ℚ) ^ 90) := by norm_num
    have hhi_eq : (((459 * 420564008299435 : ℕ) : ℚ) / ((256 * 749683857162240 : ℕ) : ℚ)) =
        (138240884427 : ℚ) / (137438953472 : ℚ) := by norm_num
    exact valid_B_43 rem Nat.zero_lt_one Nat.zero_lt_one (by norm_num)
      (by decide) hdisj
      (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl | rfl | rfl | rfl <;> norm_num)
      hrem_spec huniq hclosed hv3'
      (by simpa using hlo_cmp.trans hlb) (by rw [hhi_eq] at hub; simpa using hub)

end OMA.P_L136_H3

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H4_R1_H3_R1_H1_R1.H3 :=
  OMA.P_L136_H3.solve_H3
