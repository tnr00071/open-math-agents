import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2
import Mathlib

/-!
Proof of `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R2.H1`:
For any prime `p ≥ 2^200` with `p % 3 = 2` and residual prime support `R` (`∀ r ∈ R, 107 ≤ r`)
satisfying `(2^p + 1) * ∏(r + 1) = 2^(p - 20) * 1062153 * ∏ r`, we must have
`127 ∈ R` and `∀ r ∈ R, r ≠ 127 → 199 ≤ r`.
-/

namespace OMA.P_R2H1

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

private def compTree107 : DivTree :=
  (.node 24641503 29 (.node 876541 113 (.node 32761 181 (.node 12013 41 (.node 6847 41 (.node 3007 31 (.node 1711 29 .tip .tip) (.node 3071 37 .tip .tip)) (.node 11653 43 (.node 10057 89 .tip .tip) .tip)) (.node 15853 83 (.node 12247 37 (.node 12031 53 .tip .tip) .tip) (.node 24511 127 (.node 15871 59 .tip .tip) .tip))) (.node 328183 307 (.node 186463 199 (.node 82111 157 (.node 53071 73 .tip .tip) (.node 96127 97 .tip .tip)) (.node 287743 59 (.node 253663 29 .tip .tip) .tip)) (.node 557503 79 (.node 391933 31 (.node 391927 349 .tip .tip) .tip) (.node 849151 41 (.node 643711 241 .tip .tip) .tip)))) (.node 4193767 41 (.node 2621071 373 (.node 1567711 29 (.node 1152511 101 (.node 1015543 211 .tip .tip) (.node 1540093 271 .tip .tip)) (.node 2096767 233 (.node 2031607 587 .tip .tip) .tip)) (.node 3396607 193 (.node 3080191 31 (.node 2983423 53 .tip .tip) .tip) (.node 4063231 1567 (.node 4058623 1367 .tip .tip) .tip))) (.node 13586431 47 (.node 8387551 137 (.node 7012351 37 (.node 4603903 31 .tip .tip) .tip) (.node 12541951 563 (.node 8388607 47 .tip .tip) .tip)) (.node 16775167 1531 (.node 16775071 1447 (.node 15394303 677 .tip .tip) .tip) (.node 20968543 1061 (.node 16777087 71 .tip .tip) .tip))))) (.node 147364927 2027 (.node 56098681 1181 (.node 33550207 761 (.node 28049023 3217 (.node 27172801 197 (.node 25080841 59 .tip .tip) (.node 28045981 47 .tip .tip)) (.node 32505607 29 (.node 29826463 113 .tip .tip) .tip)) (.node 41197003 317 (.node 33554431 31 (.node 33550303 29 .tip .tip) .tip) (.node 56091967 53 (.node 49283071 3659 .tip .tip) .tip))) (.node 129989623 2239 (.node 67096573 397 (.node 65011327 83 (.node 65011207 89 .tip .tip) .tip) (.node 82392703 859 (.node 67100287 29 .tip .tip) .tip)) (.node 134200831 41 (.node 134193151 1381 (.node 130022407 139 .tip .tip) .tip) (.node 134216701 31 (.node 134216671 229 .tip .tip) .tip)))) (.node 788529151 1171 (.node 520089631 587 (.node 224394733 83 (.node 200667127 15649 (.node 147519487 3767 .tip .tip) (.node 224394727 167 .tip .tip)) (.node 448786423 181 (.node 259704373 41 .tip .tip) .tip)) (.node 590077951 151 (.node 536870911 233 (.node 536803327 5197 .tip .tip) .tip) (.node 788522947 37 (.node 659152063 79 .tip .tip) .tip))) (.node 2147213311 71 (.node 1073545183 1483 (.node 1039007743 3343 (.node 897578911 281 .tip .tip) .tip) (.node 1073733613 29 (.node 1073604607 43 .tip .tip) .tip)) (.node 51370784767 613 (.node 34359738367 31 (.node 3054641593 1129 .tip .tip) .tip) (.node 137438953471 223 (.node 81712964191 3331 .tip .tip) .tip))))))

private def compTree191 : DivTree :=
  (.node 387891967 1951 (.node 20588263 73 (.node 2299903 29 (.node 380923 113 (.node 95167 59 (.node 24487 47 (.node 13483 97 (.node 9167 89 (.node 3007 31 (.node 2291 29 .tip .tip) (.node 3071 37 .tip .tip)) (.node 12247 37 (.node 12013 41 .tip .tip) .tip)) (.node 18023 67 (.node 15853 83 (.node 13511 59 .tip .tip) (.node 15871 59 .tip .tip)) (.node 23791 37 (.node 18383 31 .tip .tip) .tip))) (.node 47611 47 (.node 36031 137 (.node 32761 181 (.node 24511 127 .tip .tip) (.node 35647 43 .tip .tip)) (.node 47603 181 (.node 47561 199 .tip .tip) .tip)) (.node 54023 89 (.node 53947 73 (.node 49141 157 .tip .tip) .tip) (.node 73343 71 (.node 71051 227 .tip .tip) .tip)))) (.node 196093 157 (.node 146903 41 (.node 107803 67 (.node 98291 227 (.node 96127 97 .tip .tip) (.node 98303 197 .tip .tip)) (.node 146687 47 (.node 144127 101 .tip .tip) .tip)) (.node 190447 43 (.node 189781 173 (.node 147071 61 .tip .tip) .tip) (.node 195847 151 (.node 195583 131 .tip .tip) .tip))) (.node 287743 59 (.node 215807 67 (.node 215581 193 (.node 196607 421 .tip .tip) (.node 215791 31 .tip .tip)) (.node 284827 41 (.node 253663 29 .tip .tip) .tip)) (.node 378943 29 (.node 294143 107 (.node 293771 263 .tip .tip) .tip) (.node 380921 313 (.node 380671 151 .tip .tip) .tip))))) (.node 877453 29 (.node 587567 367 (.node 418127 461 (.node 391933 31 (.node 384511 29 (.node 380927 167 .tip .tip) (.node 391927 349 .tip .tip)) (.node 418003 43 (.node 392191 173 .tip .tip) .tip)) (.node 557503 79 (.node 438917 67 (.node 431231 59 .tip .tip) (.node 507391 67 .tip .tip)) (.node 585223 599 (.node 568291 739 .tip .tip) .tip))) (.node 835693 29 (.node 760831 37 (.node 757123 47 (.node 588281 241 .tip .tip) (.node 759127 73 .tip .tip)) (.node 786287 37 (.node 761791 281 .tip .tip) .tip)) (.node 860983 349 (.node 858733 37 (.node 857971 83 .tip .tip) .tip) (.node 863221 269 (.node 862457 127 .tip .tip) .tip)))) (.node 1523111 67 (.node 1175087 113 (.node 1152511 101 (.node 1015621 683 (.node 1015543 211 .tip .tip) (.node 1139311 73 .tip .tip)) (.node 1173503 199 (.node 1173247 193 .tip .tip) .tip)) (.node 1287721 43 (.node 1176563 37 (.node 1175423 47 .tip .tip) .tip) (.node 1522687 349 (.node 1517821 83 .tip .tip) .tip))) (.node 1672387 67 (.node 1567711 29 (.node 1566973 373 (.node 1566841 29 .tip .tip) (.node 1567231 661 .tip .tip)) (.node 1572863 71 (.node 1572541 89 .tip .tip) .tip)) (.node 2031583 1051 (.node 1755671 167 (.node 1726463 149 .tip .tip) .tip) (.node 2096767 233 (.node 2031607 587 .tip .tip) .tip)))))) (.node 9401081 47 (.node 4611583 53 (.node 3145213 761 (.node 3046223 109 (.node 2576201 1093 (.node 2352127 37 (.node 2305663 1231 .tip .tip) (.node 2353151 881 .tip .tip)) (.node 3042271 197 (.node 3030787 173 .tip .tip) .tip)) (.node 3133693 79 (.node 3133567 37 (.node 3046271 157 .tip .tip) (.node 3133687 577 .tip .tip)) (.node 3145151 41 (.node 3133951 379 .tip .tip) .tip))) (.node 4063231 1567 (.node 3431887 263 (.node 3327601 41 (.node 3145343 61 .tip .tip) (.node 3344927 43 .tip .tip)) (.node 4058623 1367 (.node 3452863 863 .tip .tip) .tip)) (.node 4544263 1061 (.node 4458907 37 (.node 4193767 41 .tip .tip) .tip) (.node 4603903 31 (.node 4546181 31 .tip .tip) .tip)))) (.node 6092543 577 (.node 6063103 151 (.node 5160541 67 (.node 4692991 53 (.node 4676443 31 .tip .tip) (.node 5152033 577 .tip .tip)) (.node 6060811 89 (.node 6056227 337 .tip .tip) .tip)) (.node 6084223 239 (.node 6077443 29 (.node 6072007 181 .tip .tip) .tip) (.node 6092431 193 (.node 6084607 211 .tip .tip) .tip))) (.node 8125471 1321 (.node 6689827 277 (.node 6290303 29 (.node 6290287 1019 .tip .tip) (.node 6291407 1873 .tip .tip)) (.node 6898687 37 (.node 6689831 31 .tip .tip) .tip)) (.node 9091217 41 (.node 8388607 47 (.node 8387551 137 .tip .tip) .tip) (.node 9385951 487 (.node 9206683 53 .tip .tip) .tip))))) (.node 14031617 2657 (.node 12534733 449 (.node 12173311 1613 (.node 10304831 29 (.node 9403391 41 (.node 9401087 53 .tip .tip) (.node 9412607 223 .tip .tip)) (.node 12168703 89 (.node 12144163 499 .tip .tip) .tip)) (.node 12185087 73 (.node 12185071 53 (.node 12181501 103 .tip .tip) .tip) (.node 12186623 463 (.node 12186617 197 .tip .tip) .tip))) (.node 13758883 233 (.node 12582887 47 (.node 12541951 563 (.node 12534751 113 .tip .tip) (.node 12548611 71 .tip .tip)) (.node 13739743 59 (.node 13376723 53 .tip .tip) .tip)) (.node 13799327 101 (.node 13775743 271 (.node 13761931 113 .tip .tip) .tip) (.node 13811711 41 (.node 13809463 137 .tip .tip) .tip)))) (.node 18188461 41 (.node 17817517 433 (.node 16775071 1447 (.node 14044993 383 (.node 14031623 31 .tip .tip) (.node 16250881 37 .tip .tip)) (.node 16777087 71 (.node 16775167 1531 .tip .tip) .tip)) (.node 18157987 139 (.node 17839543 79 (.node 17819761 31 .tip .tip) .tip) (.node 18164863 113 (.node 18158743 307 .tip .tip) .tip))) (.node 18802103 293 (.node 18703483 101 (.node 18412243 269 (.node 18212407 31 .tip .tip) (.node 18439807 67 .tip .tip)) (.node 18801407 31 (.node 18776063 89 .tip .tip) .tip)) (.node 18806783 541 (.node 18802163 157 (.node 18802127 311 .tip .tip) .tip) (.node 18825203 1373 (.node 18822151 1571 .tip .tip) .tip))))))) (.node 96984451 971 (.node 41219327 43 (.node 27598631 1447 (.node 25069567 1307 (.node 24288127 3187 (.node 20609663 173 (.node 20609101 41 (.node 20603551 353 .tip .tip) (.node 20609647 83 .tip .tip)) (.node 24288031 41 (.node 20643383 367 .tip .tip) .tip)) (.node 24369791 37 (.node 24344503 127 (.node 24343651 83 .tip .tip) (.node 24363007 4903 .tip .tip)) (.node 25068541 89 (.node 24374431 101 .tip .tip) .tip))) (.node 25165631 233 (.node 25162723 227 (.node 25160671 2531 (.node 25075711 83 .tip .tip) (.node 25161151 2027 .tip .tip)) (.node 25162751 787 (.node 25162727 113 .tip .tip) .tip)) (.node 26724223 67 (.node 26720851 53 (.node 26620753 29 .tip .tip) .tip) (.node 27594751 1823 (.node 27525391 41 .tip .tip) .tip)))) (.node 36317503 139 (.node 32505721 37 (.node 27623383 2311 (.node 27617803 1063 (.node 27598651 1021 .tip .tip) (.node 27623143 197 .tip .tip)) (.node 32505607 29 (.node 27623423 37 .tip .tip) .tip)) (.node 33554431 31 (.node 33550303 29 (.node 33550207 761 .tip .tip) .tip) (.node 36315211 3923 (.node 35679103 2999 .tip .tip) .tip))) (.node 37613567 2861 (.node 37551103 157 (.node 37543423 593 (.node 36364871 103 .tip .tip) (.node 37545251 103 .tip .tip)) (.node 37613551 29 (.node 37552127 1283 .tip .tip) .tip)) (.node 37650407 73 (.node 37643537 29 (.node 37642771 521 .tip .tip) .tip) (.node 41219263 71 (.node 41219231 73 .tip .tip) .tip))))) (.node 53500151 313 (.node 48746471 1619 (.node 48684331 1361 (.node 48576013 2789 (.node 48492607 37 (.node 41286767 997 .tip .tip) (.node 48504067 1847 .tip .tip)) (.node 48613423 2767 (.node 48576193 4357 .tip .tip) .tip)) (.node 48739583 71 (.node 48693247 251 (.node 48692983 5923 .tip .tip) .tip) (.node 48740303 3061 (.node 48740297 449 .tip .tip) .tip))) (.node 50325503 1201 (.node 50321407 2213 (.node 50143231 233 (.node 50139007 53 .tip .tip) (.node 50200063 53 .tip .tip)) (.node 50325427 61 (.node 50323453 197 .tip .tip) .tip)) (.node 50331583 1289 (.node 50331263 97 (.node 50331251 2707 .tip .tip) .tip) (.node 53241631 37 (.node 50331647 6563 .tip .tip) .tip)))) (.node 67100287 29 (.node 64987393 149 (.node 55242751 5147 (.node 55230463 89 (.node 55065883 587 .tip .tip) (.node 55240103 317 .tip .tip)) (.node 64987063 53 (.node 55246847 3119 .tip .tip) .tip)) (.node 65011207 89 (.node 65003527 313 (.node 64999807 4027 .tip .tip) .tip) (.node 67096573 397 (.node 65011327 83 .tip .tip) .tip))) (.node 75288607 3271 (.node 74816227 3023 (.node 72849631 113 (.node 71270071 97 .tip .tip) (.node 72849661 41 .tip .tip)) (.node 75205631 4421 (.node 75087871 5701 .tip .tip) .tip)) (.node 82414207 37 (.node 82352323 89 (.node 82223971 821 .tip .tip) .tip) (.node 82436407 37 (.node 82432543 53 .tip .tip) .tip)))))) (.node 194016271 37 (.node 130022407 139 (.node 100401151 131 (.node 97497727 43 (.node 97479167 5351 (.node 97152247 41 (.node 97009663 53 .tip .tip) (.node 97352701 1327 .tip .tip)) (.node 97492991 4339 (.node 97492937 1409 .tip .tip) .tip)) (.node 100277887 1777 (.node 100138243 37 (.node 100126783 8807 .tip .tip) (.node 100274221 2971 .tip .tip)) (.node 100302847 887 (.node 100290601 379 .tip .tip) .tip))) (.node 112220903 1663 (.node 110101567 223 (.node 100662503 41 (.node 100651007 6761 .tip .tip) (.node 110080063 47 .tip .tip)) (.node 110394527 8941 (.node 110204827 83 .tip .tip) .tip)) (.node 129972223 373 (.node 112363007 401 (.node 112338493 137 .tip .tip) .tip) (.node 129990583 37 (.node 129989623 2239 .tip .tip) .tip)))) (.node 145502263 61 (.node 142559167 1021 (.node 134216671 229 (.node 134193151 1381 (.node 130022911 577 .tip .tip) (.node 134200831 41 .tip .tip)) (.node 142558111 67 (.node 134216701 31 .tip .tip) .tip)) (.node 145306687 6857 (.node 142721023 89 (.node 142667071 13759 .tip .tip) .tip) (.node 145416703 271 (.node 145317763 149 .tip .tip) .tip))) (.node 150601721 71 (.node 150208511 4817 (.node 145837973 1427 (.node 145699327 233 .tip .tip) (.node 147519487 3767 .tip .tip)) (.node 150416807 1607 (.node 150411251 151 .tip .tip) .tip)) (.node 164841343 7841 (.node 164301637 41 (.node 150601727 29 .tip .tip) .tip) (.node 193942927 101 (.node 165135811 1487 .tip .tip) .tip))))) (.node 259948543 67 (.node 200572927 11813 (.node 194985887 53 (.node 194705023 41 (.node 194304511 1087 (.node 194018563 139 .tip .tip) (.node 194305021 2003 .tip .tip)) (.node 194707453 2273 (.node 194706943 3331 .tip .tip) .tip)) (.node 200241343 461 (.node 195018751 5323 (.node 194985983 79 .tip .tip) .tip) (.node 200556541 331 (.node 200252803 1487 .tip .tip) .tip))) (.node 220190911 47 (.node 201326207 29 (.node 201285631 47 (.node 200667127 15649 .tip .tip) (.node 201289727 31 .tip .tip)) (.node 212959651 199 (.node 201326591 1223 .tip .tip) .tip)) (.node 220789027 37 (.node 220411903 71 (.node 220213561 401 .tip .tip) .tip) (.node 259704373 41 (.node 220987391 59 .tip .tip) .tip)))) (.node 299267203 53 (.node 290612611 277 (.node 285440923 43 (.node 285080287 811 (.node 260046343 127 .tip .tip) (.node 285116191 37 .tip .tip)) (.node 290539267 131 (.node 289938763 131 .tip .tip) .tip)) (.node 291398467 29 (.node 291395683 29 (.node 290914391 1429 .tip .tip) .tip) (.node 295036927 37 (.node 294612763 193 .tip .tip) .tip))) (.node 300834623 67 (.node 300406783 157 (.node 299432983 67 (.node 299341183 71 .tip .tip) (.node 300355903 43 .tip .tip)) (.node 300798181 41 (.node 300417023 37 .tip .tip) .tip)) (.node 329745631 29 (.node 319235107 241 (.node 301203437 59 .tip .tip) .tip) (.node 330196183 43 (.node 329748511 163 .tip .tip) .tip)))))))) (.node 12417041407 199 (.node 1318994023 5099 (.node 659507711 71 (.node 441578041 29 (.node 401113087 47 (.node 389414911 61 (.node 388608511 6599 (.node 388608127 41 (.node 387940831 251 .tip .tip) (.node 388608223 569 .tip .tip)) (.node 388901263 811 (.node 388608991 181 .tip .tip) .tip)) (.node 401047741 1607 (.node 389808127 13183 (.node 389512183 397 .tip .tip) (.node 389990911 113 .tip .tip)) (.node 401111551 2269 (.node 401096671 1009 .tip .tip) .tip))) (.node 402652387 43 (.node 402513931 157 (.node 401531071 29 (.node 401145343 97 .tip .tip) (.node 401604607 127 .tip .tip)) (.node 402652031 967 (.node 402522121 53 .tip .tip) .tip)) (.node 439278607 557 (.node 427587583 11003 (.node 402653183 47 .tip .tip) .tip) (.node 440406271 523 (.node 440378767 47 .tip .tip) .tip)))) (.node 570865663 457 (.node 520089631 587 (.node 448804021 113 (.node 441966583 29 (.node 441578047 97 .tip .tip) (.node 441974263 269 .tip .tip)) (.node 520029703 479 (.node 519833623 269 .tip .tip) .tip)) (.node 536803327 5197 (.node 520091647 37 (.node 520091581 347 .tip .tip) .tip) (.node 570232447 1429 (.node 536870911 233 .tip .tip) .tip))) (.node 600833983 151 (.node 598584067 53 (.node 590077951 151 (.node 579876763 53 .tip .tip) (.node 590249983 59 .tip .tip)) (.node 600711043 353 (.node 598865983 3187 .tip .tip) .tip)) (.node 657040381 31 (.node 602284351 977 (.node 601669247 37 .tip .tip) .tip) (.node 657791773 593 (.node 657206551 67 .tip .tip) .tip))))) (.node 1038880903 43 (.node 805305343 211 (.node 802226167 191 (.node 779091967 20201 (.node 777220033 67 (.node 777216247 313 .tip .tip) (.node 779087863 41 .tip .tip)) (.node 802225663 71 (.node 779616247 359 .tip .tip) .tip)) (.node 803207683 83 (.node 803203087 31 (.node 803111167 151 .tip .tip) .tip) (.node 805304063 47 (.node 805175263 5059 .tip .tip) .tip))) (.node 880784383 40961 (.node 856010461 131 (.node 851838607 293 (.node 805306367 51349 .tip .tip) (.node 853117123 251 .tip .tip)) (.node 880506943 1151 (.node 878563327 137 .tip .tip) .tip)) (.node 883023871 29 (.node 881941441 991 (.node 881054143 4273 .tip .tip) .tip) (.node 883884031 349 (.node 883687423 677 .tip .tip) .tip)))) (.node 1177541503 163 (.node 1073733613 29 (.node 1040183167 2063 (.node 1039793023 79 (.node 1039007743 3343 .tip .tip) (.node 1039798303 89 .tip .tip)) (.node 1073604607 43 (.node 1073545183 1483 .tip .tip) .tip)) (.node 1162157071 79 (.node 1140321151 29 (.node 1073733631 8941 .tip .tip) .tip) (.node 1177407103 11909 (.node 1162450447 109 .tip .tip) .tip))) (.node 1201666567 20789 (.node 1180147711 31 (.node 1177548601 223 (.node 1177541863 53 .tip .tip) (.node 1178599423 877 .tip .tip)) (.node 1201405951 107 (.node 1198537987 2269 .tip .tip) .tip)) (.node 1317557503 10589 (.node 1314295447 61 (.node 1203045301 863 .tip .tip) .tip) (.node 1318627327 37847 (.node 1317637183 1721 .tip .tip) .tip)))))) (.node 3517374463 157 (.node 2147213311 71 (.node 1604386807 29 (.node 1558180963 37 (.node 1557643231 271 (.node 1551763327 47 (.node 1550394367 73 .tip .tip) (.node 1551763453 293 .tip .tip)) (.node 1558052863 227 (.node 1557984811 47 .tip .tip) .tip)) (.node 1602028543 61 (.node 1559887871 73 (.node 1559570503 421 .tip .tip) (.node 1559961631 47 .tip .tip)) (.node 1604386687 1693 (.node 1604190967 2719 .tip .tip) .tip))) (.node 1761281023 31643 (.node 1606418431 29 (.node 1605337021 29 (.node 1604386813 103 .tip .tip) (.node 1606216207 1319 .tip .tip)) (.node 1761001663 10837 (.node 1610350591 839 .tip .tip) .tip)) (.node 2079588673 25463 (.node 1761527293 43 (.node 1761515071 29 .tip .tip) .tip) (.node 2147090431 7247 (.node 2080366591 29 .tip .tip) .tip)))) (.node 2409137407 251 (.node 2356907731 47 (.node 2326667263 37 (.node 2280946687 251 (.node 2147466751 31 .tip .tip) (.node 2283943093 1453 .tip .tip)) (.node 2331189247 677 (.node 2331183103 3557 .tip .tip) .tip)) (.node 2360007301 107 (.node 2357194351 113 (.node 2357180863 283 .tip .tip) .tip) (.node 2408579071 41 (.node 2360983543 2179 .tip .tip) .tip))) (.node 3118441231 139 (.node 3115286527 2621 (.node 3104260351 101 (.node 2638030847 37 .tip .tip) (.node 3108872191 41 .tip .tip)) (.node 3115975567 10463 (.node 3115311103 8053 .tip .tip) .tip)) (.node 3204044863 109 (.node 3204038743 3313 (.node 3203861503 83 .tip .tip) .tip) (.node 3221225471 431 (.node 3209685013 3463 .tip .tip) .tip))))) (.node 6417547231 2879 (.node 4714360603 59 (.node 4294967293 9241 (.node 4294436863 21407 (.node 4160724991 67 (.node 3522557551 47 .tip .tip) (.node 4294418431 37 .tip .tip)) (.node 4294959103 59 (.node 4294443007 33601 .tip .tip) .tip)) (.node 4649801791 47 (.node 4648628287 5237 (.node 4561893367 47 .tip .tip) .tip) (.node 4710203383 2447 (.node 4710194407 149 .tip .tip) .tip))) (.node 6208581823 31 (.node 4817121391 257 (.node 4794151951 47 (.node 4788238591 641 .tip .tip) (.node 4805694463 73 .tip .tip)) (.node 6201577471 29 (.node 5257181791 1061 .tip .tip) .tip)) (.node 6236930047 24419 (.node 6232195063 389 (.node 6216985381 157 .tip .tip) .tip) (.node 6408878173 97 (.node 6238274113 2311 .tip .tip) .tip)))) (.node 8588869633 1447 (.node 7046901361 43 (.node 7028450851 31 (.node 6440353951 257 (.node 6425673343 5179 .tip .tip) (.node 6441091081 29 .tip .tip)) (.node 7033906573 1163 (.node 7028457727 733 .tip .tip) .tip)) (.node 7070157823 49451 (.node 7063858663 37 (.node 7055531533 977 .tip .tip) .tip) (.node 8319401983 353 (.node 7182136327 31 .tip .tip) .tip))) (.node 9611376703 113 (.node 9278028223 31 (.node 8589868927 761 (.node 8589867007 43 .tip .tip) (.node 9123786751 727 .tip .tip)) (.node 9610074367 773 (.node 9420406783 733 .tip .tip) .tip)) (.node 10524643903 1009 (.node 9634316287 29 (.node 9634288723 647 .tip .tip) .tip) (.node 12414107647 239 (.node 10550001127 31 .tip .tip) .tip))))))) (.node 112456105471 83 (.node 37298827141 1303 (.node 18247436287 31 (.node 12851322943 29 (.node 12817756351 43 (.node 12472266031 29 (.node 12463902271 1229 (.node 12435472381 1103 .tip .tip) (.node 12465540433 139 .tip .tip)) (.node 12816210013 151 (.node 12477513343 59 .tip .tip) .tip)) (.node 12836667391 21227 (.node 12835094527 22147 (.node 12817767811 31 .tip .tip) (.node 12835567543 41 .tip .tip)) (.node 12849705151 53 (.node 12837197311 2659 .tip .tip) .tip))) (.node 16642998271 227 (.node 13629417727 4201 (.node 12880658761 5003 (.node 12851346943 569 .tip .tip) (.node 12882280447 8039 .tip .tip)) (.node 16638677023 233 (.node 14128381951 19793 .tip .tip) .tip)) (.node 17179737823 59 (.node 17177673727 73 (.node 17176690693 263 .tip .tip) .tip) (.node 17179820023 29 (.node 17179738111 61 .tip .tip) .tip)))) (.node 25670187007 503 (.node 21099953113 443 (.node 18882363391 29 (.node 18857554783 271 (.node 18594513151 41 .tip .tip) (.node 18857590783 163 .tip .tip)) (.node 21082194943 73 (.node 19251083647 131 .tip .tip) .tip)) (.node 24930942961 523 (.node 24927756991 359 (.node 24806309887 89 .tip .tip) .tip) (.node 25630891267 37 (.node 24953128063 827 .tip .tip) .tip))) (.node 28113803407 5851 (.node 25702694911 29959 (.node 25671135103 348731 (.node 25670188927 461 .tip .tip) (.node 25699459327 31 .tip .tip)) (.node 25764511753 569 (.node 25761415807 29 .tip .tip) .tip)) (.node 34355412991 131 (.node 33277607863 26597 (.node 28187605447 317 .tip .tip) .tip) (.node 34359738367 31 (.node 34359670783 33773 .tip .tip) .tip))))) (.node 66571993087 263 (.node 49924800511 145637 (.node 42207809023 193 (.node 37775734783 347 (.node 37299027967 136943 (.node 37298974567 41 .tip .tip) (.node 37714893823 126079 .tip .tip)) (.node 38536971133 43 (.node 38352848383 149 .tip .tip) .tip)) (.node 49855609087 61 (.node 49844583421 4003 (.node 49656426493 8647 .tip .tip) .tip) (.node 49895440381 5641 (.node 49861885951 67 .tip .tip) .tip))) (.node 51522782473 131 (.node 51348715783 43 (.node 51270780163 1181 (.node 51264840061 139 .tip .tip) (.node 51346522663 29 .tip .tip)) (.node 51398820607 136751 (.node 51370784701 29 .tip .tip) .tip)) (.node 56368479247 10691 (.node 56277991423 199 (.node 51529056223 223 .tip .tip) .tip) (.node 66555215743 67 (.node 56444252287 101561 .tip .tip) .tip)))) (.node 99689166463 577 (.node 75430147327 29 (.node 74497163263 2897 (.node 68719345663 20897 (.node 68710301761 151 .tip .tip) (.node 72989745151 20389 .tip .tip)) (.node 75421083391 131 (.node 75363254143 14923 .tip .tip) .tip)) (.node 84100973023 32831 (.node 75529453567 193 (.node 75430214767 67 .tip .tip) .tip) (.node 99484172287 173 (.node 84122437891 167 .tip .tip) .tip))) (.node 102810712063 41 (.node 102679972831 47 (.node 99837673471 359 (.node 99790880767 4549 .tip .tip) (.node 99848839231 124577 .tip .tip)) (.node 102741569407 73 (.node 102710116351 43 .tip .tip) .tip)) (.node 109038608383 36833 (.node 108914385343 41 (.node 102810779647 77617 .tip .tip) .tip) (.node 112455213631 4337 (.node 109600538623 53 .tip .tip) .tip)))))) (.node 820237832191 29 (.node 225083627473 6547 (.node 163544553727 223 (.node 137437642753 89 (.node 133110169921 43 (.node 112556244991 12829 (.node 112542397873 37 .tip .tip) (.node 113122525183 23311 .tip .tip)) (.node 137421651967 28627 (.node 133127542783 101 .tip .tip) .tip)) (.node 149196111871 151 (.node 137438953471 223 (.node 137437904893 31 .tip .tip) (.node 149177330317 29 .tip .tip)) (.node 154008669181 73 (.node 153412859407 311 .tip .tip) .tip))) (.node 205059458047 3191 (.node 199447543807 227 (.node 168800018047 797 (.node 168394302463 31 .tip .tip) (.node 199422436351 1381 .tip .tip)) (.node 199699202047 37 (.node 199581761527 113 .tip .tip) .tip)) (.node 205360924903 71 (.node 205084284991 73 (.node 205084101631 56957 .tip .tip) .tip) (.node 205483138807 229 (.node 205361496061 16189 .tip .tip) .tip)))) (.node 411243118591 59 (.node 301720876543 367 (.node 274875736063 79 (.node 274827567103 677 (.node 225473916991 31 .tip .tip) (.node 274841993473 4507 .tip .tip)) (.node 301720589311 251 (.node 301684333567 2113 .tip .tip) .tip)) (.node 398894326783 977 (.node 397251411967 229 (.node 326676153343 8167 .tip .tip) .tip) (.node 411239718913 107 (.node 410719891327 787 .tip .tip) .tip))) (.node 603438301183 344263 (.node 450221545021 79 (.node 412232974333 751 (.node 412229304961 109 .tip .tip) (.node 445255140103 137 .tip .tip)) (.node 596784447487 71707 (.node 549751611391 18583 .tip .tip) .tip)) (.node 795870232447 47 (.node 672726912511 6317 (.node 655061227063 881 .tip .tip) .tip) (.node 798698537023 3919 (.node 797790174847 773713 .tip .tip) .tip))))) (.node 3289942851583 29 (.node 1648929800173 131 (.node 1308356429791 579263 (.node 1191954612223 233 (.node 824458609927 1777 (.node 821446049791 233 .tip .tip) (.node 824463327553 71 .tip .tip)) (.node 1225751527423 163 (.node 1193563516927 286873 .tip .tip) .tip)) (.node 1642879565311 80701 (.node 1597581427711 179 (.node 1345453824991 41 .tip .tip) .tip) (.node 1648722224647 127 (.node 1644972474367 571 .tip .tip) .tip))) (.node 2616712859647 73 (.node 2199006478303 26627 (.node 1800886180063 137 (.node 1648929800191 137 .tip .tip) (.node 2198746431487 61 .tip .tip)) (.node 2387127033847 23627 (.node 2199023255551 13367 .tip .tip) .tip)) (.node 3281355014143 3209 (.node 3194794148023 211 (.node 2690907650047 577 .tip .tip) .tip) (.node 3285784199167 59 (.node 3285774798463 41 .tip .tip) .tip)))) (.node 7203599679487 239 (.node 4827529428991 39839 (.node 4398012956671 311 (.node 3601772360191 809 (.node 3297859600351 83 .tip .tip) (.node 4397492864521 168943 .tip .tip)) (.node 4774254067711 641 (.node 4767804808057 281 .tip .tip) .tip)) (.node 6355222463521 2897 (.node 5233425719167 503 (.node 4827543240703 31 .tip .tip) .tip) (.node 6595719200767 89 (.node 6356022591487 20611 .tip .tip) .tip))) (.node 51122995724221 1348483 (.node 19097016270847 29 (.node 9548508135391 37 (.node 8796093022207 431 .tip .tip) (.node 10763630599933 113 .tip .tip)) (.node 35180043567103 149 (.node 28814178881023 37 .tip .tip) .tip)) (.node 408983965793791 73 (.node 140737488355327 2351 (.node 140719771664701 27827 .tip .tip) .tip) (.node 562949953421311 127 (.node 562879086658807 271 .tip .tip) .tip)))))))))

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

private def checkGraham (ct : DivTree) (tgtNum tgtDen loNum loDen limVal kFuel : ℕ) :
    ℕ → ℕ → ℕ → ℕ → List ℕ → ℕ → Bool
  | 0, _, _, _, _, _ => false
  | Nat.succ fuel, num, den, v3, tops, H =>
    forceNat (Nat.gcd num den) fun g =>
    forceNat (Nat.div num g) fun n =>
    forceNat (Nat.div den g) fun d =>
    match Nat.ble (Nat.mul tgtNum d) (Nat.mul tgtDen n) with
    | true => true
    | false =>
      match Nat.ble (Nat.mul loNum d) (Nat.mul loDen n) with
      | true => false
      | false =>
        forceNat (Nat.sub (Nat.mul tgtNum d) (Nat.mul tgtDen n)) fun gapTgt =>
        forceNat (Nat.add (Nat.div (Nat.mul n tgtDen) gapTgt) 1) fun hTgt =>
        forceNat (match Nat.blt H hTgt with | true => hTgt | false => H) fun Heff =>
        forceNat (Nat.add (Nat.add tops.length v3) 2) fun m =>
        let pruned :=
          match Nat.blt (Nat.add (Nat.mul 2 m) 1) Heff with
          | false => false
          | true => Nat.blt (Nat.mul (Nat.mul n (Nat.sub Heff 1)) loDen)
              (Nat.mul (Nat.mul loNum d) (Nat.sub (Nat.sub Heff (Nat.mul 2 m)) 1))
        match pruned with
        | true => true
        | false =>
          forceNat (Nat.sub (Nat.mul loNum d) (Nat.mul n loDen)) fun diff =>
          forceNat (Nat.add (Nat.div (Nat.mul (Nat.mul (Nat.mul 2 m) loNum) d) diff) 2) fun hRaw =>
          forceNat (Nat.add (Nat.mul 2 m) 2) fun hMin =>
          forceNat (Nat.add (match Nat.ble hRaw hMin with | true => hMin | false => hRaw) 1) fun hMax1 =>
          match Nat.ble limVal hMax1 with
          | true => false
          | false => checkSubs ct (checkGraham ct tgtNum tgtDen loNum loDen limVal kFuel fuel) n d v3 Heff hMax1 kFuel tops 1 []

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_ok_107 :
    checkGraham compTree107 4209273 4194304 4628144607983566848 4611686018431582208
      1099511627776 42 40 1 1 1 [31, 47, 107] 108 = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem kernel_ok_191 :
    checkGraham compTree191 67623741 67108864 76137563692249733136384 75557863725914390528000
      4503599627370496 54 40 1 1 3 [31, 47, 191] 192 = true := by
  decide +kernel

private def compTree199 : DivTree :=
  (.node 3071 37 .tip .tip)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_ok_199 :
    checkGraham compTree199 1062153 1048576 1167849573977161728 1152921504607895552
      1099511627776 42 40 1 1 4 [31, 47] 199 = true := by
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

/-- Envelope bound with one reserved `3`-divisible prime `q₀ ≥ 2^100` in `rem`. -/
private lemma rem_envelope_bound {rem : Finset ℕ} {tops : List ℕ} {v3 H q0 : ℕ}
    (hH : 5 ≤ H)
    (htops_nd : tops.Nodup)
    (hrem : ∀ p ∈ rem, p.Prime ∧ 5 ≤ p ∧ H ≤ p)
    (htops : ∀ t ∈ tops, t.Prime ∧ 5 ≤ t)
    (huniq : ∀ q ∈ tops.toFinset ∪ rem, (∑ p ∈ rem, (p + 1).factorization q) ≤ 1)
    (hclosed : ∀ p ∈ rem, ∀ l : ℕ, l.Prime → 3 < l → l ∣ p + 1 → l ∈ tops.toFinset ∪ rem)
    (hq0_mem : q0 ∈ rem) (hq0_big : 2 ^ 100 ≤ q0) (hq0_3 : 3 ∣ q0 + 1)
    (hv3 : (∑ p ∈ rem, (p + 1).factorization 3) ≤ v3 + 1) :
    (∏ p ∈ rem, (((p : ℚ) + 1) / (p : ℚ))) ≤
      (((H : ℚ) + 1) / ((H : ℚ) - 1)) ^ (tops.length + v3 + 2) *
      (((2 : ℚ) ^ 100 + 1) / ((2 : ℚ) ^ 100 - 1)) := by
  classical
  have hpeel := forest_peel (fun p hp => ⟨(hrem p hp).1, (hrem p hp).2.1⟩)
    (fun q hq => huniq q (Finset.mem_union_right _ hq))
  let roots := rem.filter (fun p => ∀ q ∈ rem, ¬ q ∣ p + 1)
  let R_mers := roots.filter (fun p => ∀ l : ℕ, l.Prime → l ∣ p + 1 → l = 2)
  let R_top := roots.filter (fun p => ∃ t ∈ tops.toFinset, t ∣ p + 1)
  let R_3 := (roots.erase q0).filter (fun p => 3 ∣ p + 1)
  let R_q0 : Finset ℕ := if q0 ∈ roots then {q0} else ∅
  have hcover : roots ⊆ (R_mers ∪ (R_top ∪ R_3)) ∪ R_q0 := by
    intro p hp
    by_cases hpq0 : p = q0
    · subst hpq0
      apply Finset.mem_union_right
      simp [R_q0, hp]
    · apply Finset.mem_union_left
      by_cases hm : ∀ l : ℕ, l.Prime → l ∣ p + 1 → l = 2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hm⟩)
      · apply Finset.mem_union_right
        push Not at hm
        obtain ⟨l, hlpr, hld, hl2⟩ := hm
        by_cases hl3 : l = 3
        · subst hl3
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hpq0, hp⟩, hld⟩)
        · have hlgt3 : 3 < l := by have := hlpr.two_le; omega
          have hpR := (Finset.mem_filter.mp hp).1
          have hlU := hclosed p hpR l hlpr hlgt3 hld
          rcases Finset.mem_union.mp hlU with hlt | hlR
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, l, hlt, hld⟩)
          · exfalso; exact (Finset.mem_filter.mp hp).2 l hlR hld
  have hge1 : ∀ p ∈ (R_mers ∪ (R_top ∪ R_3)) ∪ R_q0, (1 : ℚ) ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    have hp_roots : p ∈ roots := by
      rcases Finset.mem_union.mp hp with h1 | h2
      · rcases Finset.mem_union.mp h1 with h3 | h4
        · exact (Finset.mem_filter.mp h3).1
        · rcases Finset.mem_union.mp h4 with h5 | h6
          · exact (Finset.mem_filter.mp h5).1
          · exact Finset.mem_of_mem_erase (Finset.mem_filter.mp h6).1
      · dsimp [R_q0] at h2; split_ifs at h2 with hq
        · rw [Finset.mem_singleton.mp h2]; exact hq
        · exact absurd h2 (Finset.notMem_empty _)
    have hp5 : (5 : ℚ) ≤ p := by exact_mod_cast (hrem p (Finset.mem_filter.mp hp_roots).1).2.1
    rw [one_le_div (by linarith)]; linarith
  have hsub_prod : ∏ p ∈ roots, (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤
      (∏ p ∈ R_mers, (((p : ℚ) + 1) / ((p : ℚ) - 1))) *
      (∏ p ∈ R_top, (((p : ℚ) + 1) / ((p : ℚ) - 1))) *
      (∏ p ∈ R_3, (((p : ℚ) + 1) / ((p : ℚ) - 1))) *
      (∏ p ∈ R_q0, (((p : ℚ) + 1) / ((p : ℚ) - 1))) := by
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
    have ha := hprod_union_le (R_mers ∪ (R_top ∪ R_3)) R_q0 hge1
    have hb := hprod_union_le R_mers (R_top ∪ R_3) (fun x hx => hge1 x (Finset.mem_union_left _ hx))
    have hc := hprod_union_le R_top R_3 (fun x hx => hge1 x (Finset.mem_union_left _ (Finset.mem_union_right _ hx)))
    have hnn_q0 : 0 ≤ ∏ p ∈ R_q0, (((p : ℚ) + 1) / ((p : ℚ) - 1)) :=
      Finset.prod_nonneg fun x hx => zero_le_one.trans (hge1 x (Finset.mem_union_right _ hx))
    have hnn_m : 0 ≤ ∏ p ∈ R_mers, (((p : ℚ) + 1) / ((p : ℚ) - 1)) :=
      Finset.prod_nonneg fun x hx => zero_le_one.trans (hge1 x (Finset.mem_union_left _ (Finset.mem_union_left _ hx)))
    calc _ ≤ _ := h1
      _ ≤ _ := ha
      _ ≤ ((∏ p ∈ R_mers, _) * (∏ p ∈ R_top ∪ R_3, _)) * (∏ p ∈ R_q0, _) :=
          mul_le_mul_of_nonneg_right hb hnn_q0
      _ ≤ ((∏ p ∈ R_mers, _) * ((∏ p ∈ R_top, _) * (∏ p ∈ R_3, _))) * (∏ p ∈ R_q0, _) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc hnn_m) hnn_q0
      _ = _ := by ring
  have hmers : ∏ p ∈ R_mers, (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤ (((H : ℚ) + 1) / ((H : ℚ) - 1)) ^ 2 := by
    apply prod_mersenne_le hH
    intro p hp
    have hpR := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
    have hpr := (hrem p hpR).1
    have hp5 := (hrem p hpR).2.1
    have hHp := (hrem p hpR).2.2
    have hm := (Finset.mem_filter.mp hp).2
    refine ⟨hHp, (p + 1).factorization 2, ?_, ?_⟩
    · have h2d : 2 ∣ p + 1 := by
        rcases hpr.eq_two_or_odd with rfl | _ <;> omega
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
      by_contra hlt
      have hle1 : (p + 1).factorization 2 ≤ 1 := by omega
      have := Nat.pow_le_pow_right (by decide : 0 < 2) hle1
      omega
    · have hpos : p + 1 ≠ 0 := by omega
      have h2d : 2 ∣ p + 1 := by
        rcases hpr.eq_two_or_odd with rfl | _ <;> omega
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
      exact hrec.symm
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
    have hsub : R_3 ⊆ rem.erase q0 := fun p hp => by
      have ⟨hpe, _⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hpe, (Finset.mem_filter.mp (Finset.mem_of_mem_erase hpe)).1⟩
    have h1 : R_3.card ≤ ∑ p ∈ R_3, (p + 1).factorization 3 := by
      calc R_3.card = ∑ _p ∈ R_3, (1 : ℕ) := by simp
        _ ≤ ∑ p ∈ R_3, (p + 1).factorization 3 :=
          Finset.sum_le_sum fun p hp =>
            Nat.prime_three.factorization_pos_of_dvd (by omega) (Finset.mem_filter.mp hp).2
    have h2 : ∑ p ∈ R_3, (p + 1).factorization 3 ≤ ∑ p ∈ rem.erase q0, (p + 1).factorization 3 :=
      Finset.sum_le_sum_of_subset hsub
    have h3 : (∑ p ∈ rem.erase q0, (p + 1).factorization 3) + (q0 + 1).factorization 3 =
        ∑ p ∈ rem, (p + 1).factorization 3 := Finset.sum_erase_add _ _ hq0_mem
    have hq0_v : 1 ≤ (q0 + 1).factorization 3 := Nat.prime_three.factorization_pos_of_dvd (by omega) hq0_3
    omega
  have h3_prod : ∏ p ∈ R_3, (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤
      (((H : ℚ) + 1) / ((H : ℚ) - 1)) ^ v3 := by
    have h1 : ∏ p ∈ R_3, (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤
        (((H : ℚ) + 1) / ((H : ℚ) - 1)) ^ R_3.card := by
      rw [← Finset.prod_const]
      apply Finset.prod_le_prod (fun p hp => ratio_nonneg (by
        have := (hrem p (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)).1).2.1; omega))
      intro p hp
      exact ratio_anti (by omega) (hrem p (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)).1).2.2
    have hge : (1 : ℚ) ≤ ((H : ℚ) + 1) / ((H : ℚ) - 1) := by
      have : (5 : ℚ) ≤ H := by exact_mod_cast hH
      rw [one_le_div (by linarith)]; linarith
    exact h1.trans (pow_le_pow_right₀ hge h3_card)
  have hq0_prod : ∏ p ∈ R_q0, (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤
      ((2 : ℚ) ^ 100 + 1) / ((2 : ℚ) ^ 100 - 1) := by
    dsimp [R_q0]
    split_ifs with hq
    · rw [Finset.prod_singleton]
      have h := ratio_anti (a := 2 ^ 100) (b := q0) (by norm_num) hq0_big
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using h
    · rw [Finset.prod_empty]; norm_num
  have hcomb : (∏ p ∈ R_mers, (((p : ℚ) + 1) / ((p : ℚ) - 1))) *
      (∏ p ∈ R_top, (((p : ℚ) + 1) / ((p : ℚ) - 1))) *
      (∏ p ∈ R_3, (((p : ℚ) + 1) / ((p : ℚ) - 1))) *
      (∏ p ∈ R_q0, (((p : ℚ) + 1) / ((p : ℚ) - 1))) ≤
      ((((H : ℚ) + 1) / ((H : ℚ) - 1)) ^ 2) *
      ((((H : ℚ) + 1) / ((H : ℚ) - 1)) ^ tops.length) *
      ((((H : ℚ) + 1) / ((H : ℚ) - 1)) ^ v3) *
      (((2 : ℚ) ^ 100 + 1) / ((2 : ℚ) ^ 100 - 1)) := by
    have hnn_m : 0 ≤ ∏ p ∈ R_mers, (((p : ℚ) + 1) / ((p : ℚ) - 1)) :=
      Finset.prod_nonneg fun x hx => zero_le_one.trans (hge1 x (Finset.mem_union_left _ (Finset.mem_union_left _ hx)))
    have hnn_t : 0 ≤ ∏ p ∈ R_top, (((p : ℚ) + 1) / ((p : ℚ) - 1)) :=
      Finset.prod_nonneg fun x hx => zero_le_one.trans (hge1 x (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ hx))))
    have hnn_3 : 0 ≤ ∏ p ∈ R_3, (((p : ℚ) + 1) / ((p : ℚ) - 1)) :=
      Finset.prod_nonneg fun x hx => zero_le_one.trans (hge1 x (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _ hx))))
    have hnn_q : 0 ≤ ∏ p ∈ R_q0, (((p : ℚ) + 1) / ((p : ℚ) - 1)) :=
      Finset.prod_nonneg fun x hx => zero_le_one.trans (hge1 x (Finset.mem_union_right _ hx))
    have hHnn : 0 ≤ ((H : ℚ) + 1) / ((H : ℚ) - 1) := ratio_nonneg (by omega)
    have h1 := mul_le_mul hmers htop_prod hnn_t (pow_nonneg hHnn 2)
    have h2 := mul_le_mul h1 h3_prod hnn_3 (mul_nonneg (pow_nonneg hHnn 2) (pow_nonneg hHnn tops.length))
    exact mul_le_mul h2 hq0_prod hnn_q (mul_nonneg (mul_nonneg (pow_nonneg hHnn 2) (pow_nonneg hHnn tops.length)) (pow_nonneg hHnn v3))
  calc ∏ p ∈ rem, (((p : ℚ) + 1) / (p : ℚ))
      ≤ ∏ p ∈ roots, (((p : ℚ) + 1) / ((p : ℚ) - 1)) := hpeel
    _ ≤ _ := hsub_prod.trans hcomb
    _ = _ := by
      have hp : (((H : ℚ) + 1) / ((H : ℚ) - 1)) ^ (tops.length + v3 + 2) =
          (((H : ℚ) + 1) / ((H : ℚ) - 1)) ^ 2 *
          (((H : ℚ) + 1) / ((H : ℚ) - 1)) ^ tops.length *
          (((H : ℚ) + 1) / ((H : ℚ) - 1)) ^ v3 := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      rw [hp]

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

set_option maxHeartbeats 800000 in
private lemma checkGraham_sound (ct : DivTree) (tgtNum tgtDen loNum loDen limVal kFuel : ℕ)
    (htgtN : 0 < tgtNum) (htgtD : 0 < tgtDen) (hloN : 0 < loNum) (hloD : 0 < loDen)
    (hlim_pow : limVal ≤ 2 ^ (kFuel - 1)) (hlim_big : limVal ≤ 2 ^ 100) (hkf1 : 1 ≤ kFuel) :
    ∀ (fuel num den v3 : ℕ) (tops : List ℕ) (H : ℕ),
      checkGraham ct tgtNum tgtDen loNum loDen limVal kFuel fuel num den v3 tops H = true →
      ∀ (rem : Finset ℕ) (q0 : ℕ),
        0 < num → 0 < den → 5 ≤ H →
        tops.Nodup → Disjoint tops.toFinset rem →
        (∀ t ∈ tops, t.Prime ∧ 5 ≤ t) →
        (∀ p ∈ rem, p.Prime ∧ 5 ≤ p ∧ H ≤ p) →
        (∀ q ∈ tops.toFinset ∪ rem, (∑ p ∈ rem, (p + 1).factorization q) ≤ 1) →
        (∀ p ∈ rem, ∀ l : ℕ, l.Prime → 3 < l → l ∣ p + 1 → l ∈ tops.toFinset ∪ rem) →
        q0 ∈ rem → 2 ^ 100 ≤ q0 → 3 ∣ q0 + 1 →
        (∑ p ∈ rem, (p + 1).factorization 3) ≤ v3 + 1 →
        ((loNum : ℚ) / (loDen : ℚ)) * (((2 : ℚ) ^ 100 + 1) / ((2 : ℚ) ^ 100 - 1)) ≤
          ((num : ℚ) / (den : ℚ)) * (∏ p ∈ rem, (((p : ℚ) + 1) / (p : ℚ))) →
        ((num : ℚ) / (den : ℚ)) * (∏ p ∈ rem, (((p : ℚ) + 1) / (p : ℚ))) <
          (tgtNum : ℚ) / (tgtDen : ℚ) →
        False
  | 0, _, _, _, _, _, hchk, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by
      simp [checkGraham] at hchk
  | fuel + 1, num, den, v3, tops, H, hchk, rem, q0, hnum, hden, hH5, htops_nd, hdisj, htops,
      hrem, huniq, hclosed, hq0_mem, hq0_big, hq0_3, hv3, hlow, hhigh => by
    classical
    unfold checkGraham at hchk
    simp only [forceNat_eq, nat_add_eq, nat_sub_eq, nat_mul_eq, nat_div_eq] at hchk
    set g := Nat.gcd num den
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left den hnum
    have hg_num : g ∣ num := Nat.gcd_dvd_left num den
    have hg_den : g ∣ den := Nat.gcd_dvd_right num den
    set n := num / g
    set d := den / g
    have hn_pos : 0 < n := Nat.div_pos (Nat.le_of_dvd hnum hg_num) hg_pos
    have hd_pos : 0 < d := Nat.div_pos (Nat.le_of_dvd hden hg_den) hg_pos
    have hnd_eq : (n : ℚ) / (d : ℚ) = (num : ℚ) / (den : ℚ) := by
      have h1 : num = g * n := (Nat.mul_div_cancel' hg_num).symm
      have h2 : den = g * d := (Nat.mul_div_cancel' hg_den).symm
      have hgQ : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
      have hdQ : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
      rw [h1, h2]; push_cast; field_simp [hgQ, hdQ]
    rw [← hnd_eq] at hlow hhigh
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
    set gapTgt := tgtNum * d - tgtDen * n
    set hTgt := (n * tgtDen) / gapTgt + 1
    set Heff := match Nat.blt H hTgt with | true => hTgt | false => H
    set m := tops.length + v3 + 2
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
    have hcontra_at : ∀ B : ℕ, 5 ≤ B → 2 * m + 1 < B →
        (∀ p ∈ rem, B ≤ p) →
        n * (B - 1) * loDen < loNum * d * (B - 2 * m - 1) → False := by
      intro B hB5 hBm hBrem hBineq
      have henv := rem_envelope_bound hB5 htops_nd
        (fun p hp => ⟨(hrem p hp).1, (hrem p hp).2.1, hBrem p hp⟩)
        htops huniq hclosed hq0_mem hq0_big hq0_3 hv3
      have hbern := pow_ratio_le_bernoulli hBm
      have hq0_pos : (0 : ℚ) < ((2 : ℚ) ^ 100 + 1) / ((2 : ℚ) ^ 100 - 1) := by positivity
      have hnd_pos : (0 : ℚ) < (n : ℚ) / (d : ℚ) := by positivity
      have hstep1 : ((loNum : ℚ) / (loDen : ℚ)) ≤
          ((n : ℚ) / (d : ℚ)) * (((B : ℚ) - 1) / ((B : ℚ) - 2 * (m : ℚ) - 1)) := by
        have h1 : ((loNum : ℚ) / (loDen : ℚ)) * (((2 : ℚ) ^ 100 + 1) / ((2 : ℚ) ^ 100 - 1)) ≤
            (((n : ℚ) / (d : ℚ)) * (((B : ℚ) - 1) / ((B : ℚ) - 2 * (m : ℚ) - 1))) *
            (((2 : ℚ) ^ 100 + 1) / ((2 : ℚ) ^ 100 - 1)) := by
          calc _ ≤ ((n : ℚ) / (d : ℚ)) * ∏ p ∈ rem, (((p : ℚ) + 1) / (p : ℚ)) := hlow
            _ ≤ ((n : ℚ) / (d : ℚ)) *
                ((((B : ℚ) + 1) / ((B : ℚ) - 1)) ^ m * (((2 : ℚ) ^ 100 + 1) / ((2 : ℚ) ^ 100 - 1))) :=
                mul_le_mul_of_nonneg_left henv hnd_pos.le
            _ ≤ ((n : ℚ) / (d : ℚ)) *
                ((((B : ℚ) - 1) / ((B : ℚ) - 2 * (m : ℚ) - 1)) * (((2 : ℚ) ^ 100 + 1) / ((2 : ℚ) ^ 100 - 1))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hbern hq0_pos.le) hnd_pos.le
            _ = _ := by ring
        exact le_of_mul_le_mul_right h1 hq0_pos
      have hB1Q : ((B - 1 : ℕ) : ℚ) = (B : ℚ) - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      have hB2Q : ((B - 2 * m - 1 : ℕ) : ℚ) = (B : ℚ) - 2 * (m : ℚ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      have hden_pos : (0 : ℚ) < (B : ℚ) - 2 * (m : ℚ) - 1 := by
        have : 2 * (m : ℚ) + 1 < B := by exact_mod_cast hBm
        linarith
      have hloDQ : (0 : ℚ) < loDen := Nat.cast_pos.mpr hloD
      have hdQ : (0 : ℚ) < d := Nat.cast_pos.mpr hd_pos
      have hcross_le : (loNum : ℚ) * ((d : ℚ) * ((B : ℚ) - 2 * (m : ℚ) - 1)) ≤
          ((n : ℚ) * ((B : ℚ) - 1)) * (loDen : ℚ) := by
        rw [div_mul_div_comm, div_le_div_iff₀ hloDQ (mul_pos hdQ hden_pos)] at hstep1
        exact hstep1
      have hstrictQ : ((n * (B - 1) * loDen : ℕ) : ℚ) < ((loNum * d * (B - 2 * m - 1) : ℕ) : ℚ) := by
        exact_mod_cast hBineq
      push_cast at hstrictQ
      rw [hB1Q, hB2Q] at hstrictQ
      linarith
    cases hpr : (match Nat.blt (2 * m + 1) Heff with
      | false => false
      | true => Nat.blt (n * (Heff - 1) * loDen) (loNum * d * (Heff - 2 * m - 1)))
    · rw [hpr] at hchk
      set diff := loNum * d - n * loDen
      set hRaw := (2 * m * loNum * d) / diff + 2
      set hMin := 2 * m + 2
      set hMax := match Nat.ble hRaw hMin with | true => hMin | false => hRaw
      set hMax1 := hMax + 1
      have hlim_gt : hMax1 < limVal := by
        by_contra hle; push Not at hle
        have hb : Nat.ble limVal hMax1 = true := Nat.ble_eq.mpr hle
        rw [hb] at hchk
        exact Bool.noConfusion hchk
      have hble3 : Nat.ble limVal hMax1 = false := ble_false_of_lt hlim_gt
      rw [hble3] at hchk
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
      let p0 := rem.min' ⟨q0, hq0_mem⟩
      have hp0_mem : p0 ∈ rem := rem.min'_mem ⟨q0, hq0_mem⟩
      have hp0_pr := (hrem p0 hp0_mem).1
      have hp0_5 := (hrem p0 hp0_mem).2.1
      have hp0_Heff := (hrem_Heff p0 hp0_mem).2.2
      have hp0_le_hMax : p0 + 1 ≤ hMax1 := by
        by_contra hgt; push Not at hgt
        have hall_ge : ∀ p ∈ rem, hMax1 ≤ p := fun p hp => by
          have := rem.min'_le p hp; omega
        have hnlo_lt : n * loDen < loNum * d := by linarith
        have hdiff_pos : 0 < diff := by dsimp [diff]; omega
        have hdiff_mul : 2 * m * loNum * d < diff * hMax := by
          have hstep : (2 * m * loNum * d) / diff + 1 ≤ hMax := by dsimp [hRaw] at hMax_ge_raw; omega
          have hle : ((2 * m * loNum * d) / diff + 1) * diff ≤ hMax * diff :=
            Nat.mul_le_mul_right diff hstep
          have hlt2 : 2 * m * loNum * d < ((2 * m * loNum * d) / diff + 1) * diff := by
            have : ((2 * m * loNum * d) / diff + 1) * diff =
                diff * ((2 * m * loNum * d) / diff) + diff := by ring
            rw [this]
            have := Nat.div_add_mod (2 * m * loNum * d) diff
            have := Nat.mod_lt (2 * m * loNum * d) hdiff_pos
            omega
          nlinarith
        have hineq : n * (hMax1 - 1) * loDen < loNum * d * (hMax1 - 2 * m - 1) := by
          have hs1 : hMax1 - 1 = hMax := Nat.add_sub_cancel hMax 1
          have hs2 : hMax1 - 2 * m - 1 = hMax - 2 * m := by dsimp [hMax1]; omega
          rw [hs1, hs2]
          have hdiff_eq : diff + n * loDen = loNum * d := by dsimp [diff]; omega
          have h2m_le : 2 * m ≤ hMax := by dsimp [hMin] at hMax_ge_min; omega
          have hmul_sub : loNum * d * (hMax - 2 * m) + loNum * d * (2 * m) = loNum * d * hMax := by
            rw [← Nat.mul_add, Nat.sub_add_cancel h2m_le]
          have hmul_diff : diff * hMax + n * loDen * hMax = loNum * d * hMax := by
            rw [← Nat.add_mul, hdiff_eq]
          have : n * hMax * loDen = n * loDen * hMax := by ring
          have : loNum * d * (2 * m) = 2 * m * loNum * d := by ring
          omega
        exact hcontra_at hMax1 (by dsimp [hMax1, hMin] at *; omega) (by dsimp [hMax1, hMin] at *; omega)
          hall_ge hineq
      have hp0_ne_q0 : p0 ≠ q0 := by omega
      have hq0_er : q0 ∈ rem.erase p0 := Finset.mem_erase.mpr ⟨hp0_ne_q0.symm, hq0_mem⟩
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
        have hsum_er := Finset.sum_erase_add rem (fun y => (y + 1).factorization 3) hp0_mem
        have hq0_le : (q0 + 1).factorization 3 ≤ ∑ y ∈ rem.erase p0, (y + 1).factorization 3 :=
          Finset.single_le_sum (f := fun y => (y + 1).factorization 3) (fun _ _ => Nat.zero_le _) hq0_er
        have hq0_v : 1 ≤ (q0 + 1).factorization 3 := Nat.prime_three.factorization_pos_of_dvd (by omega) hq0_3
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
          ext l
          simp only [U, Finset.mem_union, Finset.mem_filter]
          have htri : 3 < l ∨ l ≤ 3 := by omega
          tauto
        have hdisjU : Disjoint U ((p0 + 1).primeFactors.filter (fun l => l ≤ 3)) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          have := (Finset.mem_filter.mp hx1).2
          have := (Finset.mem_filter.mp hx2).2
          omega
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
        checkSubs_sound ct (checkGraham ct tgtNum tgtDen loNum loDen limVal kFuel fuel)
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
      have hv3' : (∑ p ∈ rem.erase p0, (p + 1).factorization 3) ≤ (v3 - j) + 1 := by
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
      exact checkGraham_sound ct tgtNum tgtDen loNum loDen limVal kFuel htgtN htgtD hloN hloD
        hlim_pow hlim_big hkf1 fuel (n * (p0 + 1)) (d * p0) (v3 - j) (p0 :: kept') (p0 + 1)
        hstep_ok (rem.erase p0) q0 (Nat.mul_pos hn_pos (by omega)) (Nat.mul_pos hd_pos (by omega))
        (by omega) htops'_nd hdisj' htops' hrem' huniq' hclosed' hq0_er hq0_big hq0_3 hv3'
        (hprod_eq ▸ hlow) (hprod_eq ▸ hhigh)
    · cases h1 : Nat.blt (2 * m + 1) Heff
      · rw [h1] at hpr; exact Bool.noConfusion hpr
      · rw [h1] at hpr
        exact hcontra_at Heff hHeff_ge5 (Nat.blt_eq.mp h1) (fun p hp => (hrem_Heff p hp).2.2) (Nat.blt_eq.mp hpr)

/- ### Connect Equation to `checkGraham_sound` -/

private lemma ratio_bounds_of_bal {a L D : ℕ} {R : Finset ℕ}
    (ha : 100 ≤ a) (hL : 0 < L) (hD : 0 < D)
    (hR : ∀ r ∈ R, 0 < r)
    (hbal : (2 ^ a + 1) * (2 * L) * (∏ r ∈ R, (r + 1)) = 2 ^ (a + 1) * D * (∏ r ∈ R, r)) :
    ((D : ℚ) / (L : ℚ)) * ((2 : ℚ) ^ 100 / ((2 : ℚ) ^ 100 + 1)) ≤
      ∏ r ∈ R, (((r : ℚ) + 1) / (r : ℚ)) ∧
    (∏ r ∈ R, (((r : ℚ) + 1) / (r : ℚ))) < (D : ℚ) / (L : ℚ) := by
  have hR_prod_pos : (0 : ℚ) < ∏ r ∈ R, (r : ℚ) :=
    Finset.prod_pos fun r hr => Nat.cast_pos.mpr (hR r hr)
  have hprod_div : ∏ r ∈ R, (((r : ℚ) + 1) / (r : ℚ)) =
      (∏ r ∈ R, ((r : ℚ) + 1)) / (∏ r ∈ R, (r : ℚ)) := by
    rw [Finset.prod_div_distrib]
  have hbalQ : (((2 : ℚ) ^ a + 1) * (2 * (L : ℚ))) * (∏ r ∈ R, ((r : ℚ) + 1)) =
      (2 : ℚ) ^ (a + 1) * (D : ℚ) * (∏ r ∈ R, (r : ℚ)) := by
    have h := congrArg (Nat.cast (R := ℚ)) hbal
    push_cast at h
    exact h
  have hpow2 : (2 : ℚ) ^ (a + 1) = 2 * (2 : ℚ) ^ a := by rw [pow_succ, mul_comm]
  have hLQ : (0 : ℚ) < L := Nat.cast_pos.mpr hL
  have hDQ : (0 : ℚ) < D := Nat.cast_pos.mpr hD
  have h2a_pos : (0 : ℚ) < (2 : ℚ) ^ a := by positivity
  have hexact : ∏ r ∈ R, (((r : ℚ) + 1) / (r : ℚ)) =
      ((D : ℚ) / (L : ℚ)) * ((2 : ℚ) ^ a / ((2 : ℚ) ^ a + 1)) := by
    rw [hprod_div]
    rw [hpow2] at hbalQ
    field_simp [hR_prod_pos.ne', hLQ.ne', (by positivity : (2 : ℚ) ^ a + 1 ≠ 0)]
    linarith
  rw [hexact]
  constructor
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hpow_le : (2 : ℚ) ^ 100 ≤ (2 : ℚ) ^ a := pow_le_pow_right₀ (by norm_num) ha
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · have hlt1 : (2 : ℚ) ^ a / ((2 : ℚ) ^ a + 1) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    nlinarith [div_pos hDQ hLQ]

private lemma prime_dvd_and_uniq {a L D e3 : ℕ} {R : Finset ℕ} {tops : List ℕ}
    (hD_eq : D = 3 ^ e3 * (∏ t ∈ tops.toFinset, t))
    (hL_pow2 : ∃ e : ℕ, L = 2 ^ e)
    (htops_pr : ∀ t ∈ tops, t.Prime ∧ 5 ≤ t)
    (hR_pr : ∀ r ∈ R, r.Prime ∧ 5 ≤ r)
    (hdisj : Disjoint tops.toFinset R)
    (hbal : (2 ^ a + 1) * L * (∏ r ∈ R, (r + 1)) = 2 ^ (a + 1) * D * (∏ r ∈ R, r)) :
    (∀ q ∈ tops.toFinset ∪ R, (∑ p ∈ R, (p + 1).factorization q) ≤ 1) ∧
    (∀ p ∈ R, ∀ l : ℕ, l.Prime → 3 < l → l ∣ p + 1 → l ∈ tops.toFinset ∪ R) := by
  have hD_pos : 0 < D := by
    rw [hD_eq]
    exact Nat.mul_pos (by positivity) (Finset.prod_pos fun t ht => (htops_pr t (List.mem_toFinset.mp ht)).1.pos)
  have hR_pos : 0 < ∏ r ∈ R, r := Finset.prod_pos fun r hr => (hR_pr r hr).1.pos
  have hS_pos : 0 < ∏ r ∈ R, (r + 1) := Finset.prod_pos fun r _ => Nat.succ_pos r
  have hL_pos : 0 < L := by obtain ⟨e, rfl⟩ := hL_pow2; positivity
  have hrhs_fac : ∀ q : ℕ, q.Prime → 3 < q →
      (2 ^ (a + 1) * D * (∏ r ∈ R, r)).factorization q =
        (if q ∈ tops.toFinset then 1 else 0) + (if q ∈ R then 1 else 0) := by
    intro q hq hq3
    have hq2 : q ≠ 2 := by omega
    have hq3' : q ≠ 3 := by omega
    rw [Nat.factorization_mul (Nat.mul_ne_zero (by positivity) hD_pos.ne') hR_pos.ne',
        Finsupp.add_apply,
        Nat.factorization_mul (by positivity) hD_pos.ne', Finsupp.add_apply]
    have hf2 : (2 ^ (a + 1)).factorization q = 0 := by
      rw [Nat.factorization_pow, Finsupp.smul_apply, Nat.prime_two.factorization, Finsupp.single_apply,
          if_neg hq2.symm, smul_zero]
    have hfD : D.factorization q = if q ∈ tops.toFinset then 1 else 0 := by
      conv_lhs => rw [hD_eq]
      rw [Nat.factorization_mul (by positivity)
            (Finset.prod_ne_zero_iff.mpr fun t ht => (htops_pr t (List.mem_toFinset.mp ht)).1.ne_zero),
          Finsupp.add_apply]
      have hf3 : (3 ^ e3).factorization q = 0 := by
        rw [Nat.factorization_pow, Finsupp.smul_apply, Nat.prime_three.factorization, Finsupp.single_apply,
            if_neg hq3'.symm, smul_zero]
      rw [hf3, zero_add, Nat.factorization_prod (fun t ht => (htops_pr t (List.mem_toFinset.mp ht)).1.ne_zero),
          Finsupp.finsetSum_apply]
      rw [Finset.sum_congr rfl fun t ht => by
            rw [(htops_pr t (List.mem_toFinset.mp ht)).1.factorization, Finsupp.single_apply]]
      exact Finset.sum_ite_eq' tops.toFinset q _
    have hfR : (∏ r ∈ R, r).factorization q = if q ∈ R then 1 else 0 := by
      rw [Nat.factorization_prod (fun r hr => (hR_pr r hr).1.ne_zero), Finsupp.finsetSum_apply]
      rw [Finset.sum_congr rfl fun r hr => by
            rw [(hR_pr r hr).1.factorization, Finsupp.single_apply]]
      exact Finset.sum_ite_eq' R q _
    rw [hf2, zero_add, hfD, hfR]
  have hlhs_le : ∀ q : ℕ, (∑ p ∈ R, (p + 1).factorization q) ≤
      (2 ^ (a + 1) * D * (∏ r ∈ R, r)).factorization q := by
    intro q
    rw [← hbal, Nat.factorization_mul (Nat.mul_ne_zero (by positivity) hL_pos.ne') hS_pos.ne',
        Finsupp.add_apply, Nat.factorization_prod (fun r _ => Nat.succ_ne_zero r),
        Finsupp.finsetSum_apply]
    exact Nat.le_add_left _ _
  constructor
  · intro q hq
    have ⟨hqpr, hq5⟩ : q.Prime ∧ 5 ≤ q := by
      rcases Finset.mem_union.mp hq with hqt | hqR
      · exact htops_pr q (List.mem_toFinset.mp hqt)
      · exact hR_pr q hqR
    have h1 := (hlhs_le q).trans (le_of_eq (hrhs_fac q hqpr (by omega)))
    by_cases hqt : q ∈ tops.toFinset
    · have hqnR : q ∉ R := Finset.disjoint_left.mp hdisj hqt
      simp only [hqt, hqnR, ↓reduceIte] at h1; exact h1
    · simp only [hqt, ↓reduceIte, zero_add] at h1
      split_ifs at h1 <;> omega
  · intro p hp l hlpr hl3 hld
    have hv1 : 1 ≤ (p + 1).factorization l := hlpr.factorization_pos_of_dvd (by omega) hld
    have hsum : 1 ≤ ∑ r ∈ R, (r + 1).factorization l :=
      hv1.trans (Finset.single_le_sum (f := fun r => (r + 1).factorization l) (fun _ _ => Nat.zero_le _) hp)
    have h2 := hsum.trans ((hlhs_le l).trans (le_of_eq (hrhs_fac l hlpr hl3)))
    by_contra hnot
    have ⟨hnt, hnR⟩ := Finset.notMem_union.mp hnot
    simp only [hnt, hnR, ↓reduceIte] at h2
    omega

/- ### Force 127 and Gap After 127 -/

private lemma prod_id_le_prod_succ (S : Finset ℕ) :
    (∏ s ∈ S, s) ≤ ∏ s ∈ S, (s + 1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    simp only [Finset.prod_insert ha]
    exact Nat.mul_le_mul (Nat.le_succ a) ih

private lemma gap_after_127 {p : ℕ} {R : Finset ℕ} (hp : 20 ≤ p)
    (hR : ∀ r ∈ R, 0 < r) (h127 : 127 ∈ R)
    (hbal : (2 ^ p + 1) * (∏ s ∈ R, (s + 1)) = 2 ^ (p - 20) * 1062153 * (∏ s ∈ R, s)) :
    ∀ r ∈ R, r ≠ 127 → 199 ≤ r := by
  classical
  intro r hr hr127
  let T := (R.erase 127).erase r
  let A := ∏ s ∈ T, (s + 1)
  let B := ∏ s ∈ T, s
  let P := 2 ^ (p - 20)
  have hre : r ∈ R.erase 127 := Finset.mem_erase.mpr ⟨hr127, hr⟩
  have hT : T ⊆ R := fun s hs => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hs)
  have hB : 0 < B := Finset.prod_pos fun s hs => hR s (hT hs)
  have hP : 0 < P := by dsimp [P]; positivity
  have hBA : B ≤ A := prod_id_le_prod_succ T
  have hL : (∏ s ∈ R, (s + 1)) = 128 * (r + 1) * A := by
    rw [← Finset.mul_prod_erase R (fun s : ℕ => s + 1) h127,
        ← Finset.mul_prod_erase (R.erase 127) (fun s : ℕ => s + 1) hre]
    dsimp [A, T]; ring
  have hN : (∏ s ∈ R, s) = 127 * r * B := by
    rw [← Finset.mul_prod_erase R (fun s : ℕ => s) h127,
        ← Finset.mul_prod_erase (R.erase 127) (fun s : ℕ => s) hre]
    dsimp [B, T]; ring
  have hpow : 2 ^ p = 1048576 * P := by
    have : p = (p - 20) + 20 := by omega
    conv_lhs => rw [this, pow_add]
    dsimp [P]; ring
  have hbound : P * B * (134217728 * (r + 1)) ≤ P * B * (134893431 * r) := by
    calc P * B * (134217728 * (r + 1))
        = (1048576 * P) * (128 * (r + 1) * B) := by ring
      _ ≤ (1048576 * P) * (128 * (r + 1) * A) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hBA)
      _ ≤ (1048576 * P + 1) * (128 * (r + 1) * A) := Nat.mul_le_mul_right _ (Nat.le_succ _)
      _ = (2 ^ p + 1) * (∏ s ∈ R, (s + 1)) := by rw [hpow, hL]
      _ = 2 ^ (p - 20) * 1062153 * (∏ s ∈ R, s) := hbal
      _ = P * B * (134893431 * r) := by rw [hN]; dsimp [P]; ring
  by_contra hlt
  have hrle : r ≤ 198 := by omega
  have hcoeff : 134893431 * r < 134217728 * (r + 1) := by omega
  have hstrict := Nat.mul_lt_mul_of_pos_left hcoeff (Nat.mul_pos hP hB)
  omega

private lemma two_pow_mod_nine {p : ℕ} (hp : p % 6 = 5) : (2 ^ p + 1) % 9 = 6 := by
  have h6 : p = 6 * (p / 6) + 5 := by omega
  rw [h6, pow_add, pow_mul]
  have h26 : (2 ^ 6) % 9 = 1 := by decide
  have hpow : ∀ k : ℕ, ((2 ^ 6) ^ k) % 9 = 1 := by
    intro k
    induction k with
    | zero => decide
    | succ k ih => rw [pow_succ, Nat.mul_mod, ih, h26]
  rw [Nat.add_mod, Nat.mul_mod, hpow (p / 6)]
  decide

private lemma exists_prime_mod3_eq2 {M : ℕ} (hM : M % 3 = 2) :
    ∃ q : ℕ, q.Prime ∧ q ∣ M ∧ q % 3 = 2 := by
  have hMne : M ≠ 0 := by omega
  have hlist : ∀ L : List ℕ, (∀ x ∈ L, x.Prime ∧ x % 3 ≠ 2) → L.prod % 3 ≠ 2 := by
    intro L hL
    induction L with
    | nil => decide
    | cons x xs ih =>
      have hx := hL x (List.mem_cons_self ..)
      have hxs := ih fun y hy => hL y (List.mem_cons_of_mem _ hy)
      rw [List.prod_cons, Nat.mul_mod]
      have : x % 3 = 0 ∨ x % 3 = 1 := by omega
      rcases this with h0 | h1
      · rw [h0]; simp
      · rw [h1]; omega
  by_contra hno
  push Not at hno
  have hall : ∀ x ∈ M.primeFactorsList, x.Prime ∧ x % 3 ≠ 2 := fun x hx =>
    ⟨Nat.prime_of_mem_primeFactorsList hx, hno x (Nat.prime_of_mem_primeFactorsList hx) (Nat.dvd_of_mem_primeFactorsList hx)⟩
  have hne := hlist M.primeFactorsList hall
  rw [Nat.prod_primeFactorsList hMne] at hne
  exact hne hM

private lemma exists_large_q3 {p : ℕ} {R : Finset ℕ}
    (hp : p.Prime) (hp200 : 2 ^ 200 ≤ p) (hp3 : p % 3 = 2)
    (hR : ∀ r ∈ R, r.Prime ∧ 107 ≤ r)
    (hbal : (2 ^ p + 1) * (∏ r ∈ R, (r + 1)) = 2 ^ (p - 20) * 1062153 * (∏ r ∈ R, r)) :
    (∃ q0 ∈ R, 2 ^ 100 ≤ q0 ∧ 3 ∣ q0 + 1) ∧ (∑ r ∈ R, (r + 1).factorization 3) = 5 := by
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | hodd
    · exfalso; norm_num at hp200
    · exact hodd
  have hp6 : p % 6 = 5 := by omega
  have hmod9 : (2 ^ p + 1) % 9 = 6 := two_pow_mod_nine hp6
  have h3dvd : 3 ∣ 2 ^ p + 1 := by omega
  have h9ndvd : ¬ 9 ∣ 2 ^ p + 1 := by omega
  have hv3_seed : (2 ^ p + 1).factorization 3 = 1 := by
    have hge1 : 1 ≤ (2 ^ p + 1).factorization 3 := Nat.prime_three.factorization_pos_of_dvd (by positivity) h3dvd
    have hlt2 : ¬ 2 ≤ (2 ^ p + 1).factorization 3 := by
      intro h2
      have h9 : 3 ^ 2 ∣ 2 ^ p + 1 := (Nat.prime_three.pow_dvd_iff_le_factorization (by positivity)).mpr h2
      exact h9ndvd h9
    omega
  -- Exact sum of v3 over R = 5
  have hv3_sum : (∑ r ∈ R, (r + 1).factorization 3) = 5 := by
    have hR_pos : 0 < ∏ r ∈ R, r := Finset.prod_pos fun r hr => (hR r hr).1.pos
    have hS_pos : 0 < ∏ r ∈ R, (r + 1) := Finset.prod_pos fun r _ => Nat.succ_pos r
    have hfac := congrArg (fun x : ℕ => x.factorization 3) hbal
    rw [Nat.factorization_mul (by positivity) hS_pos.ne', Finsupp.add_apply,
        Nat.factorization_prod (fun r _ => Nat.succ_ne_zero r), Finsupp.finsetSum_apply,
        Nat.factorization_mul (Nat.mul_ne_zero (by positivity) (by decide)) hR_pos.ne',
        Finsupp.add_apply,
        Nat.factorization_mul (by positivity) (by decide), Finsupp.add_apply] at hfac
    have hf2 : (2 ^ (p - 20)).factorization 3 = 0 := by
      rw [Nat.factorization_pow, Finsupp.smul_apply, Nat.prime_two.factorization, Finsupp.single_apply]
      simp
    have hfC : (1062153 : ℕ).factorization 3 = 6 := by
      have h1 : (1062153 : ℕ) = 3 ^ 6 * 1457 := by decide
      rw [h1, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
          Nat.factorization_pow, Finsupp.smul_apply, Nat.prime_three.factorization, Finsupp.single_apply]
      have h2 : (1457 : ℕ).factorization 3 = 0 :=
        Nat.factorization_eq_zero_of_not_dvd (by decide)
      simp [h2]
    have hfR : (∏ r ∈ R, r).factorization 3 = 0 := by
      rw [Nat.factorization_prod (fun r hr => (hR r hr).1.ne_zero), Finsupp.finsetSum_apply]
      apply Finset.sum_eq_zero
      intro r hr
      have hr3 : r ≠ 3 := by have := (hR r hr).2; omega
      rw [(hR r hr).1.factorization, Finsupp.single_apply, if_neg hr3]
    rw [hv3_seed, hf2, hfC, hfR] at hfac
    simp only [Nat.succ_eq_add_one] at hfac
    omega
  -- Find q0 | (2^p + 1) / 3 with q0 % 3 = 2
  set M := (2 ^ p + 1) / 3
  have hM3 : M % 3 = 2 := by dsimp [M]; omega
  obtain ⟨q0, hq0_pr, hq0_dvdM, hq0_mod3⟩ := exists_prime_mod3_eq2 hM3
  have hq0_dvd : q0 ∣ 2 ^ p + 1 := hq0_dvdM.trans (Nat.div_dvd_of_dvd h3dvd)
  have hq0_ne2 : q0 ≠ 2 := by
    intro h2; subst h2
    have hodd : (2 ^ p + 1) % 2 = 1 := by
      have hp1 : 1 ≤ p := le_trans (by norm_num : 1 ≤ 2 ^ 200) hp200
      have h2p : 2 ∣ 2 ^ p := dvd_pow_self 2 (by omega)
      omega
    omega
  have hq0_ne3 : q0 ≠ 3 := by omega
  -- Show 2 * p ∣ q0 - 1 via orderOf (2 : ZMod q0) = 2 * p
  have hq0_big : 2 ^ 100 ≤ q0 := by
    have : Fact q0.Prime := ⟨hq0_pr⟩
    have h2p_eq : (2 : ZMod q0) ^ p = -1 := by
      have h0 : ((2 ^ p + 1 : ℕ) : ZMod q0) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hq0_dvd
      push_cast at h0
      exact eq_neg_of_add_eq_zero_left h0
    have h2_2p : (2 : ZMod q0) ^ (2 * p) = 1 := by
      rw [mul_comm, pow_mul, h2p_eq]; norm_num
    have hord_dvd : orderOf (2 : ZMod q0) ∣ 2 * p := orderOf_dvd_of_pow_eq_one h2_2p
    have hneg_ne1 : (-1 : ZMod q0) ≠ 1 := by
      intro h
      have h2z : ((2 : ℕ) : ZMod q0) = 0 := by
        push_cast
        linear_combination -h
      have hq2 : q0 ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q0).mp h2z
      rcases (Nat.dvd_prime Nat.prime_two).mp hq2 with h1 | h2
      · exact hq0_pr.ne_one h1
      · exact hq0_ne2 h2
    have hord_ndvd_p : ¬ orderOf (2 : ZMod q0) ∣ p := by
      intro hd
      have h1 : (2 : ZMod q0) ^ p = 1 := orderOf_dvd_iff_pow_eq_one.mp hd
      rw [h2p_eq] at h1
      exact hneg_ne1 h1
    have hord_ne2 : orderOf (2 : ZMod q0) ≠ 2 := by
      intro h2
      have h22 : (2 : ZMod q0) ^ 2 = 1 := by rw [← h2]; exact pow_orderOf_eq_one _
      have h3z : ((3 : ℕ) : ZMod q0) = 0 := by
        have : (2 : ZMod q0) ^ 2 - 1 = 0 := sub_eq_zero.mpr h22
        norm_num at this
        simpa using this
      have hq3 : q0 ∣ 3 := (ZMod.natCast_eq_zero_iff 3 q0).mp h3z
      rcases (Nat.dvd_prime Nat.prime_three).mp hq3 with h1 | h3
      · exact hq0_pr.ne_one h1
      · exact hq0_ne3 h3
    have hord_eq : orderOf (2 : ZMod q0) = 2 * p := by
      rcases (Nat.dvd_mul.mp hord_dvd) with ⟨a, b, ha, hb, hab⟩
      rcases (Nat.dvd_prime Nat.prime_two).mp ha with rfl | rfl <;>
      rcases (Nat.dvd_prime hp).mp hb with rfl | rfl
      · exfalso; exact hord_ndvd_p (by rw [← hab]; exact one_dvd p)
      · exfalso; exact hord_ndvd_p (by rw [← hab]; simp)
      · exfalso; exact hord_ne2 (by rw [← hab])
      · exact hab.symm
    have h2ne0 : (2 : ZMod q0) ≠ 0 := by
      intro h0
      have hq2 : q0 ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q0).mp (by simpa using h0)
      rcases (Nat.dvd_prime Nat.prime_two).mp hq2 with h1 | h2
      · exact hq0_pr.ne_one h1
      · exact hq0_ne2 h2
    have hflt : (2 : ZMod q0) ^ (q0 - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2ne0
    have h2p_dvd : 2 * p ∣ q0 - 1 := by
      rw [← hord_eq]; exact orderOf_dvd_of_pow_eq_one hflt
    have hle : 2 * p ≤ q0 - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hq0_pr.one_lt) h2p_dvd
    have h100 : 2 ^ 100 ≤ 2 ^ 200 := Nat.pow_le_pow_right (by decide) (by decide)
    omega
  -- Show q0 ∈ R (since q0 ≥ 2^100 > 1062153)
  have hq0_mem : q0 ∈ R := by
    have hd1 : q0 ∣ 2 ^ (p - 20) * 1062153 * (∏ r ∈ R, r) := by
      rw [← hbal]; exact dvd_mul_of_dvd_left hq0_dvd _
    have hq0_gt : 1062153 < q0 := by
      have : 1062153 < 2 ^ 100 := by norm_num
      omega
    have hnd2 : ¬ q0 ∣ 2 ^ (p - 20) := fun h => hq0_ne2 ((Nat.prime_dvd_prime_iff_eq hq0_pr Nat.prime_two).mp (hq0_pr.dvd_of_dvd_pow h))
    have hndC : ¬ q0 ∣ 1062153 := fun h => by have := Nat.le_of_dvd (by decide) h; omega
    have hndL : ¬ q0 ∣ 2 ^ (p - 20) * 1062153 := fun h => (hq0_pr.dvd_mul.mp h).elim hnd2 hndC
    have hdR : q0 ∣ ∏ r ∈ R, r := (hq0_pr.dvd_mul.mp hd1).resolve_left hndL
    obtain ⟨r, hrR, hqr⟩ := (Prime.dvd_finsetProd_iff hq0_pr.prime _).mp hdR
    have heq : q0 = r := (Nat.prime_dvd_prime_iff_eq hq0_pr (hR r hrR).1).mp hqr
    exact heq ▸ hrR
  exact ⟨⟨q0, hq0_mem, hq0_big, by omega⟩, hv3_sum⟩

private lemma min_cand_107_191 {m : ℕ} (hm_pr : m.Prime) (hm107 : 107 ≤ m)
    (hm199 : m < 199) (hm127 : m ≠ 127)
    (hdiv : ∀ l : ℕ, l.Prime → 3 < l → l ∣ m + 1 → l = 31 ∨ l = 47) :
    m = 107 ∨ m = 191 := by
  have hcheck : ∀ x ∈ Finset.Ico 107 199,
      x = 107 ∨ x = 127 ∨ x = 191 ∨
      (∃ d ∈ ([2, 3, 5, 7, 11, 13] : List ℕ), d ∣ x) ∨
      (∃ l ∈ ([5, 7, 11, 13, 17, 19, 23, 29, 37, 41, 43, 53, 59, 67, 73, 79, 83, 89, 97] : List ℕ), l ∣ x + 1) := by
    decide
  rcases hcheck m (Finset.mem_Ico.mpr ⟨hm107, hm199⟩) with rfl | rfl | rfl | ⟨d, hd, hdm⟩ | ⟨l, hl, hlm⟩
  · exact Or.inl rfl
  · exact absurd rfl hm127
  · exact Or.inr rfl
  · exfalso
    have hd_bnd : 1 < d ∧ d < 107 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hm_pr.eq_one_or_self_of_dvd d hdm with rfl | rfl <;> omega
  · exfalso
    have hl_spec : l.Prime ∧ 3 < l ∧ l ≠ 31 ∧ l ≠ 47 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    rcases hdiv l hl_spec.1 hl_spec.2.1 hlm with h31 | h47
    · exact hl_spec.2.2.1 h31
    · exact hl_spec.2.2.2 h47

theorem solve_H1 :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2.H1 := by
  classical
  intro p hp hp200 hp3 R hR hbal
  have hp20 : 20 ≤ p := le_trans (by norm_num : 20 ≤ 2 ^ 200) hp200
  have hp100 : 100 ≤ p := le_trans (by norm_num : 100 ≤ 2 ^ 200) hp200
  by_cases h127 : 127 ∈ R
  · exact ⟨h127, gap_after_127 hp20 (fun r hr => (hR r hr).1.pos) h127 hbal⟩
  · exfalso
    obtain ⟨⟨q0, hq0_mem, hq0_big, hq0_3⟩, hv3_R⟩ := exists_large_q3 hp hp200 hp3 hR hbal
    -- Convert balance to standard form (2^p + 1) * (2 * 2^20) * ∏(r+1) = 2^(p+1) * 1062153 * ∏ r
    have hbal_std : (2 ^ p + 1) * 2 ^ 21 * (∏ r ∈ R, (r + 1)) = 2 ^ (p + 1) * 1062153 * (∏ r ∈ R, r) := by
      have heq : 2 ^ (p + 1) = 2 ^ 21 * 2 ^ (p - 20) := by
        rw [← pow_add]; congr 1; omega
      calc (2 ^ p + 1) * 2 ^ 21 * (∏ r ∈ R, (r + 1))
          = 2 ^ 21 * ((2 ^ p + 1) * (∏ r ∈ R, (r + 1))) := by ring
        _ = 2 ^ 21 * (2 ^ (p - 20) * 1062153 * (∏ r ∈ R, r)) := by rw [hbal]
        _ = 2 ^ (p + 1) * 1062153 * (∏ r ∈ R, r) := by rw [heq]; ring
    have hR5 : ∀ r ∈ R, r.Prime ∧ 5 ≤ r := fun r hr => ⟨(hR r hr).1, by have := (hR r hr).2; omega⟩
    have hdisj0 : Disjoint ([31, 47] : List ℕ).toFinset R := by
      rw [Finset.disjoint_left]; intro x hx hxR
      simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hx
      have := (hR x hxR).2; omega
    have hDeq0 : (1062153 : ℕ) = 3 ^ 6 * ∏ t ∈ ([31, 47] : List ℕ).toFinset, t := by decide
    obtain ⟨huniq0, hclosed0⟩ := prime_dvd_and_uniq (L := 2 ^ 21) (D := 1062153) (e3 := 6) (tops := [31, 47])
      hDeq0 ⟨21, rfl⟩ (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl <;> decide)
      hR5 hdisj0 hbal_std
    let m := R.min' ⟨q0, hq0_mem⟩
    have hm_mem : m ∈ R := R.min'_mem ⟨q0, hq0_mem⟩
    have hm_pr := (hR m hm_mem).1
    have hm_107 := (hR m hm_mem).2
    by_cases hm199 : 199 ≤ m
    · -- Case 3: all r ∈ R satisfy 199 ≤ r (168 nodes!)
      obtain ⟨hlb, hub⟩ := ratio_bounds_of_bal (a := p) (L := 1048576) (D := 1062153) hp100 (by norm_num) (by norm_num)
        (fun r hr => (hR5 r hr).1.pos) (by convert hbal_std using 2; norm_num)
      have hlo_cmp : ((1167849573977161728 : ℚ) / (1152921504607895552 : ℚ)) *
          (((2 : ℚ) ^ 100 + 1) / ((2 : ℚ) ^ 100 - 1)) ≤
          ((1062153 : ℚ) / (1048576 : ℚ)) * ((2 : ℚ) ^ 100 / ((2 : ℚ) ^ 100 + 1)) := by
        norm_num
      exact checkGraham_sound compTree199 1062153 1048576 1167849573977161728 1152921504607895552
        1099511627776 42 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        40 1 1 4 [31, 47] 199 kernel_ok_199 R q0 Nat.zero_lt_one Nat.zero_lt_one (by norm_num)
        (by decide) hdisj0
        (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl <;> decide)
        (fun r hr => ⟨(hR r hr).1, by have := (hR r hr).2; omega, hm199.trans (R.min'_le r hr)⟩)
        huniq0 hclosed0 hq0_mem hq0_big hq0_3 (by omega)
        (by simpa using hlo_cmp.trans hlb) (by simpa using hub)
    · -- m < 199 and m ≠ 127 => m = 107 or m = 191!
      have hm_div : ∀ l : ℕ, l.Prime → 3 < l → l ∣ m + 1 → l = 31 ∨ l = 47 := by
        intro l hlpr hl3 hld
        have hlU := hclosed0 m hm_mem l hlpr hl3 hld
        rcases Finset.mem_union.mp hlU with hlt | hlR
        · simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hlt
          exact hlt
        · exfalso
          have h2l : 2 * l ∣ m + 1 := two_mul_dvd_succ hm_pr (by omega) hlpr (by omega) hld
          have hle1 : 2 * l ≤ m + 1 := Nat.le_of_dvd (by omega) h2l
          have hle2 : m ≤ l := R.min'_le l hlR
          omega
      have hm_ne127 : m ≠ 127 := fun heq => h127 (heq ▸ hm_mem)
      have hm_cases := min_cand_107_191 hm_pr hm_107 (by omega) hm_ne127 hm_div
      rcases hm_cases with hm107 | hm191
      · -- Case 1: m = 107 -> remove 107 from R!
        have h107_mem : 107 ∈ R := hm107 ▸ hm_mem
        let R' := R.erase 107
        have hR'_gt : ∀ r ∈ R', r.Prime ∧ 107 < r := by
          intro r hr
          have hrR := Finset.mem_of_mem_erase hr
          have hrne := Finset.ne_of_mem_erase hr
          have hle : 107 ≤ r := hm107 ▸ R.min'_le r hrR
          exact ⟨(hR r hrR).1, by omega⟩
        have hR'5 : ∀ r ∈ R', r.Prime ∧ 5 ≤ r := fun r hr => ⟨(hR'_gt r hr).1, by have := (hR'_gt r hr).2; omega⟩
        have hq0_ne107 : q0 ≠ 107 := by
          have : 107 < 2 ^ 100 := by norm_num
          omega
        have hq0_mem' : q0 ∈ R' := Finset.mem_erase.mpr ⟨hq0_ne107, hq0_mem⟩
        have hv3' : (∑ r ∈ R', (r + 1).factorization 3) = 2 := by
          have hs := Finset.sum_erase_add R (fun r => (r + 1).factorization 3) h107_mem
          have h108 : (107 + 1 : ℕ).factorization 3 = 3 := by
            have : (108 : ℕ) = 3 ^ 3 * 4 := by decide
            rw [show 107 + 1 = 108 by decide, this, Nat.factorization_mul (by decide) (by decide),
                Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, Nat.prime_three.factorization,
                Finsupp.single_apply, Nat.factorization_eq_zero_of_not_dvd (by decide)]
            simp
          dsimp [R']; omega
        have hbal' : (2 ^ p + 1) * 2 ^ 23 * (∏ r ∈ R', (r + 1)) = 2 ^ (p + 1) * 4209273 * (∏ r ∈ R', r) := by
          have hS := Finset.mul_prod_erase R (fun r => r + 1) h107_mem
          have hP := Finset.mul_prod_erase R (fun r => r) h107_mem
          rw [← hS, ← hP] at hbal_std
          have hmul : 27 * ((2 ^ p + 1) * 2 ^ 23 * (∏ r ∈ R', (r + 1))) =
              27 * (2 ^ (p + 1) * 4209273 * (∏ r ∈ R', r)) := by
            dsimp [R']; linarith only [hbal_std]
          exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 27) hmul
        have hdisj : Disjoint ([31, 47, 107] : List ℕ).toFinset R' := by
          rw [Finset.disjoint_left]; intro x hx hxR
          simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hx
          have := (hR'_gt x hxR).2; omega
        have hDeq : (4209273 : ℕ) = 3 ^ 3 * ∏ t ∈ ([31, 47, 107] : List ℕ).toFinset, t := by decide
        obtain ⟨huniq, hclosed⟩ := prime_dvd_and_uniq (L := 2 ^ 23) (D := 4209273) (e3 := 3) (tops := [31, 47, 107])
          hDeq ⟨23, rfl⟩ (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl | rfl <;> decide)
          hR'5 hdisj hbal'
        obtain ⟨hlb, hub⟩ := ratio_bounds_of_bal (a := p) (L := 4194304) (D := 4209273) hp100 (by norm_num) (by norm_num)
          (fun r hr => (hR'5 r hr).1.pos) (by convert hbal' using 2; norm_num)
        have hlo_cmp : ((4628144607983566848 : ℚ) / (4611686018431582208 : ℚ)) *
            (((2 : ℚ) ^ 100 + 1) / ((2 : ℚ) ^ 100 - 1)) ≤
            ((4209273 : ℚ) / (4194304 : ℚ)) * ((2 : ℚ) ^ 100 / ((2 : ℚ) ^ 100 + 1)) := by
          norm_num
        exact checkGraham_sound compTree107 4209273 4194304 4628144607983566848 4611686018431582208
          1099511627776 42 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          40 1 1 1 [31, 47, 107] 108 kernel_ok_107 R' q0 Nat.zero_lt_one Nat.zero_lt_one (by norm_num)
          (by decide) hdisj
          (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl | rfl <;> decide)
          (fun r hr => ⟨(hR'_gt r hr).1, by have := (hR'_gt r hr).2; omega, by have := (hR'_gt r hr).2; omega⟩)
          huniq hclosed hq0_mem' hq0_big hq0_3 (by omega)
          (by simpa using hlo_cmp.trans hlb) (by simpa using hub)
      · -- Case 2: m = 191 -> remove 191 from R!
        have h191_mem : 191 ∈ R := hm191 ▸ hm_mem
        let R' := R.erase 191
        have hR'_gt : ∀ r ∈ R', r.Prime ∧ 191 < r := by
          intro r hr
          have hrR := Finset.mem_of_mem_erase hr
          have hrne := Finset.ne_of_mem_erase hr
          have hle : 191 ≤ r := hm191 ▸ R.min'_le r hrR
          exact ⟨(hR r hrR).1, by omega⟩
        have hR'5 : ∀ r ∈ R', r.Prime ∧ 5 ≤ r := fun r hr => ⟨(hR'_gt r hr).1, by have := (hR'_gt r hr).2; omega⟩
        have hq0_ne191 : q0 ≠ 191 := by
          have : 191 < 2 ^ 100 := by norm_num
          omega
        have hq0_mem' : q0 ∈ R' := Finset.mem_erase.mpr ⟨hq0_ne191, hq0_mem⟩
        have hv3' : (∑ r ∈ R', (r + 1).factorization 3) = 4 := by
          have hs := Finset.sum_erase_add R (fun r => (r + 1).factorization 3) h191_mem
          have h192 : (191 + 1 : ℕ).factorization 3 = 1 := by
            have : (192 : ℕ) = 3 * 64 := by decide
            rw [show 191 + 1 = 192 by decide, this, Nat.factorization_mul (by decide) (by decide),
                Finsupp.add_apply, Nat.prime_three.factorization, Finsupp.single_apply,
                Nat.factorization_eq_zero_of_not_dvd (by decide)]
            simp
          dsimp [R']; omega
        have hbal' : (2 ^ p + 1) * 2 ^ 27 * (∏ r ∈ R', (r + 1)) = 2 ^ (p + 1) * 67623741 * (∏ r ∈ R', r) := by
          have hS := Finset.mul_prod_erase R (fun r => r + 1) h191_mem
          have hP := Finset.mul_prod_erase R (fun r => r) h191_mem
          rw [← hS, ← hP] at hbal_std
          have hmul : 3 * ((2 ^ p + 1) * 2 ^ 27 * (∏ r ∈ R', (r + 1))) =
              3 * (2 ^ (p + 1) * 67623741 * (∏ r ∈ R', r)) := by
            dsimp [R']; linarith only [hbal_std]
          exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) hmul
        have hdisj : Disjoint ([31, 47, 191] : List ℕ).toFinset R' := by
          rw [Finset.disjoint_left]; intro x hx hxR
          simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hx
          have := (hR'_gt x hxR).2; omega
        have hDeq : (67623741 : ℕ) = 3 ^ 5 * ∏ t ∈ ([31, 47, 191] : List ℕ).toFinset, t := by decide
        obtain ⟨huniq, hclosed⟩ := prime_dvd_and_uniq (L := 2 ^ 27) (D := 67623741) (e3 := 5) (tops := [31, 47, 191])
          hDeq ⟨27, rfl⟩ (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl | rfl <;> norm_num)
          hR'5 hdisj hbal'
        obtain ⟨hlb, hub⟩ := ratio_bounds_of_bal (a := p) (L := 67108864) (D := 67623741) hp100 (by norm_num) (by norm_num)
          (fun r hr => (hR'5 r hr).1.pos) (by convert hbal' using 2; norm_num)
        have hlo_cmp : ((76137563692249733136384 : ℚ) / (75557863725914390528000 : ℚ)) *
            (((2 : ℚ) ^ 100 + 1) / ((2 : ℚ) ^ 100 - 1)) ≤
            ((67623741 : ℚ) / (67108864 : ℚ)) * ((2 : ℚ) ^ 100 / ((2 : ℚ) ^ 100 + 1)) := by
          norm_num
        exact checkGraham_sound compTree191 67623741 67108864 76137563692249733136384 75557863725914390528000
          4503599627370496 54 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          40 1 1 3 [31, 47, 191] 192 kernel_ok_191 R' q0 Nat.zero_lt_one Nat.zero_lt_one (by norm_num)
          (by decide) hdisj
          (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl | rfl <;> norm_num)
          (fun r hr => ⟨(hR'_gt r hr).1, by have := (hR'_gt r hr).2; omega, by have := (hR'_gt r hr).2; omega⟩)
          huniq hclosed hq0_mem' hq0_big hq0_3 (by omega)
          (by simpa using hlo_cmp.trans hlb) (by simpa using hub)

end OMA.P_R2H1

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2.H1 :=
  OMA.P_R2H1.solve_H1
