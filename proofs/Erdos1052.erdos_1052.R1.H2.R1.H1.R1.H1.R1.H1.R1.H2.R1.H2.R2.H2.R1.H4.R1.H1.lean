import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R2_H2_R1_H4_R1
import Mathlib

/-!
Proof of `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.R1.H1`:
After cancelling the forced support `F = {5, 7, 11, 13, 23, 43, 137, 257, 547}`, the least
unforced prime `r ∈ P \ F` satisfies `r + 1 = 2^k * 3^j` (`j ≤ 2`) and `r < 89`, leaving only
`r ∈ {17, 31, 47, 71}`, each of which is eliminated by a kernel-verified Graham prime-chain search.
-/

namespace OMA.P_L154_H1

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

private def compTree17 : DivTree :=
  (.node 330765151 59 (.node 8911261 53 (.node 999421 53 (.node 136141 109 (.node 26623 79 (.node 9703 31 (.node 4897 59 (.node 2173 41 (.node 2059 29 (.node 961 31 .tip .tip) .tip) (.node 3901 47 (.node 3481 59 .tip .tip) .tip)) (.node 7003 47 (.node 6583 29 (.node 5371 41 .tip .tip) .tip) (.node 8137 79 (.node 7807 37 .tip .tip) .tip))) (.node 16327 29 (.node 13801 37 (.node 13303 53 (.node 13207 47 .tip .tip) .tip) (.node 15871 59 (.node 15853 83 .tip .tip) .tip)) (.node 19321 139 (.node 19153 107 (.node 16591 47 .tip .tip) .tip) (.node 20221 73 (.node 20191 61 .tip .tip) .tip)))) (.node 79753 173 (.node 62431 149 (.node 32761 181 (.node 32551 43 (.node 28261 59 .tip .tip) .tip) (.node 55963 191 (.node 42907 107 .tip .tip) .tip)) (.node 69373 173 (.node 65077 59 (.node 64681 71 .tip .tip) .tip) (.node 79501 107 (.node 69631 179 .tip .tip) .tip))) (.node 105631 73 (.node 104641 269 (.node 80887 47 (.node 80383 31 .tip .tip) .tip) (.node 105463 263 (.node 104647 227 .tip .tip) .tip)) (.node 132463 31 (.node 123943 41 (.node 110413 41 .tip .tip) .tip) (.node 132793 37 .tip .tip))))) (.node 520831 31 (.node 276691 271 (.node 202903 331 (.node 160273 83 (.node 152917 29 (.node 138751 89 .tip .tip) .tip) (.node 171631 59 (.node 167767 127 .tip .tip) .tip)) (.node 253663 29 (.node 247903 157 (.node 204103 53 .tip .tip) .tip) (.node 260311 163 (.node 257911 349 .tip .tip) .tip))) (.node 418567 89 (.node 308257 281 (.node 307927 71 (.node 278527 223 .tip .tip) .tip) (.node 343807 89 (.node 320503 79 .tip .tip) .tip)) (.node 507391 67 (.node 495553 277 (.node 441457 61 .tip .tip) .tip) (.node 515617 509 (.node 515197 677 .tip .tip) .tip)))) (.node 671053 353 (.node 544321 113 (.node 531463 97 (.node 530941 59 (.node 530671 29 .tip .tip) .tip) (.node 531703 197 (.node 531577 71 .tip .tip) .tip)) (.node 555007 71 (.node 544573 227 (.node 544567 131 .tip .tip) .tip) (.node 647167 37 (.node 641023 137 .tip .tip) .tip))) (.node 845023 83 (.node 811543 173 (.node 682243 37 (.node 680461 251 .tip .tip) .tip) (.node 836167 71 (.node 816583 193 .tip .tip) .tip)) (.node 999301 181 (.node 998911 967 (.node 845311 887 .tip .tip) .tip) (.node 999391 97 .tip .tip)))))) (.node 3966463 41 (.node 1998481 37 (.node 1294207 53 (.node 1101343 137 (.node 1041037 307 (.node 1031647 157 (.node 1015543 211 .tip .tip) .tip) (.node 1063423 373 (.node 1063021 31 .tip .tip) .tip)) (.node 1233031 283 (.node 1219447 31 (.node 1113907 73 .tip .tip) .tip) (.node 1292287 653 (.node 1241983 29 .tip .tip) .tip))) (.node 1687423 29 (.node 1608073 53 (.node 1341607 97 (.node 1341517 1117 .tip .tip) .tip) (.node 1674367 547 (.node 1620727 277 .tip .tip) .tip)) (.node 1796287 89 (.node 1791367 317 (.node 1764493 37 .tip .tip) .tip) (.node 1979167 37 (.node 1808383 271 .tip .tip) .tip)))) (.node 2564383 29 (.node 2083327 101 (.node 2031583 1051 (.node 2014981 97 (.node 1998847 991 .tip .tip) .tip) (.node 2080513 71 (.node 2031607 587 .tip .tip) .tip)) (.node 2122663 31 (.node 2119423 173 (.node 2096767 233 .tip .tip) .tip) (.node 2481463 1217 (.node 2198113 29 .tip .tip) .tip))) (.node 3381247 1069 (.node 2684221 67 (.node 2683081 31 (.node 2588197 313 .tip .tip) .tip) (.node 3379213 251 (.node 2721847 59 .tip .tip) .tip)) (.node 3615361 1021 (.node 3582751 1579 (.node 3418741 229 .tip .tip) .tip) (.node 3620863 709 .tip .tip))))) (.node 6433663 811 (.node 4384297 797 (.node 4154503 73 (.node 4058623 1367 (.node 3997687 317 (.node 3997207 53 .tip .tip) .tip) (.node 4134103 1373 (.node 4063231 1567 .tip .tip) .tip)) (.node 4245343 37 (.node 4193767 41 (.node 4160773 113 .tip .tip) .tip) (.node 4247533 97 (.node 4247413 131 .tip .tip) .tip))) (.node 4965703 79 (.node 4421503 1279 (.node 4390783 83 (.node 4388863 223 .tip .tip) .tip) (.node 4877791 43 (.node 4456447 59 .tip .tip) .tip)) (.node 5441521 43 (.node 5366071 271 (.node 5103367 131 .tip .tip) .tip) (.node 5500927 47 .tip .tip)))) (.node 8249473 1069 (.node 7165453 397 (.node 7066417 71 (.node 7063327 29 (.node 6482911 73 .tip .tip) .tip) (.node 7165447 41 (.node 7107427 43 .tip .tip) .tip)) (.node 7991293 2647 (.node 7990783 59 (.node 7171543 1871 .tip .tip) .tip) (.node 8059927 151 (.node 8053831 31 .tip .tip) .tip))) (.node 8494831 41 (.node 8387551 137 (.node 8324977 127 (.node 8268181 1181 .tip .tip) .tip) (.node 8490751 313 (.node 8388607 47 .tip .tip) .tip)) (.node 8878501 1553 (.node 8781823 1973 (.node 8713183 179 .tip .tip) .tip) (.node 8880127 241 .tip .tip))))))) (.node 65011327 83 (.node 31913983 139 (.node 16706497 61 (.node 13674841 491 (.node 10889863 109 (.node 10256383 59 (.node 10176223 137 (.node 8911807 937 .tip .tip) .tip) (.node 10732327 43 (.node 10287103 83 .tip .tip) .tip)) (.node 13497943 101 (.node 13394167 41 (.node 13065343 389 .tip .tip) .tip) (.node 13631461 557 (.node 13516861 2113 .tip .tip) .tip))) (.node 14466943 61 (.node 14126647 131 (.node 14116093 241 (.node 13776247 29 .tip .tip) .tip) (.node 14331007 131 (.node 14326783 29 .tip .tip) .tip)) (.node 16505953 233 (.node 16119601 41 (.node 15990661 223 .tip .tip) .tip) (.node 16646143 113 (.node 16508221 29 .tip .tip) .tip)))) (.node 20510263 239 (.node 19543423 31 (.node 16777087 71 (.node 16775167 1531 (.node 16775071 1447 .tip .tip) .tip) (.node 17822527 181 (.node 16989703 41 .tip .tip) .tip)) (.node 20352511 283 (.node 20344381 151 (.node 19871743 2287 .tip .tip) .tip) (.node 20503543 2357 (.node 20503423 79 .tip .tip) .tip))) (.node 27000703 157 (.node 21794263 61 (.node 21793663 71 (.node 21473791 41 .tip .tip) .tip) (.node 26968063 643 (.node 26118727 1699 .tip .tip) .tip)) (.node 28253311 37 (.node 27552487 193 (.node 27349687 1901 .tip .tip) .tip) (.node 28661791 37 .tip .tip))))) (.node 41592721 2969 (.node 33554431 31 (.node 32505721 37 (.node 32215327 71 (.node 31981561 467 (.node 31977541 79 .tip .tip) .tip) (.node 32505607 29 (.node 32473087 37 .tip .tip) .tip)) (.node 33111607 139 (.node 33010231 2243 (.node 32972671 353 .tip .tip) .tip) (.node 33550303 29 (.node 33550207 761 .tip .tip) .tip))) (.node 35514007 229 (.node 33975121 421 (.node 33962623 47 (.node 33960763 1163 .tip .tip) .tip) (.node 35340541 73 (.node 35074177 163 .tip .tip) .tip)) (.node 39703423 1531 (.node 38781481 151 (.node 35612293 151 .tip .tip) .tip) (.node 41587057 47 (.node 39725383 37 .tip .tip) .tip)))) (.node 57324031 43 (.node 54067423 59 (.node 51466423 271 (.node 51361567 4211 (.node 42947551 569 .tip .tip) .tip) (.node 53576701 3389 (.node 52250623 37 .tip .tip) .tip)) (.node 56463853 109 (.node 56438047 5281 (.node 54699367 97 .tip .tip) .tip) (.node 56506591 709 (.node 56502337 709 .tip .tip) .tip))) (.node 63963013 31 (.node 63832063 47 (.node 57845791 1571 (.node 57408817 107 .tip .tip) .tip) (.node 63951421 97 (.node 63930367 3109 .tip .tip) .tip)) (.node 64987063 53 (.node 64430623 197 (.node 63963127 619 .tip .tip) .tip) (.node 65011207 89 .tip .tip)))))) (.node 142588111 281 (.node 103726591 29 (.node 68058733 31 (.node 67096573 397 (.node 66576193 61 (.node 66029101 31 (.node 65995807 31 .tip .tip) .tip) (.node 66825991 199 (.node 66599821 3617 .tip .tip) .tip)) (.node 67960693 281 (.node 67925743 29 (.node 67100287 29 .tip .tip) .tip) (.node 68027383 61 (.node 67960831 2179 .tip .tip) .tip))) (.node 81410047 29 (.node 71294191 401 (.node 71290111 31 (.node 70252543 2609 .tip .tip) .tip) (.node 79451263 157 (.node 71302963 157 .tip .tip) .tip)) (.node 87455743 31 (.node 85895167 37 (.node 82829311 463 .tip .tip) .tip) (.node 102938623 971 (.node 102756487 107 .tip .tip) .tip)))) (.node 131990791 229 (.node 129892351 227 (.node 127837321 47 (.node 112928383 571 (.node 108134911 89 .tip .tip) .tip) (.node 129868567 47 (.node 127926247 43 .tip .tip) .tip)) (.node 130022407 139 (.node 129990583 37 (.node 129989623 2239 .tip .tip) .tip) (.node 131890663 523 (.node 130022911 577 .tip .tip) .tip))) (.node 134216671 229 (.node 133168897 109 (.node 132290911 101 (.node 131991583 31 .tip .tip) .tip) (.node 134200831 41 (.node 134193151 1381 .tip .tip) .tip)) (.node 139174621 419 (.node 135921391 31 (.node 134216701 31 .tip .tip) .tip) (.node 142082047 139 .tip .tip))))) (.node 263661217 1051 (.node 209045503 233 (.node 171790207 4547 (.node 162755071 3539 (.node 156405943 31 (.node 142606207 131 .tip .tip) .tip) (.node 165412861 3089 (.node 164378623 7907 .tip .tip) .tip)) (.node 207453943 7069 (.node 174720031 37 (.node 174237823 41 .tip .tip) .tip) (.node 208948177 41 (.node 207454207 59 .tip .tip) .tip))) (.node 255819847 4861 (.node 218797441 103 (.node 217932823 313 (.node 215744383 101 .tip .tip) .tip) (.node 225855481 59 (.node 218798743 5879 .tip .tip) .tip)) (.node 259948543 67 (.node 259752991 2153 (.node 255852031 9013 .tip .tip) .tip) (.node 260046343 127 .tip .tip)))) (.node 284948353 27743 (.node 271954183 53 (.node 264116407 1033 (.node 264081823 367 (.node 263983231 107 .tip .tip) .tip) (.node 271800973 73 (.node 266337541 131 .tip .tip) .tip)) (.node 282724333 239 (.node 281944063 103 (.node 281009023 1051 .tip .tip) .tip) (.node 284163553 79 (.node 282975103 67 .tip .tip) .tip))) (.node 317460487 167 (.node 285210493 83 (.node 285210427 271 (.node 285176767 2371 .tip .tip) .tip) (.node 312811903 1103 (.node 285212671 149 .tip .tip) .tip)) (.node 328056823 307 (.node 326615551 211 (.node 325510111 41 .tip .tip) .tip) (.node 328164223 151 .tip .tip)))))))) (.node 8321483263 131 (.node 1646925823 59 (.node 651280381 34061 (.node 511349287 37 (.node 432012487 53 (.node 348700543 37 (.node 331317247 9067 (.node 330825727 89 (.node 330823201 11161 .tip .tip) .tip) (.node 348257407 7829 (.node 332740801 4721 .tip .tip) .tip)) (.node 428613631 41 (.node 414906367 3823 (.node 349821943 4691 .tip .tip) .tip) (.node 432011263 47 (.node 431980543 71 .tip .tip) .tip))) (.node 448181983 599 (.node 435945343 31 (.node 432539647 227 (.node 432013303 31 .tip .tip) .tip) (.node 437595007 29 (.node 435945463 79 .tip .tip) .tip)) (.node 451715071 15887 (.node 451710967 397 (.node 451710463 4691 .tip .tip) .tip) (.node 452249101 59 (.node 452248897 859 .tip .tip) .tip)))) (.node 529163647 47 (.node 519474271 43 (.node 511701061 53 (.node 511640671 353 (.node 511439041 29 .tip .tip) .tip) (.node 515835391 41 (.node 511705087 29 .tip .tip) .tip)) (.node 520091581 347 (.node 520089727 173 (.node 519569143 211 .tip .tip) .tip) (.node 528163711 43 (.node 527963167 4253 .tip .tip) .tip))) (.node 565448671 41 (.node 543685567 1861 (.node 536870911 233 (.node 536803327 5197 .tip .tip) .tip) (.node 556698487 449 (.node 543686587 31 .tip .tip) .tip)) (.node 570425311 613 (.node 570424831 31 (.node 569829313 73 .tip .tip) .tip) (.node 634920991 577 .tip .tip))))) (.node 1039007743 3343 (.node 864024151 271 (.node 691073293 13759 (.node 661646407 9791 (.node 661566901 2459 (.node 656392063 7583 .tip .tip) .tip) (.node 662634463 2003 (.node 661651447 2221 .tip .tip) .tip)) (.node 829816831 71 (.node 823329823 157 (.node 697416703 31 .tip .tip) .tip) (.node 863855623 181 (.node 862971463 3257 .tip .tip) .tip))) (.node 904105471 37 (.node 872415223 547 (.node 865079041 487 (.node 864026623 6091 .tip .tip) .tip) (.node 903421927 277 (.node 896991223 43 .tip .tip) .tip)) (.node 1022885887 7417 (.node 917958583 6287 (.node 904401073 467 .tip .tip) .tip) (.node 1038880903 43 (.node 1023408103 97 .tip .tip) .tip)))) (.node 1238955271 30071 (.node 1073604607 43 (.node 1040187391 79 (.node 1039793023 79 (.node 1039130887 5879 .tip .tip) .tip) (.node 1073545183 1483 (.node 1056903181 31 .tip .tip) .tip)) (.node 1085144113 13499 (.node 1073733631 8941 (.node 1073733613 29 .tip .tip) .tip) (.node 1140841711 1579 (.node 1113395713 41 .tip .tip) .tip))) (.node 1306462207 683 (.node 1271453641 29 (.node 1252744903 21589 (.node 1250778103 41 .tip .tip) .tip) (.node 1302556663 29 (.node 1280495863 71 .tip .tip) .tip)) (.node 1383012727 67 (.node 1323292807 9649 (.node 1312784383 29 .tip .tip) .tip) (.node 1644103807 4799 .tip .tip)))))) (.node 4093609447 239 (.node 2226793951 54013 (.node 2045771263 659 (.node 1808996407 251 (.node 1728049951 131 (.node 1714454527 827 (.node 1672363207 3391 .tip .tip) .tip) (.node 1806843901 1277 (.node 1806843391 41 .tip .tip) .tip)) (.node 2029655071 701 (.node 1835917183 61 (.node 1831535071 211 .tip .tip) .tip) (.node 2045640703 89 (.node 2045397181 71 .tip .tip) .tip))) (.node 2080358911 67 (.node 2046820081 41 (.node 2046819967 47 (.node 2046558781 167 .tip .tip) .tip) (.node 2080358353 607 (.node 2077999633 251 .tip .tip) .tip)) (.node 2147213311 71 (.node 2147090431 7247 (.node 2080366207 105319 .tip .tip) .tip) (.node 2177883373 91381 (.node 2147466751 31 .tip .tip) .tip)))) (.node 3288201031 31 (.node 2502495103 661 (.node 2272896511 149 (.node 2261794813 31 (.node 2261794687 97 .tip .tip) .tip) (.node 2281699327 61 (.node 2279597701 9059 .tip .tip) .tip)) (.node 2624436223 31 (.node 2623974103 37 (.node 2539683967 157 .tip .tip) .tip) (.node 2646585631 223 (.node 2646267607 4547 .tip .tip) .tip))) (.node 3617992831 67 (.node 3500760001 113 (.node 3500759071 3209 (.node 3455473663 269 .tip .tip) .tip) (.node 3613720063 6737 (.node 3500779903 53 .tip .tip) .tip)) (.node 4084737823 23789 (.node 3673205617 47 (.node 3671834623 29 .tip .tip) .tip) (.node 4090781983 281 .tip .tip))))) (.node 5293171231 179 (.node 4294443007 33601 (.node 4160737663 43 (.node 4093640191 101 (.node 4093640167 3833 (.node 4093632511 76831 .tip .tip) .tip) (.node 4156523551 83 (.node 4093640701 241 .tip .tip) .tip)) (.node 4261404481 3931 (.node 4218579487 137 (.node 4160741503 71 .tip .tip) .tip) (.node 4294436863 21407 (.node 4294418431 37 .tip .tip) .tip))) (.node 4563367867 1031 (.node 4496144383 59 (.node 4294967293 9241 (.node 4294959103 59 .tip .tip) .tip) (.node 4562828287 14437 (.node 4527460957 41 .tip .tip) .tip)) (.node 5079367807 37 (.node 4563402751 191 (.node 4563398143 14387 .tip .tip) .tip) (.node 5249171383 1613 .tip .tip)))) (.node 7227373567 53 (.node 6903804631 6581 (.node 6644323591 3911 (.node 6576834961 59 (.node 5532050911 41 .tip .tip) .tip) (.node 6857817853 3089 (.node 6689452831 31 .tip .tip) .tip)) (.node 6912199807 37 (.node 6911688703 25097 (.node 6903824383 113 .tip .tip) .tip) (.node 7170911743 59 (.node 6975125503 43 .tip .tip) .tip))) (.node 8187280327 31 (.node 7326140287 79 (.node 7277765953 43 (.node 7227375607 1291 .tip .tip) .tip) (.node 8187216991 1523 (.node 8118620287 31 .tip .tip) .tip)) (.node 8313106303 145007 (.node 8187281407 103 (.node 8187280351 14303 .tip .tip) .tip) (.node 8321464831 50047 .tip .tip))))))) (.node 57819004927 223 (.node 17177673727 73 (.node 13824425983 19571 (.node 9091586047 47 (.node 8589867007 43 (.node 8521265023 191 (.node 8521264897 3079 (.node 8458172641 857 .tip .tip) .tip) (.node 8588869633 1447 (.node 8588296201 61 .tip .tip) .tip)) (.node 8843719711 31 (.node 8698969087 809 (.node 8589868927 761 .tip .tip) .tip) (.node 8992292863 193 (.node 8907175807 2833 .tip .tip) .tip))) (.node 10169757823 73 (.node 9125134063 229 (.node 9118390807 313 (.node 9093251071 199 .tip .tip) .tip) (.node 9126733423 59 (.node 9125639167 31 .tip .tip) .tip)) (.node 11194302463 24151 (.node 10586423167 1879 (.node 10497818623 467 .tip .tip) .tip) (.node 13823351041 647 (.node 13378905457 14669 .tip .tip) .tip)))) (.node 16374562807 10289 (.node 14454833143 154897 (.node 14341823233 83 (.node 13950255103 10939 (.node 13841268733 73 .tip .tip) .tip) (.node 14454751231 107 (.node 14454750847 46663 .tip .tip) .tip)) (.node 14692822471 1013 (.node 14670608383 96821 (.node 14555531911 3541 .tip .tip) .tip) (.node 16340976241 59 (.node 14767652863 6911 .tip .tip) .tip))) (.node 16894926847 929 (.node 16624092193 37 (.node 16622094583 11549 (.node 16506714253 61 .tip .tip) .tip) (.node 16874317951 59 (.node 16642998271 227 .tip .tip) .tip)) (.node 17042130943 59 (.node 16910450911 42323 (.node 16900816927 41 .tip .tip) .tip) (.node 17176690693 263 .tip .tip))))) (.node 27615243217 188311 (.node 20903395327 28163 (.node 18041116063 67 (.node 17179820023 29 (.node 17179738111 61 (.node 17179737823 59 .tip .tip) .tip) (.node 17985175423 281 (.node 17323985023 443 .tip .tip) .tip)) (.node 18253575103 33409 (.node 18251278327 89 (.node 18109843831 12323 .tip .tip) .tip) (.node 18253611007 1109 (.node 18253586431 15263 .tip .tip) .tip))) (.node 21007273453 569 (.node 20996625751 193 (.node 20995597201 37 (.node 20995489663 59 .tip .tip) .tip) (.node 21004550143 101 (.node 20996685823 421 .tip .tip) .tip)) (.node 21204303871 331 (.node 21172684927 36389 (.node 21168969727 127 .tip .tip) .tip) (.node 26266878751 109 .tip .tip)))) (.node 34795876351 41 (.node 33801633847 149 (.node 28909502431 167 (.node 27682537471 647 (.node 27648799231 4733 .tip .tip) .tip) (.node 33244189183 21179 (.node 29374644223 43 .tip .tip) .tip)) (.node 34359670783 33773 (.node 34355412991 131 (.node 34355281951 53 .tip .tip) .tip) (.node 34377282781 53 (.node 34359738367 31 .tip .tip) .tip))) (.node 55230158881 347 (.node 41006837383 43 (.node 40397327623 47 (.node 35914235971 31 .tip .tip) .tip) (.node 52701520903 59 (.node 44604882943 571 .tip .tip) .tip)) (.node 55800910657 29 (.node 55790802943 37 (.node 55293404167 27617 .tip .tip) .tip) (.node 57818939383 50147 .tip .tip)))))) (.node 277183760383 59 (.node 110709874591 105019 (.node 72732688381 73 (.node 65452511743 977 (.node 59059795303 5309 (.node 58771289887 29 (.node 58749353983 73 .tip .tip) .tip) (.node 65363904967 1171 (.node 65355805183 5743 .tip .tip) .tip)) (.node 68719345663 20897 (.node 68182471711 43 (.node 65498242687 2143 .tip .tip) .tip) (.node 72177680383 14519 (.node 69551690293 1721 .tip .tip) .tip))) (.node 83982546943 118691 (.node 73014439423 131 (.node 73014345727 93077 (.node 73013885887 29 .tip .tip) .tip) (.node 80275255327 53 (.node 73014444031 38197 .tip .tip) .tip)) (.node 84690738961 29 (.node 84017960197 37 (.node 84007623943 31 .tip .tip) .tip) (.node 110460972871 193 (.node 105408849397 32261 .tip .tip) .tip)))) (.node 169633136767 43 (.node 137421651967 28627 (.node 130996237303 15641 (.node 117218244607 31 (.node 115775770111 41 .tip .tip) .tip) (.node 135790415743 9161 (.node 133143437311 59 .tip .tip) .tip)) (.node 146010865687 167 (.node 137438953471 223 (.node 137437904893 31 .tip .tip) .tip) (.node 168543580417 331 (.node 168513050623 1003729 .tip .tip) .tip))) (.node 261841485823 41 (.node 220920694783 55823 (.node 220920635527 1031 (.node 178538676223 590771 .tip .tip) .tip) (.node 231276019453 241 (.node 221460168703 109 .tip .tip) .tip)) (.node 274875736063 79 (.node 274827567103 677 (.node 272674095103 107 .tip .tip) .tip) (.node 274877120383 1511 .tip .tip))))) (.node 1357075447807 1327 (.node 549751611391 18583 (.node 421635397591 1021 (.node 338762955847 431 (.node 336071840791 401 (.node 292055543551 389 .tip .tip) .tip) (.node 339268861951 439 (.node 338765545471 823 .tip .tip) .tip)) (.node 540826141693 76091 (.node 442292392063 317 (.node 421636603903 59 .tip .tip) .tip) (.node 549655150591 18719 (.node 541134429181 271549 .tip .tip) .tip))) (.node 925103030143 233 (.node 674174321671 43 (.node 646357241983 149 (.node 581968068607 89 .tip .tip) .tip) (.node 841779451021 1068103 (.node 713678127103 116803 .tip .tip) .tip)) (.node 1159066025983 191 (.node 1056430874623 297601 (.node 1047174164863 229 .tip .tip) .tip) (.node 1357065073921 604559 .tip .tip)))) (.node 4398012956671 311 (.node 2603937038623 79 (.node 2198603795461 107 (.node 1863108084223 73 (.node 1427094897463 31 .tip .tip) .tip) (.node 2318114366023 71 (.node 2199023255551 13367 .tip .tip) .tip)) (.node 2861161276543 199 (.node 2710124362513 47 (.node 2696697286687 37 .tip .tip) .tip) (.node 4398012891133 4421 (.node 4224949745413 23917 .tip .tip) .tip))) (.node 17592017223943 211 (.node 7069502263807 317 (.node 5170857854983 71 (.node 4654892056543 167 .tip .tip) .tip) (.node 8796093022207 431 (.node 8796075720703 47 .tip .tip) .tip)) (.node 28278064676863 29669 (.node 26936942432767 164531 (.node 22889290212223 29 .tip .tip) .tip) (.node 33515709661183 338777 .tip .tip)))))))))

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
set_option maxHeartbeats 8000000 in
private theorem kernel_ok_17 :
    checkGraham compTree17 283985 262144 79934671261175644160 73786976294838468608
      281474976710656 50 40 1 1 0 [5, 13, 17] 18 = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_ok_31 :
    checkGraham .tip 4660695 4194304 5124488346017464320 4611686018431582208
      1099511627776 42 40 1 1 2 [5, 13, 31] 32 = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_ok_47 :
    checkGraham .tip 2355405 2097152 2589795185621729280 2305843009215791104
      1099511627776 42 40 1 1 1 [5, 13, 47] 48 = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_ok_71 :
    checkGraham .tip 1186055 1048576 1304081263681863680 1152921504607895552
      1099511627776 42 40 1 1 0 [5, 13, 71] 72 = true := by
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

/-- Envelope bound (without reserved large prime). -/
private lemma rem_envelope_bound_noq {rem : Finset ℕ} {tops : List ℕ} {v3 H : ℕ}
    (hH : 5 ≤ H)
    (htops_nd : tops.Nodup)
    (hrem : ∀ p ∈ rem, p.Prime ∧ 5 ≤ p ∧ H ≤ p)
    (htops : ∀ t ∈ tops, t.Prime ∧ 5 ≤ t)
    (huniq : ∀ q ∈ tops.toFinset ∪ rem, (∑ p ∈ rem, (p + 1).factorization q) ≤ 1)
    (hclosed : ∀ p ∈ rem, ∀ l : ℕ, l.Prime → 3 < l → l ∣ p + 1 → l ∈ tops.toFinset ∪ rem)
    (hv3 : (∑ p ∈ rem, (p + 1).factorization 3) ≤ v3) :
    (∏ p ∈ rem, (((p : ℚ) + 1) / (p : ℚ))) ≤
      (((H : ℚ) + 1) / ((H : ℚ) - 1)) ^ (tops.length + v3 + 2) := by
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
  have hmers : ∏ p ∈ R_mers, (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤ (((H : ℚ) + 1) / ((H : ℚ) - 1)) ^ 2 := by
    apply prod_mersenne_le hH
    intro p hp
    have hpR := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
    have hpr := (hrem p hpR).1
    have hp5 := (hrem p hpR).2.1
    have hHp := (hrem p hpR).2.2
    have hm := (Finset.mem_filter.mp hp).2
    refine ⟨hHp, (p + 1).factorization 2, ?_, ?_⟩
    · have h2d : 2 ∣ p + 1 := by rcases hpr.eq_two_or_odd with rfl | _ <;> omega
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
      have h2d : 2 ∣ p + 1 := by rcases hpr.eq_two_or_odd with rfl | _ <;> omega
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
  have hcomb : (∏ p ∈ R_mers, (((p : ℚ) + 1) / ((p : ℚ) - 1))) *
      (∏ p ∈ R_top, (((p : ℚ) + 1) / ((p : ℚ) - 1))) *
      (∏ p ∈ R_3, (((p : ℚ) + 1) / ((p : ℚ) - 1))) ≤
      ((((H : ℚ) + 1) / ((H : ℚ) - 1)) ^ 2) *
      ((((H : ℚ) + 1) / ((H : ℚ) - 1)) ^ tops.length) *
      ((((H : ℚ) + 1) / ((H : ℚ) - 1)) ^ v3) := by
    have hnn_t : 0 ≤ ∏ p ∈ R_top, (((p : ℚ) + 1) / ((p : ℚ) - 1)) :=
      Finset.prod_nonneg fun x hx => zero_le_one.trans (hge1 x (Finset.mem_union_right _ (Finset.mem_union_left _ hx)))
    have hnn_3 : 0 ≤ ∏ p ∈ R_3, (((p : ℚ) + 1) / ((p : ℚ) - 1)) :=
      Finset.prod_nonneg fun x hx => zero_le_one.trans (hge1 x (Finset.mem_union_right _ (Finset.mem_union_right _ hx)))
    have hHnn : 0 ≤ ((H : ℚ) + 1) / ((H : ℚ) - 1) := ratio_nonneg (by omega)
    have h1 := mul_le_mul hmers htop_prod hnn_t (pow_nonneg hHnn 2)
    exact mul_le_mul h1 h3_prod hnn_3 (mul_nonneg (pow_nonneg hHnn 2) (pow_nonneg hHnn tops.length))
  calc ∏ p ∈ rem, (((p : ℚ) + 1) / (p : ℚ))
      ≤ ∏ p ∈ roots, (((p : ℚ) + 1) / ((p : ℚ) - 1)) := hpeel
    _ ≤ _ := hsub_prod.trans hcomb
    _ = _ := by
      rw [← pow_add, ← pow_add]; congr 1; omega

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
private lemma checkGraham_sound_noq (ct : DivTree) (tgtNum tgtDen loNum loDen limVal kFuel : ℕ)
    (htgtN : 0 < tgtNum) (htgtD : 0 < tgtDen) (hloN : 0 < loNum) (hloD : 0 < loDen)
    (hlim_pow : limVal ≤ 2 ^ (kFuel - 1)) (hkf1 : 1 ≤ kFuel) :
    ∀ (fuel num den v3 : ℕ) (tops : List ℕ) (H : ℕ),
      checkGraham ct tgtNum tgtDen loNum loDen limVal kFuel fuel num den v3 tops H = true →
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
      simp [checkGraham] at hchk
  | fuel + 1, num, den, v3, tops, H, hchk, rem, hnum, hden, hH5, htops_nd, hdisj, htops,
      hrem, huniq, hclosed, hv3, hlow, hhigh => by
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
    -- Because loDen * n < loNum * d and loNum / loDen ≤ (n / d) * ∏ rem, rem is nonempty!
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
      have henv := rem_envelope_bound_noq hB5 htops_nd
        (fun p hp => ⟨(hrem p hp).1, (hrem p hp).2.1, hBrem p hp⟩)
        htops huniq hclosed hv3
      have hbern := pow_ratio_le_bernoulli hBm
      have hnd_pos : (0 : ℚ) < (n : ℚ) / (d : ℚ) := by positivity
      have hstep1 : ((loNum : ℚ) / (loDen : ℚ)) ≤
          ((n : ℚ) / (d : ℚ)) * (((B : ℚ) - 1) / ((B : ℚ) - 2 * (m : ℚ) - 1)) := by
        calc _ ≤ ((n : ℚ) / (d : ℚ)) * ∏ p ∈ rem, (((p : ℚ) + 1) / (p : ℚ)) := hlow
          _ ≤ ((n : ℚ) / (d : ℚ)) * (((B : ℚ) + 1) / ((B : ℚ) - 1)) ^ m :=
              mul_le_mul_of_nonneg_left henv hnd_pos.le
          _ ≤ ((n : ℚ) / (d : ℚ)) * (((B : ℚ) - 1) / ((B : ℚ) - 2 * (m : ℚ) - 1)) :=
              mul_le_mul_of_nonneg_left hbern hnd_pos.le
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
      let p0 := rem.min' hrem_ne
      have hp0_mem : p0 ∈ rem := rem.min'_mem hrem_ne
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
      exact checkGraham_sound_noq ct tgtNum tgtDen loNum loDen limVal kFuel htgtN htgtD hloN hloD
        hlim_pow hkf1 fuel (n * (p0 + 1)) (d * p0) (v3 - j) (p0 :: kept') (p0 + 1)
        hstep_ok (rem.erase p0) (Nat.mul_pos hn_pos (by omega)) (Nat.mul_pos hd_pos (by omega))
        (by omega) htops'_nd hdisj' htops' hrem' huniq' hclosed' hv3'
        (hprod_eq ▸ hlow) (hprod_eq ▸ hhigh)
    · cases h1 : Nat.blt (2 * m + 1) Heff
      · rw [h1] at hpr; exact Bool.noConfusion hpr
      · rw [h1] at hpr
        exact hcontra_at Heff hHeff_ge5 (Nat.blt_eq.mp h1) (fun p hp => (hrem_Heff p hp).2.2) (Nat.blt_eq.mp hpr)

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

private lemma prime_dvd_and_uniq_257 {a L D e3 : ℕ} {R : Finset ℕ} {tops : List ℕ}
    (hD_eq : D = 3 ^ e3 * 257 * (∏ t ∈ tops.toFinset, t))
    (hL_pow2 : ∃ e : ℕ, L = 2 ^ e)
    (htops_pr : ∀ t ∈ tops, t.Prime ∧ 5 ≤ t ∧ t ≠ 257)
    (hR_pr : ∀ r ∈ R, r.Prime ∧ 5 ≤ r ∧ r ≠ 257)
    (hno257 : ∀ r ∈ R, ¬ 257 ∣ r + 1)
    (hdisj : Disjoint tops.toFinset R)
    (hbal : (2 ^ a + 1) * L * (∏ r ∈ R, (r + 1)) = 2 ^ (a + 1) * D * (∏ r ∈ R, r)) :
    (∀ q ∈ tops.toFinset ∪ R, (∑ p ∈ R, (p + 1).factorization q) ≤ 1) ∧
    (∀ p ∈ R, ∀ l : ℕ, l.Prime → 3 < l → l ∣ p + 1 → l ∈ tops.toFinset ∪ R) := by
  have hD_pos : 0 < D := by
    rw [hD_eq]
    exact Nat.mul_pos (Nat.mul_pos (by positivity) (by decide))
      (Finset.prod_pos fun t ht => (htops_pr t (List.mem_toFinset.mp ht)).1.pos)
  have hR_pos : 0 < ∏ r ∈ R, r := Finset.prod_pos fun r hr => (hR_pr r hr).1.pos
  have hS_pos : 0 < ∏ r ∈ R, (r + 1) := Finset.prod_pos fun r _ => Nat.succ_pos r
  have hL_pos : 0 < L := by obtain ⟨e, rfl⟩ := hL_pow2; positivity
  have hrhs_fac : ∀ q : ℕ, q.Prime → 3 < q → q ≠ 257 →
      (2 ^ (a + 1) * D * (∏ r ∈ R, r)).factorization q =
        (if q ∈ tops.toFinset then 1 else 0) + (if q ∈ R then 1 else 0) := by
    intro q hq hq3 hq257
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
      rw [Nat.factorization_mul (Nat.mul_ne_zero (by positivity) (by decide))
            (Finset.prod_ne_zero_iff.mpr fun t ht => (htops_pr t (List.mem_toFinset.mp ht)).1.ne_zero),
          Finsupp.add_apply, Nat.factorization_mul (by positivity) (by decide), Finsupp.add_apply]
      have hf3 : (3 ^ e3).factorization q = 0 := by
        rw [Nat.factorization_pow, Finsupp.smul_apply, Nat.prime_three.factorization, Finsupp.single_apply,
            if_neg hq3'.symm, smul_zero]
      have hf257 : (257 : ℕ).factorization q = 0 := by
        rw [(by norm_num : Nat.Prime 257).factorization, Finsupp.single_apply, if_neg hq257.symm]
      rw [hf3, hf257, zero_add, zero_add,
          Nat.factorization_prod (fun t ht => (htops_pr t (List.mem_toFinset.mp ht)).1.ne_zero),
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
    have ⟨hqpr, hq5, hq257⟩ : q.Prime ∧ 5 ≤ q ∧ q ≠ 257 := by
      rcases Finset.mem_union.mp hq with hqt | hqR
      · exact htops_pr q (List.mem_toFinset.mp hqt)
      · exact hR_pr q hqR
    have h1 := (hlhs_le q).trans (le_of_eq (hrhs_fac q hqpr (by omega) hq257))
    by_cases hqt : q ∈ tops.toFinset
    · have hqnR : q ∉ R := Finset.disjoint_left.mp hdisj hqt
      simp only [hqt, hqnR, ↓reduceIte] at h1; exact h1
    · simp only [hqt, ↓reduceIte, zero_add] at h1
      split_ifs at h1 <;> omega
  · intro p hp l hlpr hl3 hld
    have hl257 : l ≠ 257 := fun h => hno257 p hp (h ▸ hld)
    have hv1 : 1 ≤ (p + 1).factorization l := hlpr.factorization_pos_of_dvd (by omega) hld
    have hsum : 1 ≤ ∑ r ∈ R, (r + 1).factorization l :=
      hv1.trans (Finset.single_le_sum (f := fun r => (r + 1).factorization l) (fun _ _ => Nat.zero_le _) hp)
    have h2 := hsum.trans ((hlhs_le l).trans (le_of_eq (hrhs_fac l hlpr hl3 hl257)))
    by_contra hnot
    have ⟨hnt, hnR⟩ := Finset.notMem_union.mp hnot
    simp only [hnt, hnR, ↓reduceIte] at h2
    omega

private lemma min_cand_17_31_47_71 {r : ℕ} (hr_pr : r.Prime) (hr17 : 17 ≤ r) (hr89 : r < 89)
    (hr23 : r ≠ 23) (hr43 : r ≠ 43)
    (hno_big : ∀ l : ℕ, l.Prime → 3 < l → ¬ l ∣ r + 1)
    (hv3 : (r + 1).factorization 3 ≤ 2) :
    r = 17 ∨ r = 31 ∨ r = 47 ∨ r = 71 := by
  have hno27 : ¬ 27 ∣ r + 1 := by
    intro h27
    have h3 : 3 ≤ (r + 1).factorization 3 := (Nat.prime_three.pow_dvd_iff_le_factorization (by omega)).mp h27
    omega
  have hcheck : ∀ x ∈ Finset.Ico 17 89,
      x = 17 ∨ x = 23 ∨ x = 31 ∨ x = 43 ∨ x = 47 ∨ x = 71 ∨
      27 ∣ x + 1 ∨
      (∃ d ∈ ([2, 3, 5, 7] : List ℕ), d ∣ x) ∨
      (∃ l ∈ ([5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ), l ∣ x + 1) := by
    decide
  rcases hcheck r (Finset.mem_Ico.mpr ⟨hr17, hr89⟩) with
    rfl | rfl | rfl | rfl | rfl | rfl | h27 | ⟨d, hd, hdr⟩ | ⟨l, hl, hlr⟩
  · exact Or.inl rfl
  · exact absurd rfl hr23
  · exact Or.inr (Or.inl rfl)
  · exact absurd rfl hr43
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))
  · exact absurd h27 hno27
  · exfalso
    have hd_bnd : 1 < d ∧ d < 17 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl <;> omega
    rcases hr_pr.eq_one_or_self_of_dvd d hdr with rfl | rfl <;> omega
  · exfalso
    have hl_spec : l.Prime ∧ 3 < l := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    exact hno_big l hl_spec.1 hl_spec.2 hlr

set_option maxHeartbeats 800000 in
theorem solve_H1 :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R2_H2_R1_H4_R1.H1 := by
  classical
  intro a P ha262 _ _ _ hP0 hforced hclosed _ hbud E r hrP hrF hrmin hno5 hno13
  let F : Finset ℕ := {5, 7, 11, 13, 23, 43, 137, 257, 547}
  let R : Finset ℕ := P \ F
  have hF_prod : ∏ p ∈ F, p = 95332589587235 := by decide
  have hF_succ : ∏ p ∈ F, (p + 1) = 166147491299328 := by decide
  have hbal_R : (2 ^ a + 1) * 2 ^ 18 * (∏ p ∈ R, (p + 1)) = 2 ^ (a + 1) * 150345 * (∏ p ∈ R, p) := by
    have hS : ∏ p ∈ P, (p + 1) = (∏ p ∈ F, (p + 1)) * (∏ p ∈ R, (p + 1)) := by
      rw [mul_comm]; exact (Finset.prod_sdiff hforced).symm
    have hPr : ∏ p ∈ P, p = (∏ p ∈ F, p) * (∏ p ∈ R, p) := by
      rw [mul_comm]; exact (Finset.prod_sdiff hforced).symm
    rw [hS, hPr, hF_succ, hF_prod] at E
    have hmul : 1386778707507 * ((2 ^ a + 1) * 2 ^ 18 * (∏ p ∈ R, (p + 1))) =
        1386778707507 * (2 ^ (a + 1) * 150345 * (∏ p ∈ R, p)) := by
      linarith only [E]
    exact Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 1386778707507) hmul
  have hv3_R : (∑ p ∈ R, (p + 1).factorization 3) ≤ 2 := by
    have hS_pos : 0 < ∏ p ∈ P, (p + 1) := Finset.prod_pos fun p _ => Nat.succ_pos p
    have hlt8 : (∏ p ∈ P, (p + 1)).factorization 3 < 8 := by
      by_contra hge
      push Not at hge
      exact hbud ((Nat.prime_three.pow_dvd_iff_le_factorization hS_pos.ne').mpr hge)
    have hS : ∏ p ∈ P, (p + 1) = (∏ p ∈ F, (p + 1)) * (∏ p ∈ R, (p + 1)) := by
      rw [mul_comm]; exact (Finset.prod_sdiff hforced).symm
    have hF_pos : 0 < ∏ p ∈ F, (p + 1) := Finset.prod_pos fun p _ => Nat.succ_pos p
    have hR_pos : 0 < ∏ p ∈ R, (p + 1) := Finset.prod_pos fun p _ => Nat.succ_pos p
    have hfF : (∏ p ∈ F, (p + 1)).factorization 3 = 5 := by
      rw [hF_succ]
      have : (166147491299328 : ℕ) = 3 ^ 5 * 683734532096 := by norm_num
      rw [this, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
          Nat.factorization_pow, Finsupp.smul_apply, Nat.prime_three.factorization,
          Finsupp.single_apply, Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
      simp
    rw [hS, Nat.factorization_mul hF_pos.ne' hR_pos.ne', Finsupp.add_apply, hfF,
        Nat.factorization_prod (fun p _ => Nat.succ_ne_zero p), Finsupp.finsetSum_apply] at hlt8
    simp only [Nat.succ_eq_add_one] at hlt8
    omega
  have hrR : r ∈ R := Finset.mem_sdiff.mpr ⟨hrP, hrF⟩
  have hR_pr : ∀ p ∈ R, p.Prime ∧ 5 ≤ p ∧ p ≠ 257 := by
    intro p hp
    have ⟨hpP, hpF⟩ := Finset.mem_sdiff.mp hp
    have ⟨hpr, hne2, hne3⟩ := hP0 p hpP
    have h2 : 2 ≤ p := hpr.two_le
    have hne4 : p ≠ 4 := fun h => by subst h; norm_num at hpr
    have hne257 : p ≠ 257 := fun h => hpF (by subst h; decide)
    exact ⟨hpr, by omega, hne257⟩
  have hR_ge17 : ∀ p ∈ R, 17 ≤ p := by
    intro p hp
    have ⟨hpP, hpF⟩ := Finset.mem_sdiff.mp hp
    have ⟨hpr, hne2, hne3⟩ := hP0 p hpP
    have h5 : p ≠ 5 := fun h => hpF (by subst h; decide)
    have h7 : p ≠ 7 := fun h => hpF (by subst h; decide)
    have h11 : p ≠ 11 := fun h => hpF (by subst h; decide)
    have h13 : p ≠ 13 := fun h => hpF (by subst h; decide)
    by_contra hlt
    have hle16 : p ≤ 16 := by omega
    have hge2 : 2 ≤ p := hpr.two_le
    interval_cases p <;> first | contradiction | norm_num at hpr
  have hdisj0 : Disjoint ([5, 13] : List ℕ).toFinset R := by
    rw [Finset.disjoint_left]; intro x hx hxR
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hx
    have := hR_ge17 x hxR; omega
  have hDeq0 : (150345 : ℕ) = 3 ^ 2 * 257 * ∏ t ∈ ([5, 13] : List ℕ).toFinset, t := by decide
  obtain ⟨huniq0, hclosed0⟩ := prime_dvd_and_uniq_257 (L := 2 ^ 18) (D := 150345) (e3 := 2) (tops := [5, 13])
    hDeq0 ⟨18, rfl⟩
    (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl <;> decide)
    hR_pr (fun p hp => (hclosed p (Finset.mem_sdiff.mp hp).1).1) hdisj0 hbal_R
  obtain ⟨hlb0, _⟩ := ratio_bounds_of_bal (a := a) (L := 131072) (D := 150345) (by omega) (by norm_num) (by norm_num)
    (fun p hp => (hR_pr p hp).1.pos) (by convert hbal_R using 2; norm_num)
  -- First eliminate 89 ≤ r directly via rem_envelope_bound_noq!
  by_cases hr89 : 89 ≤ r
  · have henv := rem_envelope_bound_noq (H := 89) (tops := [5, 13]) (v3 := 2) (by decide) (by decide)
      (fun p hp => ⟨(hR_pr p hp).1, (hR_pr p hp).2.1, hr89.trans (hrmin p (Finset.mem_sdiff.mp hp).1 (Finset.mem_sdiff.mp hp).2)⟩)
      (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl <;> decide)
      huniq0 hclosed0 hv3_R
    have hcontra : (((89 : ℚ) + 1) / ((89 : ℚ) - 1)) ^ (([5, 13] : List ℕ).length + 2 + 2) <
        ((150345 : ℚ) / (131072 : ℚ)) * ((2 : ℚ) ^ 100 / ((2 : ℚ) ^ 100 + 1)) := by
      norm_num
    linarith
  · -- So r < 89; since r is minimum of R and ¬5∣r+1 and ¬13∣r+1, no prime l > 3 divides r+1!
    have hr_no_big : ∀ l : ℕ, l.Prime → 3 < l → ¬ l ∣ r + 1 := by
      intro l hlpr hl3 hld
      have hlU := hclosed0 r hrR l hlpr hl3 hld
      rcases Finset.mem_union.mp hlU with hlt | hlR
      · simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hlt
        rcases hlt with rfl | rfl
        · exact hno5 hld
        · exact hno13 hld
      · have h2l : 2 * l ∣ r + 1 := two_mul_dvd_succ (hR_pr r hrR).1 (by have := (hR_pr r hrR).2.1; omega) hlpr (by omega) hld
        have hle1 : 2 * l ≤ r + 1 := Nat.le_of_dvd (by omega) h2l
        have hle2 : r ≤ l := hrmin l (Finset.mem_sdiff.mp hlR).1 (Finset.mem_sdiff.mp hlR).2
        omega
    have hr_v3 : (r + 1).factorization 3 ≤ 2 := by
      have hs := Finset.single_le_sum (f := fun p => (p + 1).factorization 3) (fun _ _ => Nat.zero_le _) hrR
      omega
    have hr23 : r ≠ 23 := fun h => hrF (by subst h; decide)
    have hr43 : r ≠ 43 := fun h => hrF (by subst h; decide)
    have hr_cases := min_cand_17_31_47_71 (hR_pr r hrR).1 (hR_ge17 r hrR) (by omega) hr23 hr43 hr_no_big hr_v3
    rcases hr_cases with rfl | rfl | rfl | rfl
    · -- Case r = 17
      let R' := R.erase 17
      have hR'_gt : ∀ p ∈ R', p.Prime ∧ 5 ≤ p ∧ p ≠ 257 ∧ 18 ≤ p := by
        intro p hp
        have hpR := Finset.mem_of_mem_erase hp
        have hpne := Finset.ne_of_mem_erase hp
        have hle := hrmin p (Finset.mem_sdiff.mp hpR).1 (Finset.mem_sdiff.mp hpR).2
        exact ⟨(hR_pr p hpR).1, (hR_pr p hpR).2.1, (hR_pr p hpR).2.2, by omega⟩
      have hv3' : (∑ p ∈ R', (p + 1).factorization 3) ≤ 0 := by
        have hs := Finset.sum_erase_add R (fun p => (p + 1).factorization 3) hrR
        have h18 : (17 + 1 : ℕ).factorization 3 = 2 := by
          have : (18 : ℕ) = 3 ^ 2 * 2 := by decide
          rw [show 17 + 1 = 18 by decide, this, Nat.factorization_mul (by decide) (by decide),
              Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, Nat.prime_three.factorization,
              Finsupp.single_apply, Nat.factorization_eq_zero_of_not_dvd (by decide)]
          simp
        dsimp [R']; omega
      have hbal' : (2 ^ a + 1) * 2 ^ 19 * (∏ p ∈ R', (p + 1)) = 2 ^ (a + 1) * 283985 * (∏ p ∈ R', p) := by
        have hS := Finset.mul_prod_erase R (fun p => p + 1) hrR
        have hPr := Finset.mul_prod_erase R (fun p => p) hrR
        rw [← hS, ← hPr] at hbal_R
        have hmul : 9 * ((2 ^ a + 1) * 2 ^ 19 * (∏ p ∈ R', (p + 1))) =
            9 * (2 ^ (a + 1) * 283985 * (∏ p ∈ R', p)) := by
          dsimp [R']; linarith only [hbal_R]
        exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 9) hmul
      have hdisj : Disjoint ([5, 13, 17] : List ℕ).toFinset R' := by
        rw [Finset.disjoint_left]; intro x hx hxR
        simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hx
        have := (hR'_gt x hxR).2.2.2; omega
      have hDeq : (283985 : ℕ) = 3 ^ 0 * 257 * ∏ t ∈ ([5, 13, 17] : List ℕ).toFinset, t := by decide
      obtain ⟨huniq, hclosed'⟩ := prime_dvd_and_uniq_257 (L := 2 ^ 19) (D := 283985) (e3 := 0) (tops := [5, 13, 17])
        hDeq ⟨19, rfl⟩
        (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl | rfl <;> decide)
        (fun p hp => ⟨(hR'_gt p hp).1, (hR'_gt p hp).2.1, (hR'_gt p hp).2.2.1⟩)
        (fun p hp => (hclosed p (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hp)).1).1) hdisj hbal'
      obtain ⟨hlb, hub⟩ := ratio_bounds_of_bal (a := a) (L := 262144) (D := 283985) (by omega) (by norm_num) (by norm_num)
        (fun p hp => (hR'_gt p hp).1.pos) (by convert hbal' using 2; norm_num)
      have hlo_cmp : ((79934671261175644160 : ℚ) / (73786976294838468608 : ℚ)) ≤
          ((283985 : ℚ) / (262144 : ℚ)) * ((2 : ℚ) ^ 100 / ((2 : ℚ) ^ 100 + 1)) := by
        norm_num
      exact checkGraham_sound_noq compTree17 283985 262144 79934671261175644160 73786976294838468608
        281474976710656 50 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        40 1 1 0 [5, 13, 17] 18 kernel_ok_17 R' Nat.zero_lt_one Nat.zero_lt_one (by norm_num)
        (by decide) hdisj
        (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl | rfl <;> decide)
        (fun p hp => ⟨(hR'_gt p hp).1, (hR'_gt p hp).2.1, (hR'_gt p hp).2.2.2⟩)
        huniq hclosed' hv3' (by simpa using hlo_cmp.trans hlb) (by simpa using hub)
    · -- Case r = 31
      let R' := R.erase 31
      have hR'_gt : ∀ p ∈ R', p.Prime ∧ 5 ≤ p ∧ p ≠ 257 ∧ 32 ≤ p := by
        intro p hp
        have hpR := Finset.mem_of_mem_erase hp
        have hpne := Finset.ne_of_mem_erase hp
        have hle := hrmin p (Finset.mem_sdiff.mp hpR).1 (Finset.mem_sdiff.mp hpR).2
        exact ⟨(hR_pr p hpR).1, (hR_pr p hpR).2.1, (hR_pr p hpR).2.2, by omega⟩
      have hv3' : (∑ p ∈ R', (p + 1).factorization 3) ≤ 2 :=
        (Finset.sum_le_sum_of_subset (Finset.erase_subset 31 R)).trans hv3_R
      have hbal' : (2 ^ a + 1) * 2 ^ 23 * (∏ p ∈ R', (p + 1)) = 2 ^ (a + 1) * 4660695 * (∏ p ∈ R', p) := by
        have hS := Finset.mul_prod_erase R (fun p => p + 1) hrR
        have hPr := Finset.mul_prod_erase R (fun p => p) hrR
        rw [← hS, ← hPr] at hbal_R
        dsimp [R']; linarith only [hbal_R]
      have hdisj : Disjoint ([5, 13, 31] : List ℕ).toFinset R' := by
        rw [Finset.disjoint_left]; intro x hx hxR
        simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hx
        have := (hR'_gt x hxR).2.2.2; omega
      have hDeq : (4660695 : ℕ) = 3 ^ 2 * 257 * ∏ t ∈ ([5, 13, 31] : List ℕ).toFinset, t := by decide
      obtain ⟨huniq, hclosed'⟩ := prime_dvd_and_uniq_257 (L := 2 ^ 23) (D := 4660695) (e3 := 2) (tops := [5, 13, 31])
        hDeq ⟨23, rfl⟩
        (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl | rfl <;> decide)
        (fun p hp => ⟨(hR'_gt p hp).1, (hR'_gt p hp).2.1, (hR'_gt p hp).2.2.1⟩)
        (fun p hp => (hclosed p (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hp)).1).1) hdisj hbal'
      obtain ⟨hlb, hub⟩ := ratio_bounds_of_bal (a := a) (L := 4194304) (D := 4660695) (by omega) (by norm_num) (by norm_num)
        (fun p hp => (hR'_gt p hp).1.pos) (by convert hbal' using 2; norm_num)
      have hlo_cmp : ((5124488346017464320 : ℚ) / (4611686018431582208 : ℚ)) ≤
          ((4660695 : ℚ) / (4194304 : ℚ)) * ((2 : ℚ) ^ 100 / ((2 : ℚ) ^ 100 + 1)) := by
        norm_num
      exact checkGraham_sound_noq .tip 4660695 4194304 5124488346017464320 4611686018431582208
        1099511627776 42 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        40 1 1 2 [5, 13, 31] 32 kernel_ok_31 R' Nat.zero_lt_one Nat.zero_lt_one (by norm_num)
        (by decide) hdisj
        (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl | rfl <;> decide)
        (fun p hp => ⟨(hR'_gt p hp).1, (hR'_gt p hp).2.1, (hR'_gt p hp).2.2.2⟩)
        huniq hclosed' hv3' (by simpa using hlo_cmp.trans hlb) (by simpa using hub)
    · -- Case r = 47
      let R' := R.erase 47
      have hR'_gt : ∀ p ∈ R', p.Prime ∧ 5 ≤ p ∧ p ≠ 257 ∧ 48 ≤ p := by
        intro p hp
        have hpR := Finset.mem_of_mem_erase hp
        have hpne := Finset.ne_of_mem_erase hp
        have hle := hrmin p (Finset.mem_sdiff.mp hpR).1 (Finset.mem_sdiff.mp hpR).2
        exact ⟨(hR_pr p hpR).1, (hR_pr p hpR).2.1, (hR_pr p hpR).2.2, by omega⟩
      have hv3' : (∑ p ∈ R', (p + 1).factorization 3) ≤ 1 := by
        have hs := Finset.sum_erase_add R (fun p => (p + 1).factorization 3) hrR
        have h48 : (47 + 1 : ℕ).factorization 3 = 1 := by
          have : (48 : ℕ) = 3 * 16 := by decide
          rw [show 47 + 1 = 48 by decide, this, Nat.factorization_mul (by decide) (by decide),
              Finsupp.add_apply, Nat.prime_three.factorization, Finsupp.single_apply,
              Nat.factorization_eq_zero_of_not_dvd (by decide)]
          simp
        dsimp [R']; omega
      have hbal' : (2 ^ a + 1) * 2 ^ 22 * (∏ p ∈ R', (p + 1)) = 2 ^ (a + 1) * 2355405 * (∏ p ∈ R', p) := by
        have hS := Finset.mul_prod_erase R (fun p => p + 1) hrR
        have hPr := Finset.mul_prod_erase R (fun p => p) hrR
        rw [← hS, ← hPr] at hbal_R
        have hmul : 3 * ((2 ^ a + 1) * 2 ^ 22 * (∏ p ∈ R', (p + 1))) =
            3 * (2 ^ (a + 1) * 2355405 * (∏ p ∈ R', p)) := by
          dsimp [R']; linarith only [hbal_R]
        exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) hmul
      have hdisj : Disjoint ([5, 13, 47] : List ℕ).toFinset R' := by
        rw [Finset.disjoint_left]; intro x hx hxR
        simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hx
        have := (hR'_gt x hxR).2.2.2; omega
      have hDeq : (2355405 : ℕ) = 3 ^ 1 * 257 * ∏ t ∈ ([5, 13, 47] : List ℕ).toFinset, t := by decide
      obtain ⟨huniq, hclosed'⟩ := prime_dvd_and_uniq_257 (L := 2 ^ 22) (D := 2355405) (e3 := 1) (tops := [5, 13, 47])
        hDeq ⟨22, rfl⟩
        (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl | rfl <;> decide)
        (fun p hp => ⟨(hR'_gt p hp).1, (hR'_gt p hp).2.1, (hR'_gt p hp).2.2.1⟩)
        (fun p hp => (hclosed p (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hp)).1).1) hdisj hbal'
      obtain ⟨hlb, hub⟩ := ratio_bounds_of_bal (a := a) (L := 2097152) (D := 2355405) (by omega) (by norm_num) (by norm_num)
        (fun p hp => (hR'_gt p hp).1.pos) (by convert hbal' using 2; norm_num)
      have hlo_cmp : ((2589795185621729280 : ℚ) / (2305843009215791104 : ℚ)) ≤
          ((2355405 : ℚ) / (2097152 : ℚ)) * ((2 : ℚ) ^ 100 / ((2 : ℚ) ^ 100 + 1)) := by
        norm_num
      exact checkGraham_sound_noq .tip 2355405 2097152 2589795185621729280 2305843009215791104
        1099511627776 42 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        40 1 1 1 [5, 13, 47] 48 kernel_ok_47 R' Nat.zero_lt_one Nat.zero_lt_one (by norm_num)
        (by decide) hdisj
        (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl | rfl <;> decide)
        (fun p hp => ⟨(hR'_gt p hp).1, (hR'_gt p hp).2.1, (hR'_gt p hp).2.2.2⟩)
        huniq hclosed' hv3' (by simpa using hlo_cmp.trans hlb) (by simpa using hub)
    · -- Case r = 71
      let R' := R.erase 71
      have hR'_gt : ∀ p ∈ R', p.Prime ∧ 5 ≤ p ∧ p ≠ 257 ∧ 72 ≤ p := by
        intro p hp
        have hpR := Finset.mem_of_mem_erase hp
        have hpne := Finset.ne_of_mem_erase hp
        have hle := hrmin p (Finset.mem_sdiff.mp hpR).1 (Finset.mem_sdiff.mp hpR).2
        exact ⟨(hR_pr p hpR).1, (hR_pr p hpR).2.1, (hR_pr p hpR).2.2, by omega⟩
      have hv3' : (∑ p ∈ R', (p + 1).factorization 3) ≤ 0 := by
        have hs := Finset.sum_erase_add R (fun p => (p + 1).factorization 3) hrR
        have h72 : (71 + 1 : ℕ).factorization 3 = 2 := by
          have : (72 : ℕ) = 3 ^ 2 * 8 := by decide
          rw [show 71 + 1 = 72 by decide, this, Nat.factorization_mul (by decide) (by decide),
              Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, Nat.prime_three.factorization,
              Finsupp.single_apply, Nat.factorization_eq_zero_of_not_dvd (by decide)]
          simp
        dsimp [R']; omega
      have hbal' : (2 ^ a + 1) * 2 ^ 21 * (∏ p ∈ R', (p + 1)) = 2 ^ (a + 1) * 1186055 * (∏ p ∈ R', p) := by
        have hS := Finset.mul_prod_erase R (fun p => p + 1) hrR
        have hPr := Finset.mul_prod_erase R (fun p => p) hrR
        rw [← hS, ← hPr] at hbal_R
        have hmul : 9 * ((2 ^ a + 1) * 2 ^ 21 * (∏ p ∈ R', (p + 1))) =
            9 * (2 ^ (a + 1) * 1186055 * (∏ p ∈ R', p)) := by
          dsimp [R']; linarith only [hbal_R]
        exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 9) hmul
      have hdisj : Disjoint ([5, 13, 71] : List ℕ).toFinset R' := by
        rw [Finset.disjoint_left]; intro x hx hxR
        simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hx
        have := (hR'_gt x hxR).2.2.2; omega
      have hDeq : (1186055 : ℕ) = 3 ^ 0 * 257 * ∏ t ∈ ([5, 13, 71] : List ℕ).toFinset, t := by decide
      obtain ⟨huniq, hclosed'⟩ := prime_dvd_and_uniq_257 (L := 2 ^ 21) (D := 1186055) (e3 := 0) (tops := [5, 13, 71])
        hDeq ⟨21, rfl⟩
        (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl | rfl <;> decide)
        (fun p hp => ⟨(hR'_gt p hp).1, (hR'_gt p hp).2.1, (hR'_gt p hp).2.2.1⟩)
        (fun p hp => (hclosed p (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hp)).1).1) hdisj hbal'
      obtain ⟨hlb, hub⟩ := ratio_bounds_of_bal (a := a) (L := 1048576) (D := 1186055) (by omega) (by norm_num) (by norm_num)
        (fun p hp => (hR'_gt p hp).1.pos) (by convert hbal' using 2; norm_num)
      have hlo_cmp : ((1304081263681863680 : ℚ) / (1152921504607895552 : ℚ)) ≤
          ((1186055 : ℚ) / (1048576 : ℚ)) * ((2 : ℚ) ^ 100 / ((2 : ℚ) ^ 100 + 1)) := by
        norm_num
      exact checkGraham_sound_noq .tip 1186055 1048576 1304081263681863680 1152921504607895552
        1099511627776 42 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        40 1 1 0 [5, 13, 71] 72 kernel_ok_71 R' Nat.zero_lt_one Nat.zero_lt_one (by norm_num)
        (by decide) hdisj
        (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl | rfl <;> decide)
        (fun p hp => ⟨(hR'_gt p hp).1, (hR'_gt p hp).2.1, (hR'_gt p hp).2.2.2⟩)
        huniq hclosed' hv3' (by simpa using hlo_cmp.trans hlb) (by simpa using hub)

end OMA.P_L154_H1

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R2_H2_R1_H4_R1.H1 :=
  OMA.P_L154_H1.solve_H1
