import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1
import Mathlib

/-!
Proof of `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R3.H2.R1.H4.R1.H4.R1.H4.R1.H3.R1.H3`:
No prime support `S` containing `281` with `127`-supplier `q ≥ 30000`, `∑ v₃(r+1) = 2`,
and closed under `{31, 47, 71, 73, 127}` lies in the interval `[U * 2^424/(2^424+1), U)`.
Proved via universal forest-peeling, exact Mersenne-gap lower bounds `nextMers`, delayed `127`
root-charging (`30001/29999`), and a bottom-up chunked kernel-verified Graham search.
-/

namespace OMA.P_L223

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

set_option maxRecDepth 60000 in
private def compTree : DivTree :=
  (.node 85364352511 859 (.node 4614013567 3449 (.node 288416767 149 (.node 23302483 31 (.node 3449311 1061 (.node 563383 29 (.node 98291 227 (.node 24511 127 (.node 15853 83 (.node 3503 31 (.node 3071 37 (.node 2263 31 .tip .tip) .tip) (.node 13483 97 (.node 12247 37 .tip .tip) .tip)) (.node 23791 37 (.node 18103 43 (.node 15871 59 .tip .tip) .tip) (.node 24487 47 .tip .tip))) (.node 53947 73 (.node 47561 199 (.node 41317 79 (.node 32761 181 .tip .tip) .tip) (.node 49141 157 (.node 47603 181 .tip .tip) .tip)) (.node 74743 41 (.node 72133 53 (.node 56057 29 .tip .tip) .tip) (.node 95167 59 .tip .tip)))) (.node 196607 421 (.node 143761 233 (.node 108607 67 (.node 107803 67 (.node 98303 197 .tip .tip) .tip) (.node 112127 31 (.node 108671 271 .tip .tip) .tip)) (.node 195067 97 (.node 165271 29 (.node 163957 127 .tip .tip) .tip) (.node 195847 151 .tip .tip))) (.node 296671 241 (.node 281443 431 (.node 253663 29 (.node 215581 193 .tip .tip) .tip) (.node 287743 59 .tip .tip)) (.node 391933 31 (.node 318931 43 (.node 318091 31 .tip .tip) .tip) (.node 507391 67 .tip .tip))))) (.node 2031583 1051 (.node 1195903 331 (.node 1015543 211 (.node 777493 199 (.node 760831 37 (.node 579181 47 .tip .tip) .tip) (.node 953713 163 (.node 862327 31 .tip .tip) .tip)) (.node 1154143 349 (.node 1150111 29 (.node 1141981 61 .tip .tip) .tip) (.node 1186687 523 .tip .tip))) (.node 1572541 89 (.node 1566841 29 (.node 1276831 107 (.node 1275727 787 .tip .tip) .tip) (.node 1567231 661 (.node 1566973 373 .tip .tip) .tip)) (.node 1982971 97 (.node 1737727 59 (.node 1735501 67 .tip .tip) .tip) (.node 2014981 97 .tip .tip)))) (.node 2392063 41 (.node 2299903 29 (.node 2096767 233 (.node 2080513 71 (.node 2031607 587 .tip .tip) .tip) (.node 2281933 199 (.node 2251267 67 .tip .tip) .tip)) (.node 2314681 461 (.node 2308351 67 (.node 2300191 227 .tip .tip) .tip) (.node 2373121 41 .tip .tip))) (.node 3133687 577 (.node 2644351 157 (.node 2625631 29 (.node 2553721 163 .tip .tip) .tip) (.node 3133567 37 .tip .tip)) (.node 3145213 761 (.node 3133951 379 (.node 3133693 79 .tip .tip) .tip) (.node 3448303 29 .tip .tip)))))) (.node 9566503 541 (.node 6898687 37 (.node 4193767 41 (.node 4027423 43 (.node 3574663 139 (.node 3476443 419 (.node 3475447 29 .tip .tip) .tip) (.node 3937327 97 (.node 3815971 1013 .tip .tip) .tip)) (.node 4063231 1567 (.node 4058623 1367 (.node 4030471 857 .tip .tip) .tip) (.node 4160773 113 .tip .tip))) (.node 5084941 1949 (.node 4616671 53 (.node 4603903 31 (.node 4490077 59 .tip .tip) .tip) (.node 4783543 59 (.node 4629367 137 .tip .tip) .tip)) (.node 5251327 83 (.node 5107261 113 (.node 5089471 29 .tip .tip) .tip) (.node 5307391 37 .tip .tip)))) (.node 9013021 53 (.node 8059927 151 (.node 7175023 43 (.node 6956863 89 (.node 6953983 137 .tip .tip) .tip) (.node 8053831 31 (.node 7928383 43 .tip .tip) .tip)) (.node 8903143 569 (.node 8388607 47 (.node 8387551 137 .tip .tip) .tip) (.node 9005071 53 .tip .tip))) (.node 9266911 449 (.node 9206683 53 (.node 9200767 47 (.node 9135871 839 .tip .tip) .tip) (.node 9259903 29 .tip .tip)) (.node 9306103 43 (.node 9273343 167 (.node 9269101 241 .tip .tip) .tip) (.node 9492487 71 .tip .tip))))) (.node 17817517 433 (.node 13799311 229 (.node 12534733 449 (.node 10493311 37 (.node 10214887 67 (.node 10134853 229 .tip .tip) .tip) (.node 12173311 1613 (.node 10614271 1811 .tip .tip) .tip)) (.node 13689583 1889 (.node 12541951 563 (.node 12534751 113 .tip .tip) .tip) (.node 13758883 233 .tip .tip))) (.node 16119601 41 (.node 14305663 31 (.node 14297341 71 (.node 13901791 1217 .tip .tip) .tip) (.node 15737041 491 (.node 15252001 547 .tip .tip) .tip)) (.node 16775167 1531 (.node 16775071 1447 (.node 16646143 113 .tip .tip) .tip) (.node 16777087 71 .tip .tip)))) (.node 18533677 1459 (.node 18401791 4003 (.node 18026023 29 (.node 17960311 149 (.node 17819761 31 .tip .tip) .tip) (.node 18375121 83 (.node 18255487 2063 .tip .tip) .tip)) (.node 18466813 239 (.node 18466687 41 (.node 18412243 269 .tip .tip) .tip) (.node 18531481 2683 .tip .tip))) (.node 20429791 1607 (.node 20269453 2381 (.node 19771537 47 (.node 18544423 41 .tip .tip) .tip) (.node 20357863 101 .tip .tip)) (.node 21063127 2269 (.node 21003061 431 (.node 20986477 59 .tip .tip) .tip) (.node 21229567 1439 .tip .tip))))))) (.node 99856543 103 (.node 50323423 4099 (.node 36020287 79 (.node 30505171 151 (.node 26724223 67 (.node 25069567 1307 (.node 25068541 89 (.node 24275527 149 .tip .tip) .tip) (.node 25160671 2531 (.node 25075711 83 .tip .tip) .tip)) (.node 27813823 2267 (.node 27594751 1823 (.node 27594493 389 .tip .tip) .tip) (.node 28611181 179 .tip .tip))) (.node 33288223 887 (.node 32215327 71 (.node 31740691 109 (.node 31474087 37 .tip .tip) .tip) (.node 32473087 37 (.node 32243521 181 .tip .tip) .tip)) (.node 33554431 31 (.node 33550303 29 (.node 33550207 761 .tip .tip) .tip) (.node 35775391 1871 .tip .tip)))) (.node 40859647 1381 (.node 37076407 97 (.node 37034911 43 (.node 36543487 47 (.node 36047551 29 .tip .tip) .tip) (.node 37062943 109 (.node 37062391 31 .tip .tip) .tip)) (.node 37973503 41 (.node 37969951 257 (.node 37086583 1093 .tip .tip) .tip) (.node 40539307 97 .tip .tip))) (.node 48693247 251 (.node 48551071 1319 (.node 42459007 827 (.node 41090821 137 .tip .tip) .tip) (.node 48684331 1361 .tip .tip)) (.node 50143231 233 (.node 50139007 53 (.node 49775617 3947 .tip .tip) .tip) (.node 50321407 2213 .tip .tip))))) (.node 73021951 2423 (.node 64430623 197 (.node 55654783 521 (.node 54991063 199 (.node 54756301 181 (.node 50323453 197 .tip .tip) .tip) (.node 55600507 1871 (.node 55172863 3041 .tip .tip) .tip)) (.node 62948167 461 (.node 61008007 6121 (.node 57194623 137 .tip .tip) .tip) (.node 62948191 617 .tip .tip))) (.node 67096573 397 (.node 64987063 53 (.node 64487551 167 (.node 64438783 29 .tip .tip) .tip) (.node 66576193 61 (.node 64987393 149 .tip .tip) .tip)) (.node 71849737 149 (.node 71486773 149 (.node 67100287 29 .tip .tip) .tip) (.node 72103621 647 .tip .tip)))) (.node 81719167 641 (.node 76545901 97 (.node 74125951 499 (.node 74071303 1699 (.node 73607167 293 .tip .tip) .tip) (.node 76545463 4987 (.node 75948031 41 .tip .tip) .tip)) (.node 81716191 197 (.node 81359071 6599 (.node 81080863 739 .tip .tip) .tip) (.node 81717247 61 .tip .tip))) (.node 84918271 337 (.node 84253711 59 (.node 84021247 3209 (.node 83290663 37 .tip .tip) .tip) (.node 84618697 7583 .tip .tip)) (.node 97102111 251 (.node 96625663 1999 (.node 93128143 307 .tip .tip) .tip) (.node 99493831 199 .tip .tip)))))) (.node 162157663 191 (.node 134216701 31 (.node 114444727 6719 (.node 111069583 109 (.node 109512607 83 (.node 100277887 1777 (.node 100274221 2971 .tip .tip) .tip) (.node 110379007 157 (.node 110374903 103 .tip .tip) .tip)) (.node 111309823 8521 (.node 111263743 31 (.node 111245923 3061 .tip .tip) .tip) (.node 113495581 919 .tip .tip))) (.node 129990583 37 (.node 129892351 227 (.node 129005581 173 (.node 126962767 907 .tip .tip) .tip) (.node 129989623 2239 (.node 129972223 373 .tip .tip) .tip)) (.node 134200831 41 (.node 134193151 1381 (.node 133168897 109 .tip .tip) .tip) (.node 134216671 229 .tip .tip)))) (.node 148236037 1361 (.node 144207247 9421 (.node 142559167 1021 (.node 142558111 67 (.node 142537897 523 .tip .tip) .tip) (.node 143700607 269 (.node 143682493 139 .tip .tip) .tip)) (.node 147734527 3529 (.node 147212287 3467 (.node 146042887 109 .tip .tip) .tip) (.node 148139647 103 .tip .tip))) (.node 148373503 14401 (.node 148251853 541 (.node 148251757 1289 (.node 148249567 2999 .tip .tip) .tip) (.node 148251871 149 .tip .tip)) (.node 153072823 31 (.node 151879807 313 (.node 151877521 89 .tip .tip) .tip) (.node 162157231 331 .tip .tip))))) (.node 219033343 439 (.node 168041371 199 (.node 166579081 1949 (.node 163432447 139 (.node 162718207 5503 (.node 162482377 31 .tip .tip) .tip) (.node 164479753 6269 (.node 163438591 53 .tip .tip) .tip)) (.node 168040063 101 (.node 168024511 37 (.node 166727377 47 .tip .tip) .tip) (.node 168040447 1321 .tip .tip))) (.node 200572927 11813 (.node 194068813 1297 (.node 169836397 59 (.node 169836031 37 .tip .tip) .tip) (.node 200556541 331 (.node 199712833 3109 .tip .tip) .tip)) (.node 213778483 283 (.node 201285631 47 (.node 200671231 67 .tip .tip) .tip) (.node 219025207 3583 .tip .tip)))) (.node 257913631 167 (.node 229591423 151 (.node 220072063 2087 (.node 219944041 431 (.node 219937303 43 .tip .tip) .tip) (.node 228750463 29 (.node 220731067 31 .tip .tip) .tip)) (.node 251792767 41 (.node 251775163 181 (.node 244032031 31 .tip .tip) .tip) (.node 253780411 6299 .tip .tip))) (.node 266305537 41 (.node 259704373 41 (.node 257950207 6079 (.node 257950183 59 .tip .tip) .tip) (.node 259948543 67 .tip .tip)) (.node 285116191 37 (.node 285113977 53 (.node 266337541 131 .tip .tip) .tip) (.node 287401207 43 .tip .tip)))))))) (.node 1306345471 89 (.node 645787633 79 (.node 444858367 18353 (.node 335832703 31 (.node 306183607 43 (.node 296744743 2459 (.node 295468801 1013 (.node 294424567 41 (.node 294001951 179 .tip .tip) .tip) (.node 296279551 769 (.node 295469023 29 .tip .tip) .tip)) (.node 306146377 14447 (.node 303790093 47 (.node 297795583 821 .tip .tip) .tip) (.node 306182143 839 .tip .tip))) (.node 326864767 1619 (.node 324311263 29 (.node 324034903 59 (.node 316061611 2999 .tip .tip) .tip) (.node 326586367 457 (.node 326583811 1277 .tip .tip) .tip)) (.node 328974937 9413 (.node 328726591 1367 (.node 326868991 31 .tip .tip) .tip) (.node 335783737 509 .tip .tip)))) (.node 401039641 3463 (.node 389441893 83 (.node 338477023 2521 (.node 338476471 113 (.node 338440831 43 .tip .tip) .tip) (.node 372839743 211 (.node 372838891 31 .tip .tip) .tip)) (.node 399442177 6329 (.node 397979137 73 (.node 397975327 2423 .tip .tip) .tip) (.node 399442423 3673 .tip .tip))) (.node 401145343 97 (.node 401111551 2269 (.node 401096671 1009 (.node 401047741 1607 .tip .tip) .tip) (.node 401113087 47 .tip .tip)) (.node 441508387 59 (.node 402522121 53 (.node 402513931 157 .tip .tip) .tip) (.node 441532213 43 .tip .tip))))) (.node 571894207 30133 (.node 515835391 41 (.node 453982327 29 (.node 445021183 83 (.node 445020613 283 (.node 444984823 103 .tip .tip) .tip) (.node 453945241 311 (.node 453945097 229 .tip .tip) .tip)) (.node 507602287 5147 (.node 503585503 37 (.node 457778911 37 .tip .tip) .tip) (.node 515834881 421 .tip .tip))) (.node 536870911 233 (.node 519569143 211 (.node 515900383 1291 (.node 515896351 347 .tip .tip) .tip) (.node 536803327 5197 (.node 519833623 269 .tip .tip) .tip)) (.node 571806217 43 (.node 570232447 1429 (.node 570151591 10091 .tip .tip) .tip) (.node 571821787 47 .tip .tip)))) (.node 592998271 14723 (.node 576828991 73 (.node 576397027 17483 (.node 574729417 67 (.node 572327023 4217 .tip .tip) .tip) (.node 576760831 293 (.node 576751711 47 .tip .tip) .tip)) (.node 588857341 409 (.node 588440977 31 (.node 576833251 743 .tip .tip) .tip) (.node 590829907 1289 .tip .tip))) (.node 607510087 157 (.node 595586623 41 (.node 593385343 83 (.node 593082367 683 .tip .tip) .tip) (.node 595590031 61 .tip .tip)) (.node 612293047 53 (.node 607584253 421 (.node 607580191 31 .tip .tip) .tip) (.node 645787321 239 .tip .tip)))))) (.node 1039793023 79 (.node 802225663 71 (.node 674036743 347 (.node 666909511 547 (.node 653172703 58439 (.node 648628927 113 (.node 648051853 443 .tip .tip) .tip) (.node 666324727 113 (.node 666316327 71 .tip .tip) .tip)) (.node 673947961 89 (.node 671656351 21061 (.node 671566711 953 .tip .tip) .tip) (.node 674034103 5021 .tip .tip))) (.node 779718703 79 (.node 679313407 97 (.node 676954111 37897 (.node 676952797 31 .tip .tip) .tip) (.node 779091967 20201 (.node 679341631 467 .tip .tip) .tip)) (.node 796409881 107 (.node 796022791 4789 (.node 795958783 311 .tip .tip) .tip) (.node 802046521 37 .tip .tip)))) (.node 1007170687 31 (.node 890474047 1319 (.node 879857023 1283 (.node 805175263 5059 (.node 802226167 191 .tip .tip) .tip) (.node 890059903 2473 (.node 890041231 103 .tip .tip) .tip)) (.node 915029887 47 (.node 915001783 73 (.node 890478307 67 .tip .tip) .tip) (.node 915562201 14221 .tip .tip))) (.node 1031669767 24337 (.node 1030890493 12437 (.node 1015121647 293 (.node 1007171071 2207 .tip .tip) .tip) (.node 1031654527 1993 .tip .tip)) (.node 1039007743 3343 (.node 1038880903 43 (.node 1031800831 29 .tip .tip) .tip) (.node 1039130887 5879 .tip .tip))))) (.node 1177548601 223 (.node 1152794623 79 (.node 1144653793 37 (.node 1073733613 29 (.node 1073604607 43 (.node 1073545183 1483 .tip .tip) .tip) (.node 1139602423 1021 (.node 1073733631 8941 .tip .tip) .tip)) (.node 1152649207 103 (.node 1149441847 41 (.node 1149441823 47 .tip .tip) .tip) (.node 1152649213 73133 .tip .tip))) (.node 1169389567 3163 (.node 1153520527 41 (.node 1153503487 62687 (.node 1153503391 29 .tip .tip) .tip) (.node 1168343101 347 (.node 1153667071 577 .tip .tip) .tip)) (.node 1177541503 163 (.node 1177407103 11909 (.node 1176897823 11783 .tip .tip) .tip) (.node 1177541863 53 .tip .tip)))) (.node 1186164703 61 (.node 1185267703 163 (.node 1181731951 47 (.node 1178599423 877 (.node 1177698271 37 .tip .tip) .tip) (.node 1185259783 29 (.node 1181868031 307 .tip .tip) .tip)) (.node 1186156801 53 (.node 1186037791 41 (.node 1186014847 2477 .tip .tip) .tip) (.node 1186164151 431 .tip .tip))) (.node 1264246447 181 (.node 1224587263 29 (.node 1215168511 571 (.node 1215003793 127 .tip .tip) .tip) (.node 1224727423 359 .tip .tip)) (.node 1296138511 109 (.node 1296130663 41 (.node 1265165053 419 .tip .tip) .tip) (.node 1306336351 127 .tip .tip))))))) (.node 2372329471 367 (.node 1815706807 53 (.node 1604190967 2719 (.node 1353660313 907 (.node 1343134951 109 (.node 1333694563 37 (.node 1314906367 41 (.node 1314906301 61 .tip .tip) .tip) (.node 1343134591 6029 (.node 1333818007 139 .tip .tip) .tip)) (.node 1348068223 103 (.node 1348040191 89 (.node 1344196093 103567 .tip .tip) .tip) (.node 1348072993 233 .tip .tip))) (.node 1553921503 61 (.node 1358692351 29567 (.node 1358691181 47 (.node 1358460967 53 .tip .tip) .tip) (.node 1553858023 47 (.node 1546010623 1619 .tip .tip) .tip)) (.node 1591913503 4451 (.node 1591852543 29 (.node 1558052863 227 .tip .tip) .tip) (.node 1591916551 109 .tip .tip)))) (.node 1752201727 12049 (.node 1605369343 461 (.node 1604386813 103 (.node 1604386807 29 (.node 1604386687 1693 .tip .tip) .tip) (.node 1605366793 241 (.node 1604571181 619 .tip .tip) .tip)) (.node 1723799023 13831 (.node 1722523063 29 (.node 1610350591 839 .tip .tip) .tip) (.node 1745966281 43 .tip .tip))) (.node 1766033551 5099 (.node 1765912453 1039 (.node 1761119167 1117 (.node 1759711801 83 .tip .tip) .tip) (.node 1765998463 42863 .tip .tip)) (.node 1779866623 641 (.node 1779433471 25589 (.node 1772113543 31 .tip .tip) .tip) (.node 1780948087 29 .tip .tip))))) (.node 2287272433 6701 (.node 2079586303 281 (.node 1953632761 36011 (.node 1830227821 373 (.node 1830078463 71 (.node 1822455511 3373 .tip .tip) .tip) (.node 1953139567 47 (.node 1836534823 29 .tip .tip) .tip)) (.node 2077999633 251 (.node 2063600647 29 (.node 2063339527 47 .tip .tip) .tip) (.node 2079469663 6131 .tip .tip))) (.node 2263109773 37 (.node 2147090431 7247 (.node 2130702367 61 (.node 2079834103 4021 .tip .tip) .tip) (.node 2147466751 31 (.node 2147213311 71 .tip .tip) .tip)) (.node 2281233307 95959 (.node 2280959623 631 (.node 2280946687 251 .tip .tip) .tip) (.node 2287224871 18679 .tip .tip)))) (.node 2355094957 67 (.node 2353763911 439 (.node 2336686207 53 (.node 2305298431 37 (.node 2298883711 733 .tip .tip) .tip) (.node 2352015583 101 (.node 2338783231 509 .tip .tip) .tip)) (.node 2354811961 643 (.node 2354670463 19507 (.node 2353795501 59 .tip .tip) .tip) (.node 2354965321 97 .tip .tip))) (.node 2363319631 10883 (.node 2355429367 239 (.node 2355425311 53 (.node 2355396607 401 .tip .tip) .tip) (.node 2357194351 113 .tip .tip)) (.node 2371993087 2053 (.node 2363752441 43 (.node 2363686903 67 .tip .tip) .tip) (.node 2372310637 139 .tip .tip)))))) (.node 3208896511 44699 (.node 2667636007 73 (.node 2449454263 6199 (.node 2430040351 353 (.node 2382357853 43 (.node 2373976063 31 (.node 2373969271 73 .tip .tip) .tip) (.node 2429859253 53 (.node 2382362623 37 .tip .tip) .tip)) (.node 2449172191 37 (.node 2449025023 347 (.node 2430076927 883 .tip .tip) .tip) (.node 2449211383 41 .tip .tip))) (.node 2603470951 103 (.node 2583147487 151 (.node 2449468717 107 (.node 2449466527 29 .tip .tip) .tip) (.node 2594515711 29 (.node 2583149287 1459 .tip .tip) .tip)) (.node 2665265311 41 (.node 2631795073 3581 (.node 2612688697 3373 .tip .tip) .tip) (.node 2667388873 461 .tip .tip)))) (.node 2717366527 73 (.node 2688647167 397 (.node 2686625407 149 (.node 2686287871 127 (.node 2685959953 22943 .tip .tip) .tip) (.node 2688643063 823 (.node 2686661377 18217 .tip .tip) .tip)) (.node 2707811191 10133 (.node 2696080237 751 (.node 2688661951 1433 .tip .tip) .tip) (.node 2716887127 29 .tip .tip))) (.node 3107716063 2273 (.node 3105069313 661 (.node 2959340281 43 (.node 2717376511 59 .tip .tip) .tip) (.node 3105101023 1697 .tip .tip)) (.node 3208186087 233 (.node 3185639551 179 (.node 3183704833 251 .tip .tip) .tip) (.node 3208762861 67 .tip .tip))))) (.node 4123561951 487 (.node 3560382247 65447 (.node 3519138361 43 (.node 3491647321 41911 (.node 3220701151 79 (.node 3208904701 89 .tip .tip) .tip) (.node 3518996863 53551 (.node 3491930317 1657 .tip .tip) .tip)) (.node 3532376101 367 (.node 3532065967 43 (.node 3531922831 3163 .tip .tip) .tip) (.node 3559732963 37 .tip .tip))) (.node 3906279127 8389 (.node 3660154591 67 (.node 3633620113 37 (.node 3631561951 37 .tip .tip) .tip) (.node 3904512511 79 .tip .tip)) (.node 4060249273 31 (.node 4028683993 4789 (.node 4028682751 701 .tip .tip) .tip) (.node 4060290733 59 .tip .tip)))) (.node 4294967293 9241 (.node 4261404481 3931 (.node 4155507793 1171 (.node 4155269983 2617 (.node 4127201041 73939 .tip .tip) .tip) (.node 4159698943 79 (.node 4156523551 83 .tip .tip) .tip)) (.node 4294443007 33601 (.node 4294436863 21407 (.node 4294418431 37 .tip .tip) .tip) (.node 4294959103 59 .tip .tip))) (.node 4578610093 25603 (.node 4561857337 167 (.node 4561827847 31 (.node 4561823647 37 .tip .tip) .tip) (.node 4561893367 47 .tip .tip)) (.node 4598419327 271 (.node 4597834777 59 (.node 4578615907 90499 .tip .tip) .tip) (.node 4610596831 59 .tip .tip))))))))) (.node 20919980167 47 (.node 10369117183 14303 (.node 7320862903 751 (.node 5259625471 97 (.node 4744656607 317 (.node 4709621677 1069 (.node 4673404927 59 (.node 4614631807 131 (.node 4614082111 1109 (.node 4614013951 53 .tip .tip) .tip) (.node 4673368351 109 (.node 4614668287 107 .tip .tip) .tip)) (.node 4706934487 16417 (.node 4706923783 109 (.node 4703374471 353 .tip .tip) .tip) (.node 4707590857 53 .tip .tip))) (.node 4727468827 10111 (.node 4714360603 59 (.node 4710203383 2447 (.node 4710194407 149 .tip .tip) .tip) (.node 4727373823 1249 (.node 4726606501 4643 .tip .tip) .tip)) (.node 4744627207 101 (.node 4744059391 51769 (.node 4744055671 25801 .tip .tip) .tip) (.node 4744656313 109 .tip .tip)))) (.node 5184522523 193 (.node 4897824823 67559 (.node 4859784031 431 (.node 4747943071 9257 (.node 4747915903 4691 .tip .tip) .tip) (.node 4860674047 31 (.node 4860636817 101 .tip .tip) .tip)) (.node 4898914303 71 (.node 4898422783 1129 (.node 4898321023 67 .tip .tip) .tip) (.node 5184414847 16033 .tip .tip))) (.node 5206980607 41 (.node 5206973671 859 (.node 5188979713 761 (.node 5184554047 15991 .tip .tip) .tip) (.node 5206974463 743 .tip .tip)) (.node 5229995041 19121 (.node 5229903871 41 (.node 5225345407 139 .tip .tip) .tip) (.node 5244328321 619 .tip .tip))))) (.node 6391076863 1999 (.node 5918680567 167 (.node 5415053311 41 (.node 5376783871 31 (.node 5373322501 17167 (.node 5335272031 79 .tip .tip) .tip) (.node 5392274203 41 (.node 5392237567 823 .tip .tip) .tip)) (.node 5434769407 53 (.node 5433843871 151 (.node 5433774271 31 .tip .tip) .tip) (.node 5913636997 183979 .tip .tip))) (.node 6214804663 43 (.node 6210138631 53 (.node 6209948383 103 (.node 5965422271 641 .tip .tip) .tip) (.node 6214535233 223 (.node 6210186193 229 .tip .tip) .tip)) (.node 6368182333 27647 (.node 6238274113 2311 (.node 6231070303 233 .tip .tip) .tip) (.node 6371279071 101 .tip .tip)))) (.node 7008806653 11161 (.node 6417743743 163 (.node 6416634271 131 (.node 6391078783 29 (.node 6391078657 12211 .tip .tip) .tip) (.node 6417550207 347 (.node 6417547231 2879 .tip .tip) .tip)) (.node 6440222911 79 (.node 6418321453 271 (.node 6418284727 29 .tip .tip) .tip) (.node 6441402367 29 .tip .tip))) (.node 7089766861 1399 (.node 7063858663 37 (.node 7044260863 29 (.node 7038254263 197 .tip .tip) .tip) (.node 7063940473 42709 .tip .tip)) (.node 7263619303 137 (.node 7263123871 2251 (.node 7120338943 31 .tip .tip) .tip) (.node 7263717247 1543 .tip .tip)))))) (.node 9419191303 62129 (.node 8521773151 2267 (.node 8248160287 37 (.node 8057368063 32183 (.node 7324462591 5791 (.node 7320911287 1033 (.node 7320902527 277 .tip .tip) .tip) (.node 8057366521 199 (.node 7814531047 1087 .tip .tip) .tip)) (.node 8247119863 193 (.node 8120973037 29 (.node 8120948701 79 .tip .tip) .tip) (.node 8247123967 31 .tip .tip))) (.node 8318320903 53 (.node 8310999733 13163 (.node 8254402591 1549 (.node 8253366271 269 .tip .tip) .tip) (.node 8318289943 181 (.node 8313106303 145007 .tip .tip) .tip)) (.node 8521264897 3079 (.node 8319401983 353 (.node 8319378181 101 .tip .tip) .tip) (.node 8521265023 191 .tip .tip)))) (.node 9123786751 727 (.node 8589868927 761 (.node 8588296201 61 (.node 8521785343 29 (.node 8521777213 821 .tip .tip) .tip) (.node 8589867007 43 (.node 8588869633 1447 .tip .tip) .tip)) (.node 9116748103 9749 (.node 9052432177 141761 (.node 8907166903 89 .tip .tip) .tip) (.node 9123647761 83 .tip .tip))) (.node 9222349063 41 (.node 9195663877 101 (.node 9195534847 251 (.node 9149148607 29 .tip .tip) .tip) (.node 9221193727 373 .tip .tip)) (.node 9415055647 317 (.node 9345098401 83 (.node 9229263583 61 .tip .tip) .tip) (.node 9415182463 89 .tip .tip))))) (.node 9529383427 73 (.node 9487580341 21061 (.node 9421586431 41 (.node 9419992333 59 (.node 9419992327 43 (.node 9419247847 139 .tip .tip) .tip) (.node 9420406783 733 (.node 9420379831 107 .tip .tip) .tip)) (.node 9455009791 877 (.node 9454675513 4729 (.node 9453593503 1033 .tip .tip) .tip) (.node 9479788321 59561 .tip .tip))) (.node 9495829543 619 (.node 9489312631 131 (.node 9489242551 941 (.node 9488227591 3769 .tip .tip) .tip) (.node 9494165503 2111 (.node 9489317503 307 .tip .tip) .tip)) (.node 9528259063 383 (.node 9495885577 10739 (.node 9495877087 701 .tip .tip) .tip) (.node 9528295423 7207 .tip .tip)))) (.node 9797816761 383 (.node 9721347841 157 (.node 9720105781 188159 (.node 9719567917 17191 (.node 9529440511 50053 .tip .tip) .tip) (.node 9721283071 14813 (.node 9721273927 10891 .tip .tip) .tip)) (.node 9796688767 3919 (.node 9796100023 73 (.node 9795649663 97 .tip .tip) .tip) (.node 9796826881 1511 .tip .tip))) (.node 10121447263 7411 (.node 9797875453 257 (.node 9797875447 1553 (.node 9797874871 389 .tip .tip) .tip) (.node 9797894143 277 .tip .tip)) (.node 10368757561 47 (.node 10332597151 43 (.node 10332589951 479 .tip .tip) .tip) (.node 10369044793 97 .tip .tip))))))) (.node 16506714253 61 (.node 12742558207 5333 (.node 10784587903 61 (.node 10661195647 31 (.node 10450763263 29 (.node 10413948343 29 (.node 10413945097 18133 (.node 10378062847 311 .tip .tip) .tip) (.node 10450691071 179 (.node 10450680847 31 .tip .tip) .tip)) (.node 10525211623 37 (.node 10460069887 409 (.node 10459676671 62773 .tip .tip) .tip) (.node 10661061247 53 .tip .tip))) (.node 10753568767 21611 (.node 10744001503 37 (.node 10669556257 29 (.node 10661204737 179 .tip .tip) .tip) (.node 10752619447 269 (.node 10746644191 37 .tip .tip) .tip)) (.node 10784320951 31 (.node 10784249401 29 (.node 10783167391 59 .tip .tip) .tip) (.node 10784583967 137 .tip .tip)))) (.node 10869518083 37 (.node 10867646281 19753 (.node 10830087937 73 (.node 10784620543 29 (.node 10784619367 163 .tip .tip) .tip) (.node 10867548511 31 (.node 10867515781 1129 .tip .tip) .tip)) (.node 10869501823 3023 (.node 10869499903 61 (.node 10869014263 409 .tip .tip) .tip) (.node 10869506047 113 .tip .tip))) (.node 12430804741 3539 (.node 11920359757 13033 (.node 11837361127 6229 (.node 10869538531 3919 .tip .tip) .tip) (.node 11920402147 37 .tip .tip)) (.node 12736379911 58787 (.node 12736364671 7873 (.node 12465435823 31 .tip .tip) .tip) (.node 12742558111 15241 .tip .tip))))) (.node 14017360117 31 (.node 12835567543 41 (.node 12834002821 31 (.node 12782157823 357733 (.node 12781635583 97 (.node 12742619167 109 .tip .tip) .tip) (.node 12833478781 619 (.node 12833235781 107 .tip .tip) .tip)) (.node 12835094527 22147 (.node 12835088173 443 (.node 12835051447 47 .tip .tip) .tip) (.node 12835520881 1471 .tip .tip))) (.node 12842958847 547 (.node 12835618687 74713 (.node 12835594333 184879 (.node 12835586047 37 .tip .tip) .tip) (.node 12836667391 21227 (.node 12835618813 131 .tip .tip) .tip)) (.node 13967718013 1319 (.node 12882804223 229 (.node 12882280447 8039 .tip .tip) .tip) (.node 13978455151 73 .tip .tip)))) (.node 14640618367 91493 (.node 14129504407 3923 (.node 14076506281 1979 (.node 14076464503 2657 (.node 14017613821 31 .tip .tip) .tip) (.node 14128170487 109 (.node 14088520603 101 .tip .tip) .tip)) (.node 14241528991 31 (.node 14240659711 3329 (.node 14239514623 67 .tip .tip) .tip) (.node 14527238623 221071 .tip .tip))) (.node 16055423191 71 (.node 15625116511 61 (.node 15618380923 43 (.node 14694448567 29 .tip .tip) .tip) (.node 15628866247 1181 .tip .tip)) (.node 16492234477 673 (.node 16241946367 47797 (.node 16114731007 113 .tip .tip) .tip) (.node 16506472447 317 .tip .tip)))))) (.node 18829962961 11701 (.node 17179820023 29 (.node 17043473143 193 (.node 16633660543 937 (.node 16622094583 11549 (.node 16508813311 311 (.node 16508804167 277 .tip .tip) .tip) (.node 16624092193 37 (.node 16624076341 1223 .tip .tip) .tip)) (.node 16638677023 233 (.node 16634660101 29 (.node 16634612503 563 .tip .tip) .tip) (.node 16638772231 1009 .tip .tip))) (.node 17176690693 263 (.node 17045516833 41 (.node 17043554431 331 (.node 17043505663 251 .tip .tip) .tip) (.node 17045521153 61 (.node 17045517343 131 .tip .tip) .tip)) (.node 17179737823 59 (.node 17177673727 73 (.node 17177640967 67 .tip .tip) .tip) (.node 17179738111 61 .tip .tip)))) (.node 18442371601 32183 (.node 18249866461 859 (.node 18247436287 31 (.node 18247429351 281 (.node 18247311391 1549 .tip .tip) .tip) (.node 18247676737 16703 (.node 18247438333 31 .tip .tip) .tip)) (.node 18393677293 233 (.node 18391359487 47 (.node 18391339111 421 .tip .tip) .tip) (.node 18393677311 887 .tip .tip))) (.node 18458527741 43 (.node 18458526607 701 (.node 18444713983 7793 (.node 18444704611 163 .tip .tip) .tip) (.node 18458527231 29 .tip .tip)) (.node 18693489631 43 (.node 18693471373 145121 (.node 18458664061 269 .tip .tip) .tip) (.node 18816124927 2621 .tip .tip))))) (.node 18989381503 127 (.node 18907711231 6521 (.node 18843430783 34807 (.node 18839984671 31 (.node 18838513663 41 (.node 18837232663 29 .tip .tip) .tip) (.node 18843291241 53 (.node 18843290677 929 .tip .tip) .tip)) (.node 18857590783 163 (.node 18857554783 271 (.node 18843435007 241 .tip .tip) .tip) (.node 18906556771 41 .tip .tip))) (.node 18964283263 31 (.node 18961891063 1511 (.node 18909875311 41 (.node 18909494143 587 .tip .tip) .tip) (.node 18964156543 277 (.node 18961891327 241 .tip .tip) .tip)) (.node 18978626431 3187 (.node 18978508831 29 (.node 18964283383 11489 .tip .tip) .tip) (.node 18988330441 269 .tip .tip)))) (.node 19593635077 5399 (.node 19439136127 47 (.node 19058767423 4421 (.node 19055427583 233 (.node 18991772287 109 .tip .tip) .tip) (.node 19058900863 47 (.node 19058879887 31 .tip .tip) .tip)) (.node 19592199607 41 (.node 19592069143 50459 (.node 19442285713 73 .tip .tip) .tip) (.node 19593368191 83 .tip .tip))) (.node 20813337301 1627 (.node 20737659391 97 (.node 20665178887 17789 (.node 20242640863 1297 .tip .tip) .tip) (.node 20738232121 1096159 .tip .tip)) (.node 20827922431 631 (.node 20827896703 3299 (.node 20827767613 86837 .tip .tip) .tip) (.node 20919193741 3001 .tip .tip)))))))) (.node 42980019457 31019 (.node 33277589503 68699 (.node 25671139327 4909 (.node 21736732417 419 (.node 21505206133 101 (.node 21488003071 313 (.node 21321974161 337 (.node 21054424063 79 (.node 20920121791 3461 .tip .tip) .tip) (.node 21341088127 337 (.node 21339113023 3037 .tip .tip) .tip)) (.node 21490159231 28649 (.node 21490139017 25903 (.node 21490134781 1459 .tip .tip) .tip) (.node 21492993463 127 .tip .tip))) (.node 21569167681 79 (.node 21507137503 58699 (.node 21507137023 3677 (.node 21507135487 1187 .tip .tip) .tip) (.node 21569163871 647 (.node 21568200193 43 .tip .tip) .tip)) (.node 21569238727 73369 (.node 21569176063 31 (.node 21569167903 59 .tip .tip) .tip) (.node 21569238751 73771 .tip .tip)))) (.node 25485116287 2417 (.node 24862294321 59 (.node 23654547991 191 (.node 21739077631 18443 (.node 21739058797 409 .tip .tip) .tip) (.node 24840554527 97 (.node 23674722271 35879 .tip .tip) .tip)) (.node 25470616063 59 (.node 25470579487 2377 (.node 24930942961 523 .tip .tip) .tip) (.node 25472745343 67 .tip .tip))) (.node 25669993207 31 (.node 25564315393 29 (.node 25564314631 653 (.node 25563275263 6091 .tip .tip) .tip) (.node 25666438801 46141 .tip .tip)) (.node 25670779633 61 (.node 25670188927 461 (.node 25670187007 503 .tip .tip) .tip) (.node 25671135103 348731 .tip .tip))))) (.node 29052495487 743 (.node 28169224183 27647 (.node 25764511753 569 (.node 25759810501 41 (.node 25685909503 107 (.node 25671172063 5059 .tip .tip) .tip) (.node 25760891647 1223 (.node 25759843261 137 .tip .tip) .tip)) (.node 27362630527 691 (.node 27342382303 491 (.node 25765609213 41 .tip .tip) .tip) (.node 28151779063 83 .tip .tip))) (.node 28478956543 4139 (.node 28256602567 1543 (.node 28255186807 1381 (.node 28177906681 739 .tip .tip) .tip) (.node 28359067447 991 (.node 28272551023 61 .tip .tip) .tip)) (.node 28495314943 29 (.node 28495305571 6379 (.node 28481880703 28573 .tip .tip) .tip) (.node 29051308927 131 .tip .tip)))) (.node 33013432447 37 (.node 31231097167 381943 (.node 29297850367 83 (.node 29280072823 2053 (.node 29054868991 751 .tip .tip) .tip) (.node 29387702263 1451 (.node 29384557183 2131 .tip .tip) .tip)) (.node 32988495871 101 (.node 31257732487 107 (.node 31250233087 41 .tip .tip) .tip) (.node 32992641151 79 .tip .tip))) (.node 33269304337 929 (.node 33244189183 21179 (.node 33017623543 565109 (.node 33013465087 229 .tip .tip) .tip) (.node 33248184391 59 .tip .tip)) (.node 33273498121 37 (.node 33273380863 69383 (.node 33272889343 59 .tip .tip) .tip) (.node 33277512727 150889 .tip .tip)))))) (.node 37818918457 1459 (.node 36782682751 52313 (.node 36210010687 83 (.node 34355281951 53 (.node 34087092541 41 (.node 34086946303 31 (.node 33277607863 26597 .tip .tip) .tip) (.node 34353184807 89519 (.node 34091033671 74887 .tip .tip) .tip)) (.node 34359738367 31 (.node 34359670783 33773 (.node 34355412991 131 .tip .tip) .tip) (.node 36182376961 43 .tip .tip))) (.node 36494856457 271 (.node 36494589181 59 (.node 36494586937 61 (.node 36489701887 373 .tip .tip) .tip) (.node 36494778673 41 (.node 36494591047 499 .tip .tip) .tip)) (.node 36628927261 107 (.node 36628880767 181 (.node 36596612323 58787 .tip .tip) .tip) (.node 36782139391 41 .tip .tip)))) (.node 37679445151 317 (.node 37380393607 71 (.node 36917054431 17791 (.node 36787284241 97 (.node 36782718463 9817 .tip .tip) .tip) (.node 36917328127 39509 (.node 36917297023 211 .tip .tip) .tip)) (.node 37660222591 101 (.node 37627503103 29 (.node 37380393613 1499 .tip .tip) .tip) (.node 37676883583 79 .tip .tip))) (.node 37686869887 37 (.node 37686345727 29 (.node 37681519327 41 (.node 37681330663 3631 .tip .tip) .tip) (.node 37686582487 1193 .tip .tip)) (.node 37714893823 126079 (.node 37708274587 53 (.node 37686870007 53 .tip .tip) .tip) (.node 37715109631 1087 .tip .tip))))) (.node 38878271671 293 (.node 37952910367 191 (.node 37919153287 16829 (.node 37819930963 31 (.node 37819749607 199 (.node 37818990463 107 .tip .tip) .tip) (.node 37820039071 73 (.node 37820006401 106213 .tip .tip) .tip)) (.node 37952449981 1249 (.node 37951889407 31 (.node 37924488961 97 .tip .tip) .tip) (.node 37952450047 89 .tip .tip))) (.node 38112963583 79 (.node 37956972511 61 (.node 37956972397 1831 (.node 37953190657 41 .tip .tip) .tip) (.node 37983508351 821 (.node 37957271551 41 .tip .tip) .tip)) (.node 38117762047 45893 (.node 38117725693 67 (.node 38117725663 53 .tip .tip) .tip) (.node 38117801983 53 .tip .tip)))) (.node 39191464447 71 (.node 39184399207 167 (.node 38884868023 37 (.node 38881230847 61 (.node 38878272001 29 .tip .tip) .tip) (.node 38885391367 373 (.node 38885132287 3499 .tip .tip) .tip)) (.node 39191267047 101 (.node 39187307527 59 (.node 39184400383 433 .tip .tip) .tip) (.node 39191276983 24109 .tip .tip))) (.node 41803055101 1181 (.node 41655530701 1103 (.node 41476144123 31 (.node 41475316537 37 .tip .tip) .tip) (.node 41802764287 43 .tip .tip)) (.node 41955274681 1451 (.node 41839230973 3967 (.node 41832618367 2293 .tip .tip) .tip) (.node 42108846991 53 .tip .tip))))))) (.node 72933976903 941 (.node 55120649743 139 (.node 49723218967 107 (.node 43325057023 11399 (.node 43018289143 2221 (.node 42986576767 25523 (.node 42986006527 137 (.node 42980605951 48619 .tip .tip) .tip) (.node 43018289023 179 (.node 43010477791 59 .tip .tip) .tip)) (.node 43137286141 179527 (.node 43137283807 61 (.node 43132020361 61 .tip .tip) .tip) (.node 43320351751 4637 .tip .tip))) (.node 47349444511 107 (.node 43470193891 617 (.node 43470063127 37 (.node 43325062783 3187 .tip .tip) .tip) (.node 47306773753 56983 (.node 43478154127 1301 .tip .tip) .tip)) (.node 49291465297 757 (.node 47681465983 71399 (.node 47681439031 239 .tip .tip) .tip) (.node 49716043903 8629 .tip .tip)))) (.node 50945523583 67 (.node 50941158721 787 (.node 49861885951 67 (.node 49723457023 97 (.node 49723233463 31 .tip .tip) .tip) (.node 50939281153 6247 (.node 50932034533 239 .tip .tip) .tip)) (.node 50945458687 43 (.node 50941329661 617 (.node 50941167103 193 .tip .tip) .tip) (.node 50945490943 29 .tip .tip))) (.node 51342475231 263 (.node 51335914087 83 (.node 51335487793 51839 (.node 51332943127 401 .tip .tip) .tip) (.node 51339986407 227 .tip .tip)) (.node 51529056223 223 (.node 51519686527 151 (.node 51346522663 29 .tip .tip) .tip) (.node 54297719953 41 .tip .tip))))) (.node 65964878233 103 (.node 56962662583 181 (.node 56545101763 1019 (.node 56306105983 47659 (.node 56070451231 557 (.node 55870885087 43 .tip .tip) .tip) (.node 56516051257 331739 (.node 56310408823 1601 .tip .tip) .tip)) (.node 56962638583 89 (.node 56714725357 701 (.node 56707362577 37 .tip .tip) .tip) (.node 56962638847 197 .tip .tip))) (.node 62519730463 113 (.node 56990611687 3511 (.node 56990339071 3709 (.node 56966115967 307 .tip .tip) .tip) (.node 58137921823 31 (.node 58096399681 67 .tip .tip) .tip)) (.node 64458943903 37 (.node 64458932191 28463 (.node 64457115433 67 .tip .tip) .tip) (.node 64967785471 171329 .tip .tip)))) (.node 66554691583 80909 (.node 66035253247 2203 (.node 66025889791 45853 (.node 65976991231 292577 (.node 65968937911 347 .tip .tip) .tip) (.node 66034732801 31 (.node 66026865133 67 .tip .tip) .tip)) (.node 66545270983 2753 (.node 66488314951 191 (.node 66484319743 59 .tip .tip) .tip) (.node 66546710623 41 .tip .tip))) (.node 68706369631 139 (.node 68174185087 53 (.node 66555215743 67 (.node 66555183103 317 .tip .tip) .tip) (.node 68182471711 43 .tip .tip)) (.node 68719345663 20897 (.node 68710563871 373 (.node 68710301761 151 .tip .tip) .tip) (.node 72409252183 163 .tip .tip)))))) (.node 76226290423 30773 (.node 75349452601 194713 (.node 73834110967 1993 (.node 73257761503 29 (.node 72990706951 40853 (.node 72989745151 20389 (.node 72978896071 821 .tip .tip) .tip) (.node 73257761281 43 (.node 73257281983 131 .tip .tip) .tip)) (.node 73778818447 61 (.node 73769549311 31 (.node 73769486407 88897 .tip .tip) .tip) (.node 73834106431 877 .tip .tip))) (.node 74840932351 285599 (.node 74773958653 43 (.node 74773958647 2939 (.node 74773958527 29 .tip .tip) .tip) (.node 74774478847 883 (.node 74774413183 97 .tip .tip) .tip)) (.node 75309765133 1319 (.node 75264499711 163 (.node 75253991551 83 .tip .tip) .tip) (.node 75310780543 29 .tip .tip)))) (.node 75626227087 9941 (.node 75373739767 43 (.node 75363106033 1877 (.node 75362729983 29 (.node 75353946847 2749 .tip .tip) .tip) (.node 75363254143 14923 (.node 75363110527 41 .tip .tip) .tip)) (.node 75430147327 29 (.node 75421083391 131 (.node 75416551423 283 .tip .tip) .tip) (.node 75625704031 71 .tip .tip))) (.node 75913945087 47 (.node 75640013311 43 (.node 75639934063 31 (.node 75637764781 37 .tip .tip) .tip) (.node 75904900087 81971 .tip .tip)) (.node 75953321767 521 (.node 75953192983 617 (.node 75914505727 449 .tip .tip) .tip) (.node 75967086463 37 .tip .tip))))) (.node 82952360383 31 (.node 78373510141 171427 (.node 77770172881 149 (.node 77759797813 43 (.node 76235519551 29 (.node 76226297863 227 .tip .tip) .tip) (.node 77769736063 191 (.node 77762461687 41 .tip .tip) .tip)) (.node 78365122567 1447 (.node 77770562263 79 (.node 77770264063 290141 .tip .tip) .tip) (.node 78373136383 127033 .tip .tip))) (.node 80340985261 67 (.node 78383151103 101 (.node 78374764543 41 (.node 78374540311 431 .tip .tip) .tip) (.node 80340961213 59 .tip .tip)) (.node 82660715551 409 (.node 80972899807 61 (.node 80676323341 546947 .tip .tip) .tip) (.node 82949988361 269 .tip .tip)))) (.node 83677253773 373 (.node 83605526527 107 (.node 83026788343 349 (.node 82952935423 137 (.node 82952864767 22441 .tip .tip) .tip) (.node 83311070461 37 (.node 83254552987 1229 .tip .tip) .tip)) (.node 83667198847 14753 (.node 83666720041 107 (.node 83606110207 31 .tip .tip) .tip) (.node 83667928087 227 .tip .tip))) (.node 84217692847 144577 (.node 83680487167 79 (.node 83679920671 1009 (.node 83677413373 11699 .tip .tip) .tip) (.node 83912173783 30313 .tip .tip)) (.node 85288972423 83 (.node 85288489981 47 (.node 85280437447 426383 .tip .tip) .tip) (.node 85364352253 5851 .tip .tip)))))))))) (.node 1874153289727 41 (.node 347822505487 103 (.node 172553910013 5407 (.node 145978347751 983 (.node 113026410271 59 (.node 101882317951 191953 (.node 86956061743 251 (.node 86274567031 6397 (.node 85960613887 101 (.node 85960539127 31 (.node 85952012287 137 .tip .tip) .tip) (.node 86028550141 29 (.node 85961209657 31 .tip .tip) .tip)) (.node 86941501951 37 (.node 86941004407 150089 (.node 86274572287 8623 .tip .tip) .tip) (.node 86955384961 73 .tip .tip))) (.node 99432563743 3823 (.node 86956310527 67 (.node 86956235767 37441 (.node 86956235647 37 .tip .tip) .tip) (.node 99363169351 227 (.node 95444549503 37 .tip .tip) .tip)) (.node 99802421503 162143 (.node 99458317183 101141 (.node 99449177287 31 .tip .tip) .tip) (.node 99803895823 35863 .tip .tip)))) (.node 102693208063 43 (.node 102680755711 3259 (.node 102257260543 73 (.node 102234377953 59 (.node 101890917343 73 .tip .tip) .tip) (.node 102679972831 47 (.node 102672006193 41 .tip .tip) .tip)) (.node 102684949501 81049 (.node 102684656743 41 (.node 102684167071 829 .tip .tip) .tip) (.node 102684950527 29 .tip .tip))) (.node 112612068223 39569 (.node 110307472411 1733 (.node 110241480703 10091 (.node 103062437887 797 .tip .tip) .tip) (.node 112611618103 107 .tip .tip)) (.node 113021738623 337 (.node 112711626751 29 (.node 112621555327 11471 .tip .tip) .tip) (.node 113026147327 39679 .tip .tip))))) (.node 133009768447 43 (.node 117134440447 31 (.node 116205235711 821 (.node 113414725447 151 (.node 113331558007 131 (.node 113032246783 431 .tip .tip) .tip) (.node 113927471143 42193 (.node 113837137027 269 .tip .tip) .tip)) (.node 117122054143 43 (.node 117105940663 311 (.node 116217760657 122609 .tip .tip) .tip) (.node 117123042247 41 .tip .tip))) (.node 132035659981 149 (.node 124929172651 479 (.node 124924388671 509 (.node 117534068143 31 .tip .tip) .tip) (.node 131953917943 47 (.node 125030929951 37 .tip .tip) .tip)) (.node 132070441471 47 (.node 132069466093 59 (.node 132069457951 59 .tip .tip) .tip) (.node 132992737567 107 .tip .tip)))) (.node 136364168977 569 (.node 133094117383 1889 (.node 133075183921 79 (.node 133074803143 107 (.node 133069284223 59 .tip .tip) .tip) (.node 133093134463 1439 (.node 133092639103 13477 .tip .tip) .tip)) (.node 136340240383 34883 (.node 136340238367 210437 (.node 133110169921 43 .tip .tip) .tip) (.node 136348435423 29 .tip .tip))) (.node 137437904893 31 (.node 137421914143 7817 (.node 137421651967 28627 (.node 137421127807 619 .tip .tip) .tip) (.node 137437642753 89 .tip .tip)) (.node 145869110263 89 (.node 144840042751 157 (.node 137438953471 223 .tip .tip) .tip) (.node 145959949237 119929 .tip .tip)))))) (.node 151826874631 313 (.node 150697730263 544501 (.node 147648433663 193 (.node 146386377727 31 (.node 145998931711 67 (.node 145979434813 79 (.node 145979425831 379 .tip .tip) .tip) (.node 146382391807 29 (.node 145999785991 29 .tip .tip) .tip)) (.node 147149422591 9491 (.node 147130622047 1831 (.node 146515523071 773 .tip .tip) .tip) (.node 147642313381 59753 .tip .tip))) (.node 147669384931 191 (.node 147669254143 43 (.node 147668221951 53 (.node 147668217727 41 .tip .tip) .tip) (.node 147669352447 8059 (.node 147669258271 43 .tip .tip) .tip)) (.node 150639703693 36761 (.node 150621755281 317 (.node 149548672453 263 .tip .tip) .tip) (.node 150642917407 29033 .tip .tip)))) (.node 151279108093 1109 (.node 150747479551 31 (.node 150726077311 2047547 (.node 150725358583 101 (.node 150707060863 12251 .tip .tip) .tip) (.node 150747219967 43499 (.node 150745382911 806483 .tip .tip) .tip)) (.node 151257496063 61 (.node 151257279661 53 (.node 150747480031 229 .tip .tip) .tip) (.node 151279002493 37 .tip .tip))) (.node 151694115967 41 (.node 151280156413 2741 (.node 151280026591 97 (.node 151280025607 79 .tip .tip) .tip) (.node 151693973281 283 .tip .tip)) (.node 151807557631 37 (.node 151806542221 631 (.node 151779760837 149 .tip .tip) .tip) (.node 151809898423 751 .tip .tip))))) (.node 167211052543 47 (.node 155541569023 823 (.node 152451854263 719 (.node 151906648063 53 (.node 151829086207 1061 (.node 151829002111 433229 .tip .tip) .tip) (.node 152443416127 169181 (.node 151933306663 14009 .tip .tip) .tip)) (.node 155540382847 37 (.node 155496445927 431 (.node 152470175743 29 .tip .tip) .tip) (.node 155541565471 89 .tip .tip))) (.node 160675961857 41681 (.node 156764061703 2273 (.node 156749230111 47387 (.node 156737596831 472541 .tip .tip) .tip) (.node 156765857791 127 (.node 156765068077 3571 .tip .tip) .tip)) (.node 166380652897 29 (.node 166049005567 62939 (.node 166027097713 211 .tip .tip) .tip) (.node 167117089417 9601 .tip .tip)))) (.node 171904024063 233 (.node 170575644961 77699 (.node 167353549933 30431 (.node 167212076671 347933 (.node 167211057151 191 .tip .tip) .tip) (.node 167360974303 41 (.node 167360973211 131 .tip .tip) .tip)) (.node 170712903937 307 (.node 170579275807 317 (.node 170578138903 53 .tip .tip) .tip) (.node 170728704511 71 .tip .tip))) (.node 172549144567 163 (.node 172073025463 59 (.node 171921078271 41 (.node 171921059581 53 .tip .tip) .tip) (.node 172547990431 12437 .tip .tip)) (.node 172553406463 204161 (.node 172553310847 163 (.node 172551601891 203563 .tip .tip) .tip) (.node 172553909887 1031 .tip .tip))))))) (.node 295260845941 228097 (.node 235111186423 47581 (.node 205369509343 41 (.node 198718332433 127 (.node 173912096767 89 (.node 173903734903 443 (.node 173880776191 2647 (.node 173880775567 49033 .tip .tip) .tip) (.node 173911457791 441403 (.node 173911252741 31 .tip .tip) .tip)) (.node 190725756127 223 (.node 189397778047 71593 (.node 173912616511 800441 .tip .tip) .tip) (.node 190889099263 677 .tip .tip))) (.node 205336427521 149 (.node 203765448703 149 (.node 199447543807 227 (.node 198892875871 599 .tip .tip) .tip) (.node 205331772511 53 (.node 205331477653 71 .tip .tip) .tip)) (.node 205361496061 16189 (.node 205360924903 71 (.node 205359896701 2029 .tip .tip) .tip) (.node 205369376767 73351 .tip .tip)))) (.node 226047173047 1087 (.node 220656853567 34631 (.node 206124867583 923453 (.node 206124744703 31 (.node 205369900927 121421 .tip .tip) .tip) (.node 218900828647 109 (.node 206124873727 167 .tip .tip) .tip)) (.node 226006429183 25939 (.node 225243398143 131 (.node 225224998783 101 .tip .tip) .tip) (.node 226041995623 257 .tip .tip))) (.node 227832233983 227 (.node 226052290591 101 (.node 226051391743 97 (.node 226050727807 29 .tip .tip) .tip) (.node 226829450311 139 .tip .tip)) (.node 234215406583 10937 (.node 232438933393 131 (.node 227850828031 53 .tip .tip) .tip) (.node 234248476543 421 .tip .tip))))) (.node 266218765303 47 (.node 264138931207 53 (.node 263905953517 59 (.node 257788485001 47 (.node 250061859967 6673 (.node 249684401047 151783 .tip .tip) .tip) (.node 263875751647 6971 (.node 257835696127 821 .tip .tip) .tip)) (.node 264107427967 1009 (.node 263907966463 101 (.node 263907835903 419 .tip .tip) .tip) (.node 264138915967 219647 .tip .tip))) (.node 266019405823 10859 (.node 264141012991 47 (.node 264140866687 71 (.node 264138932191 4919 .tip .tip) .tip) (.node 265985475103 521 (.node 265985221471 503 .tip .tip) .tip)) (.node 266170020223 67 (.node 266153800063 59 (.node 266149098583 31 .tip .tip) .tip) (.node 266172109057 277 .tip .tip)))) (.node 291956982271 53 (.node 274875736063 79 (.node 274827567103 677 (.node 272680484863 31 (.node 266220101821 229153 .tip .tip) .tip) (.node 274842190087 347 (.node 274841993473 4507 .tip .tip) .tip)) (.node 291954428497 47 (.node 291915584287 337 (.node 274877120383 1511 .tip .tip) .tip) (.node 291956713471 714227 .tip .tip))) (.node 293031418111 29 (.node 293031045127 162209 (.node 292809826303 73 (.node 291959013343 10487 .tip .tip) .tip) (.node 293031371263 8641 .tip .tip)) (.node 295078197247 60271 (.node 294257106943 599 (.node 294256607431 43 .tip .tip) .tip) (.node 295078198783 1543 .tip .tip)))))) (.node 311080691527 31 (.node 301720876543 367 (.node 301243807231 89 (.node 295338770431 271 (.node 295296868351 2099 (.node 295296639073 3433 (.node 295284299143 353 .tip .tip) .tip) (.node 295338624991 311 (.node 295336435711 1171 .tip .tip) .tip)) (.node 299363729407 31 (.node 299095834111 73 (.node 299095574527 209837 .tip .tip) .tip) (.node 301057998847 48473 .tip .tip))) (.node 301450625023 761 (.node 301285830751 223 (.node 301283469313 457 (.node 301279407391 31 .tip .tip) .tip) (.node 301439754367 449093 (.node 301397819383 349 .tip .tip) .tip)) (.node 301684333567 2113 (.node 301494959071 29 (.node 301452442111 16073 .tip .tip) .tip) (.node 301720589311 251 .tip .tip)))) (.node 303830104063 41 (.node 303388231807 233851 (.node 302521648447 3469 (.node 302520994273 293 (.node 302504908351 263 .tip .tip) .tip) (.node 302557995847 37 (.node 302551059127 59 .tip .tip) .tip)) (.node 303617569537 3671 (.node 303390261247 42509 (.node 303388231903 1051 .tip .tip) .tip) (.node 303619796863 131 .tip .tip))) (.node 311040526261 1129 (.node 304940346943 401 (.node 304940342143 241 (.node 303868356607 53 .tip .tip) .tip) (.node 304942413823 937 .tip .tip)) (.node 311045165047 53 (.node 311044719463 179 (.node 311043384877 89 .tip .tip) .tip) (.node 311078351431 42649 .tip .tip))))) (.node 341151586591 293179 (.node 331799953447 463 (.node 313530220543 12457 (.node 313491046663 79 (.node 313475193631 32423 (.node 311083139071 47 .tip .tip) .tip) (.node 313498441537 79 (.node 313494339583 113 .tip .tip) .tip)) (.node 323882253823 139 (.node 313532014591 29 (.node 313531715437 7949 .tip .tip) .tip) (.node 323891599231 127 .tip .tip))) (.node 334666880167 101 (.node 334421823487 43 (.node 333244281847 947 (.node 331809116923 29 .tip .tip) .tip) (.node 334424151097 263 (.node 334421880391 29 .tip .tip) .tip)) (.node 336851882623 71 (.node 335642263057 211153 (.node 334707099871 8461 .tip .tip) .tip) (.node 341121749791 101653 .tip .tip)))) (.node 344148729853 113 (.node 343844839423 97 (.node 343802874301 16447 (.node 343781885497 2297 (.node 341457669127 61 .tip .tip) .tip) (.node 343842119167 2591 (.node 343802874367 5981 .tip .tip) .tip)) (.node 344146050943 101 (.node 343855810567 41 (.node 343844847613 3533 .tip .tip) .tip) (.node 344148729823 71663 .tip .tip))) (.node 345107819647 29 (.node 345103204351 9337 (.node 345091211263 257 (.node 345091203103 925577 .tip .tip) .tip) (.node 345105465343 37 .tip .tip)) (.node 347807801503 149 (.node 346600456063 31 (.node 345107856823 28309 .tip .tip) .tip) (.node 347808456703 1783 .tip .tip)))))))) (.node 821329186813 29 (.node 598191149047 643 (.node 468538322431 170503 (.node 410738161663 41 (.node 399209432161 53 (.node 381431825023 101 (.node 347824942567 199 (.node 347824940767 107 (.node 347824578403 673 .tip .tip) .tip) (.node 347825242111 193 (.node 347824942573 29 .tip .tip) .tip)) (.node 397779991423 37 (.node 395775688303 22613 (.node 381449074183 439 .tip .tip) .tip) (.node 397784522623 1973 .tip .tip))) (.node 410719891261 190031 (.node 410670537631 339799 (.node 410664331303 191 (.node 409012404223 127703 .tip .tip) .tip) (.node 410672887783 1103 (.node 410672300263 31657 .tip .tip) .tip)) (.node 410732474143 41 (.node 410723022847 236507 (.node 410719891327 787 .tip .tip) .tip) (.node 410736570487 193 .tip .tip)))) (.node 452095606783 5923 (.node 412232974333 751 (.node 412156968031 3929 (.node 410974552063 251 (.node 410739802111 53 .tip .tip) .tip) (.node 412229304961 109 (.node 412174266367 41 .tip .tip) .tip)) (.node 452086086427 53 (.node 450846506911 79 (.node 437802088447 5437 .tip .tip) .tip) (.node 452094777247 43 .tip .tip))) (.node 455664467683 101 (.node 455576381107 29 (.node 453658901791 457 (.node 452095639543 89 .tip .tip) .tip) (.node 455664177151 997 .tip .tip)) (.node 468480949687 258949 (.node 466542470143 519413 (.node 464839927807 33749 .tip .tip) .tip) (.node 468500086783 59 .tip .tip))))) (.node 545390100733 542071 (.node 531907026943 2617 (.node 528185286721 29 (.node 527815929853 271177 (.node 515653780867 1031 (.node 499368802111 1063 .tip .tip) .tip) (.node 528181133881 4639 (.node 527815933951 2609 .tip .tip) .tip)) (.node 528281765887 73 (.node 528277864447 97 (.node 528277831681 101 .tip .tip) .tip) (.node 528281993143 229 .tip .tip))) (.node 532436517127 461 (.node 532039073791 1873 (.node 531970950271 196073 (.node 531967906303 29 .tip .tip) .tip) (.node 532370413621 23609 (.node 532369491223 15101 .tip .tip) .tip)) (.node 532437537823 9439 (.node 532437530623 55381 (.node 532437499903 3697 .tip .tip) .tip) (.node 545360953471 109537 .tip .tip)))) (.node 583913424697 131 (.node 549684510853 1451 (.node 549650826007 43 (.node 545456538751 4093 (.node 545391140863 181 .tip .tip) .tip) (.node 549684363793 1109 (.node 549655150591 18719 .tip .tip) .tip)) (.node 583839796951 139 (.node 583835230207 923467 (.node 549751611391 18583 .tip .tip) .tip) (.node 583909364767 3041 .tip .tip))) (.node 588597673471 29 (.node 583916335921 53 (.node 583913456767 827 (.node 583913426911 547 .tip .tip) .tip) (.node 586062742273 10861 .tip .tip)) (.node 598086288871 322859 (.node 590677033087 19421 (.node 590593736671 37 .tip .tip) .tip) (.node 598191084031 47 .tip .tip)))))) (.node 664196022271 85447 (.node 607311558367 6569 (.node 605043296887 197 (.node 602901425383 43 (.node 602831862271 131 (.node 602487021127 439 (.node 598195829767 71 .tip .tip) .tip) (.node 602901290623 139 (.node 602900689927 29 .tip .tip) .tip)) (.node 605029407181 31 (.node 603441178111 1823 (.node 603438301183 344263 .tip .tip) .tip) (.node 605043296863 46549 .tip .tip))) (.node 606706452607 347 (.node 605115991807 29 (.node 605103849463 373 (.node 605102695321 89 .tip .tip) .tip) (.node 605120626687 419 (.node 605120625631 157907 .tip .tip) .tip)) (.node 607205141887 71 (.node 606776463871 148153 (.node 606775893127 467 .tip .tip) .tip) (.node 607230230527 647 .tip .tip)))) (.node 626883290881 547 (.node 609885355747 919 (.node 607733072137 41 (.node 607316008447 47 (.node 607311983617 89 .tip .tip) .tip) (.node 609807417343 131 (.node 607737872383 149 .tip .tip) .tip)) (.node 622157888383 1097 (.node 622156109527 113 (.node 622152994513 43 .tip .tip) .tip) (.node 622166261887 71 .tip .tip))) (.node 627063431167 18041 (.node 626993164561 15551 (.node 626987483281 41 (.node 626980897303 53 .tip .tip) .tip) (.node 627059834887 66499 .tip .tip)) (.node 663524094061 12781 (.node 661286217727 1523 (.node 627064028671 421 .tip .tip) .tip) (.node 663600483967 1061 .tip .tip))))) (.node 690205815367 79 (.node 687605748607 61 (.node 669427695583 31 (.node 668844228607 571 (.node 668440454581 220861 (.node 666492698623 37 .tip .tip) .tip) (.node 668848880527 37 (.node 668848306591 1439 .tip .tip) .tip)) (.node 673736166517 1543 (.node 673643625397 9349 (.node 669444472831 25321 .tip .tip) .tip) (.node 682307919871 379 .tip .tip))) (.node 688292102143 773 (.node 687684238327 83 (.node 687680311327 127 (.node 687610716703 47 .tip .tip) .tip) (.node 687785228287 43 (.node 687684313087 103 .tip .tip) .tip)) (.node 690191961727 220369 (.node 690191312521 47 (.node 690098171743 37 .tip .tip) .tip) (.node 690196578271 509 .tip .tip)))) (.node 757591112191 131 (.node 695611456807 1601 (.node 695523104767 311 (.node 695518454611 31 (.node 693126823933 331 .tip .tip) .tip) (.node 695531352223 31 (.node 695528035231 14431 .tip .tip) .tip)) (.node 756903777781 89 (.node 695650466047 73 (.node 695645010967 41 .tip .tip) .tip) (.node 757591111687 37 .tip .tip))) (.node 795456702463 149 (.node 789344163031 6491 (.node 763574050531 809 (.node 762903024511 885103 .tip .tip) .tip) (.node 794873393143 61 .tip .tip)) (.node 815058539551 43 (.node 795607802113 29 (.node 795559983103 107 .tip .tip) .tip) (.node 815128379137 67 .tip .tip))))))) (.node 1210232864767 394039 (.node 1064872018711 31 (.node 911291638783 149 (.node 821546712823 41 (.node 821479596031 67 (.node 821446049791 233 (.node 821376180607 1511 (.node 821345775583 439 .tip .tip) .tip) (.node 821476458493 97 (.node 821476327423 1987 .tip .tip) .tip)) (.node 821544362623 127 (.node 821544097537 53 (.node 821540249311 7879 .tip .tip) .tip) (.node 821546647423 89 .tip .tip))) (.node 881930395903 63113 (.node 824458609927 1777 (.node 824348008543 223 (.node 821546713087 29 .tip .tip) .tip) (.node 824499494911 292661 (.node 824465948671 29 .tip .tip) .tip)) (.node 900899986663 197 (.node 900863197183 7477 (.node 882584409571 47 .tip .tip) .tip) (.node 904147104313 31 .tip .tip)))) (.node 1056555724831 149 (.node 937076644717 1537999 (.node 936976433023 37 (.node 911457855487 191 (.node 911402217343 29 .tip .tip) .tip) (.node 937069255687 1033 (.node 936998386381 37 .tip .tip) .tip)) (.node 1056414236671 859 (.node 937531211263 571 (.node 937076644831 337 .tip .tip) .tip) (.node 1056429711871 124447 .tip .tip))) (.node 1064744060167 37 (.node 1063882784863 3739 (.node 1056564051967 487 (.node 1056555959287 467 .tip .tip) .tip) (.node 1063935558943 29 .tip .tip)) (.node 1064749236223 2801 (.node 1064746189951 653 (.node 1064746156801 308801 .tip .tip) .tip) (.node 1064752873543 229 .tip .tip))))) (.node 1172116511743 293 (.node 1099369006081 1171 (.node 1090919547391 353 (.node 1090786443517 271 (.node 1064880407287 1188667 (.node 1064875065343 163 .tip .tip) .tip) (.node 1090913337343 163 (.node 1090787483647 61 .tip .tip) .tip)) (.node 1099301914111 19427 (.node 1099301913847 211 (.node 1099301619253 577007 .tip .tip) .tip) (.node 1099368760351 43 .tip .tip))) (.node 1167826853887 359 (.node 1099375247623 61 (.node 1099371118591 1423 (.node 1099369021951 29 .tip .tip) .tip) (.node 1167826786591 59 (.node 1167662337151 641 .tip .tip) .tip)) (.node 1171239304063 2851 (.node 1167835478527 20521 (.node 1167827929087 617 .tip .tip) .tip) (.node 1172083942201 46769 .tip .tip)))) (.node 1204972488703 37 (.node 1181355081727 641 (.node 1181345775487 24404441 (.node 1181345742847 269351 (.node 1181186556301 41161 .tip .tip) .tip) (.node 1181355079171 1327 (.node 1181345775613 97 .tip .tip) .tip)) (.node 1196391661567 258803 (.node 1196383338463 751 (.node 1196237295607 379 .tip .tip) .tip) (.node 1204956242143 131 .tip .tip))) (.node 1205809768447 2273 (.node 1205800229911 37 (.node 1205657974783 20551 (.node 1205655336967 163 .tip .tip) .tip) (.node 1205802848521 167381 .tip .tip)) (.node 1210204236511 859 (.node 1210059902983 320053 (.node 1205979836287 71 .tip .tip) .tip) (.node 1210232019967 7079 .tip .tip)))))) (.node 1391222872153 191 (.node 1327210201087 29 (.node 1219770712063 12889 (.node 1214493057031 812477 (.node 1213552927231 37 (.node 1210241122303 73 (.node 1210240212703 163 .tip .tip) .tip) (.node 1214410251013 47 (.node 1214312211487 541 .tip .tip) .tip)) (.node 1219620765823 293 (.node 1219538060683 107 (.node 1215466471423 79 .tip .tip) .tip) (.node 1219767336961 7549 .tip .tip))) (.node 1254126861751 491 (.node 1253900774527 443 (.node 1244162105047 53 (.node 1244156765023 59 .tip .tip) .tip) (.node 1253996232703 983 (.node 1253992644991 941 .tip .tip) .tip)) (.node 1295557958887 41 (.node 1254130449841 67 (.node 1254130417663 59 .tip .tip) .tip) (.node 1327199813791 73 .tip .tip)))) (.node 1338828399487 41 (.node 1337687293951 577 (.node 1327246966783 1171 (.node 1327246855807 43 (.node 1327237766143 1277 .tip .tip) .tip) (.node 1332987035647 89 (.node 1332974827537 839 .tip .tip) .tip)) (.node 1337696613247 631 (.node 1337696613151 29 (.node 1337687521567 3467 .tip .tip) .tip) (.node 1338675181567 225671 .tip .tip))) (.node 1375222629343 84809 (.node 1364623558783 397 (.node 1364605011361 239 (.node 1338836060383 157 .tip .tip) .tip) (.node 1375211497207 71 .tip .tip)) (.node 1380178661023 919 (.node 1375379354527 53 (.node 1375370190847 103 .tip .tip) .tip) (.node 1391056070527 3319 .tip .tip))))) (.node 1642952916991 199 (.node 1591333074943 36697 (.node 1391299772383 118043 (.node 1391291662303 41 (.node 1391290466311 20959 (.node 1391286159391 3911 .tip .tip) .tip) (.node 1391299770271 67 (.node 1391299763071 29 .tip .tip) .tip)) (.node 1591141440001 67651 (.node 1591117935391 37 (.node 1527159988663 79 .tip .tip) .tip) (.node 1591150497823 48883 .tip .tip))) (.node 1642879565311 80701 (.node 1642652083327 941 (.node 1630256758021 83 (.node 1630106910967 103 .tip .tip) .tip) (.node 1642691551231 41 .tip .tip)) (.node 1642942398463 704303 (.node 1642892091391 379 (.node 1642889189377 619 .tip .tip) .tip) (.node 1642942431223 607 .tip .tip)))) (.node 1801930782481 1861 (.node 1648986400771 1297 (.node 1643086628101 269 (.node 1642959208447 37 (.node 1642954507903 31 .tip .tip) .tip) (.node 1648629919753 53 (.node 1643093425663 277 .tip .tip) .tip)) (.node 1801506457063 277 (.node 1765168770181 613 (.node 1648995762703 1217 .tip .tip) .tip) (.node 1801726392121 2129 .tip .tip))) (.node 1822654395427 2383 (.node 1808344345711 1847 (.node 1803386027647 5171 (.node 1801934649343 1327217 .tip .tip) .tip) (.node 1822639259647 29 .tip .tip)) (.node 1865919082207 53 (.node 1822657839103 149 (.node 1822656305023 127 .tip .tip) .tip) (.node 1873968675967 661 .tip .tip))))))))) (.node 11043377569537 43759 (.node 4725382966783 71 (.node 2508256114687 41 (.node 2411617236991 37 (.node 2181837143047 2207017 (.node 2129460729457 139 (.node 2113127972863 139 (.node 2112570559711 673 (.node 2111262687103 61 (.node 1997475208447 193 .tip .tip) .tip) (.node 2113111457791 107 (.node 2113111327231 47 .tip .tip) .tip)) (.node 2129108547583 37 (.node 2129075001343 31 (.node 2127887859583 199 .tip .tip) .tip) (.node 2129448163783 29 .tip .tip))) (.node 2181443846143 2393 (.node 2129746068511 31 (.node 2129490282757 38039 (.node 2129490151423 79 .tip .tip) .tip) (.node 2129766907903 523 (.node 2129760814591 31 .tip .tip) .tip)) (.node 2181826155007 179 (.node 2181574967287 4969 (.node 2181574967041 59 .tip .tip) .tip) (.node 2181826703647 180751 .tip .tip)))) (.node 2342118268927 1049 (.node 2198738044927 3833 (.node 2198603827711 4591 (.node 2198603795461 107 (.node 2198603304031 443867 .tip .tip) .tip) (.node 2198725462111 6337 (.node 2198616277783 41 .tip .tip) .tip)) (.node 2335322643487 5927 (.node 2199023255551 13367 (.node 2199006478303 26627 .tip .tip) .tip) (.node 2335653827071 31 .tip .tip))) (.node 2362709000191 31 (.node 2362691404687 29 (.node 2362408010497 809 (.node 2354385540097 1237 .tip .tip) .tip) (.node 2362701306541 7288891 .tip .tip)) (.node 2392766676991 373 (.node 2392764596191 331 (.node 2392328548327 328721 .tip .tip) .tip) (.node 2411327449087 673 .tip .tip))))) (.node 2439092633983 142183 (.node 2420480409727 31 (.node 2420410781287 61 (.node 2413771619227 8501 (.node 2413767016447 265543 (.node 2411624136703 20563 .tip .tip) .tip) (.node 2420173187581 113 (.node 2420173186447 919 .tip .tip) .tip)) (.node 2420463974911 19259 (.node 2420463967231 73 (.node 2420463777793 31 .tip .tip) .tip) (.node 2420465729503 78233 .tip .tip))) (.node 2429229994111 73 (.node 2427105855487 34057 (.node 2420482506751 467 (.node 2420482502527 28319 .tip .tip) .tip) (.node 2429005390081 7699 (.node 2428624422943 41 .tip .tip) .tip)) (.node 2430506369023 131 (.node 2429265379327 7583 (.node 2429246240767 22571 .tip .tip) .tip) (.node 2430944534527 368399 .tip .tip)))) (.node 2488648466431 37 (.node 2439541422991 167 (.node 2439522228223 269 (.node 2439241293823 3187 (.node 2439229668223 6607 .tip .tip) .tip) (.node 2439536625661 29 (.node 2439522811903 73 .tip .tip) .tip)) (.node 2488361320447 50957 (.node 2488209387007 113513 (.node 2488192781287 199 .tip .tip) .tip) (.node 2488631558143 937 .tip .tip))) (.node 2507949933127 53 (.node 2507801608183 67 (.node 2507686313983 2837 (.node 2488665111991 37 .tip .tip) .tip) (.node 2507937941503 56659 .tip .tip)) (.node 2507987681791 107 (.node 2507972732983 241 (.node 2507954651143 29 .tip .tip) .tip) (.node 2508224987263 173 .tip .tip)))))) (.node 3285918414847 330427 (.node 2782601864191 41 (.node 2751099671101 4937 (.node 2675374297087 43 (.node 2654096376247 31 (.node 2508260900863 41 (.node 2508260899687 233 .tip .tip) .tip) (.node 2673761818327 1291673 (.node 2656784089087 167 .tip .tip) .tip)) (.node 2677777891303 569 (.node 2675395526527 1773179 (.node 2675395395583 47 .tip .tip) .tip) (.node 2731659272191 479 .tip .tip))) (.node 2782462246183 743 (.node 2760844374271 56821 (.node 2760767846911 191 (.node 2760376889953 83 .tip .tip) .tip) (.node 2760860481823 33317 (.node 2760854503423 38791 .tip .tip) .tip)) (.node 2782599540607 659 (.node 2782583324671 2179 (.node 2782467719167 373 .tip .tip) .tip) (.node 2782599544831 257 .tip .tip)))) (.node 3285758868481 906461 (.node 3182299486903 641 (.node 3030364448767 31231 (.node 3030364446751 446731 (.node 3027615111127 79 .tip .tip) .tip) (.node 3179493318943 83 (.node 3051451946623 613 .tip .tip) .tip)) (.node 3285316714501 83459 (.node 3260513516551 71333 (.node 3260114006047 31 .tip .tip) .tip) (.node 3285758347231 5641 .tip .tip))) (.node 3285784199167 59 (.node 3285783936991 29 (.node 3285777736183 67 (.node 3285774798463 41 .tip .tip) .tip) (.node 3285783937021 215899 .tip .tip)) (.node 3285912149503 31 (.node 3285785706487 257 (.node 3285785698303 7211 .tip .tip) .tip) (.node 3285918384127 349 .tip .tip))))) (.node 4363678189567 42643 (.node 3761778980863 61 (.node 3603574913023 31 (.node 3297859600351 83 (.node 3286176390151 239 (.node 3285918416383 137 .tip .tip) .tip) (.node 3603569479441 63079 (.node 3297986479621 79 .tip .tip) .tip)) (.node 3747847601143 17419 (.node 3645315743743 1597 (.node 3645166841383 59 .tip .tip) .tip) (.node 3748000596343 20261 .tip .tip))) (.node 4259500244863 383 (.node 4255775719423 2011 (.node 4226190672061 419 (.node 4222527471361 251 .tip .tip) .tip) (.node 4258984627207 71699 (.node 4258466761477 547 .tip .tip) .tip)) (.node 4259525691391 31 (.node 4259521629151 31 (.node 4259501318143 1151 .tip .tip) .tip) (.node 4363129124863 107 .tip .tip)))) (.node 4670644779271 37 (.node 4397509640191 503 (.node 4397449875781 101 (.node 4397241073663 401 (.node 4397207656447 419 .tip .tip) .tip) (.node 4397484474367 41 (.node 4397476024327 151 .tip .tip) .tip)) (.node 4398012891133 4421 (.node 4398012882943 2297 (.node 4398011908063 31 .tip .tip) .tip) (.node 4398012956671 311 .tip .tip))) (.node 4671309128977 9749 (.node 4671305354257 37 (.node 4671274630657 41 (.node 4671270855967 829 .tip .tip) .tip) (.node 4671307146367 1876697 .tip .tip)) (.node 4708175268871 434459 (.node 4688370393127 31 (.node 4688335768807 3433 .tip .tip) .tip) (.node 4725347050651 31 .tip .tip))))))) (.node 6595945603087 71 (.node 5016473895007 719 (.node 4857248845951 1601 (.node 4823210524543 311 (.node 4822621347871 151 (.node 4725419276287 84659 (.node 4725413938177 29 (.node 4725383101951 8081 .tip .tip) .tip) (.node 4785529192447 8999 (.node 4785496843261 6577 .tip .tip) .tip)) (.node 4823201325127 37 (.node 4823176770823 127 (.node 4822659497983 83 .tip .tip) .tip) (.node 4823210000383 4871 .tip .tip))) (.node 4827543240703 31 (.node 4823918280703 53 (.node 4823248271161 17419 (.node 4823239073791 47 .tip .tip) .tip) (.node 4827529428991 39839 (.node 4827529424863 139 .tip .tip) .tip)) (.node 4840821274087 47 (.node 4840792709023 37 (.node 4840346372881 73 .tip .tip) .tip) (.node 4840960850941 1796941 .tip .tip)))) (.node 4879068889087 63241 (.node 4858530631711 239 (.node 4858459689217 719 (.node 4857972228127 67 (.node 4857841717297 401 .tip .tip) .tip) (.node 4858530627583 72091 (.node 4858495569937 337 .tip .tip) .tip)) (.node 4878459336703 1051 (.node 4878189461503 29 (.node 4878189316093 37 .tip .tip) .tip) (.node 4879068886807 139 .tip .tip))) (.node 4977253622911 31 (.node 4976418816001 439 (.node 4976351603857 1361 (.node 4879069347847 37 .tip .tip) .tip) (.node 4976722640767 47 .tip .tip)) (.node 5015603118103 11321 (.node 5015603098111 67 (.node 4977330225151 31 .tip .tip) .tip) (.node 5016448778503 1482541 .tip .tip))))) (.node 5506379677663 43 (.node 5350786417567 59 (.node 5312919549247 79 (.node 5182116061183 41 (.node 5016521799391 241 (.node 5016512233471 43 .tip .tip) .tip) (.node 5308799255167 971 (.node 5290256424967 216743 .tip .tip) .tip)) (.node 5350748594143 47 (.node 5350713005851 37 (.node 5350107260857 811253 .tip .tip) .tip) (.node 5350749229087 107 .tip .tip))) (.node 5500885733887 101 (.node 5458463349991 1811 (.node 5458420045447 61 (.node 5355555782623 5939537 .tip .tip) .tip) (.node 5500845988831 31 (.node 5458463358847 29 .tip .tip) .tip)) (.node 5502199342207 947 (.node 5501479288831 206279 (.node 5501474504557 4423 .tip .tip) .tip) (.node 5506336815103 47 .tip .tip)))) (.node 6571555864063 41 (.node 6364471741567 41 (.node 5564184813631 241 (.node 5521687445503 21569 (.node 5521459246087 379 .tip .tip) .tip) (.node 5565199081087 159191 (.node 5565161865247 3083 .tip .tip) .tip)) (.node 6521027032087 41 (.node 6519432093697 31 (.node 6364479357127 3669047 .tip .tip) .tip) (.node 6571518260191 313 .tip .tip))) (.node 6571836768121 2467 (.node 6571759962181 29 (.node 6571568365567 107 (.node 6571556757511 184627 .tip .tip) .tip) (.node 6571785127807 1013729 .tip .tip)) (.node 6572373701623 37507 (.node 6571836833791 445447 (.node 6571836768127 5281 .tip .tip) .tip) (.node 6594788065303 331 .tip .tip)))))) (.node 9646393450711 31 (.node 8519067613183 42293 (.node 7496613158911 151 (.node 7290631482943 185551 (.node 7233529708543 751 (.node 7233177411583 76253 (.node 6595996024831 1457891 .tip .tip) .tip) (.node 7290333682783 13553 (.node 7259921070823 227 .tip .tip) .tip)) (.node 7464679522303 251 (.node 7438045868353 233 (.node 7437034811383 404273 .tip .tip) .tip) (.node 7496001388543 17077 .tip .tip))) (.node 8519000343361 49547 (.node 8450282238847 1275553 (.node 8445054877663 67 (.node 7932478743367 24019 .tip .tip) .tip) (.node 8517985501183 103 (.node 8517835302271 29 .tip .tip) .tip)) (.node 8519043258367 41 (.node 8519000520703 193 (.node 8519000489983 797 .tip .tip) .tip) (.node 8519050875007 443 .tip .tip)))) (.node 9341428567111 9337 (.node 8794952173663 37 (.node 8727348576223 137 (.node 8727306814591 39503 (.node 8725775255551 103 .tip .tip) .tip) (.node 8794415050753 139 (.node 8727373541407 24023 .tip .tip) .tip)) (.node 8796075720703 47 (.node 8796023816191 20333 (.node 8794952179711 13553 .tip .tip) .tip) (.node 8796093022207 431 .tip .tip))) (.node 9449632041991 59 (.node 9342661374751 10889 (.node 9342614828857 43 (.node 9342614256103 324097 .tip .tip) .tip) (.node 9342683253247 31 .tip .tip)) (.node 9645234308167 72817 (.node 9450838556671 160319 (.node 9450765618751 127 .tip .tip) .tip) (.node 9645242459263 73 .tip .tip))))) (.node 9758091084031 739 (.node 9655058853487 7699 (.node 9647809024261 43 (.node 9646468947967 79 (.node 9646420362463 23609 (.node 9646411038841 17959 .tip .tip) .tip) (.node 9646477572607 143261 (.node 9646477572343 29 .tip .tip) .tip)) (.node 9653880261931 1245929 (.node 9647838689791 1704757 (.node 9647836626943 31 .tip .tip) .tip) (.node 9653907881983 149 .tip .tip))) (.node 9681661558783 307 (.node 9681633892093 83 (.node 9680692750207 31 (.node 9655086476911 31 .tip .tip) .tip) (.node 9681642548167 1933 .tip .tip)) (.node 9717061496287 7351 (.node 9716021560327 9511 (.node 9681921638911 29 .tip .tip) .tip) (.node 9756918677503 103 .tip .tip)))) (.node 10625839098487 31 (.node 10031969828863 37 (.node 9954506652487 43 (.node 9758157307903 313 (.node 9758137769983 1019 .tip .tip) .tip) (.node 10031799732511 5994943 (.node 10031694356863 167 .tip .tip) .tip)) (.node 10364462731003 89 (.node 10033043598751 1663 (.node 10032897258001 61 .tip .tip) .tip) (.node 10617681608671 532283 .tip .tip))) (.node 11001771467767 29 (.node 10916841277567 79 (.node 10701497188351 31 (.node 10627136356351 37 .tip .tip) .tip) (.node 10916926697737 893863 .tip .tip)) (.node 11043293045887 43 (.node 11003014134841 439 (.node 11002884981247 61 .tip .tip) .tip) (.node 11043374890861 8693 .tip .tip)))))))) (.node 42626046569023 73 (.node 19516331393023 29 (.node 17589988235263 151 (.node 14413811154943 433 (.node 13141266597343 43 (.node 12121457795071 463 (.node 11130333298687 83 (.node 11129783308927 20063 (.node 11128512249853 67 .tip .tip) .tip) (.node 11130407456767 257 (.node 11130398162431 107 .tip .tip) .tip)) (.node 13040988586753 5861 (.node 12775985377537 59 (.node 12729103708423 1933 .tip .tip) .tip) (.node 13042054037503 607 .tip .tip))) (.node 13143142825951 199 (.node 13143035473927 37 (.node 13141531361407 31 (.node 13141266989023 59 .tip .tip) .tip) (.node 13143135748087 271 (.node 13143135747967 103 .tip .tip) .tip)) (.node 13189576130623 757 (.node 13144747409407 59 (.node 13143673536247 59 .tip .tip) .tip) (.node 14122038628351 233 .tip .tip)))) (.node 17033867045911 113 (.node 14991622881463 1907 (.node 14580667365631 37 (.node 14519842141663 211 (.node 14466353669023 307 .tip .tip) .tip) (.node 14991396090001 13339 (.node 14991288938503 8087 .tip .tip) .tip)) (.node 16905023780863 73 (.node 16904891660287 136711 (.node 14991749407741 29 .tip .tip) .tip) (.node 17033623542007 271 .tip .tip))) (.node 17452583096287 210101 (.node 17037995835463 3413 (.node 17037952299391 5801 (.node 17035014979711 61 .tip .tip) .tip) (.node 17038001045503 251 .tip .tip)) (.node 17588830625791 181 (.node 17588830621567 4882061 (.node 17454697152511 62591 .tip .tip) .tip) (.node 17589904351231 929 .tip .tip))))) (.node 19292784804277 11450519 (.node 18898984773937 31 (.node 18539122331383 227 (.node 17590038560767 587 (.node 17590021781503 6947 (.node 17590003961983 43 .tip .tip) .tip) (.node 17592152489983 67 (.node 17592001495423 97 .tip .tip) .tip)) (.node 18685083423871 10429 (.node 18682855103377 37 (.node 18682597394431 631 .tip .tip) .tip) (.node 18685376824327 233 .tip .tip))) (.node 18901677105151 31 (.node 18901532409853 1181 (.node 18901532405311 89 (.node 18899116938451 467 .tip .tip) .tip) (.node 18901655752711 113 (.node 18901532904973 177883 .tip .tip) .tip)) (.node 19142133383167 491 (.node 19138628099137 97 (.node 18901681307647 157 .tip .tip) .tip) (.node 19142133415903 13873 .tip .tip)))) (.node 19363323183103 353 (.node 19307760507481 107 (.node 19292955144703 211 (.node 19292822077687 47 (.node 19292805300511 31 .tip .tip) .tip) (.node 19295526039583 29867 (.node 19292993060863 97 .tip .tip) .tip)) (.node 19363267784191 6299 (.node 19360959496183 357239 (.node 19310021033983 11437 .tip .tip) .tip) (.node 19363285096327 197 .tip .tip))) (.node 19433839952893 379 (.node 19431330314503 1543 (.node 19430564016223 23039 (.node 19428995383807 43 .tip .tip) .tip) (.node 19431366869191 8039959 .tip .tip)) (.node 19516182494947 173 (.node 19513930348543 2311 (.node 19513904334871 59 .tip .tip) .tip) (.node 19516275547231 59 .tip .tip)))))) (.node 29978515318783 211 (.node 22257024499711 359 (.node 20065952989183 61 (.node 19909320380413 353 (.node 19909052465023 131 (.node 19909014491647 199 (.node 19906593680767 1818703 .tip .tip) .tip) (.node 19909320380407 37 (.node 19909187600383 390479 .tip .tip) .tip)) (.node 20063939723263 479 (.node 20063781247297 61 (.node 20062412864503 491 .tip .tip) .tip) (.node 20065929330541 41 .tip .tip))) (.node 21833680181791 46049 (.node 21235197020671 83 (.node 21161025699871 9739 (.node 20066087197567 199 .tip .tip) .tip) (.node 21403145670271 123217 (.node 21400429043431 1601 .tip .tip) .tip)) (.node 22081231026961 43 (.node 22005898018231 97 (.node 22003542935551 179 .tip .tip) .tip) (.node 22256739254527 157 .tip .tip)))) (.node 26286073044991 31 (.node 25458263040031 877 (.node 22260796209151 6668377 (.node 22260647460991 43 (.node 22257821854291 563 .tip .tip) .tip) (.node 25457917428511 2791367 (.node 24412793357713 5009 .tip .tip) .tip)) (.node 26282533978111 442919 (.node 26080909999873 467 (.node 25549418889607 829723 .tip .tip) .tip) (.node 26282914408447 56629 .tip .tip))) (.node 26289461264383 1231 (.node 26287140511231 140473 (.node 26287078375423 79 (.node 26286273462271 41 .tip .tip) .tip) (.node 26287347335167 18899 .tip .tip)) (.node 29161309503223 1831 (.node 28934036052997 503 (.node 28824103313023 37907 .tip .tip) .tip) (.node 29749755379711 59 .tip .tip))))) (.node 38585606406727 381371 (.node 35177929637887 559201 (.node 34076173033471 79 (.node 33809783324671 60449 (.node 33809783320561 31 (.node 32007918067711 787 .tip .tip) .tip) (.node 34075999977463 67 (.node 34075742111743 107 .tip .tip) .tip)) (.node 35177652864511 401 (.node 34909494165631 89 (.node 34909427597311 181 .tip .tip) .tip) (.node 35177661243007 29 .tip .tip))) (.node 37370645499007 619 (.node 35184027107857 61 (.node 35180077105153 13691 (.node 35180043567103 149 .tip .tip) .tip) (.node 37365714268447 47 (.node 35184095264767 31013 .tip .tip) .tip)) (.node 38284229377663 37 (.node 37797969801727 47 (.node 37375945213951 53377 .tip .tip) .tip) (.node 38580937232671 1783 .tip .tip)))) (.node 39032662767871 937 (.node 38727720108031 401 (.node 38585644155391 31 (.node 38585608301137 71 (.node 38585607356983 107 .tip .tip) .tip) (.node 38620235413951 37 (.node 38585875791871 29 .tip .tip) .tip)) (.node 39032364335863 139 (.node 39025482143743 179 (.node 38867966951551 61 .tip .tip) .tip) (.node 39032552456257 1351913 .tip .tip))) (.node 40127802908671 193 (.node 40124825730943 787 (.node 40124825698303 223759 (.node 39818375462911 9067 .tip .tip) .tip) (.node 40127563727863 2459161 .tip .tip)) (.node 40132174413823 59 (.node 40132097835007 19694251 (.node 40131829432831 29 .tip .tip) .tip) (.node 42508545425407 13747499 .tip .tip))))))) (.node 210262914366727 37 (.node 85006712787901 367 (.node 70355859243013 53 (.node 52572141895711 11833 (.node 44519133235711 137 (.node 44017594737631 53 (.node 44011539924991 2617 (.node 43667706871423 36313 .tip .tip) .tip) (.node 44173672054783 73 (.node 44167853637631 1277 .tip .tip) .tip)) (.node 52565824623127 59 (.node 51103941510151 6197 (.node 44519482425343 37 .tip .tip) .tip) (.node 52566125445607 315269 .tip .tip))) (.node 68151809197567 29 (.node 52574694662143 61 (.node 52572571303807 31 (.node 52572542992351 317 .tip .tip) .tip) (.node 68134494168031 29 (.node 60188463693823 229 .tip .tip) .tip)) (.node 70355725082623 524047 (.node 69810066030337 79 (.node 68151999954943 193 .tip .tip) .tip) (.node 70355857178623 269 .tip .tip)))) (.node 77453071136767 47 (.node 70368207306751 37 (.node 70368056312863 59 (.node 70359952932991 24767 (.node 70359550289023 131 .tip .tip) .tip) (.node 70368190529023 29 (.node 70368188432383 73523 .tip .tip) .tip)) (.node 77171288310751 31 (.node 77157304991743 137 (.node 75606129621247 31 .tip .tip) .tip) (.node 77452683344383 29633 .tip .tip))) (.node 78064729979791 229 (.node 77667387342847 29 (.node 77455440197887 29 (.node 77453140385407 283 .tip .tip) .tip) (.node 78055349387263 774217 .tip .tip)) (.node 80254397843713 2267 (.node 80254397794567 201247 (.node 78065109565567 4973 .tip .tip) .tip) (.node 84940788082687 3907 .tip .tip))))) (.node 140710644972031 2473 (.node 115736144211991 21817 (.node 105144292179967 359 (.node 88014171742207 103 (.node 87335413599871 233 (.node 85006712787967 444887 .tip .tip) .tip) (.node 105132259278847 47 (.node 89028013084663 3499 .tip .tip) .tip)) (.node 105148012669957 41 (.node 105145094242303 29 (.node 105145085984767 89 .tip .tip) .tip) (.node 115310489095807 144451 .tip .tip))) (.node 136303618394623 499 (.node 135239133282247 29 (.node 118999021518847 12111713 (.node 116158737133183 257 .tip .tip) .tip) (.node 136286589753343 919 (.node 136285364836351 359 .tip .tip) .tip)) (.node 136304616636631 89 (.node 136304008331263 233 (.node 136303739996167 137 .tip .tip) .tip) (.node 139637577219583 223 .tip .tip)))) (.node 154364944388191 2891087 (.node 140737488355327 2351 (.node 140719503179263 3623821 (.node 140719234875391 59 (.node 140718429575167 29 .tip .tip) .tip) (.node 140736108431431 137 (.node 140719905816583 47 .tip .tip) .tip)) (.node 153136629198061 44687 (.node 150662014828543 89 (.node 150661583781061 47 .tip .tip) .tip) (.node 154342429428223 551539 .tip .tip))) (.node 156130218082561 37 (.node 154910880432127 103 (.node 154887666533503 89 (.node 154481383630591 1109 .tip .tip) .tip) (.node 155315812921207 47 .tip .tip)) (.node 160527623913343 113 (.node 160507109709823 149 (.node 159273501851647 298247 .tip .tip) .tip) (.node 176046159699967 463 .tip .tip)))))) (.node 612546516792247 47 (.node 321022404134911 236231 (.node 281440348534783 62903 (.node 272608016728063 409897 (.node 210290188746751 151 (.node 210290171969407 31 (.node 210290171967487 89 .tip .tip) .tip) (.node 239865966812167 30319 (.node 231490041341497 470609 .tip .tip) .tip)) (.node 281439006359551 5779 (.node 279273822744607 101 (.node 272609384265727 37 .tip .tip) .tip) (.node 281440063391743 122869 .tip .tip))) (.node 309812561541631 83 (.node 306274134654463 151 (.node 306274134646783 137 (.node 300061827006463 29 .tip .tip) .tip) (.node 308960336543743 31 (.node 308512209252223 3911 .tip .tip) .tip)) (.node 310941439246303 71 (.node 309821760791551 306707 (.node 309821760719983 263 .tip .tip) .tip) (.node 312221397678991 29 .tip .tip)))) (.node 545214959984671 7159 (.node 420592050679831 31 (.node 356170665549823 349 (.node 353388082233343 139 (.node 321023035572223 239 .tip .tip) .tip) (.node 420577034891527 2186101 (.node 417294559997983 163 .tip .tip) .tip)) (.node 466580952051583 743 (.node 420631916969983 131 (.node 420597557362687 1301 .tip .tip) .tip) (.node 540483247898623 89 .tip .tip))) (.node 562945524236287 3229 (.node 562881233682463 47 (.node 562846874206207 5416303 (.node 545216033202241 89 .tip .tip) .tip) (.node 562944416948743 389 .tip .tip)) (.node 562949953421311 127 (.node 562948342546423 316321 (.node 562945658445823 53 .tip .tip) .tip) (.node 604849037115391 44549 .tip .tip))))) (.node 1249044127023103 1345537 (.node 1125691601321983 151 (.node 642105596739583 31 (.node 619550703878143 241 (.node 617845243317823 53 (.node 617369732818207 3623 .tip .tip) .tip) (.node 621882878492671 4583 (.node 619639226753023 291647 .tip .tip) .tip)) (.node 1090437537062911 47 (.node 841160687869951 127 (.node 712341331116031 73 .tip .tip) .tip) (.node 1117095290978431 131 .tip .tip))) (.node 1125896685617023 2339 (.node 1125756025438207 2617067 (.node 1125753610600447 229 (.node 1125693747888223 23933983 .tip .tip) .tip) (.node 1125891316908031 367 .tip .tip)) (.node 1248885590715967 283 (.node 1234739465636407 99497 (.node 1234739435423743 823 .tip .tip) .tip) (.node 1249041635022847 33487 .tip .tip)))) (.node 3703840661463967 79 (.node 2251795384500223 43 (.node 2251369783328767 641 (.node 2180859839938783 1235659 (.node 1682308139566111 2011439 .tip .tip) .tip) (.node 2251782096945151 31 (.node 2251387496824831 8338021 .tip .tip) .tip)) (.node 2478257344053247 83 (.node 2469478870851583 1097 (.node 2251795517669377 269 .tip .tip) .tip) (.node 2794733239769983 389 .tip .tip))) (.node 9007199254740991 6361 (.node 4957000984666111 229 (.node 4938957862545631 271 (.node 4503041014267903 5209 .tip .tip) .tip) (.node 6730110671519743 163 .tip .tip)) (.node 13458578249613823 1093 (.node 9912811262050303 79 (.node 9912791764013701 1915721 .tip .tip) .tip) (.node 19828003938664447 3929 .tip .tip)))))))))))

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


private def checkGrahamMers127 (ct : DivTree) (skipStd : ℕ → ℕ → ℕ → List ℕ → ℕ → Bool) (tgtNum tgtDen loNum loDen limVal kFuel : ℕ) :
    ℕ → ℕ → ℕ → ℕ → List ℕ → ℕ → Bool
  | 0, _, _, _, _, _ => false
  | Nat.succ fuel, n, d, v3, tops, H =>
    match Nat.ble (Nat.mul tgtNum d) (Nat.mul tgtDen n) with
    | true => true
    | false =>
      match Nat.ble (Nat.mul loNum d) (Nat.mul loDen n) with
      | true => false
      | false =>
        forceNat (Nat.sub (Nat.mul tgtNum d) (Nat.mul tgtDen n)) fun gapTgt =>
        forceNat (Nat.add (Nat.div (Nat.mul n tgtDen) gapTgt) 1) fun hTgt =>
        forceNat (match Nat.blt H hTgt with | true => hTgt | false => H) fun Heff =>
        match Nat.ble 30000 Heff with
        | true =>
          checkGrahamMersCut ct skipStd tgtNum tgtDen loNum loDen limVal kFuel fuel n d v3 (127 :: tops) Heff
        | false =>
          forceNat (Nat.add tops.length v3) fun m =>
          forceNat (nextMers Heff) fun M =>
          forceNat (Nat.mul (Nat.mul n (Nat.sub M 1)) 30001) fun nM =>
          forceNat (Nat.mul (Nat.mul d (Nat.sub M 5)) 29999) fun dM =>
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
                forceNat (Nat.add m 3) fun m2 =>
                forceNat (Nat.sub (Nat.mul loNum d) (Nat.mul n loDen)) fun diff =>
                forceNat (Nat.add (Nat.div (Nat.mul (Nat.mul (Nat.mul 2 m2) loNum) d) diff) 2) fun hRaw =>
                forceNat (Nat.add (Nat.mul 2 m2) 2) fun hMin =>
                Nat.add (match Nat.ble hRaw hMin with | true => hMin | false => hRaw) 1) fun hMax1 =>
            match Nat.ble limVal hMax1 with
            | true => false
            | false =>
              match checkSubs ct (checkGrahamMers127 ct skipStd tgtNum tgtDen loNum loDen limVal kFuel fuel) n d v3 Heff hMax1 kFuel tops 1 [] with
              | false => false
              | true =>
                match Nat.ble 30000 hMax1 with
                | false => true
                | true =>
                  checkSubs ct (checkGrahamMersCut ct skipStd tgtNum tgtDen loNum loDen limVal kFuel fuel) n d v3 30000 hMax1 kFuel tops 127 []













private def skip_std_0 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_0 :
    checkGrahamMersCut compTree skip_std_0 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 13 4111394373431090467292381345161936896 4090186068877535698559471160274933379 0 [127, 24481, 991, 71, 281, 9343, 16381] 303346 = true := by
  decide +kernel

private def skip_std_1 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_1 :
    checkGrahamMersCut compTree skip_std_1 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 14 6700958185142037898288563043650502656 6666497052174443523884704822765823159 0 [127, 39901, 12241, 991, 9343, 16381] 52405 = true := by
  decide +kernel

private def skip_std_2 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_2 :
    checkGrahamMersCut compTree skip_std_2 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 12 6057093875537642797741263391769493504 6025927901074550877821349059990850953 0 [36067, 12241, 991, 281, 9343, 16381] 36068 = true := by
  decide +kernel

private def skip_std_3 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_3 :
    checkGrahamMersCut compTree skip_std_3 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 9 10014214277172956404950592139827347456 9962915227048565527636985456695569059 0 [127, 39901, 8191, 991, 9343, 24481] 39902 = true := by
  decide +kernel

private def skip_std_4 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_4 :
    checkGrahamMersCut compTree skip_std_4 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 12 264899569561387753562584249270272 263541638273190029497553038061333 0 [127, 39901, 8191, 6121, 7927, 9343] 39902 = true := by
  decide +kernel

private def skip_std_5 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_5 :
    checkGrahamMersCut compTree skip_std_5 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 12 692339540342570735046495049904543196351080337830875081211904 688766591475251664775134209320913210386372084548066601498907 0 [1312813, 524287, 12241, 7927, 71, 16381, 127, 131071] 1312814 = true := by
  decide +kernel

private def skip_std_6 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 692339540342570735046495049904543196351080337830875081211904 688766591475251664775134209320913210386372084548066601498907 0 [1312813, 524287, 12241, 7927, 71, 16381, 127, 131071] 1312814 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_6 :
    checkGrahamMersCut compTree skip_std_6 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 15 527370625498029983719319758857342469192955238008487936 524649429488626076048252271512327506191949717551598439 0 [656407, 131071, 127, 16381, 71, 7927, 12241, 524287] 656408 = true := by
  decide +kernel

private def skip_std_7 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 527370625498029983719319758857342469192955238008487936 524649429488626076048252271512327506191949717551598439 0 [656407, 131071, 127, 16381, 71, 7927, 12241, 524287] 656408 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_7 :
    checkGrahamMersCut compTree skip_std_7 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 15 11691284439217886544373179535664873472 11631086860510858939288251366252574001 0 [82051, 12241, 7927, 71, 16381, 127] 82052 = true := by
  decide +kernel

private def skip_std_8 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_8 :
    checkGrahamMersCut compTree skip_std_8 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 11 10567922589186274670002802854302056448 10513495498939792018990527099984822317 0 [74167, 12241, 7927, 71, 281, 16381] 74168 = true := by
  decide +kernel

private def skip_std_9 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 11691284439217886544373179535664873472 11631086860510858939288251366252574001 0 [82051, 12241, 7927, 71, 16381, 127] 82052 n d v3 tops H with | true => true | false => match matchState 10567922589186274670002802854302056448 10513495498939792018990527099984822317 0 [74167, 12241, 7927, 71, 281, 16381] 74168 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_9 :
    checkGrahamMersCut compTree skip_std_9 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 17 142486282347997447281884409102336 141754358393083069545627126619451 0 [127, 16381, 281, 73, 71, 7927, 12241] 39957 = true := by
  decide +kernel

private def skip_std_10 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_10 :
    checkGrahamMersCut compTree skip_std_10 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 11 347056991713453433124267591991296 345286652478017676450770281377371 0 [127, 39901, 8191, 73, 7927, 12241] 39902 = true := by
  decide +kernel

private def skip_std_11 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_11 :
    checkGrahamMersCut compTree skip_std_11 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 8 23635089987930256884070264289510817792 23513802972091496697115508767991280371 0 [127, 131071, 12241, 7927, 281, 8191, 20731] 131072 = true := by
  decide +kernel

private def skip_std_12 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_12 :
    checkGrahamMersCut compTree skip_std_12 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 9 17658516634659074372430670481439326208 17567853939071220918879312945831512027 0 [127, 97927, 7927, 281, 8191, 20731] 97928 = true := by
  decide +kernel

private def skip_std_13 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_13 :
    checkGrahamMersCut compTree skip_std_13 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 8 27910200322424684016776394478863777792 27767180095498139532202246401485434121 0 [127, 131071, 7927, 71, 73, 281, 8191, 24481] 131072 = true := by
  decide +kernel

private def skip_std_14 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_14 :
    checkGrahamMersCut compTree skip_std_14 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 14 8496649271128766949748319187130908672 8452962539314350737191307258399419451 0 [127, 39901, 7927, 73, 8191, 24481] 49597 = true := by
  decide +kernel

private def skip_std_15 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_15 :
    checkGrahamMersCut compTree skip_std_15 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 11 17471983008236619361454290159452291072 17382372103788922391350691758575744101 0 [127, 82051, 7927, 71, 8191, 24481] 82052 = true := by
  decide +kernel

private def skip_std_16 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_16 :
    checkGrahamMersCut compTree skip_std_16 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 17 7680245248635967278420188873776693248 7640735818787766924094104881799750917 0 [36067, 7927, 73, 281, 8191, 24481] 36068 = true := by
  decide +kernel

private def skip_std_17 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_17 :
    checkGrahamMersCut compTree skip_std_17 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 10 313709878630666092574960741515264 312108811682029611702712506915557 0 [36067, 8191, 281, 73, 7927, 12241] 36068 = true := by
  decide +kernel

private def skip_std_18 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_18 :
    checkGrahamMersCut compTree skip_std_18 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 14 12358553024101374492672 12294778043821290420017 0 [143743, 127, 1531, 991, 71, 73, 131071] 143744 = true := by
  decide +kernel

private def skip_std_19 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_19 :
    checkGrahamMersCut compTree skip_std_19 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 14 94288276856242176 93802428026194127 0 [143743, 73, 71, 991, 1531, 127] 143744 = true := by
  decide +kernel

private def skip_std_20 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 12358553024101374492672 12294778043821290420017 0 [143743, 127, 1531, 991, 71, 73, 131071] 143744 n d v3 tops H with | true => true | false => match matchState 94288276856242176 93802428026194127 0 [143743, 73, 71, 991, 1531, 127] 143744 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_20 :
    checkGrahamMersCut compTree skip_std_20 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 17 655945826304 652570407089 0 [127, 1531, 991, 71, 73, 1123] 62886 = true := by
  decide +kernel

private def skip_std_21 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_21 :
    checkGrahamMersCut compTree skip_std_21 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 10 1300754210313058256820716460789756830324187897186484224 1294041083835144712052921993497036322031895534831344791 0 [1566847, 149503, 127, 16381, 3967, 71, 1123, 131071, 524287] 1566848 = true := by
  decide +kernel

private def skip_std_22 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_22 :
    checkGrahamMersCut compTree skip_std_22 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 12 870497358598156776271550234710806969533965643192205312 866004492717073968390958768461226825147542036104806469 0 [1048573, 149503, 127, 16381, 3967, 71, 1123, 12241, 131071] 1048574 = true := by
  decide +kernel

private def skip_std_23 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_23 :
    checkGrahamMersCut compTree skip_std_23 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 11 620247941166428688440664511103514113580793331712 617046868494416351731540424638027184740054366409 0 [391711, 131071, 1123, 71, 3967, 16381, 127, 149503] 391712 = true := by
  decide +kernel

private def skip_std_24 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 1300754210313058256820716460789756830324187897186484224 1294041083835144712052921993497036322031895534831344791 0 [1566847, 149503, 127, 16381, 3967, 71, 1123, 131071, 524287] 1566848 n d v3 tops H with | true => true | false => match matchState 870497358598156776271550234710806969533965643192205312 866004492717073968390958768461226825147542036104806469 0 [1048573, 149503, 127, 16381, 3967, 71, 1123, 12241, 131071] 1048574 n d v3 tops H with | true => true | false => match matchState 620247941166428688440664511103514113580793331712 617046868494416351731540424638027184740054366409 0 [391711, 131071, 1123, 71, 3967, 16381, 127, 149503] 391712 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_24 :
    checkGrahamMersCut compTree skip_std_24 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 14 1583428491254872683095397922717491712229376 1575260507094302564215813251703493608144919 0 [149503, 127, 16381, 3967, 71, 1123, 12241, 131071] 149504 = true := by
  decide +kernel

private def skip_std_25 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_25 :
    checkGrahamMersCut compTree skip_std_25 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 17 1376175119463013652477724384010921939507385204736 1369077769644430830479796430821486093772754887433 0 [391711, 131071, 1123, 3967, 16381, 127, 331711] 391712 = true := by
  decide +kernel

private def skip_std_26 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_26 :
    checkGrahamMersCut compTree skip_std_26 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 12 14797824676994214661327470298120338335689523756070077774954496 14721445589467951471961098871584223805892495383463585425664913 0 [16121887, 524287, 131071, 12241, 71, 73, 16381, 1149943] 16121888 = true := by
  decide +kernel

private def skip_std_27 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_27 :
    checkGrahamMersCut compTree skip_std_27 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 13 141666559333180460711309921969321860205564825312498258184729821970432 140935331303495506752935385943080094367132142624066654365891543504231 0 [16777183, 127, 16381, 3967, 73, 71, 12241, 131071, 9199543] 16777184 = true := by
  decide +kernel

private def skip_std_28 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 141666559333180460711309921969321860205564825312498258184729821970432 140935331303495506752935385943080094367132142624066654365891543504231 0 [16777183, 127, 16381, 3967, 73, 71, 12241, 131071, 9199543] 16777184 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_28 :
    checkGrahamMersCut compTree skip_std_28 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 13 8444001051259881319255360254099964583184211683706768560488448 8400416881874359167026752103918762426751388634436821388065657 0 [9199543, 524287, 131071, 12241, 71, 73, 3967, 16381, 127] 9199544 = true := by
  decide +kernel

private def skip_std_29 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 14797824676994214661327470298120338335689523756070077774954496 14721445589467951471961098871584223805892495383463585425664913 0 [16121887, 524287, 131071, 12241, 71, 73, 16381, 1149943] 16121888 n d v3 tops H with | true => true | false => match matchState 8444001051259881319255360254099964583184211683706768560488448 8400416881874359167026752103918762426751388634436821388065657 0 [9199543, 524287, 131071, 12241, 71, 73, 3967, 16381, 127] 9199544 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_29 :
    checkGrahamMersCut compTree skip_std_29 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 15 917871695734036526077309946460385925996355002346504192 913134150454469223854571048139974173363979997097336399 0 [1149943, 127, 16381, 3967, 73, 71, 12241, 131071, 524287] 1149944 = true := by
  decide +kernel

private def skip_std_30 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_30 :
    checkGrahamMersCut compTree skip_std_30 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 14 1250639536114353101378137487557274760662725178544881664 1244184715448621140342489221696183300922595264732226071 0 [1566847, 143743, 127, 16381, 3967, 73, 71, 131071, 524287] 1566848 = true := by
  decide +kernel

private def skip_std_31 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_31 :
    checkGrahamMersCut compTree skip_std_31 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 15 836959361049426421021362083544722796906372788788396032 832639370424876848213223722968248981807610114150305989 0 [1048573, 143743, 127, 16381, 3967, 73, 71, 12241, 131071] 1048574 = true := by
  decide +kernel

private def skip_std_32 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_32 :
    checkGrahamMersCut compTree skip_std_32 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 11 596351402337242651642864936617505436259615506432 593273499648788918262154038773428905213203981129 0 [391711, 131071, 71, 73, 3967, 16381, 127, 143743] 391712 = true := by
  decide +kernel

private def skip_std_33 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_33 :
    checkGrahamMersCut compTree skip_std_33 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 10 505006015572899054564981450288135066764739346432 502399334820823057983200314404172656823977641129 0 [331711, 131071, 12241, 3967, 16381, 127, 143743] 331712 = true := by
  decide +kernel

private def skip_std_34 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_34 :
    checkGrahamMersCut compTree skip_std_34 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 13 1750701323955605556635494130059024669640264515584 1741668495412759087779348044372593967357535084977 0 [1149943, 131071, 12241, 71, 73, 3967, 16381, 127] 1149944 = true := by
  decide +kernel

private def skip_std_35 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 917871695734036526077309946460385925996355002346504192 913134150454469223854571048139974173363979997097336399 0 [1149943, 127, 16381, 3967, 73, 71, 12241, 131071, 524287] 1149944 n d v3 tops H with | true => true | false => match matchState 1250639536114353101378137487557274760662725178544881664 1244184715448621140342489221696183300922595264732226071 0 [1566847, 143743, 127, 16381, 3967, 73, 71, 131071, 524287] 1566848 n d v3 tops H with | true => true | false => match matchState 836959361049426421021362083544722796906372788788396032 832639370424876848213223722968248981807610114150305989 0 [1048573, 143743, 127, 16381, 3967, 73, 71, 12241, 131071] 1048574 n d v3 tops H with | true => true | false => match matchState 596351402337242651642864936617505436259615506432 593273499648788918262154038773428905213203981129 0 [391711, 131071, 71, 73, 3967, 16381, 127, 143743] 391712 n d v3 tops H with | true => true | false => match matchState 505006015572899054564981450288135066764739346432 502399334820823057983200314404172656823977641129 0 [331711, 131071, 12241, 3967, 16381, 127, 143743] 331712 n d v3 tops H with | true => true | false => match matchState 1750701323955605556635494130059024669640264515584 1741668495412759087779348044372593967357535084977 0 [1149943, 131071, 12241, 71, 73, 3967, 16381, 127] 1149944 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_35 :
    checkGrahamMersCut compTree skip_std_35 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 17 1522423112739059951298058105489506158247936 1514569413799431004649228739487604139820439 0 [143743, 127, 16381, 3967, 73, 71, 12241, 131071] 143744 = true := by
  decide +kernel

private def skip_std_36 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_36 :
    checkGrahamMersCut compTree skip_std_36 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 16 3852890133460228382606364824585991415136256 3833031981298861365086100772895397584698199 0 [331711, 127, 16381, 3967, 12241, 143743] 331712 = true := by
  decide +kernel

private def skip_std_37 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 3852890133460228382606364824585991415136256 3833031981298861365086100772895397584698199 0 [331711, 127, 16381, 3967, 12241, 143743] 331712 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_37 :
    checkGrahamMersCut compTree skip_std_37 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 17 11615166570579986200699295848766373888 11555335763055374603453309576394504809 0 [143743, 12241, 71, 73, 3967, 16381, 127] 143744 = true := by
  decide +kernel

private def skip_std_38 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_38 :
    checkGrahamMersCut compTree skip_std_38 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 17 11453717476495342903778172358120343935663430968616681472 11394598447900864222574926155438810567229880848660354679 0 [16248703, 131071, 127, 16381, 73, 71, 1123, 12241, 524287] 16248704 = true := by
  decide +kernel

private def skip_std_39 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_39 :
    checkGrahamMersCut compTree skip_std_39 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 10 11826243224516739491333012948964970027880964748436570112 11765201405425944761270623712014637118344123470419151319 0 [16777183, 131071, 127, 16381, 73, 71, 1123, 12241, 126943] 16777184 = true := by
  decide +kernel

private def skip_std_40 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 11453717476495342903778172358120343935663430968616681472 11394598447900864222574926155438810567229880848660354679 0 [16248703, 131071, 127, 16381, 73, 71, 1123, 12241, 524287] 16248704 n d v3 tops H with | true => true | false => match matchState 11826243224516739491333012948964970027880964748436570112 11765201405425944761270623712014637118344123470419151319 0 [16777183, 131071, 127, 16381, 73, 71, 1123, 12241, 126943] 16777184 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_40 :
    checkGrahamMersCut compTree skip_std_40 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 14 704900370915449189287845501900972775161848659968 701262029830988000862279663517685723422348285193 0 [524287, 126943, 12241, 1123, 71, 73, 16381, 127, 131071] 524288 = true := by
  decide +kernel

private def skip_std_41 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_41 :
    checkGrahamMersCut compTree skip_std_41 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 13 773049918494188905830322752573039479010503950336 769060340990727988708003034027532398027775858569 0 [524287, 126943, 12241, 71, 73, 16381, 127, 143743] 524288 = true := by
  decide +kernel

private def skip_std_42 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 704900370915449189287845501900972775161848659968 701262029830988000862279663517685723422348285193 0 [524287, 126943, 12241, 1123, 71, 73, 16381, 127, 131071] 524288 n d v3 tops H with | true => true | false => match matchState 773049918494188905830322752573039479010503950336 769060340990727988708003034027532398027775858569 0 [524287, 126943, 12241, 71, 73, 16381, 127, 143743] 524288 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_42 :
    checkGrahamMersCut compTree skip_std_42 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 17 10257650442005967332630032642933260288 10204802931409101092130910566471046409 0 [126943, 12241, 1123, 71, 73, 16381, 127] 126944 = true := by
  decide +kernel

private def skip_std_43 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 1583428491254872683095397922717491712229376 1575260507094302564215813251703493608144919 0 [149503, 127, 16381, 3967, 71, 1123, 12241, 131071] 149504 n d v3 tops H with | true => true | false => match matchState 1376175119463013652477724384010921939507385204736 1369077769644430830479796430821486093772754887433 0 [391711, 131071, 1123, 3967, 16381, 127, 331711] 391712 n d v3 tops H with | true => true | false => match matchState 1522423112739059951298058105489506158247936 1514569413799431004649228739487604139820439 0 [143743, 127, 16381, 3967, 73, 71, 12241, 131071] 143744 n d v3 tops H with | true => true | false => match matchState 11615166570579986200699295848766373888 11555335763055374603453309576394504809 0 [143743, 12241, 71, 73, 3967, 16381, 127] 143744 n d v3 tops H with | true => true | false => match matchState 10257650442005967332630032642933260288 10204802931409101092130910566471046409 0 [126943, 12241, 1123, 71, 73, 16381, 127] 126944 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_43 :
    checkGrahamMersCut compTree skip_std_43 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 15 80804531462739218337456143204352 80388859026563899483476131543063 0 [127, 16381, 3967, 73, 71, 1123, 12241] 56756 = true := by
  decide +kernel

private def skip_std_44 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_44 :
    checkGrahamMersCut compTree skip_std_44 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 9 626153732267486713016117241053184 622965809865643189801044537358589 0 [127, 126943, 8191, 73, 71, 1123, 12241] 126944 = true := by
  decide +kernel

private def skip_std_45 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_45 :
    checkGrahamMersCut compTree skip_std_45 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 26 10014214277172956404950592139827347456 9962725306766815810768357795435261751 0 [97927, 1123, 3967, 8191, 20731, 127] 97928 = true := by
  decide +kernel

private def skip_std_46 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_46 :
    checkGrahamMersCut compTree skip_std_46 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 18 95805116255412858077132711630306443206226856229470208 95311114662005310038208825358988032299656904887062097 0 [391711, 131071, 127, 20731, 8191, 126943, 143743] 391712 = true := by
  decide +kernel

private def skip_std_47 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 95805116255412858077132711630306443206226856229470208 95311114662005310038208825358988032299656904887062097 0 [391711, 131071, 127, 20731, 8191, 126943, 143743] 391712 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_47 :
    checkGrahamMersCut compTree skip_std_47 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 19 244580498568879324802744648186183837120708214784 243319985045110579070306489628802949877988886927 0 [143743, 126943, 12241, 8191, 20731, 127, 131071] 143744 = true := by
  decide +kernel

private def skip_std_48 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 10014214277172956404950592139827347456 9962725306766815810768357795435261751 0 [97927, 1123, 3967, 8191, 20731, 127] 97928 n d v3 tops H with | true => true | false => match matchState 244580498568879324802744648186183837120708214784 243319985045110579070306489628802949877988886927 0 [143743, 126943, 12241, 8191, 20731, 127, 131071] 143744 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_48 :
    checkGrahamMersCut compTree skip_std_48 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 16 102260990494781435390803367165952 101736245435547048421460453148113 0 [127, 20731, 8191, 3967, 1123, 12241] 32864 = true := by
  decide +kernel

private def skip_std_49 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_49 :
    checkGrahamMersCut compTree skip_std_49 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 17 15827984441173231500936764578326380544 15746760463423820213347987034831067773 0 [127, 131071, 1123, 71, 73, 3967, 8191, 24481] 131072 = true := by
  decide +kernel

private def skip_std_50 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_50 :
    checkGrahamMersCut compTree skip_std_50 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 10 17358229030700721655812486935020044288 17269163959181895224170714348312915709 0 [127, 143743, 71, 73, 3967, 8191, 24481] 143744 = true := by
  decide +kernel

private def skip_std_51 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_51 :
    checkGrahamMersCut compTree skip_std_51 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 12 170062785839953231923868191581180399172183636379828603459453993013342125239400002982609158144 169184972647458486203191098989084236566534392974277620759685734246062448444737937903775399963 0 [4159668223, 1048573, 524221, 149503, 131071, 71, 127, 143743, 12534271] 4159668224 = true := by
  decide +kernel

private def skip_std_52 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 170062785839953231923868191581180399172183636379828603459453993013342125239400002982609158144 169184972647458486203191098989084236566534392974277620759685734246062448444737937903775399963 0 [4159668223, 1048573, 524221, 149503, 131071, 71, 127, 143743, 12534271] 4159668224 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_52 :
    checkGrahamMersCut compTree skip_std_52 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 13 40883738000724076960390817837778688950598295692302935807279901228329821056276627456 40672708393420944765380414088156048729786974881596853922858100562041495405278609381 0 [12534271, 143743, 127, 126943, 71, 131071, 149503, 524221, 1048573] 12534272 = true := by
  decide +kernel

private def skip_std_53 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 40883738000724076960390817837778688950598295692302935807279901228329821056276627456 40672708393420944765380414088156048729786974881596853922858100562041495405278609381 0 [12534271, 143743, 127, 126943, 71, 131071, 149503, 524221, 1048573] 12534272 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_53 :
    checkGrahamMersCut compTree skip_std_53 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 17 3261756087686949585934533560288039780100375649443616335059579146545552949248 3244920138827455124065884173731048956081049698191211433266290521566152144411 0 [1048573, 524221, 149503, 131071, 24481, 71, 126943, 127, 143743] 1048574 = true := by
  decide +kernel

private def skip_std_54 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 3261756087686949585934533560288039780100375649443616335059579146545552949248 3244920138827455124065884173731048956081049698191211433266290521566152144411 0 [1048573, 524221, 149503, 131071, 24481, 71, 126943, 127, 143743] 1048574 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_54 :
    checkGrahamMersCut compTree skip_std_54 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 17 11317936059465363405662381661224961100471226474374713311232 11259570854997034305834101462969476836095891297728538298941 0 [262111, 143743, 127, 126943, 71, 24481, 131071, 149503] 262112 = true := by
  decide +kernel

private def skip_std_55 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 11317936059465363405662381661224961100471226474374713311232 11259570854997034305834101462969476836095891297728538298941 0 [262111, 143743, 127, 126943, 71, 24481, 131071, 149503] 262112 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_55 :
    checkGrahamMersCut compTree skip_std_55 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 17 15329495673372609708060582295464050688 15250825991320810929519371319075617309 0 [127, 126943, 1123, 71, 73, 8191, 24481] 126944 = true := by
  decide +kernel

private def skip_std_56 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_56 :
    checkGrahamMersCut compTree skip_std_56 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 14 626076604679313628681844778772302957379584 622846936515813415050165154400601930876503 0 [143743, 24481, 8191, 3967, 73, 36067] 143744 = true := by
  decide +kernel

private def skip_std_57 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 626076604679313628681844778772302957379584 622846936515813415050165154400601930876503 0 [143743, 24481, 8191, 3967, 73, 36067] 143744 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_57 :
    checkGrahamMersCut compTree skip_std_57 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 14 4355497305482758436399743841637236736 4333059255169388527094642204494145321 0 [36067, 1123, 73, 3967, 8191, 24481] 36068 = true := by
  decide +kernel

private def skip_std_58 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_58 :
    checkGrahamMersCut compTree skip_std_58 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 13 11257073750041376656745394648988095048552779471429548650524286872715264 11198970822784026492359268838984838224391443827891604318922408111535053 0 [1048573, 524221, 131071, 74167, 1123, 71, 24481, 126943] 1048574 = true := by
  decide +kernel

private def skip_std_59 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_59 :
    checkGrahamMersCut compTree skip_std_59 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 15 21421214374009565098232137987762180083082413276659712 21310684320694205594457169634481033537163244816736059 0 [143743, 126943, 24481, 8191, 71, 74167, 131071] 143744 = true := by
  decide +kernel

private def skip_std_60 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 11257073750041376656745394648988095048552779471429548650524286872715264 11198970822784026492359268838984838224391443827891604318922408111535053 0 [1048573, 524221, 131071, 74167, 1123, 71, 24481, 126943] 1048574 n d v3 tops H with | true => true | false => match matchState 21421214374009565098232137987762180083082413276659712 21310684320694205594457169634481033537163244816736059 0 [143743, 126943, 24481, 8191, 71, 74167, 131071] 143744 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_60 :
    checkGrahamMersCut compTree skip_std_60 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 20 1136958035102699716827437267689977711427584 1131108011298290584209663212621881308956603 0 [126943, 24481, 8191, 71, 1123, 74167] 126944 = true := by
  decide +kernel

private def skip_std_61 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 1136958035102699716827437267689977711427584 1131108011298290584209663212621881308956603 0 [126943, 24481, 8191, 71, 1123, 74167] 126944 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_61 :
    checkGrahamMersCut compTree skip_std_61 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 20 8956374740851869460765670434916007936 8910361432282918981036080860085875621 0 [74167, 1123, 71, 3967, 8191, 24481] 74168 = true := by
  decide +kernel

private def skip_std_62 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_62 :
    checkGrahamMersCut compTree skip_std_62 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 11 483031751744788558988548723703808 480571381349998350816089807314421 0 [127, 97927, 8191, 3967, 73, 71, 1123] 97928 = true := by
  decide +kernel

private def skip_std_63 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_63 :
    checkGrahamMersCut compTree skip_std_63 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 10 365835092755978656186817679720448 363970484550586944203099581719941 0 [74167, 8191, 3967, 71, 1123, 12241] 74168 = true := by
  decide +kernel

private def skip_std_64 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_64 :
    checkGrahamMersCut compTree skip_std_64 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 14 177906106751195099926466131918848 176996824278803501780754144213641 0 [36067, 8191, 3967, 73, 1123, 12241] 36068 = true := by
  decide +kernel

private def skip_std_65 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_65 :
    checkGrahamMersCut compTree skip_std_65 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 11 477926848089151760041055342297088 475481542486292322711474480233747 0 [127, 126943, 8191, 71, 1123, 6121, 9343] 126944 = true := by
  decide +kernel

private def skip_std_66 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_66 :
    checkGrahamMersCut compTree skip_std_66 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 14 178546830000426367397434948842571414980424766788105660268544 177625273741198703725939542805566264334981855727130007585547 0 [1048573, 143743, 126943, 9343, 6121, 8191, 36067, 131071] 1048574 = true := by
  decide +kernel

private def skip_std_67 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 178546830000426367397434948842571414980424766788105660268544 177625273741198703725939542805566264334981855727130007585547 0 [1048573, 143743, 126943, 9343, 6121, 8191, 36067, 131071] 1048574 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_67 :
    checkGrahamMersCut compTree skip_std_67 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 18 324775411267415643195018542796487866054095142912 323100031396417230017930249811955110339386807897 0 [143743, 126943, 9343, 6121, 8191, 36067, 131071] 143744 = true := by
  decide +kernel

private def skip_std_68 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 324775411267415643195018542796487866054095142912 323100031396417230017930249811955110339386807897 0 [143743, 126943, 9343, 6121, 8191, 36067, 131071] 143744 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_68 :
    checkGrahamMersCut compTree skip_std_68 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 19 135791101248420765701102723137536 135093646698542693990489826761543 0 [36067, 8191, 3967, 1123, 6121, 9343] 36068 = true := by
  decide +kernel

private def skip_std_69 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_69 :
    checkGrahamMersCut compTree skip_std_69 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 16 8689410618242070933085898512320415936806912 8644669024738848221754516032966784932841737 0 [144271, 131071, 7933, 73, 6121, 8191, 143743] 144272 = true := by
  decide +kernel

private def skip_std_70 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 8689410618242070933085898512320415936806912 8644669024738848221754516032966784932841737 0 [144271, 131071, 7933, 73, 6121, 8191, 143743] 144272 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_70 :
    checkGrahamMersCut compTree skip_std_70 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 18 419004359968571406063390985027584 416852704582693170483895890757529 0 [127, 131071, 7933, 73, 71, 1123, 6121, 8191] 131072 = true := by
  decide +kernel

private def skip_std_71 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_71 :
    checkGrahamMersCut compTree skip_std_71 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 17 3975564425577093830966710926513588513275904 3955060481213825567793748253268932342775281 0 [149503, 127, 63463, 71, 1123, 6121, 8191, 131071] 149504 = true := by
  decide +kernel

private def skip_std_72 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_72 :
    checkGrahamMersCut compTree skip_std_72 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 12 2416179604487354979736692128685444975503719441795783499710464 2403708563981188967141172464811762739816236741390497042055047 0 [1149943, 524287, 131071, 6121, 71, 73, 63463, 127, 1048447] 1149944 = true := by
  decide +kernel

private def skip_std_73 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 2416179604487354979736692128685444975503719441795783499710464 2403708563981188967141172464811762739816236741390497042055047 0 [1149943, 524287, 131071, 6121, 71, 73, 63463, 127, 1048447] 1149944 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_73 :
    checkGrahamMersCut compTree skip_std_73 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 16 2101128058833608401571460983043909073401591244265619456 2090284965412363018985438812890519564722979087998706929 0 [1048447, 143743, 127, 63463, 73, 71, 6121, 131071, 524287] 1048448 = true := by
  decide +kernel

private def skip_std_74 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_74 :
    checkGrahamMersCut compTree skip_std_74 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 16 2101380567432425924861693788184329516326036329283452928 2090536171153465771666682753013791609437833625581520211 0 [1048573, 143743, 127, 63463, 73, 71, 6121, 8191, 131071] 1048574 = true := by
  decide +kernel

private def skip_std_75 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_75 :
    checkGrahamMersCut compTree skip_std_75 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 15 2994801613192235668393090170265863600044110774272 2979351344602703062850056519117293377319254638607 0 [783487, 131071, 8191, 71, 73, 63463, 127, 143743] 783488 = true := by
  decide +kernel

private def skip_std_76 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 2101128058833608401571460983043909073401591244265619456 2090284965412363018985438812890519564722979087998706929 0 [1048447, 143743, 127, 63463, 73, 71, 6121, 131071, 524287] 1048448 n d v3 tops H with | true => true | false => match matchState 2101380567432425924861693788184329516326036329283452928 2090536171153465771666682753013791609437833625581520211 0 [1048573, 143743, 127, 63463, 73, 71, 6121, 8191, 131071] 1048574 n d v3 tops H with | true => true | false => match matchState 2994801613192235668393090170265863600044110774272 2979351344602703062850056519117293377319254638607 0 [783487, 131071, 8191, 71, 73, 63463, 127, 143743] 783488 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_76 :
    checkGrahamMersCut compTree skip_std_76 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 17 3822396275619072236451726344584554709254144 3802681275634060377326052020157696780315761 0 [143743, 127, 63463, 73, 71, 6121, 8191, 131071] 143744 = true := by
  decide +kernel

private def skip_std_77 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_77 :
    checkGrahamMersCut compTree skip_std_77 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 18 29162569241478517428983507877994954752 29012377075280270825171487363014677391 0 [143743, 8191, 6121, 71, 73, 63463, 127] 143744 = true := by
  decide +kernel

private def skip_std_78 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 3975564425577093830966710926513588513275904 3955060481213825567793748253268932342775281 0 [149503, 127, 63463, 71, 1123, 6121, 8191, 131071] 149504 n d v3 tops H with | true => true | false => match matchState 3822396275619072236451726344584554709254144 3802681275634060377326052020157696780315761 0 [143743, 127, 63463, 73, 71, 6121, 8191, 131071] 143744 n d v3 tops H with | true => true | false => match matchState 29162569241478517428983507877994954752 29012377075280270825171487363014677391 0 [143743, 8191, 6121, 71, 73, 63463, 127] 143744 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_78 :
    checkGrahamMersCut compTree skip_std_78 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 16 202878514870036435809379924574208 201835060317930409308081001252337 0 [127, 63463, 73, 71, 1123, 6121, 8191] 63464 = true := by
  decide +kernel

private def skip_std_79 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_79 :
    checkGrahamMersCut compTree skip_std_79 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 12 459513570551470399423035230650368 457154201271296201332610928620057 0 [127, 143743, 7933, 73, 71, 6121, 8191] 143744 = true := by
  decide +kernel

private def skip_std_80 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_80 :
    checkGrahamMersCut compTree skip_std_80 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 16 1834962117755204128130370257548869842561737160688402432 1825496164331424215295551473644154892729553583444062881 0 [783487, 143743, 74167, 7933, 71, 8191, 131071, 524287] 783488 = true := by
  decide +kernel

private def skip_std_81 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_81 :
    checkGrahamMersCut compTree skip_std_81 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 13 34081202500661456584407676986876493824 33905755645688225364235754742963767519 0 [143743, 8191, 6121, 71, 7933, 74167] 143744 = true := by
  decide +kernel

private def skip_std_82 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 1834962117755204128130370257548869842561737160688402432 1825496164331424215295551473644154892729553583444062881 0 [783487, 143743, 74167, 7933, 71, 8191, 131071, 524287] 783488 n d v3 tops H with | true => true | false => match matchState 34081202500661456584407676986876493824 33905755645688225364235754742963767519 0 [143743, 8191, 6121, 71, 7933, 74167] 143744 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_82 :
    checkGrahamMersCut compTree skip_std_82 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 21 237096522294227630957867298717696 235877612445045848244684991568033 0 [74167, 7933, 71, 1123, 6121, 8191] 74168 = true := by
  decide +kernel

private def skip_std_83 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_83 :
    checkGrahamMersCut compTree skip_std_83 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 13 115300363581439464369921768554496 114705972306490334092535138146133 0 [36067, 7933, 73, 1123, 6121, 8191] 36068 = true := by
  decide +kernel

private def skip_std_84 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_84 :
    checkGrahamMersCut compTree skip_std_84 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 10 461201454325757857479687074217984 458833430299987994284640721864329 0 [144271, 7933, 73, 1123, 6121, 8191] 144272 = true := by
  decide +kernel

private def skip_std_85 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_85 :
    checkGrahamMersCut compTree skip_std_85 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 9 303178561894407476462210575761408 301631421481111725105630513530687 0 [127, 63463, 73, 71, 1123, 12241] 63464 = true := by
  decide +kernel

private def skip_std_86 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_86 :
    checkGrahamMersCut compTree skip_std_86 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 13 99040368479687000535966054088704 98531758642436178137888630792819 0 [127, 20731, 7933, 1123, 12241] 37796 = true := by
  decide +kernel

private def skip_std_87 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_87 :
    checkGrahamMersCut compTree skip_std_87 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 15 15329495673372609708060582295464050688 15250769229195600751128016255318625399 0 [127, 131071, 1123, 71, 73, 7933, 24481] 131072 = true := by
  decide +kernel

private def skip_std_88 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_88 :
    checkGrahamMersCut compTree skip_std_88 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 15 7422417552298883838747839315790790656 7384238829279096142310940601744748447 0 [127, 63463, 1123, 71, 73, 24481] 63464 = true := by
  decide +kernel

private def skip_std_89 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_89 :
    checkGrahamMersCut compTree skip_std_89 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 17 8674301415273282751674173490066358272 8629702996252032264260679949097943023 0 [74167, 1123, 71, 7933, 24481] 74168 = true := by
  decide +kernel

private def skip_std_90 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_90 :
    checkGrahamMersCut compTree skip_std_90 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 14 172303106807126699562571080400896 171421780857495809989833063856283 0 [36067, 7933, 73, 1123, 12241] 36068 = true := by
  decide +kernel

private def skip_std_91 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_91 :
    checkGrahamMersCut compTree skip_std_91 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 10 231408306023635309595073976467456 230221580826568650246050640300401 0 [127, 63463, 71, 1123, 6121, 9343] 63464 = true := by
  decide +kernel

private def skip_std_92 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_92 :
    checkGrahamMersCut compTree skip_std_92 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 14 131514477210079389046942017257472 130838468960998558347766548125909 0 [36067, 7933, 1123, 6121, 9343] 36068 = true := by
  decide +kernel

private def skip_std_93 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_93 :
    checkGrahamMersCut compTree skip_std_93 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 13 4967989114066271341518457819367473152 4942470103900329264881606899839921833 0 [36067, 1123, 3967, 9343, 24481] 36068 = true := by
  decide +kernel

private def skip_std_94 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_94 :
    checkGrahamMersCut compTree skip_std_94 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 11 79930962363162407434177644331008 79520735888007082059740313712877 0 [127, 16381, 71, 1123, 3061, 7933, 9343] 33791 = true := by
  decide +kernel

private def skip_std_95 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_95 :
    checkGrahamMersCut compTree skip_std_95 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 10 41013214572161842956475150108662901506048 40801851305692640973978369982482308653061 0 [127, 24481, 8803, 1123, 9343, 16381] 121912 = true := by
  decide +kernel

private def skip_std_96 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_96 :
    checkGrahamMersCut compTree skip_std_96 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 10 117977069807610719237268440946510749761536 117372197806494540881111014634874050172563 0 [127, 70423, 12241, 1123, 9343, 16381] 70424 = true := by
  decide +kernel

private def skip_std_97 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_97 :
    checkGrahamMersCut compTree skip_std_97 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 9 422839024615114728175338258432 420664613541930433545553878179 0 [127, 24571, 9343, 7927, 281, 283, 16381] 51567 = true := by
  decide +kernel

private def skip_std_98 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_98 :
    checkGrahamMersCut compTree skip_std_98 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 9 1010736815376603021312 1005553164260911433171 0 [127, 16381, 7927, 73, 283, 3371] 30043 = true := by
  decide +kernel

private def skip_std_99 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_99 :
    checkGrahamMersCut compTree skip_std_99 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 9 44184186516605987979264 43957345781789603746823 0 [127, 131071, 11887, 73, 281, 283, 16381] 131072 = true := by
  decide +kernel

private def skip_std_100 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_100 :
    checkGrahamMersCut compTree skip_std_100 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 10 27659613586887775617024 27517484254652965011563 0 [127, 82051, 11887, 283, 16381] 82052 = true := by
  decide +kernel

private def skip_std_101 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_101 :
    checkGrahamMersCut compTree skip_std_101 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 10 24231320916646359465984 24106766349084225396353 0 [71881, 11887, 73, 281, 16381] 71882 = true := by
  decide +kernel

private def skip_std_102 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_102 :
    checkGrahamMersCut compTree skip_std_102 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 9 35165146103793831641088 34985053196799907841249 0 [71881, 73, 281, 8191, 23773] 71882 = true := by
  decide +kernel

private def skip_std_103 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_103 :
    checkGrahamMersCut compTree skip_std_103 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 16 264960399906963456 263596072055850857 0 [127, 16381, 283, 281, 743, 9343] 79432 = true := by
  decide +kernel

private def skip_std_104 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_104 :
    checkGrahamMersCut compTree skip_std_104 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 13 581998958012792832 579017344056116753 0 [127, 131071, 1697, 73, 31, 1123, 8191] 131072 = true := by
  decide +kernel

private def skip_std_105 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_105 :
    checkGrahamMersCut compTree skip_std_105 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 15 281905745287446528 280459248209677841 0 [127, 63487, 1697, 73, 1123, 8191] 63488 = true := by
  decide +kernel

private def skip_std_106 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_106 :
    checkGrahamMersCut compTree skip_std_106 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 10 638266435398795264 634996987027324049 0 [127, 143743, 1697, 73, 31, 8191] 143744 = true := by
  decide +kernel

private def skip_std_107 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_107 :
    checkGrahamMersCut compTree skip_std_107 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 16 329328145735876608 327639060941093081 0 [74167, 1697, 31, 1123, 8191] 74168 = true := by
  decide +kernel

private def skip_std_108 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_108 :
    checkGrahamMersCut compTree skip_std_108 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 15 12956579900192082990599813340363045735506116608 12889717068942247316375754074108552159899710209 0 [786271, 131071, 16381, 3967, 283, 1123, 9343, 127, 524287] 786272 = true := by
  decide +kernel

private def skip_std_109 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 12956579900192082990599813340363045735506116608 12889717068942247316375754074108552159899710209 0 [786271, 131071, 16381, 3967, 283, 1123, 9343, 127, 524287] 786272 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_109 :
    checkGrahamMersCut compTree skip_std_109 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 16 16478495864270993995207527853418468081664 16393478926403552104014715122532246718879 0 [524287, 127, 24571, 9343, 1123, 283, 3967, 16381, 131071] 524288 = true := by
  decide +kernel

private def skip_std_110 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 16478495864270993995207527853418468081664 16393478926403552104014715122532246718879 0 [524287, 127, 24571, 9343, 1123, 283, 3967, 16381, 131071] 524288 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_110 :
    checkGrahamMersCut compTree skip_std_110 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 16 239793674907865264616084865024 238558790705487918776222452127 0 [127, 24571, 9343, 1123, 283, 3967, 16381] 83440 = true := by
  decide +kernel

private def skip_std_111 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_111 :
    checkGrahamMersCut compTree skip_std_111 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 8 32100892173779486348673024 31937718291950196482561381 0 [127, 63463, 283, 73, 1123, 6143, 8191] 63464 = true := by
  decide +kernel

private def skip_std_112 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_112 :
    checkGrahamMersCut compTree skip_std_112 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 9 1629071307064602379901724524544 1620737693378099703386019252767 0 [127, 131071, 8191, 1123, 73, 283, 7933, 24571] 131072 = true := by
  decide +kernel

private def skip_std_113 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_113 :
    checkGrahamMersCut compTree skip_std_113 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 21 58502466629143116255887934099554304 58201935895128914437591254869430017 0 [74167, 24571, 283, 1123, 8191, 63463] 74168 = true := by
  decide +kernel

private def skip_std_114 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 58502466629143116255887934099554304 58201935895128914437591254869430017 0 [74167, 24571, 283, 1123, 8191, 63463] 74168 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_114 :
    checkGrahamMersCut compTree skip_std_114 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 18 788783122494109538559593545728 784741676151508277773015692551 0 [127, 63463, 8191, 1123, 73, 283, 24571] 63464 = true := by
  decide +kernel

private def skip_std_115 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_115 :
    checkGrahamMersCut compTree skip_std_115 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 13 921821294421138224125298343936 917100293007404541821080863959 0 [74167, 8191, 1123, 283, 7933, 24571] 74168 = true := by
  decide +kernel

private def skip_std_116 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_116 :
    checkGrahamMersCut compTree skip_std_116 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 13 893408994250623689820066545664 888833122030893063904986228137 0 [71881, 8191, 1123, 73, 7933, 24571] 71882 = true := by
  decide +kernel

private def skip_std_117 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_117 :
    checkGrahamMersCut compTree skip_std_117 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 11 1086091736624300675059012337664 1080513782720550699652695510137 0 [127, 131071, 6143, 1123, 73, 283, 7933, 16381] 131072 = true := by
  decide +kernel

private def skip_std_118 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_118 :
    checkGrahamMersCut compTree skip_std_118 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 12 18641227790132541749616498193121682365297046754041457016832 18545011426841983702274859814766217211343631173403131683979 0 [3120643, 524287, 131071, 16381, 283, 73, 63463, 1149943] 3120644 = true := by
  decide +kernel

private def skip_std_119 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_119 :
    checkGrahamMersCut compTree skip_std_119 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 9 54953655485645617910096107807729242513267855828432067756032 54670024753464008306742158806667039511759538901393900635679 0 [9199543, 524287, 131071, 16381, 283, 73, 6143, 63463, 127] 9199544 = true := by
  decide +kernel

private def skip_std_120 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_120 :
    checkGrahamMersCut compTree skip_std_120 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 15 5446941100952819541750994391682238450680814305804288 5418828092931487335026525822028747218060397090276083 0 [1048573, 143743, 127, 63463, 6143, 73, 283, 16381, 131071] 1048574 = true := by
  decide +kernel

private def skip_std_121 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 18641227790132541749616498193121682365297046754041457016832 18545011426841983702274859814766217211343631173403131683979 0 [3120643, 524287, 131071, 16381, 283, 73, 63463, 1149943] 3120644 n d v3 tops H with | true => true | false => match matchState 54953655485645617910096107807729242513267855828432067756032 54670024753464008306742158806667039511759538901393900635679 0 [9199543, 524287, 131071, 16381, 283, 73, 6143, 63463, 127] 9199544 n d v3 tops H with | true => true | false => match matchState 5446941100952819541750994391682238450680814305804288 5418828092931487335026525822028747218060397090276083 0 [1048573, 143743, 127, 63463, 6143, 73, 283, 16381, 131071] 1048574 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_121 :
    checkGrahamMersCut compTree skip_std_121 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 15 5194617738903329227837991779008671253226586112 5167811962478041428709804488603795079656253871 0 [524287, 131071, 16381, 283, 73, 6143, 63463, 127, 143743] 524288 = true := by
  decide +kernel

private def skip_std_122 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 5194617738903329227837991779008671253226586112 5167811962478041428709804488603795079656253871 0 [524287, 131071, 16381, 283, 73, 6143, 63463, 127, 143743] 524288 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_122 :
    checkGrahamMersCut compTree skip_std_122 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 16 525876815590855545363961479168 523171763340436168580837982161 0 [127, 63463, 6143, 1123, 73, 283, 16381] 63464 = true := by
  decide +kernel

private def skip_std_123 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_123 :
    checkGrahamMersCut compTree skip_std_123 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 19 614572539687737521879400841216 611412636838317276446669880449 0 [74167, 6143, 1123, 283, 7933, 16381] 74168 = true := by
  decide +kernel

private def skip_std_124 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_124 :
    checkGrahamMersCut compTree skip_std_124 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 21 595630235382293557163939856384 592567472711247376168148606207 0 [71881, 6143, 1123, 73, 7933, 16381] 71882 = true := by
  decide +kernel

private def skip_std_125 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_125 :
    checkGrahamMersCut compTree skip_std_125 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 12 288405511157320474509214482432 286925433902842314840288728201 0 [127, 26947, 9343, 283, 3967, 16381] 33418 = true := by
  decide +kernel

private def skip_std_126 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_126 :
    checkGrahamMersCut compTree skip_std_126 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 9 948688074122839627630173487104 943844262730979449922704345313 0 [127, 63463, 8191, 73, 283, 26947] 63464 = true := by
  decide +kernel

private def skip_std_127 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_127 :
    checkGrahamMersCut compTree skip_std_127 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 14 17645820222943403586046075919145771615784009728 17554745004399917930350250055030783596260523951 0 [1048573, 131071, 16381, 7933, 283, 73, 26947, 127] 1048574 = true := by
  decide +kernel

private def skip_std_128 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 17645820222943403586046075919145771615784009728 17554745004399917930350250055030783596260523951 0 [1048573, 131071, 16381, 7933, 283, 73, 26947, 127] 1048574 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_128 :
    checkGrahamMersCut compTree skip_std_128 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 14 16828397636164356150396706306990037532672 16741557339736878529535139713716435189787 0 [524287, 127, 26947, 73, 283, 7933, 16381, 131071] 524288 = true := by
  decide +kernel

private def skip_std_129 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 16828397636164356150396706306990037532672 16741557339736878529535139713716435189787 0 [524287, 127, 26947, 73, 283, 7933, 16381, 131071] 524288 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_129 :
    checkGrahamMersCut compTree skip_std_129 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 16 244885415830712825851467005952 243624046575109502689501282331 0 [127, 26947, 73, 283, 7933, 16381] 91725 = true := by
  decide +kernel

private def skip_std_130 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_130 :
    checkGrahamMersCut compTree skip_std_130 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 12 576718421785674587347391348736 573760079704463367691535973599 0 [127, 63463, 6737, 73, 283, 16381] 63464 = true := by
  decide +kernel

private def skip_std_131 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_131 :
    checkGrahamMersCut compTree skip_std_131 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 9 5224791467746363359363072 5197839340328429736837317 0 [127, 9343, 7933, 1123, 6791, 8191] 311556 = true := by
  decide +kernel

private def skip_std_132 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_std_132 :
    checkGrahamMersCut compTree skip_std_132 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 11 581340385985203591164066791424 578359017555738567610690336457 0 [127, 63463, 6791, 1123, 73, 16381] 63464 = true := by
  decide +kernel

private def skip_root (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 4111394373431090467292381345161936896 4090186068877535698559471160274933379 0 [127, 24481, 991, 71, 281, 9343, 16381] 303346 n d v3 tops H with | true => true | false => match matchState 6700958185142037898288563043650502656 6666497052174443523884704822765823159 0 [127, 39901, 12241, 991, 9343, 16381] 52405 n d v3 tops H with | true => true | false => match matchState 6057093875537642797741263391769493504 6025927901074550877821349059990850953 0 [36067, 12241, 991, 281, 9343, 16381] 36068 n d v3 tops H with | true => true | false => match matchState 10014214277172956404950592139827347456 9962915227048565527636985456695569059 0 [127, 39901, 8191, 991, 9343, 24481] 39902 n d v3 tops H with | true => true | false => match matchState 264899569561387753562584249270272 263541638273190029497553038061333 0 [127, 39901, 8191, 6121, 7927, 9343] 39902 n d v3 tops H with | true => true | false => match matchState 142486282347997447281884409102336 141754358393083069545627126619451 0 [127, 16381, 281, 73, 71, 7927, 12241] 39957 n d v3 tops H with | true => true | false => match matchState 347056991713453433124267591991296 345286652478017676450770281377371 0 [127, 39901, 8191, 73, 7927, 12241] 39902 n d v3 tops H with | true => true | false => match matchState 23635089987930256884070264289510817792 23513802972091496697115508767991280371 0 [127, 131071, 12241, 7927, 281, 8191, 20731] 131072 n d v3 tops H with | true => true | false => match matchState 17658516634659074372430670481439326208 17567853939071220918879312945831512027 0 [127, 97927, 7927, 281, 8191, 20731] 97928 n d v3 tops H with | true => true | false => match matchState 27910200322424684016776394478863777792 27767180095498139532202246401485434121 0 [127, 131071, 7927, 71, 73, 281, 8191, 24481] 131072 n d v3 tops H with | true => true | false => match matchState 8496649271128766949748319187130908672 8452962539314350737191307258399419451 0 [127, 39901, 7927, 73, 8191, 24481] 49597 n d v3 tops H with | true => true | false => match matchState 17471983008236619361454290159452291072 17382372103788922391350691758575744101 0 [127, 82051, 7927, 71, 8191, 24481] 82052 n d v3 tops H with | true => true | false => match matchState 7680245248635967278420188873776693248 7640735818787766924094104881799750917 0 [36067, 7927, 73, 281, 8191, 24481] 36068 n d v3 tops H with | true => true | false => match matchState 313709878630666092574960741515264 312108811682029611702712506915557 0 [36067, 8191, 281, 73, 7927, 12241] 36068 n d v3 tops H with | true => true | false => match matchState 655945826304 652570407089 0 [127, 1531, 991, 71, 73, 1123] 62886 n d v3 tops H with | true => true | false => match matchState 80804531462739218337456143204352 80388859026563899483476131543063 0 [127, 16381, 3967, 73, 71, 1123, 12241] 56756 n d v3 tops H with | true => true | false => match matchState 626153732267486713016117241053184 622965809865643189801044537358589 0 [127, 126943, 8191, 73, 71, 1123, 12241] 126944 n d v3 tops H with | true => true | false => match matchState 102260990494781435390803367165952 101736245435547048421460453148113 0 [127, 20731, 8191, 3967, 1123, 12241] 32864 n d v3 tops H with | true => true | false => match matchState 15827984441173231500936764578326380544 15746760463423820213347987034831067773 0 [127, 131071, 1123, 71, 73, 3967, 8191, 24481] 131072 n d v3 tops H with | true => true | false => match matchState 17358229030700721655812486935020044288 17269163959181895224170714348312915709 0 [127, 143743, 71, 73, 3967, 8191, 24481] 143744 n d v3 tops H with | true => true | false => match matchState 15329495673372609708060582295464050688 15250825991320810929519371319075617309 0 [127, 126943, 1123, 71, 73, 8191, 24481] 126944 n d v3 tops H with | true => true | false => match matchState 4355497305482758436399743841637236736 4333059255169388527094642204494145321 0 [36067, 1123, 73, 3967, 8191, 24481] 36068 n d v3 tops H with | true => true | false => match matchState 8956374740851869460765670434916007936 8910361432282918981036080860085875621 0 [74167, 1123, 71, 3967, 8191, 24481] 74168 n d v3 tops H with | true => true | false => match matchState 483031751744788558988548723703808 480571381349998350816089807314421 0 [127, 97927, 8191, 3967, 73, 71, 1123] 97928 n d v3 tops H with | true => true | false => match matchState 365835092755978656186817679720448 363970484550586944203099581719941 0 [74167, 8191, 3967, 71, 1123, 12241] 74168 n d v3 tops H with | true => true | false => match matchState 177906106751195099926466131918848 176996824278803501780754144213641 0 [36067, 8191, 3967, 73, 1123, 12241] 36068 n d v3 tops H with | true => true | false => match matchState 477926848089151760041055342297088 475481542486292322711474480233747 0 [127, 126943, 8191, 71, 1123, 6121, 9343] 126944 n d v3 tops H with | true => true | false => match matchState 135791101248420765701102723137536 135093646698542693990489826761543 0 [36067, 8191, 3967, 1123, 6121, 9343] 36068 n d v3 tops H with | true => true | false => match matchState 419004359968571406063390985027584 416852704582693170483895890757529 0 [127, 131071, 7933, 73, 71, 1123, 6121, 8191] 131072 n d v3 tops H with | true => true | false => match matchState 202878514870036435809379924574208 201835060317930409308081001252337 0 [127, 63463, 73, 71, 1123, 6121, 8191] 63464 n d v3 tops H with | true => true | false => match matchState 459513570551470399423035230650368 457154201271296201332610928620057 0 [127, 143743, 7933, 73, 71, 6121, 8191] 143744 n d v3 tops H with | true => true | false => match matchState 237096522294227630957867298717696 235877612445045848244684991568033 0 [74167, 7933, 71, 1123, 6121, 8191] 74168 n d v3 tops H with | true => true | false => match matchState 115300363581439464369921768554496 114705972306490334092535138146133 0 [36067, 7933, 73, 1123, 6121, 8191] 36068 n d v3 tops H with | true => true | false => match matchState 461201454325757857479687074217984 458833430299987994284640721864329 0 [144271, 7933, 73, 1123, 6121, 8191] 144272 n d v3 tops H with | true => true | false => match matchState 303178561894407476462210575761408 301631421481111725105630513530687 0 [127, 63463, 73, 71, 1123, 12241] 63464 n d v3 tops H with | true => true | false => match matchState 99040368479687000535966054088704 98531758642436178137888630792819 0 [127, 20731, 7933, 1123, 12241] 37796 n d v3 tops H with | true => true | false => match matchState 15329495673372609708060582295464050688 15250769229195600751128016255318625399 0 [127, 131071, 1123, 71, 73, 7933, 24481] 131072 n d v3 tops H with | true => true | false => match matchState 7422417552298883838747839315790790656 7384238829279096142310940601744748447 0 [127, 63463, 1123, 71, 73, 24481] 63464 n d v3 tops H with | true => true | false => match matchState 8674301415273282751674173490066358272 8629702996252032264260679949097943023 0 [74167, 1123, 71, 7933, 24481] 74168 n d v3 tops H with | true => true | false => match matchState 172303106807126699562571080400896 171421780857495809989833063856283 0 [36067, 7933, 73, 1123, 12241] 36068 n d v3 tops H with | true => true | false => match matchState 231408306023635309595073976467456 230221580826568650246050640300401 0 [127, 63463, 71, 1123, 6121, 9343] 63464 n d v3 tops H with | true => true | false => match matchState 131514477210079389046942017257472 130838468960998558347766548125909 0 [36067, 7933, 1123, 6121, 9343] 36068 n d v3 tops H with | true => true | false => match matchState 4967989114066271341518457819367473152 4942470103900329264881606899839921833 0 [36067, 1123, 3967, 9343, 24481] 36068 n d v3 tops H with | true => true | false => match matchState 79930962363162407434177644331008 79520735888007082059740313712877 0 [127, 16381, 71, 1123, 3061, 7933, 9343] 33791 n d v3 tops H with | true => true | false => match matchState 41013214572161842956475150108662901506048 40801851305692640973978369982482308653061 0 [127, 24481, 8803, 1123, 9343, 16381] 121912 n d v3 tops H with | true => true | false => match matchState 117977069807610719237268440946510749761536 117372197806494540881111014634874050172563 0 [127, 70423, 12241, 1123, 9343, 16381] 70424 n d v3 tops H with | true => true | false => match matchState 422839024615114728175338258432 420664613541930433545553878179 0 [127, 24571, 9343, 7927, 281, 283, 16381] 51567 n d v3 tops H with | true => true | false => match matchState 1010736815376603021312 1005553164260911433171 0 [127, 16381, 7927, 73, 283, 3371] 30043 n d v3 tops H with | true => true | false => match matchState 44184186516605987979264 43957345781789603746823 0 [127, 131071, 11887, 73, 281, 283, 16381] 131072 n d v3 tops H with | true => true | false => match matchState 27659613586887775617024 27517484254652965011563 0 [127, 82051, 11887, 283, 16381] 82052 n d v3 tops H with | true => true | false => match matchState 24231320916646359465984 24106766349084225396353 0 [71881, 11887, 73, 281, 16381] 71882 n d v3 tops H with | true => true | false => match matchState 35165146103793831641088 34985053196799907841249 0 [71881, 73, 281, 8191, 23773] 71882 n d v3 tops H with | true => true | false => match matchState 264960399906963456 263596072055850857 0 [127, 16381, 283, 281, 743, 9343] 79432 n d v3 tops H with | true => true | false => match matchState 581998958012792832 579017344056116753 0 [127, 131071, 1697, 73, 31, 1123, 8191] 131072 n d v3 tops H with | true => true | false => match matchState 281905745287446528 280459248209677841 0 [127, 63487, 1697, 73, 1123, 8191] 63488 n d v3 tops H with | true => true | false => match matchState 638266435398795264 634996987027324049 0 [127, 143743, 1697, 73, 31, 8191] 143744 n d v3 tops H with | true => true | false => match matchState 329328145735876608 327639060941093081 0 [74167, 1697, 31, 1123, 8191] 74168 n d v3 tops H with | true => true | false => match matchState 239793674907865264616084865024 238558790705487918776222452127 0 [127, 24571, 9343, 1123, 283, 3967, 16381] 83440 n d v3 tops H with | true => true | false => match matchState 32100892173779486348673024 31937718291950196482561381 0 [127, 63463, 283, 73, 1123, 6143, 8191] 63464 n d v3 tops H with | true => true | false => match matchState 1629071307064602379901724524544 1620737693378099703386019252767 0 [127, 131071, 8191, 1123, 73, 283, 7933, 24571] 131072 n d v3 tops H with | true => true | false => match matchState 788783122494109538559593545728 784741676151508277773015692551 0 [127, 63463, 8191, 1123, 73, 283, 24571] 63464 n d v3 tops H with | true => true | false => match matchState 921821294421138224125298343936 917100293007404541821080863959 0 [74167, 8191, 1123, 283, 7933, 24571] 74168 n d v3 tops H with | true => true | false => match matchState 893408994250623689820066545664 888833122030893063904986228137 0 [71881, 8191, 1123, 73, 7933, 24571] 71882 n d v3 tops H with | true => true | false => match matchState 1086091736624300675059012337664 1080513782720550699652695510137 0 [127, 131071, 6143, 1123, 73, 283, 7933, 16381] 131072 n d v3 tops H with | true => true | false => match matchState 525876815590855545363961479168 523171763340436168580837982161 0 [127, 63463, 6143, 1123, 73, 283, 16381] 63464 n d v3 tops H with | true => true | false => match matchState 614572539687737521879400841216 611412636838317276446669880449 0 [74167, 6143, 1123, 283, 7933, 16381] 74168 n d v3 tops H with | true => true | false => match matchState 595630235382293557163939856384 592567472711247376168148606207 0 [71881, 6143, 1123, 73, 7933, 16381] 71882 n d v3 tops H with | true => true | false => match matchState 288405511157320474509214482432 286925433902842314840288728201 0 [127, 26947, 9343, 283, 3967, 16381] 33418 n d v3 tops H with | true => true | false => match matchState 948688074122839627630173487104 943844262730979449922704345313 0 [127, 63463, 8191, 73, 283, 26947] 63464 n d v3 tops H with | true => true | false => match matchState 244885415830712825851467005952 243624046575109502689501282331 0 [127, 26947, 73, 283, 7933, 16381] 91725 n d v3 tops H with | true => true | false => match matchState 576718421785674587347391348736 573760079704463367691535973599 0 [127, 63463, 6737, 73, 283, 16381] 63464 n d v3 tops H with | true => true | false => match matchState 5224791467746363359363072 5197839340328429736837317 0 [127, 9343, 7933, 1123, 6791, 8191] 311556 n d v3 tops H with | true => true | false => match matchState 581340385985203591164066791424 578359017555738567610690336457 0 [127, 63463, 6791, 1123, 73, 16381] 63464 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_root :
    checkGrahamMers127 compTree skip_root 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
      1152921504606846976 62 21 1 1 1 [31, 71, 73, 281] 282 = true := by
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





private lemma skip_step {P : Prop} {b1 b2 : Bool}
    (h : (match b1 with | true => true | false => b2) = true)
    (h1 : b1 = true → P) (h2 : b2 = true → P) : P := by
  cases b1
  · exact h2 h
  · exact h1 rfl

private lemma valid_of_match {tN tD loN loD n0 d0 v30 H0 n d v3 H : ℕ} {tops0 tops : List ℕ}
    (hv : StateValid tN tD loN loD n0 d0 v30 tops0 H0)
    (hm : matchState n0 d0 v30 tops0 H0 n d v3 tops H = true) :
    StateValid tN tD loN loD n d v3 tops H := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm
  exact hv

private lemma hconst :
    0 < 4420865697621 ∧ 0 < 4398046511104 ∧ 0 < 5096911131766001521887434244096 ∧ 0 < 5070602400912917610384859332608 ∧ 1152921504606846976 ≤ 2 ^ (62 - 1) ∧ 1 ≤ 62 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma valid_std_0 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 4111394373431090467292381345161936896 4090186068877535698559471160274933379 0 [127, 24481, 991, 71, 281, 9343, 16381] 303346 :=
  checkGrahamMersCut_sound compTree skip_std_0 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 13 4111394373431090467292381345161936896 4090186068877535698559471160274933379 0 [127, 24481, 991, 71, 281, 9343, 16381] 303346 kernel_std_0

private lemma valid_std_1 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 6700958185142037898288563043650502656 6666497052174443523884704822765823159 0 [127, 39901, 12241, 991, 9343, 16381] 52405 :=
  checkGrahamMersCut_sound compTree skip_std_1 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 14 6700958185142037898288563043650502656 6666497052174443523884704822765823159 0 [127, 39901, 12241, 991, 9343, 16381] 52405 kernel_std_1

private lemma valid_std_2 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 6057093875537642797741263391769493504 6025927901074550877821349059990850953 0 [36067, 12241, 991, 281, 9343, 16381] 36068 :=
  checkGrahamMersCut_sound compTree skip_std_2 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 12 6057093875537642797741263391769493504 6025927901074550877821349059990850953 0 [36067, 12241, 991, 281, 9343, 16381] 36068 kernel_std_2

private lemma valid_std_3 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 10014214277172956404950592139827347456 9962915227048565527636985456695569059 0 [127, 39901, 8191, 991, 9343, 24481] 39902 :=
  checkGrahamMersCut_sound compTree skip_std_3 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 9 10014214277172956404950592139827347456 9962915227048565527636985456695569059 0 [127, 39901, 8191, 991, 9343, 24481] 39902 kernel_std_3

private lemma valid_std_4 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 264899569561387753562584249270272 263541638273190029497553038061333 0 [127, 39901, 8191, 6121, 7927, 9343] 39902 :=
  checkGrahamMersCut_sound compTree skip_std_4 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 12 264899569561387753562584249270272 263541638273190029497553038061333 0 [127, 39901, 8191, 6121, 7927, 9343] 39902 kernel_std_4

private lemma valid_std_5 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 692339540342570735046495049904543196351080337830875081211904 688766591475251664775134209320913210386372084548066601498907 0 [1312813, 524287, 12241, 7927, 71, 16381, 127, 131071] 1312814 :=
  checkGrahamMersCut_sound compTree skip_std_5 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 12 692339540342570735046495049904543196351080337830875081211904 688766591475251664775134209320913210386372084548066601498907 0 [1312813, 524287, 12241, 7927, 71, 16381, 127, 131071] 1312814 kernel_std_5

private lemma valid_std_6 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 527370625498029983719319758857342469192955238008487936 524649429488626076048252271512327506191949717551598439 0 [656407, 131071, 127, 16381, 71, 7927, 12241, 524287] 656408 :=
  checkGrahamMersCut_sound compTree skip_std_6 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ hs => skip_step hs (valid_of_match valid_std_5) fun hs => Bool.noConfusion hs) 15 527370625498029983719319758857342469192955238008487936 524649429488626076048252271512327506191949717551598439 0 [656407, 131071, 127, 16381, 71, 7927, 12241, 524287] 656408 kernel_std_6

private lemma valid_std_7 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 11691284439217886544373179535664873472 11631086860510858939288251366252574001 0 [82051, 12241, 7927, 71, 16381, 127] 82052 :=
  checkGrahamMersCut_sound compTree skip_std_7 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ hs => skip_step hs (valid_of_match valid_std_6) fun hs => Bool.noConfusion hs) 15 11691284439217886544373179535664873472 11631086860510858939288251366252574001 0 [82051, 12241, 7927, 71, 16381, 127] 82052 kernel_std_7

private lemma valid_std_8 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 10567922589186274670002802854302056448 10513495498939792018990527099984822317 0 [74167, 12241, 7927, 71, 281, 16381] 74168 :=
  checkGrahamMersCut_sound compTree skip_std_8 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 11 10567922589186274670002802854302056448 10513495498939792018990527099984822317 0 [74167, 12241, 7927, 71, 281, 16381] 74168 kernel_std_8

private lemma valid_std_9 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 142486282347997447281884409102336 141754358393083069545627126619451 0 [127, 16381, 281, 73, 71, 7927, 12241] 39957 :=
  checkGrahamMersCut_sound compTree skip_std_9 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ hs => skip_step hs (valid_of_match valid_std_7) fun hs => skip_step hs (valid_of_match valid_std_8) fun hs => Bool.noConfusion hs) 17 142486282347997447281884409102336 141754358393083069545627126619451 0 [127, 16381, 281, 73, 71, 7927, 12241] 39957 kernel_std_9

private lemma valid_std_10 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 347056991713453433124267591991296 345286652478017676450770281377371 0 [127, 39901, 8191, 73, 7927, 12241] 39902 :=
  checkGrahamMersCut_sound compTree skip_std_10 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 11 347056991713453433124267591991296 345286652478017676450770281377371 0 [127, 39901, 8191, 73, 7927, 12241] 39902 kernel_std_10

private lemma valid_std_11 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 23635089987930256884070264289510817792 23513802972091496697115508767991280371 0 [127, 131071, 12241, 7927, 281, 8191, 20731] 131072 :=
  checkGrahamMersCut_sound compTree skip_std_11 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 8 23635089987930256884070264289510817792 23513802972091496697115508767991280371 0 [127, 131071, 12241, 7927, 281, 8191, 20731] 131072 kernel_std_11

private lemma valid_std_12 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 17658516634659074372430670481439326208 17567853939071220918879312945831512027 0 [127, 97927, 7927, 281, 8191, 20731] 97928 :=
  checkGrahamMersCut_sound compTree skip_std_12 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 9 17658516634659074372430670481439326208 17567853939071220918879312945831512027 0 [127, 97927, 7927, 281, 8191, 20731] 97928 kernel_std_12

private lemma valid_std_13 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 27910200322424684016776394478863777792 27767180095498139532202246401485434121 0 [127, 131071, 7927, 71, 73, 281, 8191, 24481] 131072 :=
  checkGrahamMersCut_sound compTree skip_std_13 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 8 27910200322424684016776394478863777792 27767180095498139532202246401485434121 0 [127, 131071, 7927, 71, 73, 281, 8191, 24481] 131072 kernel_std_13

private lemma valid_std_14 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 8496649271128766949748319187130908672 8452962539314350737191307258399419451 0 [127, 39901, 7927, 73, 8191, 24481] 49597 :=
  checkGrahamMersCut_sound compTree skip_std_14 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 14 8496649271128766949748319187130908672 8452962539314350737191307258399419451 0 [127, 39901, 7927, 73, 8191, 24481] 49597 kernel_std_14

private lemma valid_std_15 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 17471983008236619361454290159452291072 17382372103788922391350691758575744101 0 [127, 82051, 7927, 71, 8191, 24481] 82052 :=
  checkGrahamMersCut_sound compTree skip_std_15 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 11 17471983008236619361454290159452291072 17382372103788922391350691758575744101 0 [127, 82051, 7927, 71, 8191, 24481] 82052 kernel_std_15

private lemma valid_std_16 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 7680245248635967278420188873776693248 7640735818787766924094104881799750917 0 [36067, 7927, 73, 281, 8191, 24481] 36068 :=
  checkGrahamMersCut_sound compTree skip_std_16 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 17 7680245248635967278420188873776693248 7640735818787766924094104881799750917 0 [36067, 7927, 73, 281, 8191, 24481] 36068 kernel_std_16

private lemma valid_std_17 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 313709878630666092574960741515264 312108811682029611702712506915557 0 [36067, 8191, 281, 73, 7927, 12241] 36068 :=
  checkGrahamMersCut_sound compTree skip_std_17 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 10 313709878630666092574960741515264 312108811682029611702712506915557 0 [36067, 8191, 281, 73, 7927, 12241] 36068 kernel_std_17

private lemma valid_std_18 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 12358553024101374492672 12294778043821290420017 0 [143743, 127, 1531, 991, 71, 73, 131071] 143744 :=
  checkGrahamMersCut_sound compTree skip_std_18 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 14 12358553024101374492672 12294778043821290420017 0 [143743, 127, 1531, 991, 71, 73, 131071] 143744 kernel_std_18

private lemma valid_std_19 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 94288276856242176 93802428026194127 0 [143743, 73, 71, 991, 1531, 127] 143744 :=
  checkGrahamMersCut_sound compTree skip_std_19 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 14 94288276856242176 93802428026194127 0 [143743, 73, 71, 991, 1531, 127] 143744 kernel_std_19

private lemma valid_std_20 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 655945826304 652570407089 0 [127, 1531, 991, 71, 73, 1123] 62886 :=
  checkGrahamMersCut_sound compTree skip_std_20 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ hs => skip_step hs (valid_of_match valid_std_18) fun hs => skip_step hs (valid_of_match valid_std_19) fun hs => Bool.noConfusion hs) 17 655945826304 652570407089 0 [127, 1531, 991, 71, 73, 1123] 62886 kernel_std_20

private lemma valid_std_21 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 1300754210313058256820716460789756830324187897186484224 1294041083835144712052921993497036322031895534831344791 0 [1566847, 149503, 127, 16381, 3967, 71, 1123, 131071, 524287] 1566848 :=
  checkGrahamMersCut_sound compTree skip_std_21 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 10 1300754210313058256820716460789756830324187897186484224 1294041083835144712052921993497036322031895534831344791 0 [1566847, 149503, 127, 16381, 3967, 71, 1123, 131071, 524287] 1566848 kernel_std_21

private lemma valid_std_22 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 870497358598156776271550234710806969533965643192205312 866004492717073968390958768461226825147542036104806469 0 [1048573, 149503, 127, 16381, 3967, 71, 1123, 12241, 131071] 1048574 :=
  checkGrahamMersCut_sound compTree skip_std_22 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 12 870497358598156776271550234710806969533965643192205312 866004492717073968390958768461226825147542036104806469 0 [1048573, 149503, 127, 16381, 3967, 71, 1123, 12241, 131071] 1048574 kernel_std_22

private lemma valid_std_23 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 620247941166428688440664511103514113580793331712 617046868494416351731540424638027184740054366409 0 [391711, 131071, 1123, 71, 3967, 16381, 127, 149503] 391712 :=
  checkGrahamMersCut_sound compTree skip_std_23 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 11 620247941166428688440664511103514113580793331712 617046868494416351731540424638027184740054366409 0 [391711, 131071, 1123, 71, 3967, 16381, 127, 149503] 391712 kernel_std_23

private lemma valid_std_24 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 1583428491254872683095397922717491712229376 1575260507094302564215813251703493608144919 0 [149503, 127, 16381, 3967, 71, 1123, 12241, 131071] 149504 :=
  checkGrahamMersCut_sound compTree skip_std_24 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ hs => skip_step hs (valid_of_match valid_std_21) fun hs => skip_step hs (valid_of_match valid_std_22) fun hs => skip_step hs (valid_of_match valid_std_23) fun hs => Bool.noConfusion hs) 14 1583428491254872683095397922717491712229376 1575260507094302564215813251703493608144919 0 [149503, 127, 16381, 3967, 71, 1123, 12241, 131071] 149504 kernel_std_24

private lemma valid_std_25 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 1376175119463013652477724384010921939507385204736 1369077769644430830479796430821486093772754887433 0 [391711, 131071, 1123, 3967, 16381, 127, 331711] 391712 :=
  checkGrahamMersCut_sound compTree skip_std_25 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 17 1376175119463013652477724384010921939507385204736 1369077769644430830479796430821486093772754887433 0 [391711, 131071, 1123, 3967, 16381, 127, 331711] 391712 kernel_std_25

private lemma valid_std_26 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 14797824676994214661327470298120338335689523756070077774954496 14721445589467951471961098871584223805892495383463585425664913 0 [16121887, 524287, 131071, 12241, 71, 73, 16381, 1149943] 16121888 :=
  checkGrahamMersCut_sound compTree skip_std_26 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 12 14797824676994214661327470298120338335689523756070077774954496 14721445589467951471961098871584223805892495383463585425664913 0 [16121887, 524287, 131071, 12241, 71, 73, 16381, 1149943] 16121888 kernel_std_26

private lemma valid_std_27 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 141666559333180460711309921969321860205564825312498258184729821970432 140935331303495506752935385943080094367132142624066654365891543504231 0 [16777183, 127, 16381, 3967, 73, 71, 12241, 131071, 9199543] 16777184 :=
  checkGrahamMersCut_sound compTree skip_std_27 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 13 141666559333180460711309921969321860205564825312498258184729821970432 140935331303495506752935385943080094367132142624066654365891543504231 0 [16777183, 127, 16381, 3967, 73, 71, 12241, 131071, 9199543] 16777184 kernel_std_27

private lemma valid_std_28 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 8444001051259881319255360254099964583184211683706768560488448 8400416881874359167026752103918762426751388634436821388065657 0 [9199543, 524287, 131071, 12241, 71, 73, 3967, 16381, 127] 9199544 :=
  checkGrahamMersCut_sound compTree skip_std_28 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ hs => skip_step hs (valid_of_match valid_std_27) fun hs => Bool.noConfusion hs) 13 8444001051259881319255360254099964583184211683706768560488448 8400416881874359167026752103918762426751388634436821388065657 0 [9199543, 524287, 131071, 12241, 71, 73, 3967, 16381, 127] 9199544 kernel_std_28

private lemma valid_std_29 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 917871695734036526077309946460385925996355002346504192 913134150454469223854571048139974173363979997097336399 0 [1149943, 127, 16381, 3967, 73, 71, 12241, 131071, 524287] 1149944 :=
  checkGrahamMersCut_sound compTree skip_std_29 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ hs => skip_step hs (valid_of_match valid_std_26) fun hs => skip_step hs (valid_of_match valid_std_28) fun hs => Bool.noConfusion hs) 15 917871695734036526077309946460385925996355002346504192 913134150454469223854571048139974173363979997097336399 0 [1149943, 127, 16381, 3967, 73, 71, 12241, 131071, 524287] 1149944 kernel_std_29

private lemma valid_std_30 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 1250639536114353101378137487557274760662725178544881664 1244184715448621140342489221696183300922595264732226071 0 [1566847, 143743, 127, 16381, 3967, 73, 71, 131071, 524287] 1566848 :=
  checkGrahamMersCut_sound compTree skip_std_30 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 14 1250639536114353101378137487557274760662725178544881664 1244184715448621140342489221696183300922595264732226071 0 [1566847, 143743, 127, 16381, 3967, 73, 71, 131071, 524287] 1566848 kernel_std_30

private lemma valid_std_31 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 836959361049426421021362083544722796906372788788396032 832639370424876848213223722968248981807610114150305989 0 [1048573, 143743, 127, 16381, 3967, 73, 71, 12241, 131071] 1048574 :=
  checkGrahamMersCut_sound compTree skip_std_31 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 15 836959361049426421021362083544722796906372788788396032 832639370424876848213223722968248981807610114150305989 0 [1048573, 143743, 127, 16381, 3967, 73, 71, 12241, 131071] 1048574 kernel_std_31

private lemma valid_std_32 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 596351402337242651642864936617505436259615506432 593273499648788918262154038773428905213203981129 0 [391711, 131071, 71, 73, 3967, 16381, 127, 143743] 391712 :=
  checkGrahamMersCut_sound compTree skip_std_32 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 11 596351402337242651642864936617505436259615506432 593273499648788918262154038773428905213203981129 0 [391711, 131071, 71, 73, 3967, 16381, 127, 143743] 391712 kernel_std_32

private lemma valid_std_33 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 505006015572899054564981450288135066764739346432 502399334820823057983200314404172656823977641129 0 [331711, 131071, 12241, 3967, 16381, 127, 143743] 331712 :=
  checkGrahamMersCut_sound compTree skip_std_33 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 10 505006015572899054564981450288135066764739346432 502399334820823057983200314404172656823977641129 0 [331711, 131071, 12241, 3967, 16381, 127, 143743] 331712 kernel_std_33

private lemma valid_std_34 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 1750701323955605556635494130059024669640264515584 1741668495412759087779348044372593967357535084977 0 [1149943, 131071, 12241, 71, 73, 3967, 16381, 127] 1149944 :=
  checkGrahamMersCut_sound compTree skip_std_34 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 13 1750701323955605556635494130059024669640264515584 1741668495412759087779348044372593967357535084977 0 [1149943, 131071, 12241, 71, 73, 3967, 16381, 127] 1149944 kernel_std_34

private lemma valid_std_35 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 1522423112739059951298058105489506158247936 1514569413799431004649228739487604139820439 0 [143743, 127, 16381, 3967, 73, 71, 12241, 131071] 143744 :=
  checkGrahamMersCut_sound compTree skip_std_35 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ hs => skip_step hs (valid_of_match valid_std_29) fun hs => skip_step hs (valid_of_match valid_std_30) fun hs => skip_step hs (valid_of_match valid_std_31) fun hs => skip_step hs (valid_of_match valid_std_32) fun hs => skip_step hs (valid_of_match valid_std_33) fun hs => skip_step hs (valid_of_match valid_std_34) fun hs => Bool.noConfusion hs) 17 1522423112739059951298058105489506158247936 1514569413799431004649228739487604139820439 0 [143743, 127, 16381, 3967, 73, 71, 12241, 131071] 143744 kernel_std_35

private lemma valid_std_36 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 3852890133460228382606364824585991415136256 3833031981298861365086100772895397584698199 0 [331711, 127, 16381, 3967, 12241, 143743] 331712 :=
  checkGrahamMersCut_sound compTree skip_std_36 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 16 3852890133460228382606364824585991415136256 3833031981298861365086100772895397584698199 0 [331711, 127, 16381, 3967, 12241, 143743] 331712 kernel_std_36

private lemma valid_std_37 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 11615166570579986200699295848766373888 11555335763055374603453309576394504809 0 [143743, 12241, 71, 73, 3967, 16381, 127] 143744 :=
  checkGrahamMersCut_sound compTree skip_std_37 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ hs => skip_step hs (valid_of_match valid_std_36) fun hs => Bool.noConfusion hs) 17 11615166570579986200699295848766373888 11555335763055374603453309576394504809 0 [143743, 12241, 71, 73, 3967, 16381, 127] 143744 kernel_std_37

private lemma valid_std_38 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 11453717476495342903778172358120343935663430968616681472 11394598447900864222574926155438810567229880848660354679 0 [16248703, 131071, 127, 16381, 73, 71, 1123, 12241, 524287] 16248704 :=
  checkGrahamMersCut_sound compTree skip_std_38 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 17 11453717476495342903778172358120343935663430968616681472 11394598447900864222574926155438810567229880848660354679 0 [16248703, 131071, 127, 16381, 73, 71, 1123, 12241, 524287] 16248704 kernel_std_38

private lemma valid_std_39 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 11826243224516739491333012948964970027880964748436570112 11765201405425944761270623712014637118344123470419151319 0 [16777183, 131071, 127, 16381, 73, 71, 1123, 12241, 126943] 16777184 :=
  checkGrahamMersCut_sound compTree skip_std_39 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 10 11826243224516739491333012948964970027880964748436570112 11765201405425944761270623712014637118344123470419151319 0 [16777183, 131071, 127, 16381, 73, 71, 1123, 12241, 126943] 16777184 kernel_std_39

private lemma valid_std_40 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 704900370915449189287845501900972775161848659968 701262029830988000862279663517685723422348285193 0 [524287, 126943, 12241, 1123, 71, 73, 16381, 127, 131071] 524288 :=
  checkGrahamMersCut_sound compTree skip_std_40 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ hs => skip_step hs (valid_of_match valid_std_38) fun hs => skip_step hs (valid_of_match valid_std_39) fun hs => Bool.noConfusion hs) 14 704900370915449189287845501900972775161848659968 701262029830988000862279663517685723422348285193 0 [524287, 126943, 12241, 1123, 71, 73, 16381, 127, 131071] 524288 kernel_std_40

private lemma valid_std_41 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 773049918494188905830322752573039479010503950336 769060340990727988708003034027532398027775858569 0 [524287, 126943, 12241, 71, 73, 16381, 127, 143743] 524288 :=
  checkGrahamMersCut_sound compTree skip_std_41 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 13 773049918494188905830322752573039479010503950336 769060340990727988708003034027532398027775858569 0 [524287, 126943, 12241, 71, 73, 16381, 127, 143743] 524288 kernel_std_41

private lemma valid_std_42 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 10257650442005967332630032642933260288 10204802931409101092130910566471046409 0 [126943, 12241, 1123, 71, 73, 16381, 127] 126944 :=
  checkGrahamMersCut_sound compTree skip_std_42 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ hs => skip_step hs (valid_of_match valid_std_40) fun hs => skip_step hs (valid_of_match valid_std_41) fun hs => Bool.noConfusion hs) 17 10257650442005967332630032642933260288 10204802931409101092130910566471046409 0 [126943, 12241, 1123, 71, 73, 16381, 127] 126944 kernel_std_42

private lemma valid_std_43 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 80804531462739218337456143204352 80388859026563899483476131543063 0 [127, 16381, 3967, 73, 71, 1123, 12241] 56756 :=
  checkGrahamMersCut_sound compTree skip_std_43 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ hs => skip_step hs (valid_of_match valid_std_24) fun hs => skip_step hs (valid_of_match valid_std_25) fun hs => skip_step hs (valid_of_match valid_std_35) fun hs => skip_step hs (valid_of_match valid_std_37) fun hs => skip_step hs (valid_of_match valid_std_42) fun hs => Bool.noConfusion hs) 15 80804531462739218337456143204352 80388859026563899483476131543063 0 [127, 16381, 3967, 73, 71, 1123, 12241] 56756 kernel_std_43

private lemma valid_std_44 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 626153732267486713016117241053184 622965809865643189801044537358589 0 [127, 126943, 8191, 73, 71, 1123, 12241] 126944 :=
  checkGrahamMersCut_sound compTree skip_std_44 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 9 626153732267486713016117241053184 622965809865643189801044537358589 0 [127, 126943, 8191, 73, 71, 1123, 12241] 126944 kernel_std_44

private lemma valid_std_45 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 10014214277172956404950592139827347456 9962725306766815810768357795435261751 0 [97927, 1123, 3967, 8191, 20731, 127] 97928 :=
  checkGrahamMersCut_sound compTree skip_std_45 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 26 10014214277172956404950592139827347456 9962725306766815810768357795435261751 0 [97927, 1123, 3967, 8191, 20731, 127] 97928 kernel_std_45

private lemma valid_std_46 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 95805116255412858077132711630306443206226856229470208 95311114662005310038208825358988032299656904887062097 0 [391711, 131071, 127, 20731, 8191, 126943, 143743] 391712 :=
  checkGrahamMersCut_sound compTree skip_std_46 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 18 95805116255412858077132711630306443206226856229470208 95311114662005310038208825358988032299656904887062097 0 [391711, 131071, 127, 20731, 8191, 126943, 143743] 391712 kernel_std_46

private lemma valid_std_47 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 244580498568879324802744648186183837120708214784 243319985045110579070306489628802949877988886927 0 [143743, 126943, 12241, 8191, 20731, 127, 131071] 143744 :=
  checkGrahamMersCut_sound compTree skip_std_47 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ hs => skip_step hs (valid_of_match valid_std_46) fun hs => Bool.noConfusion hs) 19 244580498568879324802744648186183837120708214784 243319985045110579070306489628802949877988886927 0 [143743, 126943, 12241, 8191, 20731, 127, 131071] 143744 kernel_std_47

private lemma valid_std_48 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 102260990494781435390803367165952 101736245435547048421460453148113 0 [127, 20731, 8191, 3967, 1123, 12241] 32864 :=
  checkGrahamMersCut_sound compTree skip_std_48 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ hs => skip_step hs (valid_of_match valid_std_45) fun hs => skip_step hs (valid_of_match valid_std_47) fun hs => Bool.noConfusion hs) 16 102260990494781435390803367165952 101736245435547048421460453148113 0 [127, 20731, 8191, 3967, 1123, 12241] 32864 kernel_std_48

private lemma valid_std_49 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 15827984441173231500936764578326380544 15746760463423820213347987034831067773 0 [127, 131071, 1123, 71, 73, 3967, 8191, 24481] 131072 :=
  checkGrahamMersCut_sound compTree skip_std_49 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 17 15827984441173231500936764578326380544 15746760463423820213347987034831067773 0 [127, 131071, 1123, 71, 73, 3967, 8191, 24481] 131072 kernel_std_49

private lemma valid_std_50 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 17358229030700721655812486935020044288 17269163959181895224170714348312915709 0 [127, 143743, 71, 73, 3967, 8191, 24481] 143744 :=
  checkGrahamMersCut_sound compTree skip_std_50 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 10 17358229030700721655812486935020044288 17269163959181895224170714348312915709 0 [127, 143743, 71, 73, 3967, 8191, 24481] 143744 kernel_std_50

private lemma valid_std_51 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 170062785839953231923868191581180399172183636379828603459453993013342125239400002982609158144 169184972647458486203191098989084236566534392974277620759685734246062448444737937903775399963 0 [4159668223, 1048573, 524221, 149503, 131071, 71, 127, 143743, 12534271] 4159668224 :=
  checkGrahamMersCut_sound compTree skip_std_51 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 12 170062785839953231923868191581180399172183636379828603459453993013342125239400002982609158144 169184972647458486203191098989084236566534392974277620759685734246062448444737937903775399963 0 [4159668223, 1048573, 524221, 149503, 131071, 71, 127, 143743, 12534271] 4159668224 kernel_std_51

private lemma valid_std_52 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 40883738000724076960390817837778688950598295692302935807279901228329821056276627456 40672708393420944765380414088156048729786974881596853922858100562041495405278609381 0 [12534271, 143743, 127, 126943, 71, 131071, 149503, 524221, 1048573] 12534272 :=
  checkGrahamMersCut_sound compTree skip_std_52 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ hs => skip_step hs (valid_of_match valid_std_51) fun hs => Bool.noConfusion hs) 13 40883738000724076960390817837778688950598295692302935807279901228329821056276627456 40672708393420944765380414088156048729786974881596853922858100562041495405278609381 0 [12534271, 143743, 127, 126943, 71, 131071, 149503, 524221, 1048573] 12534272 kernel_std_52

private lemma valid_std_53 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 3261756087686949585934533560288039780100375649443616335059579146545552949248 3244920138827455124065884173731048956081049698191211433266290521566152144411 0 [1048573, 524221, 149503, 131071, 24481, 71, 126943, 127, 143743] 1048574 :=
  checkGrahamMersCut_sound compTree skip_std_53 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ hs => skip_step hs (valid_of_match valid_std_52) fun hs => Bool.noConfusion hs) 17 3261756087686949585934533560288039780100375649443616335059579146545552949248 3244920138827455124065884173731048956081049698191211433266290521566152144411 0 [1048573, 524221, 149503, 131071, 24481, 71, 126943, 127, 143743] 1048574 kernel_std_53

private lemma valid_std_54 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 11317936059465363405662381661224961100471226474374713311232 11259570854997034305834101462969476836095891297728538298941 0 [262111, 143743, 127, 126943, 71, 24481, 131071, 149503] 262112 :=
  checkGrahamMersCut_sound compTree skip_std_54 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ hs => skip_step hs (valid_of_match valid_std_53) fun hs => Bool.noConfusion hs) 17 11317936059465363405662381661224961100471226474374713311232 11259570854997034305834101462969476836095891297728538298941 0 [262111, 143743, 127, 126943, 71, 24481, 131071, 149503] 262112 kernel_std_54

private lemma valid_std_55 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 15329495673372609708060582295464050688 15250825991320810929519371319075617309 0 [127, 126943, 1123, 71, 73, 8191, 24481] 126944 :=
  checkGrahamMersCut_sound compTree skip_std_55 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ hs => skip_step hs (valid_of_match valid_std_54) fun hs => Bool.noConfusion hs) 17 15329495673372609708060582295464050688 15250825991320810929519371319075617309 0 [127, 126943, 1123, 71, 73, 8191, 24481] 126944 kernel_std_55

private lemma valid_std_56 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 626076604679313628681844778772302957379584 622846936515813415050165154400601930876503 0 [143743, 24481, 8191, 3967, 73, 36067] 143744 :=
  checkGrahamMersCut_sound compTree skip_std_56 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 14 626076604679313628681844778772302957379584 622846936515813415050165154400601930876503 0 [143743, 24481, 8191, 3967, 73, 36067] 143744 kernel_std_56

private lemma valid_std_57 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 4355497305482758436399743841637236736 4333059255169388527094642204494145321 0 [36067, 1123, 73, 3967, 8191, 24481] 36068 :=
  checkGrahamMersCut_sound compTree skip_std_57 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ hs => skip_step hs (valid_of_match valid_std_56) fun hs => Bool.noConfusion hs) 14 4355497305482758436399743841637236736 4333059255169388527094642204494145321 0 [36067, 1123, 73, 3967, 8191, 24481] 36068 kernel_std_57

private lemma valid_std_58 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 11257073750041376656745394648988095048552779471429548650524286872715264 11198970822784026492359268838984838224391443827891604318922408111535053 0 [1048573, 524221, 131071, 74167, 1123, 71, 24481, 126943] 1048574 :=
  checkGrahamMersCut_sound compTree skip_std_58 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 13 11257073750041376656745394648988095048552779471429548650524286872715264 11198970822784026492359268838984838224391443827891604318922408111535053 0 [1048573, 524221, 131071, 74167, 1123, 71, 24481, 126943] 1048574 kernel_std_58

private lemma valid_std_59 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 21421214374009565098232137987762180083082413276659712 21310684320694205594457169634481033537163244816736059 0 [143743, 126943, 24481, 8191, 71, 74167, 131071] 143744 :=
  checkGrahamMersCut_sound compTree skip_std_59 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 15 21421214374009565098232137987762180083082413276659712 21310684320694205594457169634481033537163244816736059 0 [143743, 126943, 24481, 8191, 71, 74167, 131071] 143744 kernel_std_59

private lemma valid_std_60 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 1136958035102699716827437267689977711427584 1131108011298290584209663212621881308956603 0 [126943, 24481, 8191, 71, 1123, 74167] 126944 :=
  checkGrahamMersCut_sound compTree skip_std_60 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ hs => skip_step hs (valid_of_match valid_std_58) fun hs => skip_step hs (valid_of_match valid_std_59) fun hs => Bool.noConfusion hs) 20 1136958035102699716827437267689977711427584 1131108011298290584209663212621881308956603 0 [126943, 24481, 8191, 71, 1123, 74167] 126944 kernel_std_60

private lemma valid_std_61 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 8956374740851869460765670434916007936 8910361432282918981036080860085875621 0 [74167, 1123, 71, 3967, 8191, 24481] 74168 :=
  checkGrahamMersCut_sound compTree skip_std_61 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ hs => skip_step hs (valid_of_match valid_std_60) fun hs => Bool.noConfusion hs) 20 8956374740851869460765670434916007936 8910361432282918981036080860085875621 0 [74167, 1123, 71, 3967, 8191, 24481] 74168 kernel_std_61

private lemma valid_std_62 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 483031751744788558988548723703808 480571381349998350816089807314421 0 [127, 97927, 8191, 3967, 73, 71, 1123] 97928 :=
  checkGrahamMersCut_sound compTree skip_std_62 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 11 483031751744788558988548723703808 480571381349998350816089807314421 0 [127, 97927, 8191, 3967, 73, 71, 1123] 97928 kernel_std_62

private lemma valid_std_63 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 365835092755978656186817679720448 363970484550586944203099581719941 0 [74167, 8191, 3967, 71, 1123, 12241] 74168 :=
  checkGrahamMersCut_sound compTree skip_std_63 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 10 365835092755978656186817679720448 363970484550586944203099581719941 0 [74167, 8191, 3967, 71, 1123, 12241] 74168 kernel_std_63

private lemma valid_std_64 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 177906106751195099926466131918848 176996824278803501780754144213641 0 [36067, 8191, 3967, 73, 1123, 12241] 36068 :=
  checkGrahamMersCut_sound compTree skip_std_64 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 14 177906106751195099926466131918848 176996824278803501780754144213641 0 [36067, 8191, 3967, 73, 1123, 12241] 36068 kernel_std_64

private lemma valid_std_65 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 477926848089151760041055342297088 475481542486292322711474480233747 0 [127, 126943, 8191, 71, 1123, 6121, 9343] 126944 :=
  checkGrahamMersCut_sound compTree skip_std_65 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 11 477926848089151760041055342297088 475481542486292322711474480233747 0 [127, 126943, 8191, 71, 1123, 6121, 9343] 126944 kernel_std_65

private lemma valid_std_66 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 178546830000426367397434948842571414980424766788105660268544 177625273741198703725939542805566264334981855727130007585547 0 [1048573, 143743, 126943, 9343, 6121, 8191, 36067, 131071] 1048574 :=
  checkGrahamMersCut_sound compTree skip_std_66 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 14 178546830000426367397434948842571414980424766788105660268544 177625273741198703725939542805566264334981855727130007585547 0 [1048573, 143743, 126943, 9343, 6121, 8191, 36067, 131071] 1048574 kernel_std_66

private lemma valid_std_67 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 324775411267415643195018542796487866054095142912 323100031396417230017930249811955110339386807897 0 [143743, 126943, 9343, 6121, 8191, 36067, 131071] 143744 :=
  checkGrahamMersCut_sound compTree skip_std_67 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ hs => skip_step hs (valid_of_match valid_std_66) fun hs => Bool.noConfusion hs) 18 324775411267415643195018542796487866054095142912 323100031396417230017930249811955110339386807897 0 [143743, 126943, 9343, 6121, 8191, 36067, 131071] 143744 kernel_std_67

private lemma valid_std_68 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 135791101248420765701102723137536 135093646698542693990489826761543 0 [36067, 8191, 3967, 1123, 6121, 9343] 36068 :=
  checkGrahamMersCut_sound compTree skip_std_68 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ hs => skip_step hs (valid_of_match valid_std_67) fun hs => Bool.noConfusion hs) 19 135791101248420765701102723137536 135093646698542693990489826761543 0 [36067, 8191, 3967, 1123, 6121, 9343] 36068 kernel_std_68

private lemma valid_std_69 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 8689410618242070933085898512320415936806912 8644669024738848221754516032966784932841737 0 [144271, 131071, 7933, 73, 6121, 8191, 143743] 144272 :=
  checkGrahamMersCut_sound compTree skip_std_69 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 16 8689410618242070933085898512320415936806912 8644669024738848221754516032966784932841737 0 [144271, 131071, 7933, 73, 6121, 8191, 143743] 144272 kernel_std_69

private lemma valid_std_70 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 419004359968571406063390985027584 416852704582693170483895890757529 0 [127, 131071, 7933, 73, 71, 1123, 6121, 8191] 131072 :=
  checkGrahamMersCut_sound compTree skip_std_70 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ hs => skip_step hs (valid_of_match valid_std_69) fun hs => Bool.noConfusion hs) 18 419004359968571406063390985027584 416852704582693170483895890757529 0 [127, 131071, 7933, 73, 71, 1123, 6121, 8191] 131072 kernel_std_70

private lemma valid_std_71 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 3975564425577093830966710926513588513275904 3955060481213825567793748253268932342775281 0 [149503, 127, 63463, 71, 1123, 6121, 8191, 131071] 149504 :=
  checkGrahamMersCut_sound compTree skip_std_71 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 17 3975564425577093830966710926513588513275904 3955060481213825567793748253268932342775281 0 [149503, 127, 63463, 71, 1123, 6121, 8191, 131071] 149504 kernel_std_71

private lemma valid_std_72 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 2416179604487354979736692128685444975503719441795783499710464 2403708563981188967141172464811762739816236741390497042055047 0 [1149943, 524287, 131071, 6121, 71, 73, 63463, 127, 1048447] 1149944 :=
  checkGrahamMersCut_sound compTree skip_std_72 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 12 2416179604487354979736692128685444975503719441795783499710464 2403708563981188967141172464811762739816236741390497042055047 0 [1149943, 524287, 131071, 6121, 71, 73, 63463, 127, 1048447] 1149944 kernel_std_72

private lemma valid_std_73 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 2101128058833608401571460983043909073401591244265619456 2090284965412363018985438812890519564722979087998706929 0 [1048447, 143743, 127, 63463, 73, 71, 6121, 131071, 524287] 1048448 :=
  checkGrahamMersCut_sound compTree skip_std_73 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ hs => skip_step hs (valid_of_match valid_std_72) fun hs => Bool.noConfusion hs) 16 2101128058833608401571460983043909073401591244265619456 2090284965412363018985438812890519564722979087998706929 0 [1048447, 143743, 127, 63463, 73, 71, 6121, 131071, 524287] 1048448 kernel_std_73

private lemma valid_std_74 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 2101380567432425924861693788184329516326036329283452928 2090536171153465771666682753013791609437833625581520211 0 [1048573, 143743, 127, 63463, 73, 71, 6121, 8191, 131071] 1048574 :=
  checkGrahamMersCut_sound compTree skip_std_74 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 16 2101380567432425924861693788184329516326036329283452928 2090536171153465771666682753013791609437833625581520211 0 [1048573, 143743, 127, 63463, 73, 71, 6121, 8191, 131071] 1048574 kernel_std_74

private lemma valid_std_75 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 2994801613192235668393090170265863600044110774272 2979351344602703062850056519117293377319254638607 0 [783487, 131071, 8191, 71, 73, 63463, 127, 143743] 783488 :=
  checkGrahamMersCut_sound compTree skip_std_75 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 15 2994801613192235668393090170265863600044110774272 2979351344602703062850056519117293377319254638607 0 [783487, 131071, 8191, 71, 73, 63463, 127, 143743] 783488 kernel_std_75

private lemma valid_std_76 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 3822396275619072236451726344584554709254144 3802681275634060377326052020157696780315761 0 [143743, 127, 63463, 73, 71, 6121, 8191, 131071] 143744 :=
  checkGrahamMersCut_sound compTree skip_std_76 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ hs => skip_step hs (valid_of_match valid_std_73) fun hs => skip_step hs (valid_of_match valid_std_74) fun hs => skip_step hs (valid_of_match valid_std_75) fun hs => Bool.noConfusion hs) 17 3822396275619072236451726344584554709254144 3802681275634060377326052020157696780315761 0 [143743, 127, 63463, 73, 71, 6121, 8191, 131071] 143744 kernel_std_76

private lemma valid_std_77 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 29162569241478517428983507877994954752 29012377075280270825171487363014677391 0 [143743, 8191, 6121, 71, 73, 63463, 127] 143744 :=
  checkGrahamMersCut_sound compTree skip_std_77 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 18 29162569241478517428983507877994954752 29012377075280270825171487363014677391 0 [143743, 8191, 6121, 71, 73, 63463, 127] 143744 kernel_std_77

private lemma valid_std_78 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 202878514870036435809379924574208 201835060317930409308081001252337 0 [127, 63463, 73, 71, 1123, 6121, 8191] 63464 :=
  checkGrahamMersCut_sound compTree skip_std_78 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ hs => skip_step hs (valid_of_match valid_std_71) fun hs => skip_step hs (valid_of_match valid_std_76) fun hs => skip_step hs (valid_of_match valid_std_77) fun hs => Bool.noConfusion hs) 16 202878514870036435809379924574208 201835060317930409308081001252337 0 [127, 63463, 73, 71, 1123, 6121, 8191] 63464 kernel_std_78

private lemma valid_std_79 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 459513570551470399423035230650368 457154201271296201332610928620057 0 [127, 143743, 7933, 73, 71, 6121, 8191] 143744 :=
  checkGrahamMersCut_sound compTree skip_std_79 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 12 459513570551470399423035230650368 457154201271296201332610928620057 0 [127, 143743, 7933, 73, 71, 6121, 8191] 143744 kernel_std_79

private lemma valid_std_80 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 1834962117755204128130370257548869842561737160688402432 1825496164331424215295551473644154892729553583444062881 0 [783487, 143743, 74167, 7933, 71, 8191, 131071, 524287] 783488 :=
  checkGrahamMersCut_sound compTree skip_std_80 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 16 1834962117755204128130370257548869842561737160688402432 1825496164331424215295551473644154892729553583444062881 0 [783487, 143743, 74167, 7933, 71, 8191, 131071, 524287] 783488 kernel_std_80

private lemma valid_std_81 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 34081202500661456584407676986876493824 33905755645688225364235754742963767519 0 [143743, 8191, 6121, 71, 7933, 74167] 143744 :=
  checkGrahamMersCut_sound compTree skip_std_81 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 13 34081202500661456584407676986876493824 33905755645688225364235754742963767519 0 [143743, 8191, 6121, 71, 7933, 74167] 143744 kernel_std_81

private lemma valid_std_82 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 237096522294227630957867298717696 235877612445045848244684991568033 0 [74167, 7933, 71, 1123, 6121, 8191] 74168 :=
  checkGrahamMersCut_sound compTree skip_std_82 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ hs => skip_step hs (valid_of_match valid_std_80) fun hs => skip_step hs (valid_of_match valid_std_81) fun hs => Bool.noConfusion hs) 21 237096522294227630957867298717696 235877612445045848244684991568033 0 [74167, 7933, 71, 1123, 6121, 8191] 74168 kernel_std_82

private lemma valid_std_83 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 115300363581439464369921768554496 114705972306490334092535138146133 0 [36067, 7933, 73, 1123, 6121, 8191] 36068 :=
  checkGrahamMersCut_sound compTree skip_std_83 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 13 115300363581439464369921768554496 114705972306490334092535138146133 0 [36067, 7933, 73, 1123, 6121, 8191] 36068 kernel_std_83

private lemma valid_std_84 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 461201454325757857479687074217984 458833430299987994284640721864329 0 [144271, 7933, 73, 1123, 6121, 8191] 144272 :=
  checkGrahamMersCut_sound compTree skip_std_84 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 10 461201454325757857479687074217984 458833430299987994284640721864329 0 [144271, 7933, 73, 1123, 6121, 8191] 144272 kernel_std_84

private lemma valid_std_85 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 303178561894407476462210575761408 301631421481111725105630513530687 0 [127, 63463, 73, 71, 1123, 12241] 63464 :=
  checkGrahamMersCut_sound compTree skip_std_85 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 9 303178561894407476462210575761408 301631421481111725105630513530687 0 [127, 63463, 73, 71, 1123, 12241] 63464 kernel_std_85

private lemma valid_std_86 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 99040368479687000535966054088704 98531758642436178137888630792819 0 [127, 20731, 7933, 1123, 12241] 37796 :=
  checkGrahamMersCut_sound compTree skip_std_86 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 13 99040368479687000535966054088704 98531758642436178137888630792819 0 [127, 20731, 7933, 1123, 12241] 37796 kernel_std_86

private lemma valid_std_87 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 15329495673372609708060582295464050688 15250769229195600751128016255318625399 0 [127, 131071, 1123, 71, 73, 7933, 24481] 131072 :=
  checkGrahamMersCut_sound compTree skip_std_87 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 15 15329495673372609708060582295464050688 15250769229195600751128016255318625399 0 [127, 131071, 1123, 71, 73, 7933, 24481] 131072 kernel_std_87

private lemma valid_std_88 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 7422417552298883838747839315790790656 7384238829279096142310940601744748447 0 [127, 63463, 1123, 71, 73, 24481] 63464 :=
  checkGrahamMersCut_sound compTree skip_std_88 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 15 7422417552298883838747839315790790656 7384238829279096142310940601744748447 0 [127, 63463, 1123, 71, 73, 24481] 63464 kernel_std_88

private lemma valid_std_89 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 8674301415273282751674173490066358272 8629702996252032264260679949097943023 0 [74167, 1123, 71, 7933, 24481] 74168 :=
  checkGrahamMersCut_sound compTree skip_std_89 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 17 8674301415273282751674173490066358272 8629702996252032264260679949097943023 0 [74167, 1123, 71, 7933, 24481] 74168 kernel_std_89

private lemma valid_std_90 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 172303106807126699562571080400896 171421780857495809989833063856283 0 [36067, 7933, 73, 1123, 12241] 36068 :=
  checkGrahamMersCut_sound compTree skip_std_90 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 14 172303106807126699562571080400896 171421780857495809989833063856283 0 [36067, 7933, 73, 1123, 12241] 36068 kernel_std_90

private lemma valid_std_91 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 231408306023635309595073976467456 230221580826568650246050640300401 0 [127, 63463, 71, 1123, 6121, 9343] 63464 :=
  checkGrahamMersCut_sound compTree skip_std_91 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 10 231408306023635309595073976467456 230221580826568650246050640300401 0 [127, 63463, 71, 1123, 6121, 9343] 63464 kernel_std_91

private lemma valid_std_92 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 131514477210079389046942017257472 130838468960998558347766548125909 0 [36067, 7933, 1123, 6121, 9343] 36068 :=
  checkGrahamMersCut_sound compTree skip_std_92 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 14 131514477210079389046942017257472 130838468960998558347766548125909 0 [36067, 7933, 1123, 6121, 9343] 36068 kernel_std_92

private lemma valid_std_93 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 4967989114066271341518457819367473152 4942470103900329264881606899839921833 0 [36067, 1123, 3967, 9343, 24481] 36068 :=
  checkGrahamMersCut_sound compTree skip_std_93 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 13 4967989114066271341518457819367473152 4942470103900329264881606899839921833 0 [36067, 1123, 3967, 9343, 24481] 36068 kernel_std_93

private lemma valid_std_94 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 79930962363162407434177644331008 79520735888007082059740313712877 0 [127, 16381, 71, 1123, 3061, 7933, 9343] 33791 :=
  checkGrahamMersCut_sound compTree skip_std_94 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 11 79930962363162407434177644331008 79520735888007082059740313712877 0 [127, 16381, 71, 1123, 3061, 7933, 9343] 33791 kernel_std_94

private lemma valid_std_95 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 41013214572161842956475150108662901506048 40801851305692640973978369982482308653061 0 [127, 24481, 8803, 1123, 9343, 16381] 121912 :=
  checkGrahamMersCut_sound compTree skip_std_95 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 10 41013214572161842956475150108662901506048 40801851305692640973978369982482308653061 0 [127, 24481, 8803, 1123, 9343, 16381] 121912 kernel_std_95

private lemma valid_std_96 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 117977069807610719237268440946510749761536 117372197806494540881111014634874050172563 0 [127, 70423, 12241, 1123, 9343, 16381] 70424 :=
  checkGrahamMersCut_sound compTree skip_std_96 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 10 117977069807610719237268440946510749761536 117372197806494540881111014634874050172563 0 [127, 70423, 12241, 1123, 9343, 16381] 70424 kernel_std_96

private lemma valid_std_97 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 422839024615114728175338258432 420664613541930433545553878179 0 [127, 24571, 9343, 7927, 281, 283, 16381] 51567 :=
  checkGrahamMersCut_sound compTree skip_std_97 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 9 422839024615114728175338258432 420664613541930433545553878179 0 [127, 24571, 9343, 7927, 281, 283, 16381] 51567 kernel_std_97

private lemma valid_std_98 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 1010736815376603021312 1005553164260911433171 0 [127, 16381, 7927, 73, 283, 3371] 30043 :=
  checkGrahamMersCut_sound compTree skip_std_98 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 9 1010736815376603021312 1005553164260911433171 0 [127, 16381, 7927, 73, 283, 3371] 30043 kernel_std_98

private lemma valid_std_99 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 44184186516605987979264 43957345781789603746823 0 [127, 131071, 11887, 73, 281, 283, 16381] 131072 :=
  checkGrahamMersCut_sound compTree skip_std_99 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 9 44184186516605987979264 43957345781789603746823 0 [127, 131071, 11887, 73, 281, 283, 16381] 131072 kernel_std_99

private lemma valid_std_100 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 27659613586887775617024 27517484254652965011563 0 [127, 82051, 11887, 283, 16381] 82052 :=
  checkGrahamMersCut_sound compTree skip_std_100 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 10 27659613586887775617024 27517484254652965011563 0 [127, 82051, 11887, 283, 16381] 82052 kernel_std_100

private lemma valid_std_101 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 24231320916646359465984 24106766349084225396353 0 [71881, 11887, 73, 281, 16381] 71882 :=
  checkGrahamMersCut_sound compTree skip_std_101 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 10 24231320916646359465984 24106766349084225396353 0 [71881, 11887, 73, 281, 16381] 71882 kernel_std_101

private lemma valid_std_102 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 35165146103793831641088 34985053196799907841249 0 [71881, 73, 281, 8191, 23773] 71882 :=
  checkGrahamMersCut_sound compTree skip_std_102 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 9 35165146103793831641088 34985053196799907841249 0 [71881, 73, 281, 8191, 23773] 71882 kernel_std_102

private lemma valid_std_103 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 264960399906963456 263596072055850857 0 [127, 16381, 283, 281, 743, 9343] 79432 :=
  checkGrahamMersCut_sound compTree skip_std_103 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 16 264960399906963456 263596072055850857 0 [127, 16381, 283, 281, 743, 9343] 79432 kernel_std_103

private lemma valid_std_104 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 581998958012792832 579017344056116753 0 [127, 131071, 1697, 73, 31, 1123, 8191] 131072 :=
  checkGrahamMersCut_sound compTree skip_std_104 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 13 581998958012792832 579017344056116753 0 [127, 131071, 1697, 73, 31, 1123, 8191] 131072 kernel_std_104

private lemma valid_std_105 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 281905745287446528 280459248209677841 0 [127, 63487, 1697, 73, 1123, 8191] 63488 :=
  checkGrahamMersCut_sound compTree skip_std_105 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 15 281905745287446528 280459248209677841 0 [127, 63487, 1697, 73, 1123, 8191] 63488 kernel_std_105

private lemma valid_std_106 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 638266435398795264 634996987027324049 0 [127, 143743, 1697, 73, 31, 8191] 143744 :=
  checkGrahamMersCut_sound compTree skip_std_106 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 10 638266435398795264 634996987027324049 0 [127, 143743, 1697, 73, 31, 8191] 143744 kernel_std_106

private lemma valid_std_107 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 329328145735876608 327639060941093081 0 [74167, 1697, 31, 1123, 8191] 74168 :=
  checkGrahamMersCut_sound compTree skip_std_107 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 16 329328145735876608 327639060941093081 0 [74167, 1697, 31, 1123, 8191] 74168 kernel_std_107

private lemma valid_std_108 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 12956579900192082990599813340363045735506116608 12889717068942247316375754074108552159899710209 0 [786271, 131071, 16381, 3967, 283, 1123, 9343, 127, 524287] 786272 :=
  checkGrahamMersCut_sound compTree skip_std_108 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 15 12956579900192082990599813340363045735506116608 12889717068942247316375754074108552159899710209 0 [786271, 131071, 16381, 3967, 283, 1123, 9343, 127, 524287] 786272 kernel_std_108

private lemma valid_std_109 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 16478495864270993995207527853418468081664 16393478926403552104014715122532246718879 0 [524287, 127, 24571, 9343, 1123, 283, 3967, 16381, 131071] 524288 :=
  checkGrahamMersCut_sound compTree skip_std_109 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ hs => skip_step hs (valid_of_match valid_std_108) fun hs => Bool.noConfusion hs) 16 16478495864270993995207527853418468081664 16393478926403552104014715122532246718879 0 [524287, 127, 24571, 9343, 1123, 283, 3967, 16381, 131071] 524288 kernel_std_109

private lemma valid_std_110 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 239793674907865264616084865024 238558790705487918776222452127 0 [127, 24571, 9343, 1123, 283, 3967, 16381] 83440 :=
  checkGrahamMersCut_sound compTree skip_std_110 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ hs => skip_step hs (valid_of_match valid_std_109) fun hs => Bool.noConfusion hs) 16 239793674907865264616084865024 238558790705487918776222452127 0 [127, 24571, 9343, 1123, 283, 3967, 16381] 83440 kernel_std_110

private lemma valid_std_111 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 32100892173779486348673024 31937718291950196482561381 0 [127, 63463, 283, 73, 1123, 6143, 8191] 63464 :=
  checkGrahamMersCut_sound compTree skip_std_111 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 8 32100892173779486348673024 31937718291950196482561381 0 [127, 63463, 283, 73, 1123, 6143, 8191] 63464 kernel_std_111

private lemma valid_std_112 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 1629071307064602379901724524544 1620737693378099703386019252767 0 [127, 131071, 8191, 1123, 73, 283, 7933, 24571] 131072 :=
  checkGrahamMersCut_sound compTree skip_std_112 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 9 1629071307064602379901724524544 1620737693378099703386019252767 0 [127, 131071, 8191, 1123, 73, 283, 7933, 24571] 131072 kernel_std_112

private lemma valid_std_113 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 58502466629143116255887934099554304 58201935895128914437591254869430017 0 [74167, 24571, 283, 1123, 8191, 63463] 74168 :=
  checkGrahamMersCut_sound compTree skip_std_113 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 21 58502466629143116255887934099554304 58201935895128914437591254869430017 0 [74167, 24571, 283, 1123, 8191, 63463] 74168 kernel_std_113

private lemma valid_std_114 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 788783122494109538559593545728 784741676151508277773015692551 0 [127, 63463, 8191, 1123, 73, 283, 24571] 63464 :=
  checkGrahamMersCut_sound compTree skip_std_114 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ hs => skip_step hs (valid_of_match valid_std_113) fun hs => Bool.noConfusion hs) 18 788783122494109538559593545728 784741676151508277773015692551 0 [127, 63463, 8191, 1123, 73, 283, 24571] 63464 kernel_std_114

private lemma valid_std_115 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 921821294421138224125298343936 917100293007404541821080863959 0 [74167, 8191, 1123, 283, 7933, 24571] 74168 :=
  checkGrahamMersCut_sound compTree skip_std_115 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 13 921821294421138224125298343936 917100293007404541821080863959 0 [74167, 8191, 1123, 283, 7933, 24571] 74168 kernel_std_115

private lemma valid_std_116 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 893408994250623689820066545664 888833122030893063904986228137 0 [71881, 8191, 1123, 73, 7933, 24571] 71882 :=
  checkGrahamMersCut_sound compTree skip_std_116 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 13 893408994250623689820066545664 888833122030893063904986228137 0 [71881, 8191, 1123, 73, 7933, 24571] 71882 kernel_std_116

private lemma valid_std_117 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 1086091736624300675059012337664 1080513782720550699652695510137 0 [127, 131071, 6143, 1123, 73, 283, 7933, 16381] 131072 :=
  checkGrahamMersCut_sound compTree skip_std_117 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 11 1086091736624300675059012337664 1080513782720550699652695510137 0 [127, 131071, 6143, 1123, 73, 283, 7933, 16381] 131072 kernel_std_117

private lemma valid_std_118 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 18641227790132541749616498193121682365297046754041457016832 18545011426841983702274859814766217211343631173403131683979 0 [3120643, 524287, 131071, 16381, 283, 73, 63463, 1149943] 3120644 :=
  checkGrahamMersCut_sound compTree skip_std_118 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 12 18641227790132541749616498193121682365297046754041457016832 18545011426841983702274859814766217211343631173403131683979 0 [3120643, 524287, 131071, 16381, 283, 73, 63463, 1149943] 3120644 kernel_std_118

private lemma valid_std_119 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 54953655485645617910096107807729242513267855828432067756032 54670024753464008306742158806667039511759538901393900635679 0 [9199543, 524287, 131071, 16381, 283, 73, 6143, 63463, 127] 9199544 :=
  checkGrahamMersCut_sound compTree skip_std_119 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 9 54953655485645617910096107807729242513267855828432067756032 54670024753464008306742158806667039511759538901393900635679 0 [9199543, 524287, 131071, 16381, 283, 73, 6143, 63463, 127] 9199544 kernel_std_119

private lemma valid_std_120 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 5446941100952819541750994391682238450680814305804288 5418828092931487335026525822028747218060397090276083 0 [1048573, 143743, 127, 63463, 6143, 73, 283, 16381, 131071] 1048574 :=
  checkGrahamMersCut_sound compTree skip_std_120 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 15 5446941100952819541750994391682238450680814305804288 5418828092931487335026525822028747218060397090276083 0 [1048573, 143743, 127, 63463, 6143, 73, 283, 16381, 131071] 1048574 kernel_std_120

private lemma valid_std_121 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 5194617738903329227837991779008671253226586112 5167811962478041428709804488603795079656253871 0 [524287, 131071, 16381, 283, 73, 6143, 63463, 127, 143743] 524288 :=
  checkGrahamMersCut_sound compTree skip_std_121 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ hs => skip_step hs (valid_of_match valid_std_118) fun hs => skip_step hs (valid_of_match valid_std_119) fun hs => skip_step hs (valid_of_match valid_std_120) fun hs => Bool.noConfusion hs) 15 5194617738903329227837991779008671253226586112 5167811962478041428709804488603795079656253871 0 [524287, 131071, 16381, 283, 73, 6143, 63463, 127, 143743] 524288 kernel_std_121

private lemma valid_std_122 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 525876815590855545363961479168 523171763340436168580837982161 0 [127, 63463, 6143, 1123, 73, 283, 16381] 63464 :=
  checkGrahamMersCut_sound compTree skip_std_122 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ hs => skip_step hs (valid_of_match valid_std_121) fun hs => Bool.noConfusion hs) 16 525876815590855545363961479168 523171763340436168580837982161 0 [127, 63463, 6143, 1123, 73, 283, 16381] 63464 kernel_std_122

private lemma valid_std_123 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 614572539687737521879400841216 611412636838317276446669880449 0 [74167, 6143, 1123, 283, 7933, 16381] 74168 :=
  checkGrahamMersCut_sound compTree skip_std_123 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 19 614572539687737521879400841216 611412636838317276446669880449 0 [74167, 6143, 1123, 283, 7933, 16381] 74168 kernel_std_123

private lemma valid_std_124 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 595630235382293557163939856384 592567472711247376168148606207 0 [71881, 6143, 1123, 73, 7933, 16381] 71882 :=
  checkGrahamMersCut_sound compTree skip_std_124 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 21 595630235382293557163939856384 592567472711247376168148606207 0 [71881, 6143, 1123, 73, 7933, 16381] 71882 kernel_std_124

private lemma valid_std_125 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 288405511157320474509214482432 286925433902842314840288728201 0 [127, 26947, 9343, 283, 3967, 16381] 33418 :=
  checkGrahamMersCut_sound compTree skip_std_125 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 12 288405511157320474509214482432 286925433902842314840288728201 0 [127, 26947, 9343, 283, 3967, 16381] 33418 kernel_std_125

private lemma valid_std_126 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 948688074122839627630173487104 943844262730979449922704345313 0 [127, 63463, 8191, 73, 283, 26947] 63464 :=
  checkGrahamMersCut_sound compTree skip_std_126 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 9 948688074122839627630173487104 943844262730979449922704345313 0 [127, 63463, 8191, 73, 283, 26947] 63464 kernel_std_126

private lemma valid_std_127 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 17645820222943403586046075919145771615784009728 17554745004399917930350250055030783596260523951 0 [1048573, 131071, 16381, 7933, 283, 73, 26947, 127] 1048574 :=
  checkGrahamMersCut_sound compTree skip_std_127 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 14 17645820222943403586046075919145771615784009728 17554745004399917930350250055030783596260523951 0 [1048573, 131071, 16381, 7933, 283, 73, 26947, 127] 1048574 kernel_std_127

private lemma valid_std_128 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 16828397636164356150396706306990037532672 16741557339736878529535139713716435189787 0 [524287, 127, 26947, 73, 283, 7933, 16381, 131071] 524288 :=
  checkGrahamMersCut_sound compTree skip_std_128 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ hs => skip_step hs (valid_of_match valid_std_127) fun hs => Bool.noConfusion hs) 14 16828397636164356150396706306990037532672 16741557339736878529535139713716435189787 0 [524287, 127, 26947, 73, 283, 7933, 16381, 131071] 524288 kernel_std_128

private lemma valid_std_129 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 244885415830712825851467005952 243624046575109502689501282331 0 [127, 26947, 73, 283, 7933, 16381] 91725 :=
  checkGrahamMersCut_sound compTree skip_std_129 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ hs => skip_step hs (valid_of_match valid_std_128) fun hs => Bool.noConfusion hs) 16 244885415830712825851467005952 243624046575109502689501282331 0 [127, 26947, 73, 283, 7933, 16381] 91725 kernel_std_129

private lemma valid_std_130 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 576718421785674587347391348736 573760079704463367691535973599 0 [127, 63463, 6737, 73, 283, 16381] 63464 :=
  checkGrahamMersCut_sound compTree skip_std_130 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 12 576718421785674587347391348736 573760079704463367691535973599 0 [127, 63463, 6737, 73, 283, 16381] 63464 kernel_std_130

private lemma valid_std_131 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 5224791467746363359363072 5197839340328429736837317 0 [127, 9343, 7933, 1123, 6791, 8191] 311556 :=
  checkGrahamMersCut_sound compTree skip_std_131 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 9 5224791467746363359363072 5197839340328429736837317 0 [127, 9343, 7933, 1123, 6791, 8191] 311556 kernel_std_131

private lemma valid_std_132 :
    StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 581340385985203591164066791424 578359017555738567610690336457 0 [127, 63463, 6791, 1123, 73, 16381] 63464 :=
  checkGrahamMersCut_sound compTree skip_std_132 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 11 581340385985203591164066791424 578359017555738567610690336457 0 [127, 63463, 6791, 1123, 73, 16381] 63464 kernel_std_132

private lemma hskip_root :
    ∀ n d v3 tops H, skip_root n d v3 tops H = true → StateValid 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608 n d v3 tops H :=
  (fun _ _ _ _ _ hs => skip_step hs (valid_of_match valid_std_0) fun hs => skip_step hs (valid_of_match valid_std_1) fun hs => skip_step hs (valid_of_match valid_std_2) fun hs => skip_step hs (valid_of_match valid_std_3) fun hs => skip_step hs (valid_of_match valid_std_4) fun hs => skip_step hs (valid_of_match valid_std_9) fun hs => skip_step hs (valid_of_match valid_std_10) fun hs => skip_step hs (valid_of_match valid_std_11) fun hs => skip_step hs (valid_of_match valid_std_12) fun hs => skip_step hs (valid_of_match valid_std_13) fun hs => skip_step hs (valid_of_match valid_std_14) fun hs => skip_step hs (valid_of_match valid_std_15) fun hs => skip_step hs (valid_of_match valid_std_16) fun hs => skip_step hs (valid_of_match valid_std_17) fun hs => skip_step hs (valid_of_match valid_std_20) fun hs => skip_step hs (valid_of_match valid_std_43) fun hs => skip_step hs (valid_of_match valid_std_44) fun hs => skip_step hs (valid_of_match valid_std_48) fun hs => skip_step hs (valid_of_match valid_std_49) fun hs => skip_step hs (valid_of_match valid_std_50) fun hs => skip_step hs (valid_of_match valid_std_55) fun hs => skip_step hs (valid_of_match valid_std_57) fun hs => skip_step hs (valid_of_match valid_std_61) fun hs => skip_step hs (valid_of_match valid_std_62) fun hs => skip_step hs (valid_of_match valid_std_63) fun hs => skip_step hs (valid_of_match valid_std_64) fun hs => skip_step hs (valid_of_match valid_std_65) fun hs => skip_step hs (valid_of_match valid_std_68) fun hs => skip_step hs (valid_of_match valid_std_70) fun hs => skip_step hs (valid_of_match valid_std_78) fun hs => skip_step hs (valid_of_match valid_std_79) fun hs => skip_step hs (valid_of_match valid_std_82) fun hs => skip_step hs (valid_of_match valid_std_83) fun hs => skip_step hs (valid_of_match valid_std_84) fun hs => skip_step hs (valid_of_match valid_std_85) fun hs => skip_step hs (valid_of_match valid_std_86) fun hs => skip_step hs (valid_of_match valid_std_87) fun hs => skip_step hs (valid_of_match valid_std_88) fun hs => skip_step hs (valid_of_match valid_std_89) fun hs => skip_step hs (valid_of_match valid_std_90) fun hs => skip_step hs (valid_of_match valid_std_91) fun hs => skip_step hs (valid_of_match valid_std_92) fun hs => skip_step hs (valid_of_match valid_std_93) fun hs => skip_step hs (valid_of_match valid_std_94) fun hs => skip_step hs (valid_of_match valid_std_95) fun hs => skip_step hs (valid_of_match valid_std_96) fun hs => skip_step hs (valid_of_match valid_std_97) fun hs => skip_step hs (valid_of_match valid_std_98) fun hs => skip_step hs (valid_of_match valid_std_99) fun hs => skip_step hs (valid_of_match valid_std_100) fun hs => skip_step hs (valid_of_match valid_std_101) fun hs => skip_step hs (valid_of_match valid_std_102) fun hs => skip_step hs (valid_of_match valid_std_103) fun hs => skip_step hs (valid_of_match valid_std_104) fun hs => skip_step hs (valid_of_match valid_std_105) fun hs => skip_step hs (valid_of_match valid_std_106) fun hs => skip_step hs (valid_of_match valid_std_107) fun hs => skip_step hs (valid_of_match valid_std_110) fun hs => skip_step hs (valid_of_match valid_std_111) fun hs => skip_step hs (valid_of_match valid_std_112) fun hs => skip_step hs (valid_of_match valid_std_114) fun hs => skip_step hs (valid_of_match valid_std_115) fun hs => skip_step hs (valid_of_match valid_std_116) fun hs => skip_step hs (valid_of_match valid_std_117) fun hs => skip_step hs (valid_of_match valid_std_122) fun hs => skip_step hs (valid_of_match valid_std_123) fun hs => skip_step hs (valid_of_match valid_std_124) fun hs => skip_step hs (valid_of_match valid_std_125) fun hs => skip_step hs (valid_of_match valid_std_126) fun hs => skip_step hs (valid_of_match valid_std_129) fun hs => skip_step hs (valid_of_match valid_std_130) fun hs => skip_step hs (valid_of_match valid_std_131) fun hs => skip_step hs (valid_of_match valid_std_132) fun hs => Bool.noConfusion hs)


/- ### Delayed `127`-Supplier Envelope & Soundness -/

private lemma rem_envelope_bound_mers127 {rem : Finset ℕ} {tops : List ℕ} {v3 H : ℕ}
    (hH : 5 ≤ H)
    (htops_nd : tops.Nodup)
    (hrem : ∀ p ∈ rem, p.Prime ∧ 5 ≤ p ∧ H ≤ p)
    (htops : ∀ t ∈ tops, t.Prime ∧ 5 ≤ t)
    (h127_min : ∀ p ∈ rem, p < 30000 → ¬ 127 ∣ p + 1)
    (huniq : ∀ q ∈ (127 :: tops).toFinset ∪ rem, (∑ p ∈ rem, (p + 1).factorization q) ≤ 1)
    (hclosed : ∀ p ∈ rem, ∀ l : ℕ, l.Prime → 3 < l → l ∣ p + 1 → l ∈ (127 :: tops).toFinset ∪ rem)
    (hv3 : (∑ p ∈ rem, (p + 1).factorization 3) ≤ v3) :
    (∏ p ∈ rem, (((p : ℚ) + 1) / (p : ℚ))) ≤
      ((((nextMers H : ℚ) - 1) / ((nextMers H : ℚ) - 5))) *
      ((30001 : ℚ) / (29999 : ℚ)) *
      (((H : ℚ) + 1) / ((H : ℚ) - 1)) ^ (tops.length + v3) := by
  classical
  have hpeel := forest_peel (fun p hp => ⟨(hrem p hp).1, (hrem p hp).2.1⟩)
    (fun q hq => huniq q (Finset.mem_union_right _ hq))
  let roots := rem.filter (fun p => ∀ q ∈ rem, ¬ q ∣ p + 1)
  let R_mers := roots.filter (fun p => ∀ l : ℕ, l.Prime → l ∣ p + 1 → l = 2)
  let R_127 := roots.filter (fun p => 127 ∣ p + 1)
  let R_top := roots.filter (fun p => ∃ t ∈ tops.toFinset, t ∣ p + 1)
  let R_3 := roots.filter (fun p => 3 ∣ p + 1)
  have hcover : roots ⊆ R_mers ∪ (R_127 ∪ (R_top ∪ R_3)) := by
    intro p hp
    by_cases hm : ∀ l : ℕ, l.Prime → l ∣ p + 1 → l = 2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hm⟩)
    · apply Finset.mem_union_right
      push Not at hm
      obtain ⟨l, hlpr, hld, hl2⟩ := hm
      by_cases hl3 : l = 3
      · subst hl3
        exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, hld⟩))
      · have hlgt3 : 3 < l := by have := hlpr.two_le; omega
        have hpR := (Finset.mem_filter.mp hp).1
        have hlU := hclosed p hpR l hlpr hlgt3 hld
        rcases Finset.mem_union.mp hlU with hlt | hlR
        · rw [List.toFinset_cons, Finset.mem_insert] at hlt
          rcases hlt with rfl | hlt'
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hld⟩)
          · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, l, hlt', hld⟩))
        · exfalso; exact (Finset.mem_filter.mp hp).2 l hlR hld
  have hge1 : ∀ p ∈ R_mers ∪ (R_127 ∪ (R_top ∪ R_3)), (1 : ℚ) ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    have hp_roots : p ∈ roots := by
      rcases Finset.mem_union.mp hp with h1 | h2
      · exact (Finset.mem_filter.mp h1).1
      · rcases Finset.mem_union.mp h2 with h3 | h4
        · exact (Finset.mem_filter.mp h3).1
        · rcases Finset.mem_union.mp h4 with h5 | h6
          · exact (Finset.mem_filter.mp h5).1
          · exact (Finset.mem_filter.mp h6).1
    have hp5 : (5 : ℚ) ≤ p := by exact_mod_cast (hrem p (Finset.mem_filter.mp hp_roots).1).2.1
    rw [one_le_div (by linarith)]; linarith
  have hsub_prod : (∏ p ∈ roots, (((p : ℚ) + 1) / ((p : ℚ) - 1))) ≤
      (∏ p ∈ R_mers, (((p : ℚ) + 1) / ((p : ℚ) - 1))) *
      (∏ p ∈ R_127, (((p : ℚ) + 1) / ((p : ℚ) - 1))) *
      (∏ p ∈ R_top, (((p : ℚ) + 1) / ((p : ℚ) - 1))) *
      (∏ p ∈ R_3, (((p : ℚ) + 1) / ((p : ℚ) - 1))) := by
    have h1 := Finset.prod_le_prod_of_subset_of_one_le hcover
      (fun p hp => zero_le_one.trans (hge1 p (hcover hp)))
      (fun p hp _ => hge1 p hp)
    have prod_union_le : ∀ A B : Finset ℕ,
        (∀ x ∈ A, (1 : ℚ) ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1)) →
        (∀ x ∈ B, (1 : ℚ) ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1)) →
        (∏ x ∈ A ∪ B, (((x : ℚ) + 1) / ((x : ℚ) - 1))) ≤
          (∏ x ∈ A, (((x : ℚ) + 1) / ((x : ℚ) - 1))) * (∏ x ∈ B, (((x : ℚ) + 1) / ((x : ℚ) - 1))) := by
      intro A B hA hB
      have hui := Finset.prod_union_inter (s₁ := A) (s₂ := B) (f := fun x => (((x : ℚ) + 1) / ((x : ℚ) - 1)))
      have hI : 1 ≤ ∏ x ∈ A ∩ B, (((x : ℚ) + 1) / ((x : ℚ) - 1)) :=
        Finset.one_le_prod fun x hx => hA x (Finset.mem_inter.mp hx).1
      have hU : 0 ≤ ∏ x ∈ A ∪ B, (((x : ℚ) + 1) / ((x : ℚ) - 1)) :=
        Finset.prod_nonneg fun x hx => by
          rcases Finset.mem_union.mp hx with hxa | hxb
          · exact zero_le_one.trans (hA x hxa)
          · exact zero_le_one.trans (hB x hxb)
      nlinarith
    have h2 := prod_union_le R_mers (R_127 ∪ (R_top ∪ R_3))
      (fun p hp => hge1 p (Finset.mem_union_left _ hp))
      (fun p hp => hge1 p (Finset.mem_union_right _ hp))
    have h3 := prod_union_le R_127 (R_top ∪ R_3)
      (fun p hp => hge1 p (Finset.mem_union_right _ (Finset.mem_union_left _ hp)))
      (fun p hp => hge1 p (Finset.mem_union_right _ (Finset.mem_union_right _ hp)))
    have h4 := prod_union_le R_top R_3
      (fun p hp => hge1 p (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ hp))))
      (fun p hp => hge1 p (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ hp))))
    have hnn_m : (0 : ℚ) ≤ ∏ p ∈ R_mers, (((p : ℚ) + 1) / ((p : ℚ) - 1)) :=
      Finset.prod_nonneg fun p hp => zero_le_one.trans (hge1 p (Finset.mem_union_left _ hp))
    have hnn_127 : (0 : ℚ) ≤ ∏ p ∈ R_127, (((p : ℚ) + 1) / ((p : ℚ) - 1)) :=
      Finset.prod_nonneg fun p hp => zero_le_one.trans (hge1 p (Finset.mem_union_right _ (Finset.mem_union_left _ hp)))
    have hstep := h1.trans (h2.trans (mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left h4 hnn_127)) hnn_m))
    linarith [show (∏ p ∈ R_mers, (((p : ℚ) + 1) / ((p : ℚ) - 1))) *
      ((∏ p ∈ R_127, (((p : ℚ) + 1) / ((p : ℚ) - 1))) *
        ((∏ p ∈ R_top, (((p : ℚ) + 1) / ((p : ℚ) - 1))) *
         (∏ p ∈ R_3, (((p : ℚ) + 1) / ((p : ℚ) - 1))))) =
      (∏ p ∈ R_mers, (((p : ℚ) + 1) / ((p : ℚ) - 1))) *
      (∏ p ∈ R_127, (((p : ℚ) + 1) / ((p : ℚ) - 1))) *
      (∏ p ∈ R_top, (((p : ℚ) + 1) / ((p : ℚ) - 1))) *
      (∏ p ∈ R_3, (((p : ℚ) + 1) / ((p : ℚ) - 1))) by ring]
  have hM7 : 7 ≤ nextMers H := nextMers_ge7 H
  have hmers : (∏ p ∈ R_mers, (((p : ℚ) + 1) / ((p : ℚ) - 1))) ≤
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
  have h127_card : R_127.card ≤ 1 := by
    have hsum1 : R_127.card ≤ ∑ p ∈ R_127, (p + 1).factorization 127 := by
      calc R_127.card = ∑ _p ∈ R_127, (1 : ℕ) := by simp
        _ ≤ ∑ p ∈ R_127, (p + 1).factorization 127 :=
          Finset.sum_le_sum fun p hp =>
            (by norm_num : Nat.Prime 127).factorization_pos_of_dvd (by omega) (Finset.mem_filter.mp hp).2
    have hsub : R_127 ⊆ rem := fun p hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
    have h127_u := huniq 127 (Finset.mem_union_left _ (by simp))
    exact (hsum1.trans (Finset.sum_le_sum_of_subset hsub)).trans h127_u
  have h127_prod : (∏ p ∈ R_127, (((p : ℚ) + 1) / ((p : ℚ) - 1))) ≤ (30001 : ℚ) / (29999 : ℚ) := by
    have hle : (∏ p ∈ R_127, (((p : ℚ) + 1) / ((p : ℚ) - 1))) ≤ ((30001 : ℚ) / (29999 : ℚ)) ^ R_127.card := by
      rw [← Finset.prod_const]
      apply Finset.prod_le_prod
      · intro p hp
        exact ratio_nonneg (by have := (hrem p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2.1; omega)
      · intro p hp
        have hp_mem := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
        have hp30 : 30000 ≤ p := by
          by_contra hlt; push Not at hlt
          exact h127_min p hp_mem hlt (Finset.mem_filter.mp hp).2
        have hr := ratio_anti (by omega) hp30; norm_num at hr; exact hr
    exact hle.trans ((pow_le_pow_right₀ (by norm_num) h127_card).trans (by norm_num))
  have htop_card : R_top.card ≤ tops.length := by
    let f : ∀ p ∈ R_top, ℕ := fun p hp => Classical.choose (Finset.mem_filter.mp hp).2
    have hf : ∀ p (hp : p ∈ R_top), f p hp ∈ tops.toFinset ∧ f p hp ∣ p + 1 :=
      fun p hp => Classical.choose_spec (Finset.mem_filter.mp hp).2
    have hinj : Set.InjOn (fun p => if hp : p ∈ R_top then f p hp else 0) (R_top : Set ℕ) := by
      intro p1 hp1 p2 hp2 heq
      have hp1' : p1 ∈ R_top := hp1
      have hp2' : p2 ∈ R_top := hp2
      simp only [dif_pos hp1', dif_pos hp2'] at heq
      set t := f p1 hp1'
      have ht_mem : t ∈ tops.toFinset := (hf p1 hp1').1
      have ht_pr : t.Prime := (htops t (List.mem_toFinset.mp ht_mem)).1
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
      have hu := huniq t (Finset.mem_union_left rem (by rw [List.toFinset_cons]; exact Finset.mem_insert_of_mem ht_mem))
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
  have hnn_127 : 0 ≤ ∏ p ∈ R_127, (((p : ℚ) + 1) / ((p : ℚ) - 1)) :=
    Finset.prod_nonneg fun x hx => zero_le_one.trans (hge1 x (Finset.mem_union_right _ (Finset.mem_union_left _ hx)))
  have hnn_t : 0 ≤ ∏ p ∈ R_top, (((p : ℚ) + 1) / ((p : ℚ) - 1)) :=
    Finset.prod_nonneg fun x hx => zero_le_one.trans (hge1 x (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ hx))))
  have hnn_3 : 0 ≤ ∏ p ∈ R_3, (((p : ℚ) + 1) / ((p : ℚ) - 1)) :=
    Finset.prod_nonneg fun x hx => zero_le_one.trans (hge1 x (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ hx))))
  have hHnn : 0 ≤ ((H : ℚ) + 1) / ((H : ℚ) - 1) := ratio_nonneg (by omega)
  have hcomb : (∏ p ∈ R_mers, (((p : ℚ) + 1) / ((p : ℚ) - 1))) *
      (∏ p ∈ R_127, (((p : ℚ) + 1) / ((p : ℚ) - 1))) *
      (∏ p ∈ R_top, (((p : ℚ) + 1) / ((p : ℚ) - 1))) *
      (∏ p ∈ R_3, (((p : ℚ) + 1) / ((p : ℚ) - 1))) ≤
      (((nextMers H : ℚ) - 1) / ((nextMers H : ℚ) - 5)) *
      ((30001 : ℚ) / (29999 : ℚ)) *
      ((((H : ℚ) + 1) / ((H : ℚ) - 1)) ^ tops.length) *
      ((((H : ℚ) + 1) / ((H : ℚ) - 1)) ^ v3) := by
    have h1 := mul_le_mul hmers h127_prod hnn_127 hMnn
    have h2 := mul_le_mul h1 htop_prod hnn_t (mul_nonneg hMnn (by norm_num))
    exact mul_le_mul h2 h3_prod hnn_3 (mul_nonneg (mul_nonneg hMnn (by norm_num)) (pow_nonneg hHnn tops.length))
  calc ∏ p ∈ rem, (((p : ℚ) + 1) / (p : ℚ))
      ≤ ∏ p ∈ roots, (((p : ℚ) + 1) / ((p : ℚ) - 1)) := hpeel
    _ ≤ _ := hsub_prod.trans hcomb
    _ = _ := by rw [mul_assoc, ← pow_add]

set_option maxHeartbeats 1200000 in
private lemma checkGrahamMers127_sound (ct : DivTree)
    (skipStd : ℕ → ℕ → ℕ → List ℕ → ℕ → Bool)
    (tgtNum tgtDen loNum loDen limVal kFuel : ℕ)
    (htgtN : 0 < tgtNum) (htgtD : 0 < tgtDen) (hloN : 0 < loNum) (hloD : 0 < loDen)
    (hlim_pow : limVal ≤ 2 ^ (kFuel - 1)) (hkf1 : 1 ≤ kFuel)
    (hskipStd : ∀ n d v3 tops H, skipStd n d v3 tops H = true → StateValid tgtNum tgtDen loNum loDen n d v3 tops H) :
    ∀ (fuel n d v3 : ℕ) (tops : List ℕ) (H : ℕ),
      checkGrahamMers127 ct skipStd tgtNum tgtDen loNum loDen limVal kFuel fuel n d v3 tops H = true →
      ∀ (rem : Finset ℕ),
        0 < n → 0 < d → 5 ≤ H →
        (127 :: tops).Nodup → Disjoint (127 :: tops).toFinset rem →
        (∀ t ∈ tops, t.Prime ∧ 5 ≤ t) →
        (∀ p ∈ rem, p.Prime ∧ 5 ≤ p ∧ H ≤ p) →
        (∀ p ∈ rem, p < 30000 → ¬ 127 ∣ p + 1) →
        (∀ q ∈ (127 :: tops).toFinset ∪ rem, (∑ p ∈ rem, (p + 1).factorization q) ≤ 1) →
        (∀ p ∈ rem, ∀ l : ℕ, l.Prime → 3 < l → l ∣ p + 1 → l ∈ (127 :: tops).toFinset ∪ rem) →
        (∑ p ∈ rem, (p + 1).factorization 3) ≤ v3 →
        ((loNum : ℚ) / (loDen : ℚ)) ≤
          ((n : ℚ) / (d : ℚ)) * (∏ p ∈ rem, (((p : ℚ) + 1) / (p : ℚ))) →
        ((n : ℚ) / (d : ℚ)) * (∏ p ∈ rem, (((p : ℚ) + 1) / (p : ℚ))) <
          (tgtNum : ℚ) / (tgtDen : ℚ) →
        False
  | 0, _, _, _, _, _, hchk, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by
      simp [checkGrahamMers127] at hchk
  | fuel + 1, n, d, v3, tops, H, hchk, rem, hn_pos, hd_pos, hH5, h127_nd, hdisj, htops,
      hrem, h127_min, huniq, hclosed, hv3, hlow, hhigh => by
    classical
    unfold checkGrahamMers127 at hchk
    simp only [forceNat_eq, nat_add_eq, nat_sub_eq, nat_mul_eq, nat_div_eq] at hchk
    have htops_nd : tops.Nodup := (List.nodup_cons.mp h127_nd).2
    have h127_not_tops : 127 ∉ tops := (List.nodup_cons.mp h127_nd).1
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
    -- Merge 127 when 30000 ≤ Heff!
    cases h30 : Nat.ble 30000 Heff
    · rw [h30] at hchk
      set m := tops.length + v3
      set M := nextMers Heff
      set nM := n * (M - 1) * 30001
      set dM := d * (M - 5) * 29999
      have hM7 : 7 ≤ M := nextMers_ge7 Heff
      -- Tight Mersenne + 127 contradiction helper
      have hcontra_mers : ∀ B : ℕ, Heff ≤ B → 2 * m + 1 < B →
          (∀ p ∈ rem, B ≤ p) →
          nM * (B - 1) * loDen < loNum * dM * (B - 2 * m - 1) → False := by
        intro B hBeff hBm hBrem hBineq
        have hB5 : 5 ≤ B := hHeff_ge5.trans hBeff
        have henv := rem_envelope_bound_mers127 hB5 htops_nd
          (fun p hp => ⟨(hrem p hp).1, (hrem p hp).2.1, hBrem p hp⟩)
          htops h127_min huniq hclosed hv3
        have hMle : M ≤ nextMers B := nextMers_mono hBeff
        have hManti := mers_ratio_anti hM7 hMle
        have hbern := pow_ratio_le_bernoulli hBm
        have hnd_pos : (0 : ℚ) < (n : ℚ) / (d : ℚ) := by positivity
        have hM_eq : ((nM : ℚ) / (dM : ℚ)) =
            ((n : ℚ) / (d : ℚ)) * ((((M : ℚ) - 1) / ((M : ℚ) - 5)) * ((30001 : ℚ) / (29999 : ℚ))) := by
          dsimp [nM, dM]
          rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
              Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_sub (by omega : 5 ≤ M)]
          push_cast; field_simp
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
                ((((nextMers B : ℚ) - 1) / ((nextMers B : ℚ) - 5)) * ((30001 : ℚ) / (29999 : ℚ)) *
                  (((B : ℚ) + 1) / ((B : ℚ) - 1)) ^ m) :=
                mul_le_mul_of_nonneg_left henv hnd_pos.le
            _ ≤ ((n : ℚ) / (d : ℚ)) *
                (((((M : ℚ) - 1) / ((M : ℚ) - 5)) * ((30001 : ℚ) / (29999 : ℚ))) *
                  (((B : ℚ) - 1) / ((B : ℚ) - 2 * (m : ℚ) - 1))) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul (mul_le_mul_of_nonneg_right hManti (by norm_num)) hbern hpow_nn (mul_nonneg hMnn (by norm_num)))
                  hnd_pos.le
        have hB1Q : ((B - 1 : ℕ) : ℚ) = (B : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
        have hB2Q : ((B - 2 * m - 1 : ℕ) : ℚ) = (B : ℚ) - 2 * (m : ℚ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
        have hden_pos : (0 : ℚ) < (B : ℚ) - 2 * (m : ℚ) - 1 := by
          have : 2 * (m : ℚ) + 1 < B := by exact_mod_cast hBm
          linarith
        have hloDQ : (0 : ℚ) < loDen := Nat.cast_pos.mpr hloD
        have hdMQ : (0 : ℚ) < dM := Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos hd_pos (by omega)) (by decide))
        have hcross_le : (loNum : ℚ) * ((dM : ℚ) * ((B : ℚ) - 2 * (m : ℚ) - 1)) ≤
            ((nM : ℚ) * ((B : ℚ) - 1)) * (loDen : ℚ) := by
          rw [div_mul_div_comm, div_le_div_iff₀ hloDQ (mul_pos hdMQ hden_pos)] at hstep1
          exact hstep1
        have hstrictQ : ((nM * (B - 1) * loDen : ℕ) : ℚ) < ((loNum * dM * (B - 2 * m - 1) : ℕ) : ℚ) := by
          exact_mod_cast hBineq
        push_cast at hstrictQ
        rw [hB1Q, hB2Q] at hstrictQ
        linarith
      -- Coarse contradiction helper using m + 3 (via standard rem_envelope_bound_mers on 127 :: tops!)
      have hcontra_coarse : ∀ B : ℕ, 7 ≤ B → 2 * (m + 3) + 1 < B →
          (∀ p ∈ rem, B ≤ p) →
          n * (B - 1) * loDen < loNum * d * (B - 2 * (m + 3) - 1) → False := by
        intro B hB7 hBm hBrem hBineq
        have hB5 : 5 ≤ B := by omega
        have henv := rem_envelope_bound_mers hB5 h127_nd
          (fun p hp => ⟨(hrem p hp).1, (hrem p hp).2.1, hBrem p hp⟩)
          (fun t ht => by
            simp only [List.mem_cons] at ht
            rcases ht with rfl | ht'
            · exact ⟨by norm_num, by decide⟩
            · exact htops t ht')
          huniq hclosed hv3
        have hlen127 : (127 :: tops).length + v3 = m + 1 := by simp [m]; omega
        rw [hlen127] at henv
        have hMleB : B ≤ nextMers B := nextMers_geH B
        have hMantiB := mers_ratio_anti hB7 hMleB
        have hbern := pow_ratio_le_bernoulli (H := B) (m := m + 1) (by omega)
        have hnd_pos : (0 : ℚ) < (n : ℚ) / (d : ℚ) := by positivity
        have hBnn : (0 : ℚ) ≤ ((B : ℚ) - 1) / ((B : ℚ) - 5) := by
          have : (7 : ℚ) ≤ B := by exact_mod_cast hB7
          exact div_nonneg (by linarith) (by linarith)
        have hpow_nn : (0 : ℚ) ≤ (((B : ℚ) + 1) / ((B : ℚ) - 1)) ^ (m + 1) :=
          pow_nonneg (ratio_nonneg (by omega)) (m + 1)
        have hprod_le : (((B : ℚ) - 1) / ((B : ℚ) - 5)) * (((B : ℚ) - 1) / ((B : ℚ) - 2 * ((m + 1 : ℕ) : ℚ) - 1)) ≤
            ((B : ℚ) - 1) / ((B : ℚ) - 2 * ((m + 3 : ℕ) : ℚ) - 1) := by
          have hBQ : 2 * ((m + 3 : ℕ) : ℚ) + 1 < B := by exact_mod_cast hBm
          push_cast at hBQ ⊢
          rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
          have hm0 : (0 : ℚ) ≤ m := Nat.cast_nonneg m
          nlinarith
        have hstep1 : ((loNum : ℚ) / (loDen : ℚ)) ≤
            ((n : ℚ) / (d : ℚ)) * (((B : ℚ) - 1) / ((B : ℚ) - 2 * ((m + 3 : ℕ) : ℚ) - 1)) := by
          calc _ ≤ ((n : ℚ) / (d : ℚ)) * ∏ p ∈ rem, (((p : ℚ) + 1) / (p : ℚ)) := hlow
            _ ≤ ((n : ℚ) / (d : ℚ)) *
                ((((nextMers B : ℚ) - 1) / ((nextMers B : ℚ) - 5)) * (((B : ℚ) + 1) / ((B : ℚ) - 1)) ^ (m + 1)) :=
                mul_le_mul_of_nonneg_left henv hnd_pos.le
            _ ≤ ((n : ℚ) / (d : ℚ)) *
                ((((B : ℚ) - 1) / ((B : ℚ) - 5)) * (((B : ℚ) - 1) / ((B : ℚ) - 2 * ((m + 1 : ℕ) : ℚ) - 1))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul hMantiB hbern hpow_nn hBnn) hnd_pos.le
            _ ≤ ((n : ℚ) / (d : ℚ)) * (((B : ℚ) - 1) / ((B : ℚ) - 2 * ((m + 3 : ℕ) : ℚ) - 1)) :=
                mul_le_mul_of_nonneg_left hprod_le hnd_pos.le
        have hB1Q : ((B - 1 : ℕ) : ℚ) = (B : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
        have hB2Q : ((B - 2 * (m + 3) - 1 : ℕ) : ℚ) = (B : ℚ) - 2 * ((m + 3 : ℕ) : ℚ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
        have hden_pos : (0 : ℚ) < (B : ℚ) - 2 * ((m + 3 : ℕ) : ℚ) - 1 := by
          have : 2 * ((m + 3 : ℕ) : ℚ) + 1 < B := by exact_mod_cast hBm
          linarith
        have hloDQ : (0 : ℚ) < loDen := Nat.cast_pos.mpr hloD
        have hdQ : (0 : ℚ) < d := Nat.cast_pos.mpr hd_pos
        have hcross_le : (loNum : ℚ) * ((d : ℚ) * ((B : ℚ) - 2 * ((m + 3 : ℕ) : ℚ) - 1)) ≤
            ((n : ℚ) * ((B : ℚ) - 1)) * (loDen : ℚ) := by
          rw [div_mul_div_comm, div_le_div_iff₀ hloDQ (mul_pos hdQ hden_pos)] at hstep1
          exact hstep1
        have hstrictQ : ((n * (B - 1) * loDen : ℕ) : ℚ) < ((loNum * d * (B - 2 * (m + 3) - 1) : ℕ) : ℚ) := by
          exact_mod_cast hBineq
        push_cast at hstrictQ hcross_le
        rw [hB1Q, hB2Q] at hstrictQ
        push_cast at hstrictQ
        linarith
      -- Check early pruned branch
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
          | false => (match Nat.ble ((2 * (m + 3) * loNum * d) / (loNum * d - n * loDen) + 2) (2 * (m + 3) + 2) with
              | true => 2 * (m + 3) + 2 | false => (2 * (m + 3) * loNum * d) / (loNum * d - n * loDen) + 2) + 1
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
          cases hut : useTight
          · have hMax1_eq : hMax1 = (match Nat.ble ((2 * (m + 3) * loNum * d) / (loNum * d - n * loDen) + 2) (2 * (m + 3) + 2) with
                | true => 2 * (m + 3) + 2 | false => (2 * (m + 3) * loNum * d) / (loNum * d - n * loDen) + 2) + 1 := by
              dsimp [hMax1]; rw [hut]
            set m2 := m + 3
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
          · have hMax1_eq : hMax1 = (match Nat.ble ((2 * m * loNum * dM) / (loNum * dM - nM * loDen) + 2) (2 * m + 2) with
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
        -- Extract both checkSubs results from hchk
        have hsubs1 : checkSubs ct (checkGrahamMers127 ct skipStd tgtNum tgtDen loNum loDen limVal kFuel fuel)
            n d v3 Heff hMax1 kFuel tops 1 [] = true := by
          cases hs1 : checkSubs ct (checkGrahamMers127 ct skipStd tgtNum tgtDen loNum loDen limVal kFuel fuel)
              n d v3 Heff hMax1 kFuel tops 1 []
          · rw [hs1] at hchk; exact Bool.noConfusion hchk
          · rfl
        rw [hsubs1] at hchk
        -- Factorize p0 + 1
        let U := (p0 + 1).primeFactors.filter (fun l => 3 < l)
        have hU_sub : U ⊆ (127 :: tops).toFinset := by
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
        have hj_le : j ≤ v3 :=
          (Finset.single_le_sum (f := fun y => (y + 1).factorization 3) (fun _ _ => Nat.zero_le _) hp0_mem).trans hv3
        have hk_ge1 : 1 ≤ k := by
          have h2d : 2 ∣ p0 + 1 := even_iff_two_dvd.mp ((hp0_pr.odd_of_ne_two (by omega)).add_one)
          exact Nat.prime_two.factorization_pos_of_dvd (by omega) h2d
        have hp0_eq : p0 + 1 = 2 ^ k * 3 ^ j * ∏ x ∈ U, x := by
          have hfac := Nat.prod_factorization_pow_eq_self (show p0 + 1 ≠ 0 by omega)
          have hpf_part : (p0 + 1).primeFactors =
              ((p0 + 1).primeFactors.filter (fun l => l ≤ 3)) ∪ U := by
            ext l; simp only [Finset.mem_union, Finset.mem_filter, U]
            constructor
            · intro h; by_cases hl : l ≤ 3; exact Or.inl ⟨h, hl⟩; exact Or.inr ⟨h, by omega⟩
            · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          have hpf_disj : Disjoint ((p0 + 1).primeFactors.filter (fun l => l ≤ 3)) U := by
            rw [Finset.disjoint_left]; intro l h1 h2
            have := (Finset.mem_filter.mp h1).2
            have := (Finset.mem_filter.mp h2).2; omega
          have hU_prod : ∏ x ∈ U, x ^ (p0 + 1).factorization x = ∏ x ∈ U, x :=
            Finset.prod_congr rfl fun x hx => by rw [hU_fac1 x hx, pow_one]
          have h23 : ∏ x ∈ (p0 + 1).primeFactors.filter (fun l => l ≤ 3), x ^ (p0 + 1).factorization x =
              2 ^ k * 3 ^ j := by
            have hsub23 : (p0 + 1).primeFactors.filter (fun l => l ≤ 3) ⊆ {2, 3} := by
              intro l hl
              have hlpr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hl).1
              have hle3 := (Finset.mem_filter.mp hl).2
              have hge2 := hlpr.two_le
              simp only [Finset.mem_insert, Finset.mem_singleton]; omega
            rw [Finset.prod_subset hsub23]
            · rw [Finset.prod_pair (by decide)]
            · intro x _ hxnot
              have hnotpf : x ∉ (p0 + 1).primeFactors := fun h => by
                apply hxnot; apply Finset.mem_filter.mpr; refine ⟨h, ?_⟩
                simp only [Finset.mem_insert, Finset.mem_singleton] at *; omega
              have : (p0 + 1).factorization x = 0 := Finsupp.notMem_support_iff.mp (by rw [Nat.support_factorization]; exact hnotpf)
              rw [this, pow_zero]
          calc p0 + 1 = ∏ x ∈ (p0 + 1).primeFactors, x ^ (p0 + 1).factorization x := hfac.symm
            _ = (∏ x ∈ (p0 + 1).primeFactors.filter (fun l => l ≤ 3), x ^ (p0 + 1).factorization x) *
                (∏ x ∈ U, x ^ (p0 + 1).factorization x) := by
                conv_lhs => rw [hpf_part, Finset.prod_union hpf_disj]
            _ = 2 ^ k * 3 ^ j * ∏ x ∈ U, x := by rw [h23, hU_prod]
        have hrem_erase_ratio :
            ((loNum : ℚ) / (loDen : ℚ)) ≤
              ((n * (p0 + 1) : ℕ) : ℚ) / ((d * p0 : ℕ) : ℚ) *
                (∏ p ∈ rem.erase p0, (((p : ℚ) + 1) / (p : ℚ))) ∧
            ((n * (p0 + 1) : ℕ) : ℚ) / ((d * p0 : ℕ) : ℚ) *
              (∏ p ∈ rem.erase p0, (((p : ℚ) + 1) / (p : ℚ))) <
              (tgtNum : ℚ) / (tgtDen : ℚ) := by
          have hpe := Finset.mul_prod_erase rem (fun x => (((x : ℚ) + 1) / (x : ℚ))) hp0_mem
          have heq : ((n * (p0 + 1) : ℕ) : ℚ) / ((d * p0 : ℕ) : ℚ) *
                (∏ p ∈ rem.erase p0, (((p : ℚ) + 1) / (p : ℚ))) =
              ((n : ℚ) / (d : ℚ)) * (∏ p ∈ rem, (((p : ℚ) + 1) / (p : ℚ))) := by
            rw [← hpe, ← mul_assoc]; congr 1
            push_cast; rw [div_mul_div_comm]
          rw [heq]; exact ⟨hlow, hhigh⟩
        have hv3_er : (∑ p ∈ rem.erase p0, (p + 1).factorization 3) ≤ v3 - j := by
          have hs := Finset.sum_erase_add rem (fun p => (p + 1).factorization 3) hp0_mem
          omega
        have hrem_er_spec : ∀ p ∈ rem.erase p0, p.Prime ∧ 5 ≤ p ∧ p0 + 1 ≤ p := by
          intro p hp
          have hne : p ≠ p0 := (Finset.mem_erase.mp hp).1
          have hle : p0 ≤ p := rem.min'_le p (Finset.mem_of_mem_erase hp)
          exact ⟨(hrem p (Finset.mem_of_mem_erase hp)).1, (hrem p (Finset.mem_of_mem_erase hp)).2.1, by omega⟩
        -- Split on whether 127 ∈ U!
        by_cases h127_in : 127 ∈ U
        · -- Case 127 ∣ p0 + 1: p0 ≥ 30000, so second checkSubs fires and jumps to checkGrahamMers_sound!
          have h127_dvd : 127 ∣ p0 + 1 := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp h127_in).1
          have hp0_30 : 30000 ≤ p0 := by
            by_contra hlt; push Not at hlt
            exact h127_min p0 hp0_mem hlt h127_dvd
          have h30_le_hMax : 30000 ≤ hMax1 := by omega
          rw [Nat.ble_eq.mpr h30_le_hMax] at hchk
          let U' := U.erase 127
          have hU'_sub : U' ⊆ tops.toFinset := by
            intro x hx
            have hxne : x ≠ 127 := (Finset.mem_erase.mp hx).1
            have hx127 := hU_sub (Finset.mem_of_mem_erase hx)
            rw [List.toFinset_cons, Finset.mem_insert] at hx127
            exact hx127.resolve_left hxne
          have hU'_prod : 127 * ∏ x ∈ U', x = ∏ x ∈ U, x := Finset.mul_prod_erase U id h127_in
          have hk_lt : k ≤ kFuel - 1 := by
            have hpow : 2 ^ k ≤ hMax1 := by
              have hpos : 1 ≤ 3 ^ j * ∏ x ∈ U, x :=
                Nat.mul_pos (by positivity) (Finset.prod_pos fun x hx =>
                  (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hx).1).pos)
              have : 2 ^ k ≤ p0 + 1 := by rw [hp0_eq]; nlinarith
              omega
            by_contra hgt; push Not at hgt
            have : 2 ^ (kFuel - 1) < 2 ^ k := Nat.pow_lt_pow_right (by decide) (by omega)
            omega
          obtain ⟨kept, hkept_nd, hkept_set0, hstep_ok⟩ :=
            checkSubs_sound ct (checkGrahamMersCut ct skipStd tgtNum tgtDen loNum loDen limVal kFuel fuel)
              n d v3 30000 hMax1 kFuel tops 127 [] hchk htops_nd List.nodup_nil
              (Finset.disjoint_empty_right _) (fun t ht => by have := (htops t ht).2; omega) (by decide)
              U' j k p0 hU'_sub hj_le hk_ge1 (by omega) (by rw [hp0_eq, ← hU'_prod]; ring)
              hp0_30 hp0_le_hMax hp0_pr
          have hkept_set : kept.toFinset = tops.toFinset \ U' := by simpa using hkept_set0
          have hp0_not_kept : p0 ∉ kept := by
            intro hmem
            have : p0 ∈ tops.toFinset := by
              have : p0 ∈ kept.toFinset := List.mem_toFinset.mpr hmem
              rw [hkept_set] at this
              exact (Finset.mem_sdiff.mp this).1
            exact Finset.disjoint_left.mp hdisj (by rw [List.toFinset_cons]; exact Finset.mem_insert_of_mem this) hp0_mem
          have hdisj' : Disjoint (p0 :: kept).toFinset (rem.erase p0) := by
            rw [Finset.disjoint_left]; intro x hx hxr
            rw [List.toFinset_cons, Finset.mem_insert] at hx
            rcases hx with rfl | hxk
            · exact (Finset.mem_erase.mp hxr).1 rfl
            · rw [hkept_set] at hxk
              exact Finset.disjoint_left.mp hdisj (by rw [List.toFinset_cons]; exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mp hxk).1)
                (Finset.mem_of_mem_erase hxr)
          have htops' : ∀ t ∈ p0 :: kept, t.Prime ∧ 5 ≤ t := by
            intro t ht
            rcases List.mem_cons.mp ht with rfl | htk
            · exact ⟨hp0_pr, hp0_5⟩
            · have : t ∈ tops.toFinset := by
                have := List.mem_toFinset.mpr htk
                rw [hkept_set] at this; exact (Finset.mem_sdiff.mp this).1
              exact htops t (List.mem_toFinset.mp this)
          have hsub_union : (p0 :: kept).toFinset ∪ rem.erase p0 ⊆ (127 :: tops).toFinset ∪ rem := by
            intro x hx
            rcases Finset.mem_union.mp hx with hxt | hxr
            · rw [List.toFinset_cons, Finset.mem_insert] at hxt
              rcases hxt with rfl | hxk
              · exact Finset.mem_union_right _ hp0_mem
              · rw [hkept_set] at hxk
                exact Finset.mem_union_left _ (by rw [List.toFinset_cons]; exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mp hxk).1)
            · exact Finset.mem_union_right _ (Finset.mem_of_mem_erase hxr)
          have huniq' : ∀ q ∈ (p0 :: kept).toFinset ∪ rem.erase p0,
              (∑ p ∈ rem.erase p0, (p + 1).factorization q) ≤ 1 := fun q hq =>
            (Finset.sum_le_sum_of_subset (Finset.erase_subset p0 rem)).trans (huniq q (hsub_union hq))
          have hclosed' : ∀ p ∈ rem.erase p0, ∀ l : ℕ, l.Prime → 3 < l → l ∣ p + 1 →
              l ∈ (p0 :: kept).toFinset ∪ rem.erase p0 := by
            intro p hp l hlpr hl3 hld
            have hpR := Finset.mem_of_mem_erase hp
            have hne_p0 : p ≠ p0 := (Finset.mem_erase.mp hp).1
            have hnotU : l ∉ U := by
              intro hlU
              have hl_dvd0 : l ∣ p0 + 1 := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hlU).1
              have hv1 : 1 ≤ (p + 1).factorization l := hlpr.factorization_pos_of_dvd (by omega) hld
              have hv2 : 1 ≤ (p0 + 1).factorization l := hlpr.factorization_pos_of_dvd (by omega) hl_dvd0
              have hpair : ({p, p0} : Finset ℕ) ⊆ rem := by
                intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
                rcases hy with rfl | rfl; exact hpR; exact hp0_mem
              have hs := Finset.sum_le_sum_of_subset (f := fun y => (y + 1).factorization l) hpair
              rw [Finset.sum_pair hne_p0] at hs
              have hu := huniq l (Finset.mem_union_left rem (hU_sub hlU))
              omega
            rcases Finset.mem_union.mp (hclosed p hpR l hlpr hl3 hld) with hlt | hlR
            · rw [List.toFinset_cons, Finset.mem_insert] at hlt
              rcases hlt with rfl | hlt'
              · exact absurd h127_in hnotU
              · apply Finset.mem_union_left
                rw [List.toFinset_cons, Finset.mem_insert]; right; rw [hkept_set]
                exact Finset.mem_sdiff.mpr ⟨hlt', fun h => hnotU (Finset.mem_of_mem_erase h)⟩
            · by_cases hlp0 : l = p0
              · subst hlp0; exact Finset.mem_union_left _ (by simp)
              · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hlp0, hlR⟩)
          exact checkGrahamMersCut_sound ct skipStd tgtNum tgtDen loNum loDen limVal kFuel htgtN htgtD hloN hloD
            hlim_pow hkf1 hskipStd fuel (n * (p0 + 1)) (d * p0) (v3 - j) (p0 :: kept) (p0 + 1) hstep_ok
            (rem.erase p0) (Nat.mul_pos hn_pos (by omega)) (Nat.mul_pos hd_pos (by omega)) (by omega)
            (List.nodup_cons.mpr ⟨hp0_not_kept, hkept_nd⟩) hdisj' htops' hrem_er_spec huniq' hclosed'
            hv3_er hrem_erase_ratio.1 hrem_erase_ratio.2
        · -- Case 127 ∉ U: first checkSubs fires and recurses via IH!
          have hU_sub' : U ⊆ tops.toFinset := by
            intro x hx
            have hx127 := hU_sub hx
            rw [List.toFinset_cons, Finset.mem_insert] at hx127
            exact hx127.resolve_left (fun h => h127_in (h ▸ hx))
          have hk_lt : k ≤ kFuel - 1 := by
            have hpow : 2 ^ k ≤ hMax1 := by
              have hpos : 1 ≤ 3 ^ j * ∏ x ∈ U, x :=
                Nat.mul_pos (by positivity) (Finset.prod_pos fun x hx =>
                  (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hx).1).pos)
              have : 2 ^ k ≤ p0 + 1 := by rw [hp0_eq]; nlinarith
              omega
            by_contra hgt; push Not at hgt
            have : 2 ^ (kFuel - 1) < 2 ^ k := Nat.pow_lt_pow_right (by decide) (by omega)
            omega
          obtain ⟨kept, hkept_nd, hkept_set0, hstep_ok⟩ :=
            checkSubs_sound ct (checkGrahamMers127 ct skipStd tgtNum tgtDen loNum loDen limVal kFuel fuel)
              n d v3 Heff hMax1 kFuel tops 1 [] hsubs1 htops_nd List.nodup_nil
              (Finset.disjoint_empty_right _) (fun t ht => by have := (htops t ht).2; omega) Nat.zero_lt_one
              U j k p0 hU_sub' hj_le hk_ge1 (by omega) (by rw [hp0_eq]; ring)
              hp0_Heff hp0_le_hMax hp0_pr
          have hkept_set : kept.toFinset = tops.toFinset \ U := by simpa using hkept_set0
          have hp0_not_kept : p0 ∉ kept := by
            intro hmem
            have : p0 ∈ tops.toFinset := by
              have : p0 ∈ kept.toFinset := List.mem_toFinset.mpr hmem
              rw [hkept_set] at this; exact (Finset.mem_sdiff.mp this).1
            exact Finset.disjoint_left.mp hdisj (by rw [List.toFinset_cons]; exact Finset.mem_insert_of_mem this) hp0_mem
          have h127_not_p0 : 127 ≠ p0 := fun h =>
            Finset.disjoint_left.mp hdisj (by simp) (h ▸ hp0_mem)
          have h127_not_kept : 127 ∉ kept := by
            intro hmem
            have : 127 ∈ tops.toFinset := by
              have : 127 ∈ kept.toFinset := List.mem_toFinset.mpr hmem
              rw [hkept_set] at this; exact (Finset.mem_sdiff.mp this).1
            exact h127_not_tops (List.mem_toFinset.mp this)
          have h127_nd' : (127 :: p0 :: kept).Nodup :=
            List.nodup_cons.mpr ⟨by simp [h127_not_p0, h127_not_kept], List.nodup_cons.mpr ⟨hp0_not_kept, hkept_nd⟩⟩
          have hdisj' : Disjoint (127 :: p0 :: kept).toFinset (rem.erase p0) := by
            rw [Finset.disjoint_left]; intro x hx hxr
            rw [List.toFinset_cons, Finset.mem_insert] at hx
            rcases hx with rfl | hx'
            · exact Finset.disjoint_left.mp hdisj (by simp) (Finset.mem_of_mem_erase hxr)
            · rw [List.toFinset_cons, Finset.mem_insert] at hx'
              rcases hx' with rfl | hxk
              · exact (Finset.mem_erase.mp hxr).1 rfl
              · rw [hkept_set] at hxk
                exact Finset.disjoint_left.mp hdisj (by rw [List.toFinset_cons]; exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mp hxk).1)
                  (Finset.mem_of_mem_erase hxr)
          have htops' : ∀ t ∈ p0 :: kept, t.Prime ∧ 5 ≤ t := by
            intro t ht
            rcases List.mem_cons.mp ht with rfl | htk
            · exact ⟨hp0_pr, hp0_5⟩
            · have : t ∈ tops.toFinset := by
                have := List.mem_toFinset.mpr htk
                rw [hkept_set] at this; exact (Finset.mem_sdiff.mp this).1
              exact htops t (List.mem_toFinset.mp this)
          have hsub_union : (127 :: p0 :: kept).toFinset ∪ rem.erase p0 ⊆ (127 :: tops).toFinset ∪ rem := by
            intro x hx
            rcases Finset.mem_union.mp hx with hxt | hxr
            · rw [List.toFinset_cons, Finset.mem_insert] at hxt
              rcases hxt with rfl | hxt'
              · exact Finset.mem_union_left _ (by simp)
              · rw [List.toFinset_cons, Finset.mem_insert] at hxt'
                rcases hxt' with rfl | hxk
                · exact Finset.mem_union_right _ hp0_mem
                · rw [hkept_set] at hxk
                  exact Finset.mem_union_left _ (by rw [List.toFinset_cons]; exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mp hxk).1)
            · exact Finset.mem_union_right _ (Finset.mem_of_mem_erase hxr)
          have huniq' : ∀ q ∈ (127 :: p0 :: kept).toFinset ∪ rem.erase p0,
              (∑ p ∈ rem.erase p0, (p + 1).factorization q) ≤ 1 := fun q hq =>
            (Finset.sum_le_sum_of_subset (Finset.erase_subset p0 rem)).trans (huniq q (hsub_union hq))
          have hclosed' : ∀ p ∈ rem.erase p0, ∀ l : ℕ, l.Prime → 3 < l → l ∣ p + 1 →
              l ∈ (127 :: p0 :: kept).toFinset ∪ rem.erase p0 := by
            intro p hp l hlpr hl3 hld
            have hpR := Finset.mem_of_mem_erase hp
            have hne_p0 : p ≠ p0 := (Finset.mem_erase.mp hp).1
            have hnotU : l ∉ U := by
              intro hlU
              have hl_dvd0 : l ∣ p0 + 1 := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hlU).1
              have hv1 : 1 ≤ (p + 1).factorization l := hlpr.factorization_pos_of_dvd (by omega) hld
              have hv2 : 1 ≤ (p0 + 1).factorization l := hlpr.factorization_pos_of_dvd (by omega) hl_dvd0
              have hpair : ({p, p0} : Finset ℕ) ⊆ rem := by
                intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
                rcases hy with rfl | rfl; exact hpR; exact hp0_mem
              have hs := Finset.sum_le_sum_of_subset (f := fun y => (y + 1).factorization l) hpair
              rw [Finset.sum_pair hne_p0] at hs
              have hu := huniq l (Finset.mem_union_left rem (hU_sub hlU))
              omega
            rcases Finset.mem_union.mp (hclosed p hpR l hlpr hl3 hld) with hlt | hlR
            · rw [List.toFinset_cons, Finset.mem_insert] at hlt
              rcases hlt with rfl | hlt'
              · exact Finset.mem_union_left _ (by simp)
              · apply Finset.mem_union_left
                rw [List.toFinset_cons, Finset.mem_insert]; right
                rw [List.toFinset_cons, Finset.mem_insert]; right; rw [hkept_set]
                exact Finset.mem_sdiff.mpr ⟨hlt', hnotU⟩
            · by_cases hlp0 : l = p0
              · subst hlp0; exact Finset.mem_union_left _ (by simp)
              · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hlp0, hlR⟩)
          exact checkGrahamMers127_sound ct skipStd tgtNum tgtDen loNum loDen limVal kFuel htgtN htgtD hloN hloD
            hlim_pow hkf1 hskipStd fuel (n * (p0 + 1)) (d * p0) (v3 - j) (p0 :: kept) (p0 + 1) hstep_ok
            (rem.erase p0) (Nat.mul_pos hn_pos (by omega)) (Nat.mul_pos hd_pos (by omega)) (by omega)
            h127_nd' hdisj' htops' hrem_er_spec
            (fun p hp => h127_min p (Finset.mem_of_mem_erase hp))
            huniq' hclosed' hv3_er hrem_erase_ratio.1 hrem_erase_ratio.2
      · -- Early pruned branch (`pruned = true`)
        cases hm0 : Nat.beq m 0
        · rw [hm0] at hpr
          cases hlt1 : Nat.blt (2 * m + 1) Heff
          · rw [hlt1] at hpr; exact Bool.noConfusion hpr
          · rw [hlt1] at hpr
            exact hcontra_mers Heff le_rfl (Nat.blt_eq.mp hlt1) (fun p hp => (hrem_Heff p hp).2.2) (Nat.blt_eq.mp hpr)
        · rw [hm0] at hpr
          have hmeq0 : m = 0 := Nat.eq_of_beq_eq_true hm0
          have henv := rem_envelope_bound_mers127 hHeff_ge5 htops_nd hrem_Heff htops h127_min huniq hclosed hv3
          rw [show tops.length + v3 = 0 by omega, pow_zero, mul_one] at henv
          have hnd_pos : (0 : ℚ) < (n : ℚ) / (d : ℚ) := by positivity
          have hM_eq : ((nM : ℚ) / (dM : ℚ)) =
              ((n : ℚ) / (d : ℚ)) * ((((M : ℚ) - 1) / ((M : ℚ) - 5)) * ((30001 : ℚ) / (29999 : ℚ))) := by
            dsimp [nM, dM]
            rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
                Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_sub (by omega : 5 ≤ M)]
            push_cast; field_simp
          have hstep1 : (loNum : ℚ) / (loDen : ℚ) ≤ (nM : ℚ) / (dM : ℚ) := by
            rw [hM_eq]; exact hlow.trans (mul_le_mul_of_nonneg_left henv hnd_pos.le)
          have hloDQ : (0 : ℚ) < loDen := Nat.cast_pos.mpr hloD
          have hdMQ : (0 : ℚ) < dM := Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos hd_pos (by omega)) (by decide))
          have hcross : (loNum : ℚ) * (dM : ℚ) ≤ (nM : ℚ) * (loDen : ℚ) := by
            rwa [div_le_div_iff₀ hloDQ hdMQ] at hstep1
          have hstrictQ : ((nM * loDen : ℕ) : ℚ) < ((loNum * dM : ℕ) : ℚ) := by
            exact_mod_cast Nat.blt_eq.mp hpr
          push_cast at hstrictQ; linarith
    · -- Heff ≥ 30000: merged 127 into tops and called checkGrahamMers!
      rw [h30] at hchk
      exact checkGrahamMersCut_sound ct skipStd tgtNum tgtDen loNum loDen limVal kFuel htgtN htgtD hloN hloD
        hlim_pow hkf1 hskipStd fuel n d v3 (127 :: tops) Heff hchk rem hn_pos hd_pos hHeff_ge5
        h127_nd hdisj
        (fun t ht => by
          simp only [List.mem_cons] at ht
          rcases ht with rfl | ht'
          · exact ⟨by norm_num, by decide⟩
          · exact htops t ht')
        hrem_Heff huniq hclosed hv3 hlow hhigh

/- ### Connect `H3` Hypotheses to `checkGrahamMers127_sound` -/

private lemma uniq_from_not_sq_dvd {S rem : Finset ℕ} (hsub : rem ⊆ S) {x : ℕ}
    (hx : x.Prime) (hnsq : ¬ x ^ 2 ∣ ∏ r ∈ S, (r + 1)) :
    (∑ r ∈ rem, (r + 1).factorization x) ≤ 1 := by
  have h1 : (∑ r ∈ rem, (r + 1).factorization x) ≤ ∑ r ∈ S, (r + 1).factorization x :=
    Finset.sum_le_sum_of_subset hsub
  have h2 : (∏ r ∈ S, (r + 1)).factorization x = ∑ r ∈ S, (r + 1).factorization x := by
    rw [Nat.factorization_prod (fun r _ => Nat.succ_ne_zero r), Finsupp.finset_sum_apply]
  have hne : (∏ r ∈ S, (r + 1)) ≠ 0 := (Finset.prod_pos fun r _ => Nat.succ_pos r).ne'
  by_contra hgt; push Not at hgt
  have hle : 2 ≤ (∏ r ∈ S, (r + 1)).factorization x := by omega
  exact hnsq ((hx.pow_dvd_iff_le_factorization hne).mpr hle)

private lemma not_dvd_rem_of_dvd_erased {S rem : Finset ℕ} {q x : ℕ}
    (hq : q ∈ S) (hq_not : q ∉ rem) (hsub : rem ⊆ S) (hx : x.Prime)
    (hxd : x ∣ q + 1) (hnsq : ¬ x ^ 2 ∣ ∏ r ∈ S, (r + 1)) :
    ∀ p ∈ rem, ¬ x ∣ p + 1 := by
  intro p hp hpd
  have hne : p ≠ q := fun h => hq_not (h ▸ hp)
  have hpS : p ∈ S := hsub hp
  have hv1 : 1 ≤ (p + 1).factorization x := hx.factorization_pos_of_dvd (by omega) hpd
  have hv2 : 1 ≤ (q + 1).factorization x := hx.factorization_pos_of_dvd (by omega) hxd
  have hpair : ({p, q} : Finset ℕ) ⊆ S := by
    intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl; exact hpS; exact hq
  have hsum : (p + 1).factorization x + (q + 1).factorization x ≤ ∑ r ∈ S, (r + 1).factorization x := by
    have hs := Finset.sum_le_sum_of_subset (f := fun r => (r + 1).factorization x) hpair
    rwa [Finset.sum_pair hne] at hs
  have h2 : (∏ r ∈ S, (r + 1)).factorization x = ∑ r ∈ S, (r + 1).factorization x := by
    rw [Nat.factorization_prod (fun r _ => Nat.succ_ne_zero r), Finsupp.finset_sum_apply]
  have hne0 : (∏ r ∈ S, (r + 1)) ≠ 0 := (Finset.prod_pos fun r _ => Nat.succ_pos r).ne'
  exact hnsq ((hx.pow_dvd_iff_le_factorization hne0).mpr (by omega))

private lemma ratio_bounds_pmin {S : Finset ℕ}
    (hmin : 281 ∈ S)
    (hSpos : ∀ r ∈ S, 0 < r)
    (hlo : 257 * 8631514233 * (∏ r ∈ S, r) * 2 ^ 424 ≤ 2 ^ 41 * (∏ r ∈ S, (r + 1)) * (2 ^ 424 + 1))
    (hhi : 2 ^ 41 * (∏ r ∈ S, (r + 1)) < 257 * 8631514233 * (∏ r ∈ S, r)) :
    let rem := S.erase 281
    (((257 * 8631514233 * 281 : ℕ) : ℚ) / ((2 ^ 41 * (281 + 1) : ℕ) : ℚ)) *
        ((2 : ℚ) ^ 100 / ((2 : ℚ) ^ 100 + 1)) ≤
      (∏ r ∈ rem, (((r : ℚ) + 1) / (r : ℚ))) ∧
    (∏ r ∈ rem, (((r : ℚ) + 1) / (r : ℚ))) <
      (((257 * 8631514233 * 281 : ℕ) : ℚ) / ((2 ^ 41 * (281 + 1) : ℕ) : ℚ)) := by
  intro rem
  have hS_succ : ∏ r ∈ S, (r + 1) = (281 + 1) * ∏ r ∈ rem, (r + 1) :=
    (Finset.mul_prod_erase S (fun r => r + 1) hmin).symm
  have hS_id : ∏ r ∈ S, r = 281 * ∏ r ∈ rem, r :=
    (Finset.mul_prod_erase S (fun r => r) hmin).symm
  have hrem_sub : rem ⊆ S := Finset.erase_subset 281 S
  have hP_pos : (0 : ℚ) < ∏ r ∈ rem, (r : ℚ) :=
    Finset.prod_pos fun r hr => Nat.cast_pos.mpr (hSpos r (hrem_sub hr))
  have hD_pos : (0 : ℚ) < ((2 ^ 41 * (281 + 1) : ℕ) : ℚ) := by positivity
  have hprod_div : ∏ r ∈ rem, (((r : ℚ) + 1) / (r : ℚ)) =
      (∏ r ∈ rem, ((r : ℚ) + 1)) / (∏ r ∈ rem, (r : ℚ)) := by
    rw [Finset.prod_div_distrib]
  rw [hprod_div]
  constructor
  · have hloQ : ((257 * 8631514233 * 281 : ℕ) : ℚ) * (∏ r ∈ rem, (r : ℚ)) * (2 : ℚ) ^ 424 ≤
        ((2 ^ 41 * (281 + 1) : ℕ) : ℚ) * (∏ r ∈ rem, ((r : ℚ) + 1)) * ((2 : ℚ) ^ 424 + 1) := by
      have h : ((257 * 8631514233 * (∏ r ∈ S, r) * 2 ^ 424 : ℕ) : ℚ) ≤
          ((2 ^ 41 * (∏ r ∈ S, (r + 1)) * (2 ^ 424 + 1) : ℕ) : ℚ) := by exact_mod_cast hlo
      rw [hS_succ, hS_id] at h
      push_cast at h ⊢
      linarith
    have h424 : ((2 : ℚ) ^ 100 / ((2 : ℚ) ^ 100 + 1)) ≤ (2 : ℚ) ^ 424 / ((2 : ℚ) ^ 424 + 1) := by
      have hp : (2 : ℚ) ^ 100 ≤ (2 : ℚ) ^ 424 := pow_le_pow_right₀ (by norm_num) (by decide)
      rw [div_le_div_iff₀ (by positivity) (by positivity), mul_add, mul_add, mul_one, mul_one,
          mul_comm ((2 : ℚ) ^ 424)]
      exact add_le_add le_rfl hp
    have hstep : (((257 * 8631514233 * 281 : ℕ) : ℚ) / ((2 ^ 41 * (281 + 1) : ℕ) : ℚ)) *
        ((2 : ℚ) ^ 424 / ((2 : ℚ) ^ 424 + 1)) ≤ (∏ r ∈ rem, ((r : ℚ) + 1)) / (∏ r ∈ rem, (r : ℚ)) := by
      rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hD_pos (by positivity)) hP_pos]
      linarith
    exact (mul_le_mul_of_nonneg_left h424 (by positivity)).trans hstep
  · have hhiQ : ((2 ^ 41 * (281 + 1) : ℕ) : ℚ) * (∏ r ∈ rem, ((r : ℚ) + 1)) <
        ((257 * 8631514233 * 281 : ℕ) : ℚ) * (∏ r ∈ rem, (r : ℚ)) := by
      have h : ((2 ^ 41 * (∏ r ∈ S, (r + 1)) : ℕ) : ℚ) <
          ((257 * 8631514233 * (∏ r ∈ S, r) : ℕ) : ℚ) := by exact_mod_cast hhi
      rw [hS_succ, hS_id] at h
      push_cast at h ⊢
      linarith
    rw [div_lt_div_iff₀ hP_pos hD_pos]
    linarith

set_option maxHeartbeats 800000 in
theorem solve_H3 :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1.H3 := by
  classical
  intro S hS hmin hcl hsq hsp hv3 ⟨q, hqS, hq127, hq30⟩ hlo hhi
  have hSpos : ∀ r ∈ S, 0 < r := fun r hr => (hS r hr).1.pos
  have hpmin_v3 : (281 + 1 : ℕ).factorization 3 = 1 := by
    have : (282 : ℕ) = 3 * 94 := by decide
    rw [show 281 + 1 = 282 by decide, this, Nat.factorization_mul (by decide) (by decide),
        Finsupp.add_apply, Nat.prime_three.factorization, Finsupp.single_apply,
        Nat.factorization_eq_zero_of_not_dvd (by decide)]
    simp
  let rem := S.erase 281
  have hrem_sub : rem ⊆ S := Finset.erase_subset 281 S
  have hmin_not : 281 ∉ rem := Finset.notMem_erase 281 S
  have hrem_spec : ∀ p ∈ rem, p.Prime ∧ 5 ≤ p ∧ 282 ≤ p := by
    intro p hp
    have hpS := hrem_sub hp
    have hpne : p ≠ 281 := (Finset.mem_erase.mp hp).1
    have hge := (hS p hpS).2.1
    exact ⟨(hS p hpS).1, by omega, by omega⟩
  have h127_min : ∀ p ∈ rem, p < 30000 → ¬ 127 ∣ p + 1 := by
    intro p hp hplt hpd
    have hpS : p ∈ S := hrem_sub hp
    have hne : p ≠ q := by omega
    have hv1 : 1 ≤ (p + 1).factorization 127 := (by norm_num : Nat.Prime 127).factorization_pos_of_dvd (by omega) hpd
    have hv2 : 1 ≤ (q + 1).factorization 127 := (by norm_num : Nat.Prime 127).factorization_pos_of_dvd (by omega) hq127
    have hpair : ({p, q} : Finset ℕ) ⊆ S := by
      intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl; exact hpS; exact hqS
    have hsum := Finset.sum_le_sum_of_subset (f := fun r => (r + 1).factorization 127) hpair
    rw [Finset.sum_pair hne] at hsum
    have h2 : (∏ r ∈ S, (r + 1)).factorization 127 = ∑ r ∈ S, (r + 1).factorization 127 := by
      rw [Nat.factorization_prod (fun r _ => Nat.succ_ne_zero r), Finsupp.finset_sum_apply]
    have hne0 : (∏ r ∈ S, (r + 1)) ≠ 0 := (Finset.prod_pos fun r _ => Nat.succ_pos r).ne'
    exact (hsp 127 (by decide)).2 (((by norm_num : Nat.Prime 127).pow_dvd_iff_le_factorization hne0).mpr (by omega))
  have hno47 := not_dvd_rem_of_dvd_erased hmin hmin_not hrem_sub (by norm_num) (by decide : 47 ∣ 281 + 1) (hsp 47 (by decide)).2
  have hdisj : Disjoint ([127, 31, 71, 73, 281] : List ℕ).toFinset rem := by
    rw [Finset.disjoint_left]; intro x hx hxr
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have := (hrem_spec 127 hxr).2.2; omega
    · have := (hrem_spec 31 hxr).2.2; omega
    · have := (hrem_spec 71 hxr).2.2; omega
    · have := (hrem_spec 73 hxr).2.2; omega
    · exact hmin_not hxr
  have huniq : ∀ x ∈ ([127, 31, 71, 73, 281] : List ℕ).toFinset ∪ rem,
      (∑ p ∈ rem, (p + 1).factorization x) ≤ 1 := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxt | hxr
    · simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hxt
      rcases hxt with rfl | rfl | rfl | rfl | rfl
      · exact uniq_from_not_sq_dvd hrem_sub (by norm_num) (hsp 127 (by decide)).2
      · exact uniq_from_not_sq_dvd hrem_sub (by norm_num) (hsp 31 (by decide)).2
      · exact uniq_from_not_sq_dvd hrem_sub (by norm_num) (hsp 71 (by decide)).2
      · exact uniq_from_not_sq_dvd hrem_sub (by norm_num) (hsp 73 (by decide)).2
      · exact uniq_from_not_sq_dvd hrem_sub (by norm_num) (hsq 281 hmin)
    · exact uniq_from_not_sq_dvd hrem_sub (hrem_spec x hxr).1 (hsq x (hrem_sub hxr))
  have hclosed : ∀ p ∈ rem, ∀ l : ℕ, l.Prime → 3 < l → l ∣ p + 1 →
      l ∈ ([127, 31, 71, 73, 281] : List ℕ).toFinset ∪ rem := by
    intro p hp l hlpr hl3 hld
    rcases hcl p (hrem_sub hp) l hlpr hld with hconst | hlS
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hconst
      rcases hconst with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · omega
      · omega
      · exact Finset.mem_union_left _ (by decide)
      · exact absurd hld (hno47 p hp)
      · exact Finset.mem_union_left _ (by decide)
      · exact Finset.mem_union_left _ (by decide)
      · exact Finset.mem_union_left _ (by decide)
    · by_cases h1 : l = 281
      · subst h1; exact Finset.mem_union_left _ (by decide)
      · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨h1, hlS⟩)
  have hv3' : (∑ p ∈ rem, (p + 1).factorization 3) ≤ 1 := by
    have hs2 := Finset.sum_erase_add S (fun p => (p + 1).factorization 3) hmin
    have hv3_p : 1 ≤ (281 + 1).factorization 3 := Nat.prime_three.factorization_pos_of_dvd (by decide) (by decide)
    dsimp only [rem]; omega
  obtain ⟨hlb, hub⟩ := ratio_bounds_pmin hmin hSpos hlo hhi
  have hlo_cmp : ((5096911131766001521887434244096 : ℚ) / (5070602400912917610384859332608 : ℚ)) ≤
      (((257 * 8631514233 * 281 : ℕ) : ℚ) / ((2 ^ 41 * (281 + 1) : ℕ) : ℚ)) *
        ((2 : ℚ) ^ 100 / ((2 : ℚ) ^ 100 + 1)) := by norm_num
  have hhi_eq : (((257 * 8631514233 * 281 : ℕ) : ℚ) / ((2 ^ 41 * (281 + 1) : ℕ) : ℚ)) =
      (4420865697621 : ℚ) / (4398046511104 : ℚ) := by norm_num
  exact checkGrahamMers127_sound compTree skip_root 4420865697621 4398046511104 5096911131766001521887434244096 5070602400912917610384859332608
    1152921504606846976 62 hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2.1 hconst.2.2.2.2.1 hconst.2.2.2.2.2
    hskip_root 21 1 1 1 [31, 71, 73, 281] 282 kernel_root rem Nat.zero_lt_one Nat.zero_lt_one (by norm_num)
    (by decide) hdisj
    (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl | rfl | rfl <;> norm_num)
    hrem_spec h127_min huniq hclosed hv3'
    (by simpa using hlo_cmp.trans hlb) (by rw [hhi_eq] at hub; simpa using hub)

end OMA.P_L223

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1.H3 :=
  OMA.P_L223.solve_H3
