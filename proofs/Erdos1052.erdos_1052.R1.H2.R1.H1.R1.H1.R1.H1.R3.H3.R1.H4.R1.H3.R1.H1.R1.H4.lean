import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H4_R1_H3_R1_H1_R1
import Mathlib

/-!
Proof of `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R3.H3.R1.H4.R1.H3.R1.H1.R1.H4`:
No prime support `U` containing `{5, 7, 11, 13, 31, 43, 61, 79}` with `17, 19, 23, 29, 47, 59, 103, 137, 547 ∉ U`
satisfies `∏ (p + 1) ∣ 2^a * 3^3 * ∏ p` in the abundance window `[459/256 * (1 - 2^-90), 459/256)`.
Proved via universal forest-peeling, exact Mersenne-gap lower bounds `nextMers`, Bernoulli
linearization, and a bottom-up chunked kernel-verified Graham search.
-/

namespace OMA.P_L133_H4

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
private def compTreeH4 : DivTree :=
  (.node 71497605631 53 (.node 2324215807 128431 (.node 134193151 1381 (.node 12541951 563 (.node 1708303 29 (.node 392191 173 (.node 79501 107 (.node 24487 47 (.node 10921 67 (.node 3901 47 (.node 3071 37 (.node 1247 29 .tip .tip) .tip) (.node 8137 79 (.node 7807 37 .tip .tip) .tip)) (.node 13303 53 (.node 13207 47 (.node 12247 37 .tip .tip) .tip) (.node 17887 31 (.node 16441 41 .tip .tip) .tip))) (.node 46603 29 (.node 32551 43 (.node 26623 79 (.node 24511 127 .tip .tip) .tip) (.node 35743 31 (.node 32761 181 .tip .tip) .tip)) (.node 65077 59 (.node 62431 149 (.node 53491 149 .tip .tip) .tip) (.node 79447 53 (.node 68197 47 .tip .tip) .tip)))) (.node 196093 157 (.node 158911 367 (.node 123943 41 (.node 105631 73 (.node 88063 83 .tip .tip) .tip) (.node 158887 59 (.node 131407 331 .tip .tip) .tip)) (.node 194563 53 (.node 174751 37 (.node 167527 233 .tip .tip) .tip) (.node 195847 151 (.node 195583 131 .tip .tip) .tip))) (.node 318463 31 (.node 247903 157 (.node 213823 37 (.node 202903 331 .tip .tip) .tip) (.node 286207 503 (.node 260311 163 .tip .tip) .tip)) (.node 391927 349 (.node 389371 401 (.node 320503 79 .tip .tip) .tip) (.node 391933 31 .tip .tip))))) (.node 999421 53 (.node 641023 137 (.node 526663 283 (.node 520831 31 (.node 495553 277 (.node 430687 83 .tip .tip) .tip) (.node 526333 107 (.node 525631 59 .tip .tip) .tip)) (.node 605851 79 (.node 605827 43 (.node 545557 317 .tip .tip) .tip) (.node 636583 53 (.node 631951 163 .tip .tip) .tip))) (.node 845311 887 (.node 777493 199 (.node 745663 43 (.node 704383 43 .tip .tip) .tip) (.node 845023 83 (.node 812023 107 .tip .tip) .tip)) (.node 999301 181 (.node 998911 967 (.node 855871 191 .tip .tip) .tip) (.node 999391 97 .tip .tip)))) (.node 1566841 29 (.node 1135543 101 (.node 1052383 59 (.node 1041247 67 (.node 1041037 307 .tip .tip) .tip) (.node 1052983 37 (.node 1052671 29 .tip .tip) .tip)) (.node 1342903 29 (.node 1340137 571 (.node 1219447 31 .tip .tip) .tip) (.node 1490563 739 (.node 1398013 173 .tip .tip) .tip))) (.node 1611373 1009 (.node 1567711 29 (.node 1567231 661 (.node 1566973 373 .tip .tip) .tip) (.node 1611271 499 (.node 1608073 53 .tip .tip) .tip)) (.node 1690111 701 (.node 1623121 43 (.node 1620727 277 .tip .tip) .tip) (.node 1703623 509 .tip .tip)))))) (.node 4576573 2017 (.node 3246247 127 (.node 2289241 337 (.node 2080513 71 (.node 1979167 37 (.node 1912291 449 (.node 1721977 197 .tip .tip) .tip) (.node 1998847 991 (.node 1998481 37 .tip .tip) .tip)) (.node 2104831 829 (.node 2096767 233 (.node 2083327 101 .tip .tip) .tip) (.node 2269741 569 (.node 2177863 101 .tip .tip) .tip))) (.node 2546023 89 (.node 2521963 727 (.node 2437921 139 (.node 2289631 839 .tip .tip) .tip) (.node 2542207 83 (.node 2527807 349 .tip .tip) .tip)) (.node 3133687 577 (.node 3133567 37 (.node 3113731 907 .tip .tip) .tip) (.node 3133951 379 (.node 3133693 79 .tip .tip) .tip)))) (.node 3997687 317 (.node 3445417 71 (.node 3416263 67 (.node 3381247 1069 (.node 3379213 251 .tip .tip) .tip) (.node 3444127 29 (.node 3421183 109 .tip .tip) .tip)) (.node 3958081 1249 (.node 3833623 41 (.node 3826111 1583 .tip .tip) .tip) (.node 3997207 53 (.node 3966463 41 .tip .tip) .tip))) (.node 4193767 41 (.node 4164757 31 (.node 4160773 113 (.node 4134103 1373 .tip .tip) .tip) (.node 4166551 367 (.node 4164991 181 .tip .tip) .tip)) (.node 4355641 137 (.node 4210903 53 (.node 4209133 463 .tip .tip) .tip) (.node 4575223 89 .tip .tip))))) (.node 7991293 2647 (.node 6209767 103 (.node 5095423 109 (.node 5044693 149 (.node 4885303 151 (.node 4877791 43 .tip .tip) .tip) (.node 5095063 59 (.node 5085181 587 .tip .tip) .tip)) (.node 5368807 71 (.node 5329591 29 (.node 5148223 619 .tip .tip) .tip) (.node 5918707 317 (.node 5591701 199 .tip .tip) .tip))) (.node 6814903 953 (.node 6492901 61 (.node 6482911 73 (.node 6445063 47 .tip .tip) .tip) (.node 6760063 191 (.node 6508267 29 .tip .tip) .tip)) (.node 6890941 257 (.node 6887911 107 (.node 6832183 31 .tip .tip) .tip) (.node 7990783 59 .tip .tip)))) (.node 10170367 1667 (.node 9078967 463 (.node 8388607 47 (.node 8387551 137 (.node 8268181 1181 .tip .tip) .tip) (.node 8426623 457 (.node 8418301 449 .tip .tip) .tip)) (.node 10090657 809 (.node 9157537 37 (.node 9156991 647 .tip .tip) .tip) (.node 10107661 2141 (.node 10090903 31 .tip .tip) .tip))) (.node 11270143 31 (.node 10721791 419 (.node 10256383 59 (.node 10176223 137 .tip .tip) .tip) (.node 11182081 29 (.node 10743463 509 .tip .tip) .tip)) (.node 12534733 449 (.node 12419551 907 (.node 11930623 67 .tip .tip) .tip) (.node 12534751 113 .tip .tip))))))) (.node 45088423 1213 (.node 25729183 1777 (.node 16836607 43 (.node 15988831 29 (.node 13524991 29 (.node 12984997 137 (.node 12965503 37 (.node 12958093 31 .tip .tip) .tip) (.node 13516861 2113 (.node 12992383 3449 .tip .tip) .tip)) (.node 13775737 2099 (.node 13674343 683 (.node 13631461 557 .tip .tip) .tip) (.node 15304447 331 (.node 13781671 631 .tip .tip) .tip))) (.node 16721581 109 (.node 16646143 113 (.node 16530781 31 (.node 15990661 223 .tip .tip) .tip) (.node 16705063 31 (.node 16659967 53 .tip .tip) .tip)) (.node 16777087 71 (.node 16775167 1531 (.node 16775071 1447 .tip .tip) .tip) (.node 16836541 1117 (.node 16817167 317 .tip .tip) .tip)))) (.node 21439687 37 (.node 20344381 151 (.node 19543423 31 (.node 17455513 103 (.node 16852903 2287 .tip .tip) .tip) (.node 20340223 29 (.node 20338687 1621 .tip .tip) .tip)) (.node 20503423 79 (.node 20370661 587 (.node 20352511 283 .tip .tip) .tip) (.node 20510263 239 (.node 20503543 2357 .tip .tip) .tip))) (.node 23860483 31 (.node 22544383 41 (.node 22364191 29 (.node 21442207 911 .tip .tip) .tip) (.node 23844493 41 (.node 23674831 199 .tip .tip) .tip)) (.node 25068541 89 (.node 24839167 29 (.node 24839071 41 .tip .tip) .tip) (.node 25069567 1307 .tip .tip))))) (.node 33673183 83 (.node 31758037 43 (.node 27259543 53 (.node 25931767 619 (.node 25931263 47 (.node 25780351 101 .tip .tip) .tip) (.node 25971607 191 (.node 25956103 103 .tip .tip) .tip)) (.node 27552991 397 (.node 27262897 59 (.node 27259621 4007 .tip .tip) .tip) (.node 27564013 41 (.node 27564007 29 .tip .tip) .tip))) (.node 33072727 113 (.node 31981561 467 (.node 31977541 79 (.node 31913983 139 .tip .tip) .tip) (.node 33059623 29 (.node 32078341 239 .tip .tip) .tip)) (.node 33550303 29 (.node 33550207 761 (.node 33288223 887 .tip .tip) .tip) (.node 33554431 31 .tip .tip)))) (.node 38774521 31 (.node 36336007 199 (.node 34845133 263 (.node 34844791 1699 (.node 33677311 191 .tip .tip) .tip) (.node 34866037 113 (.node 34845823 37 .tip .tip) .tip)) (.node 36627901 3259 (.node 36348343 47 (.node 36336031 103 .tip .tip) .tip) (.node 36634111 439 (.node 36627967 59 .tip .tip) .tip))) (.node 42950377 37 (.node 40681471 41 (.node 39021361 59 (.node 38781481 151 .tip .tip) .tip) (.node 42887167 31 (.node 41130703 53 .tip .tip) .tip)) (.node 44736511 2731 (.node 44731381 59 (.node 42950461 1109 .tip .tip) .tip) (.node 44791423 37 .tip .tip)))))) (.node 77549047 239 (.node 63516127 229 (.node 54090061 211 (.node 51908881 71 (.node 49775617 3947 (.node 49678207 311 (.node 47349541 197 .tip .tip) .tip) (.node 50143231 233 (.node 50139007 53 .tip .tip) .tip)) (.node 51940087 43 (.node 51939991 139 (.node 51939967 191 .tip .tip) .tip) (.node 54067423 59 (.node 51969943 29 .tip .tip) .tip))) (.node 61190287 47 (.node 54664963 1367 (.node 54660223 31 (.node 54519217 29 .tip .tip) .tip) (.node 55127551 131 (.node 55102951 1213 .tip .tip) .tip)) (.node 63430657 2143 (.node 63329311 31 (.node 61300423 31 .tip .tip) .tip) (.node 63430903 71 .tip .tip)))) (.node 67100287 29 (.node 66145663 461 (.node 63955327 5821 (.node 63930367 3109 (.node 63832063 47 .tip .tip) .tip) (.node 63963127 619 (.node 63963013 31 .tip .tip) .tip)) (.node 66755263 5651 (.node 66639871 8059 (.node 66576193 61 .tip .tip) .tip) (.node 67096573 397 (.node 66853561 37 .tip .tip) .tip))) (.node 72683623 31 (.node 69691561 107 (.node 67379881 4703 (.node 67346413 109 .tip .tip) .tip) (.node 72672031 179 (.node 72631807 167 .tip .tip) .tip)) (.node 73255807 41 (.node 72696823 29 (.node 72696703 43 .tip .tip) .tip) (.node 77504101 103 .tip .tip))))) (.node 102913687 37 (.node 89462101 211 (.node 80846167 61 (.node 80726983 1013 (.node 80699791 1129 (.node 78159853 43 .tip .tip) .tip) (.node 80846113 29 (.node 80727061 263 .tip .tip) .tip)) (.node 85263481 859 (.node 82260643 4441 (.node 81410047 29 .tip .tip) .tip) (.node 89456767 1033 (.node 89456701 7951 .tip .tip) .tip))) (.node 99439183 53 (.node 94699327 31 (.node 90177277 113 (.node 90166441 2137 .tip .tip) .tip) (.node 95389981 2017 (.node 95389663 37 .tip .tip) .tip)) (.node 100138243 37 (.node 100126783 8807 (.node 99493831 199 .tip .tip) .tip) (.node 100274221 2971 .tip .tip)))) (.node 122380567 389 (.node 109038463 29 (.node 103879807 1373 (.node 103726591 29 (.node 103128061 43 .tip .tip) .tip) (.node 108134911 89 (.node 103880191 449 .tip .tip) .tip)) (.node 110211967 43 (.node 109394407 2129 (.node 109372183 5113 .tip .tip) .tip) (.node 110256127 347 (.node 110255071 29 .tip .tip) .tip))) (.node 127926247 43 (.node 127663153 349 (.node 126666751 29 (.node 122386687 1321 .tip .tip) .tip) (.node 127845127 97 (.node 127837321 47 .tip .tip) .tip)) (.node 133510183 101 (.node 133168897 109 (.node 132290911 101 .tip .tip) .tip) (.node 133707037 359 .tip .tip)))))))) (.node 558575047 67 (.node 266559487 661 (.node 198713341 1699 (.node 156079327 31 (.node 139464151 79 (.node 134709247 2749 (.node 134216701 31 (.node 134216671 229 (.node 134200831 41 .tip .tip) .tip) (.node 134692351 313 (.node 134684581 1709 .tip .tip) .tip)) (.node 134825293 31 (.node 134748841 71 (.node 134748583 73 .tip .tip) .tip) (.node 139383037 31 (.node 139379167 2683 .tip .tip) .tip))) (.node 145393447 491 (.node 145344103 37 (.node 145306201 79 (.node 139644121 157 .tip .tip) .tip) (.node 145367143 7057 (.node 145366993 89 .tip .tip) .tip)) (.node 146538463 37 (.node 146511487 31 (.node 145393663 1759 .tip .tip) .tip) (.node 155098087 53 (.node 155008723 149 .tip .tip) .tip)))) (.node 178913407 89 (.node 162755071 3539 (.node 162696091 31 (.node 161454463 97 (.node 156319711 653 .tip .tip) .tip) (.node 162745927 43 (.node 162709471 7237 .tip .tip) .tip)) (.node 171506497 211 (.node 170417857 10247 (.node 162965293 13627 .tip .tip) .tip) (.node 178913341 617 (.node 178913311 59 .tip .tip) .tip))) (.node 180332023 53 (.node 179163703 2297 (.node 178946023 37 (.node 178945783 113 .tip .tip) .tip) (.node 179166103 4451 (.node 179164543 1123 .tip .tip) .tip)) (.node 190889983 47 (.node 190791427 59 (.node 180332797 31 .tip .tip) .tip) (.node 198712573 31 .tip .tip))))) (.node 218076973 3229 (.node 207454207 59 (.node 200667127 15649 (.node 200252803 1487 (.node 200241343 461 (.node 198858343 461 .tip .tip) .tip) (.node 200572927 11813 (.node 200556541 331 .tip .tip) .tip)) (.node 206136493 2099 (.node 205833217 43 (.node 205827121 5827 .tip .tip) .tip) (.node 207453943 7069 (.node 207453823 1451 .tip .tip) .tip))) (.node 216399871 31 (.node 207773641 4919 (.node 207760351 47 (.node 207759967 79 .tip .tip) .tip) (.node 216360247 73 (.node 216269791 29 .tip .tip) .tip)) (.node 218063863 2503 (.node 217932823 313 (.node 216932761 31 .tip .tip) .tip) (.node 218076871 1307 .tip .tip)))) (.node 253538881 5237 (.node 220506751 31 (.node 220373137 71 (.node 218623183 331 (.node 218077183 14639 .tip .tip) .tip) (.node 220472191 73 (.node 220413097 5281 .tip .tip) .tip)) (.node 244871167 101 (.node 242861083 967 (.node 233299621 1747 .tip .tip) .tip) (.node 253317247 137 (.node 245231743 29 .tip .tip) .tip))) (.node 255852031 9013 (.node 254064511 43 (.node 254064277 8179 (.node 253722631 31 .tip .tip) .tip) (.node 255821311 491 (.node 255819847 4861 .tip .tip) .tip)) (.node 266305537 41 (.node 256461811 139 (.node 256359721 73 .tip .tip) .tip) (.node 266337541 131 .tip .tip)))))) (.node 401113087 47 (.node 312694783 1091 (.node 279287521 5119 (.node 269646463 31 (.node 267348811 193 (.node 267281023 29 (.node 267020023 29 .tip .tip) .tip) (.node 269519527 41 (.node 269074681 1319 .tip .tip) .tip)) (.node 276588727 31 (.node 276588721 1453 (.node 269651881 211 .tip .tip) .tip) (.node 278766247 4273 (.node 278757991 149 .tip .tip) .tip))) (.node 309739783 1193 (.node 290688127 43 (.node 290526721 107 (.node 279288133 149 .tip .tip) .tip) (.node 290786911 883 (.node 290734183 509 .tip .tip) .tip)) (.node 312178687 83 (.node 310193167 41 (.node 310016683 271 .tip .tip) .tip) (.node 312638797 743 .tip .tip)))) (.node 357892063 61 (.node 325493887 353 (.node 323384671 41 (.node 322909183 59 (.node 322876417 47 .tip .tip) .tip) (.node 325493821 281 (.node 325451647 347 .tip .tip) .tip)) (.node 328056823 307 (.node 325930981 991 (.node 325510111 41 .tip .tip) .tip) (.node 355531927 37 (.node 328164223 151 .tip .tip) .tip))) (.node 378797311 2791 (.node 358332181 433 (.node 358331263 31 (.node 358124233 53 .tip .tip) .tip) (.node 378795847 241 (.node 360710143 139 .tip .tip) .tip)) (.node 397979137 73 (.node 397975327 2423 (.node 382090573 29 .tip .tip) .tip) (.node 401096671 1009 .tip .tip))))) (.node 437577631 1409 (.node 415520767 37 (.node 412512223 37 (.node 411666181 37 (.node 411654751 229 (.node 401145343 97 .tip .tip) .tip) (.node 412508191 1091 (.node 411666943 181 .tip .tip) .tip)) (.node 414907903 43 (.node 414906367 3823 (.node 414900223 61 .tip .tip) .tip) (.node 415519231 1069 (.node 414908287 67 .tip .tip) .tip))) (.node 435945463 79 (.node 433865527 59 (.node 432539647 227 (.node 415545727 29 .tip .tip) .tip) (.node 435945343 31 (.node 433908451 97 .tip .tip) .tip)) (.node 437235361 911 (.node 436153951 277 (.node 436127743 409 .tip .tip) .tip) (.node 437245603 521 .tip .tip)))) (.node 513253471 2777 (.node 503327161 29 (.node 441020413 631 (.node 441020287 277 (.node 437578753 487 .tip .tip) .tip) (.node 486631741 1129 (.node 441024127 37 .tip .tip) .tip)) (.node 511640671 353 (.node 511380511 1429 (.node 511349287 37 .tip .tip) .tip) (.node 511705087 29 (.node 511701061 53 .tip .tip) .tip))) (.node 536870911 233 (.node 533331943 3359 (.node 533053897 31 (.node 529163647 47 .tip .tip) .tip) (.node 536803327 5197 (.node 534828493 139 .tip .tip) .tip)) (.node 557420881 331 (.node 553177447 191 (.node 538247167 131 .tip .tip) .tip) (.node 557533183 307 .tip .tip))))))) (.node 1117152991 20693 (.node 831520741 29 (.node 715784191 41 (.node 624341791 823 (.node 586047487 3361 (.node 581468263 223 (.node 581053951 7523 (.node 558576511 29 .tip .tip) .tip) (.node 586045951 653 (.node 585522463 14447 .tip .tip) .tip)) (.node 620310121 1693 (.node 620032603 163 (.node 619479583 61 .tip .tip) .tip) (.node 624067981 277 (.node 620392447 29 .tip .tip) .tip))) (.node 656406697 5279 (.node 650987521 101 (.node 650903551 73 (.node 645802111 41 .tip .tip) .tip) (.node 656392063 7583 (.node 651280381 34061 .tip .tip) .tip)) (.node 687478783 1321 (.node 686194687 7127 (.node 682107001 2153 .tip .tip) .tip) (.node 715653247 10333 (.node 711063601 367 .tip .tip) .tip)))) (.node 823329823 157 (.node 795958783 311 (.node 721418911 487 (.node 721414783 167 (.node 721332223 113 .tip .tip) .tip) (.node 794850943 31 (.node 757155457 37 .tip .tip) .tip)) (.node 802225663 71 (.node 796409881 107 (.node 796022791 4789 .tip .tip) .tip) (.node 823317631 5939 (.node 802226167 191 .tip .tip) .tip))) (.node 831094567 257 (.node 829791223 25307 (.node 829699153 53 (.node 825024511 47 .tip .tip) .tip) (.node 831039871 109 (.node 829816831 71 .tip .tip) .tip)) (.node 831519103 103 (.node 831094783 163 (.node 831094573 107 .tip .tip) .tip) (.node 831520663 47 .tip .tip))))) (.node 1023283783 2423 (.node 882027007 53 (.node 872307487 229 (.node 867815077 449 (.node 865079167 823 (.node 865079041 487 .tip .tip) .tip) (.node 872303743 271 (.node 871784503 67 .tip .tip) .tip)) (.node 875157253 53 (.node 872415223 547 (.node 872412733 157 .tip .tip) .tip) (.node 881652391 37 (.node 881647231 41 .tip .tip) .tip))) (.node 1014829567 29 (.node 979044511 31 (.node 933197731 113 (.node 882048511 3329 .tip .tip) .tip) (.node 1014578857 3491 (.node 981010801 379 .tip .tip) .tip)) (.node 1016257111 1987 (.node 1015414783 2137 (.node 1014894337 31 .tip .tip) .tip) (.node 1022885887 7417 .tip .tip)))) (.node 1073733613 29 (.node 1066237951 131 (.node 1023408103 97 (.node 1023402361 9007 (.node 1023285247 2797 .tip .tip) .tip) (.node 1057907863 311 (.node 1025847247 29 .tip .tip) .tip)) (.node 1069395247 257 (.node 1068081127 10639 (.node 1066663903 31 .tip .tip) .tip) (.node 1073604607 43 (.node 1073545183 1483 .tip .tip) .tip))) (.node 1115044351 67 (.node 1077538687 79039 (.node 1076494303 103 (.node 1073733631 8941 .tip .tip) .tip) (.node 1078602367 439 (.node 1077542623 3257 .tip .tip) .tip)) (.node 1117142017 103 (.node 1115064991 43151 (.node 1115064217 307 .tip .tip) .tip) (.node 1117151071 13873 .tip .tip)))))) (.node 1659630463 2897 (.node 1302556663 29 (.node 1241006407 577 (.node 1172094463 397 (.node 1162937473 6143 (.node 1162106887 9043 (.node 1117152997 1987 .tip .tip) .tip) (.node 1172092927 82699 (.node 1171257343 47 .tip .tip) .tip)) (.node 1172307943 61 (.node 1172304613 29 (.node 1172160391 1889 .tip .tip) .tip) (.node 1238955271 30071 (.node 1172307967 829 .tip .tip) .tip))) (.node 1301676031 3049 (.node 1250555191 1783 (.node 1248603457 47 (.node 1241007301 101 .tip .tip) .tip) (.node 1301675743 683 (.node 1250778103 41 .tip .tip) .tip)) (.node 1302040447 227 (.node 1301975263 53 (.node 1301806591 31 .tip .tip) .tip) (.node 1302528001 347 .tip .tip)))) (.node 1591916551 109 (.node 1514309941 3677 (.node 1312784383 29 (.node 1312067143 12227 (.node 1302560767 577 .tip .tip) .tip) (.node 1442663071 233 (.node 1316872663 701 .tip .tip) .tip)) (.node 1589702143 41 (.node 1526236687 47 (.node 1515183391 74161 .tip .tip) .tip) (.node 1591913503 4451 (.node 1589706751 53 .tip .tip) .tip))) (.node 1605337021 29 (.node 1604386807 29 (.node 1604386687 1693 (.node 1602028543 61 .tip .tip) .tip) (.node 1604571181 619 (.node 1604386813 103 .tip .tip) .tip)) (.node 1650048997 31 (.node 1650048991 6343 (.node 1605337087 53 .tip .tip) .tip) (.node 1659621001 41 .tip .tip))))) (.node 2045514241 104347 (.node 1749529303 463 (.node 1680429097 739 (.node 1662832183 2833 (.node 1662079717 89 (.node 1662078973 71 .tip .tip) .tip) (.node 1664851381 71 (.node 1663041223 28643 .tip .tip) .tip)) (.node 1731195673 7529 (.node 1731185767 863 (.node 1731185713 13729 .tip .tip) .tip) (.node 1744830463 229 (.node 1738191493 179 .tip .tip) .tip))) (.node 2029789183 353 (.node 1943659261 3583 (.node 1764098047 47 (.node 1750313527 37 .tip .tip) .tip) (.node 2026668031 227 (.node 1958187001 37 .tip .tip) .tip)) (.node 2032514431 1031 (.node 2032496071 20921 (.node 2030829313 29 .tip .tip) .tip) (.node 2045397181 71 .tip .tip)))) (.node 2140351573 11149 (.node 2046819967 47 (.node 2045767873 307 (.node 2045640703 89 (.node 2045522047 29 .tip .tip) .tip) (.node 2046558781 167 (.node 2045771263 659 .tip .tip) .tip)) (.node 2130702367 61 (.node 2053013887 43 (.node 2046820081 41 .tip .tip) .tip) (.node 2138240833 43 (.node 2133327871 3691 .tip .tip) .tip))) (.node 2155085311 31 (.node 2147466751 31 (.node 2147213311 71 (.node 2147090431 7247 .tip .tip) .tip) (.node 2154822751 43 (.node 2152597471 29 .tip .tip) .tip)) (.node 2234306047 127 (.node 2230129897 37 (.node 2230063903 79 .tip .tip) .tip) (.node 2324213791 797 .tip .tip))))))))) (.node 16238311423 113 (.node 6996503167 1979 (.node 4231631863 24967 (.node 3208904701 89 (.node 2728428007 7753 (.node 2587074073 71 (.node 2344583167 11071 (.node 2326295263 307 (.node 2325874951 149 (.node 2325871903 41 .tip .tip) .tip) (.node 2344189951 199 (.node 2344185847 167 .tip .tip) .tip)) (.node 2481569791 6007 (.node 2480119021 43987 (.node 2462179471 1103 .tip .tip) .tip) (.node 2583265567 29 (.node 2501556223 191 .tip .tip) .tip))) (.node 2624436223 31 (.node 2603934847 83 (.node 2603614207 1303 (.node 2603286451 83 .tip .tip) .tip) (.node 2605121527 193 (.node 2603950087 71437 .tip .tip) .tip)) (.node 2625634303 170021 (.node 2625629287 10597 (.node 2625626791 59 .tip .tip) .tip) (.node 2726685727 431 (.node 2726676961 443 .tip .tip) .tip)))) (.node 3157194091 1619 (.node 2863136383 743 (.node 2862613471 1123 (.node 2844254407 2339 (.node 2750326783 23827 .tip .tip) .tip) (.node 2862616573 11393 (.node 2862614527 61 .tip .tip) .tip)) (.node 2885312383 31 (.node 2866659241 1439 (.node 2863136767 149 .tip .tip) .tip) (.node 3054239743 4397 (.node 2885675647 179 .tip .tip) .tip))) (.node 3203861503 83 (.node 3179405311 41 (.node 3179405287 47 (.node 3179025391 271 .tip .tip) .tip) (.node 3185639551 179 (.node 3185590783 31 .tip .tip) .tip)) (.node 3208762861 67 (.node 3204044863 109 (.node 3204038743 3313 .tip .tip) .tip) (.node 3208896511 44699 .tip .tip))))) (.node 3732790927 251 (.node 3461955481 83 (.node 3319267327 2113 (.node 3293331487 97 (.node 3293329201 59 (.node 3293270527 137 .tip .tip) .tip) (.node 3319169023 38039 (.node 3300098047 79 .tip .tip) .tip)) (.node 3326050303 1051 (.node 3325658023 79 (.node 3324165631 101 .tip .tip) .tip) (.node 3326083063 193 (.node 3326082967 293 .tip .tip) .tip))) (.node 3489234943 89 (.node 3487124743 41 (.node 3462397951 37 (.node 3462371281 59 .tip .tip) .tip) (.node 3489229951 61 (.node 3489021847 4261 .tip .tip) .tip)) (.node 3500629777 461 (.node 3497969413 31 (.node 3489654061 59 .tip .tip) .tip) (.node 3528193783 199 .tip .tip)))) (.node 4091040193 17449 (.node 4059318271 103 (.node 4053075967 71 (.node 3923707903 43 (.node 3732793951 37 .tip .tip) .tip) (.node 4058302903 181 (.node 4056622111 131 .tip .tip) .tip)) (.node 4073949433 101 (.node 4065028837 61 (.node 4065028447 487 .tip .tip) .tip) (.node 4090781983 281 (.node 4084737823 23789 .tip .tip) .tip))) (.node 4093640167 3833 (.node 4093608373 31 (.node 4093509631 149 (.node 4091250193 83 .tip .tip) .tip) (.node 4093632511 76831 (.node 4093609447 239 .tip .tip) .tip)) (.node 4106011333 79 (.node 4093640701 241 (.node 4093640191 101 .tip .tip) .tip) (.node 4106012167 47 .tip .tip)))))) (.node 5251258567 409 (.node 4651746943 29 (.node 4294959103 59 (.node 4278267541 30467 (.node 4272320383 1607 (.node 4264951807 2909 (.node 4261404481 3931 .tip .tip) .tip) (.node 4277580991 10477 (.node 4276494367 29 .tip .tip) .tip)) (.node 4294418431 37 (.node 4278627967 31 (.node 4278625213 47 .tip .tip) .tip) (.node 4294443007 33601 (.node 4294436863 21407 .tip .tip) .tip))) (.node 4466839303 83 (.node 4314409471 83 (.node 4305194911 577 (.node 4294967293 9241 .tip .tip) .tip) (.node 4460259967 563 (.node 4460177143 509 .tip .tip) .tip)) (.node 4468611967 67 (.node 4468610143 683 (.node 4468600351 59 .tip .tip) .tip) (.node 4468611991 2083 .tip .tip)))) (.node 5166531967 32479 (.node 4962494353 31 (.node 4688371711 233 (.node 4687807591 503 (.node 4652596831 269 .tip .tip) .tip) (.node 4960278403 461 (.node 4688641567 97 .tip .tip) .tip)) (.node 5002220767 3559 (.node 4994733361 31 (.node 4964025631 293 .tip .tip) .tip) (.node 5166526921 55021 (.node 5002706503 311 .tip .tip) .tip))) (.node 5207188687 21803 (.node 5206048681 89 (.node 5174151397 22937 (.node 5166546943 421 .tip .tip) .tip) (.node 5206704127 149 (.node 5206562971 28309 .tip .tip) .tip)) (.node 5249171383 1613 (.node 5207902207 277 (.node 5207901151 83 .tip .tip) .tip) (.node 5250620071 31 .tip .tip))))) (.node 6408878173 97 (.node 5770652287 293 (.node 5726265343 73 (.node 5497648381 103 (.node 5489515621 947 (.node 5453355871 53 .tip .tip) .tip) (.node 5726262613 2339 (.node 5725541761 106397 .tip .tip) .tip)) (.node 5733265381 41 (.node 5733263743 127 (.node 5726273023 11351 .tip .tip) .tip) (.node 5733318397 1871 (.node 5733314911 59 .tip .tip) .tip))) (.node 6108478723 21019 (.node 5771350951 149 (.node 5771345791 677 (.node 5770657663 43 .tip .tip) .tip) (.node 6107414023 5861 (.node 6060756991 37 .tip .tip) .tip)) (.node 6368182333 27647 (.node 6358802431 1447 (.node 6358802413 347 .tip .tip) .tip) (.node 6371279071 101 .tip .tip)))) (.node 6648318871 47 (.node 6600187903 71 (.node 6417743743 163 (.node 6417550207 347 (.node 6417547231 2879 .tip .tip) .tip) (.node 6418321453 271 (.node 6418284727 29 .tip .tip) .tip)) (.node 6637686301 193 (.node 6600195967 353 (.node 6600195841 53 .tip .tip) .tip) (.node 6647540743 107 (.node 6638484007 43 .tip .tip) .tip))) (.node 6978043903 67 (.node 6652147111 30949 (.node 6648756607 86389 (.node 6648331903 311 .tip .tip) .tip) (.node 6975125503 43 (.node 6924743071 653 .tip .tip) .tip)) (.node 6979308541 50647 (.node 6979301887 1367 (.node 6979268503 3313 .tip .tip) .tip) (.node 6995941783 1087 .tip .tip))))))) (.node 10415739391 131 (.node 8589868927 761 (.node 8181555973 47 (.node 7832748031 181 (.node 7056324607 109 (.node 7052292607 13421 (.node 7007507641 739 (.node 7001263501 283 .tip .tip) .tip) (.node 7053565951 33533 (.node 7053565933 5233 .tip .tip) .tip)) (.node 7464241207 66373 (.node 7056386047 337 (.node 7056326623 47 .tip .tip) .tip) (.node 7786107871 293 (.node 7786102861 47 .tip .tip) .tip))) (.node 8116635871 7603 (.node 8106672127 281 (.node 7847415181 25913 (.node 7847405791 131 .tip .tip) .tip) (.node 8116630237 179 (.node 8116605823 1787 .tip .tip) .tip)) (.node 8169460063 3371 (.node 8123318143 37 (.node 8123318017 73 .tip .tip) .tip) (.node 8181064543 367 (.node 8169979903 89 .tip .tip) .tip)))) (.node 8521265023 191 (.node 8187279871 71 (.node 8186281981 1249 (.node 8186265601 31643 (.node 8181588607 113 .tip .tip) .tip) (.node 8187257983 79 (.node 8187216991 1523 .tip .tip) .tip)) (.node 8187281407 103 (.node 8187280351 14303 (.node 8187280327 31 .tip .tip) .tip) (.node 8521264897 3079 (.node 8206777861 1613 .tip .tip) .tip))) (.node 8544640681 2251 (.node 8533287073 41 (.node 8533245757 227 (.node 8521773151 2267 .tip .tip) .tip) (.node 8543121343 271 (.node 8533311433 12821 .tip .tip) .tip)) (.node 8588869633 1447 (.node 8588296201 61 (.node 8552996863 16193 .tip .tip) .tip) (.node 8589867007 43 .tip .tip))))) (.node 9375598801 31 (.node 8850795607 10273 (.node 8620326853 97 (.node 8619258121 7669 (.node 8611954303 313 (.node 8610390013 3461 .tip .tip) .tip) (.node 8620306423 53 (.node 8619291007 37 .tip .tip) .tip)) (.node 8620343293 29 (.node 8620343287 37 (.node 8620335103 677 .tip .tip) .tip) (.node 8850664033 53 (.node 8628686503 857 .tip .tip) .tip))) (.node 9296855167 5077 (.node 8920530943 619 (.node 8920519591 71 (.node 8850828373 277 .tip .tip) .tip) (.node 8937223807 127 (.node 8925705727 563 .tip .tip) .tip)) (.node 9303493783 193 (.node 9303492223 208519 (.node 9296863231 1483 .tip .tip) .tip) (.node 9303493861 1489 .tip .tip)))) (.node 9926181367 62119 (.node 9378332671 47 (.node 9376743391 29 (.node 9376742911 78191 (.node 9376735231 61 .tip .tip) .tip) (.node 9377283031 31 (.node 9376753663 71 .tip .tip) .tip)) (.node 9848729623 401 (.node 9843020953 101 (.node 9378463741 37 .tip .tip) .tip) (.node 9924961951 521 (.node 9920476087 96737 .tip .tip) .tip))) (.node 10348309501 151 (.node 10333053847 227 (.node 10000446151 97 (.node 9928059373 37 .tip .tip) .tip) (.node 10333067263 4789 (.node 10333053943 233 .tip .tip) .tip)) (.node 10413406207 37 (.node 10413145807 919 (.node 10413125917 43 .tip .tip) .tip) (.node 10414376611 83 .tip .tip)))))) (.node 13172935807 101 (.node 11542636543 5527 (.node 10913725663 47 (.node 10502507167 103 (.node 10497818623 467 (.node 10497061303 2153 (.node 10415802367 61609 .tip .tip) .tip) (.node 10502454583 1367 (.node 10501215103 181 .tip .tip) .tip)) (.node 10893340663 8111 (.node 10893339697 1721 (.node 10502517127 29 .tip .tip) .tip) (.node 10913725441 5651 (.node 10906742911 3929 .tip .tip) .tip))) (.node 11466637183 43 (.node 11451132673 43 (.node 11450454013 139 (.node 11450453983 277 .tip .tip) .tip) (.node 11459970481 73 (.node 11452459351 173 .tip .tip) .tip)) (.node 11541299071 5647 (.node 11540594437 194309 (.node 11539207681 43 .tip .tip) .tip) (.node 11542633447 29 .tip .tip)))) (.node 12736364671 7873 (.node 12628776367 4211 (.node 12209861407 31 (.node 12131580343 521 (.node 12121467013 1657 .tip .tip) .tip) (.node 12216956683 73 (.node 12210651391 43 .tip .tip) .tip)) (.node 12716052421 179 (.node 12715325341 641 (.node 12652417153 5569 .tip .tip) .tip) (.node 12717621151 14557 (.node 12717615103 809 .tip .tip) .tip))) (.node 12835051447 47 (.node 12742558207 5333 (.node 12742558111 15241 (.node 12736379911 58787 .tip .tip) .tip) (.node 12817767811 31 (.node 12817756351 43 .tip .tip) .tip)) (.node 12836667391 21227 (.node 12835586047 37 (.node 12835088173 443 .tip .tip) .tip) (.node 12841128991 101 .tip .tip))))) (.node 13950255103 10939 (.node 13304331871 139273 (.node 13296637951 18587 (.node 13275372577 8893 (.node 13200391957 229 (.node 13173325951 29 .tip .tip) .tip) (.node 13296631807 1289 (.node 13276705873 23957 .tip .tip) .tip)) (.node 13297516543 37 (.node 13297513183 46549 (.node 13296662527 71 .tip .tip) .tip) (.node 13304305351 157733 (.node 13302695521 89 .tip .tip) .tip))) (.node 13849485127 359 (.node 13841266687 97 (.node 13423683583 37 (.node 13318810711 5521 .tip .tip) .tip) (.node 13849482841 31 (.node 13841268481 193 .tip .tip) .tip)) (.node 13948538887 53 (.node 13885054663 1987 (.node 13849552183 55793 .tip .tip) .tip) (.node 13950228493 41491 .tip .tip)))) (.node 14112653311 31 (.node 13958643583 421 (.node 13958533471 269 (.node 13956926461 569 (.node 13956087391 109 .tip .tip) .tip) (.node 13958617087 4519 (.node 13958536183 167 .tip .tip) .tip)) (.node 13994393143 79 (.node 13991883463 599 (.node 13991858563 41 .tip .tip) .tip) (.node 14106438271 151 (.node 14002394143 5903 .tip .tip) .tip))) (.node 16213220557 1907 (.node 14112784351 263 (.node 14112784297 53 (.node 14112776191 89 .tip .tip) .tip) (.node 15695932543 41 (.node 14112784381 61 .tip .tip) .tip)) (.node 16237240321 37 (.node 16233261727 179 (.node 16232566087 73 .tip .tip) .tip) (.node 16238248447 2477 .tip .tip)))))))) (.node 34172484613 1069 (.node 22919935957 701 (.node 17840973823 41 (.node 17064441991 4133 (.node 16413555601 52253 (.node 16366108663 3109 (.node 16340976241 59 (.node 16340883703 15017 (.node 16246636543 10369 .tip .tip) .tip) (.node 16366045441 231607 (.node 16363177471 29 .tip .tip) .tip)) (.node 16374437887 10267 (.node 16372470271 42017 (.node 16366127383 31 .tip .tip) .tip) (.node 16374562807 10289 (.node 16374531583 47 .tip .tip) .tip))) (.node 17045517343 131 (.node 17043473143 193 (.node 16926525823 359 (.node 16413555967 2239 .tip .tip) .tip) (.node 17045516833 41 (.node 17043505663 251 .tip .tip) .tip)) (.node 17057724631 103 (.node 17057659657 4003 (.node 17045521153 61 .tip .tip) .tip) (.node 17059807231 61 (.node 17059807021 241 .tip .tip) .tip)))) (.node 17220779647 167 (.node 17176690693 263 (.node 17089346821 46457 (.node 17089298047 61 (.node 17086198663 14051 .tip .tip) .tip) (.node 17122812337 29059 (.node 17114511871 521 .tip .tip) .tip)) (.node 17179737823 59 (.node 17177673727 73 (.node 17177640967 67 .tip .tip) .tip) (.node 17179820023 29 (.node 17179738111 61 .tip .tip) .tip))) (.node 17701431193 5407 (.node 17240621053 822431 (.node 17240619007 47 (.node 17238516247 61 .tip .tip) .tip) (.node 17701132237 1489 (.node 17240686591 41 .tip .tip) .tip)) (.node 17840511487 1289 (.node 17701678591 5717 (.node 17701678573 47 .tip .tip) .tip) (.node 17840709631 59 .tip .tip))))) (.node 20825099011 47 (.node 18756927487 29 (.node 18593725951 41 (.node 17841056383 1783 (.node 17841039871 47 (.node 17841027487 89 .tip .tip) .tip) (.node 17874401407 283 (.node 17841057991 1901 .tip .tip) .tip)) (.node 18751208353 2843 (.node 18751181221 263 (.node 18606999583 31 .tip .tip) .tip) (.node 18756927313 29 (.node 18756927103 79 .tip .tip) .tip))) (.node 20666107687 29 (.node 19856116831 283 (.node 19841050111 73 (.node 19841024761 47 .tip .tip) .tip) (.node 20012449663 211 (.node 19856118781 271 .tip .tip) .tip)) (.node 20696605693 59 (.node 20666186623 163 (.node 20666127871 29 .tip .tip) .tip) (.node 20696619007 11699 .tip .tip)))) (.node 21004550143 101 (.node 20838348721 29 (.node 20831604223 31 (.node 20828913661 61 (.node 20826812407 641 .tip .tip) .tip) (.node 20832648961 71 (.node 20832647167 83 .tip .tip) .tip)) (.node 20996625751 193 (.node 20995597201 37 (.node 20995489663 59 .tip .tip) .tip) (.node 21002480287 131 (.node 20996685823 421 .tip .tip) .tip))) (.node 21827451391 8123 (.node 21069962623 44351 (.node 21005074303 29 (.node 21004908541 59 .tip .tip) .tip) (.node 21827424061 857 (.node 21813378151 653 .tip .tip) .tip)) (.node 22900903933 27793 (.node 22754063341 277 (.node 21955423921 491 .tip .tip) .tip) (.node 22900915711 79 .tip .tip)))))) (.node 27913846783 283 (.node 25670188927 461 (.node 25432106107 137 (.node 24243027967 379 (.node 23078305303 59 (.node 22933259647 71 (.node 22933061527 163 .tip .tip) .tip) (.node 24228959071 113 (.node 23078404357 557 .tip .tip) .tip)) (.node 24430795483 173 (.node 24419753983 563 (.node 24419722783 31 .tip .tip) .tip) (.node 25430552401 47 (.node 24433917187 31 .tip .tip) .tip))) (.node 25452596863 163 (.node 25435234303 101 (.node 25435209727 269 (.node 25435209661 491 .tip .tip) .tip) (.node 25435242463 59167 (.node 25435242367 29 .tip .tip) .tip)) (.node 25485116287 2417 (.node 25472745343 67 (.node 25470616063 59 .tip .tip) .tip) (.node 25670187007 503 .tip .tip)))) (.node 26593263583 1361 (.node 26400783967 263 (.node 25685393407 244877 (.node 25685197441 137 (.node 25671172063 5059 .tip .tip) .tip) (.node 26400524287 317 (.node 26346650887 29 .tip .tip) .tip)) (.node 26554087423 29 (.node 26554007551 44357 (.node 26553319423 367 .tip .tip) .tip) (.node 26593230847 43 (.node 26554130431 43 .tip .tip) .tip))) (.node 27699183361 1987 (.node 26608612237 29 (.node 26605391047 7057 (.node 26605314943 129641 .tip .tip) .tip) (.node 27699130783 257 (.node 26886865567 67 .tip .tip) .tip)) (.node 27897064471 53 (.node 27765114571 9133 (.node 27699183583 73 .tip .tip) .tip) (.node 27897104383 31 .tip .tip))))) (.node 32681758657 43 (.node 29862327421 827 (.node 27992468863 29 (.node 27917207551 37 (.node 27917072383 647 (.node 27917066917 173 .tip .tip) .tip) (.node 27986012671 193 (.node 27917234167 33479 .tip .tip) .tip)) (.node 28005016447 26297 (.node 28004968273 479 (.node 27999159367 67 .tip .tip) .tip) (.node 28224858751 20177 (.node 28005056503 37 .tip .tip) .tip))) (.node 32466520951 53 (.node 31144411447 701 (.node 31098548191 71 (.node 31086123637 743 .tip .tip) .tip) (.node 31330992031 11321 (.node 31146616141 199 .tip .tip) .tip)) (.node 32520257533 41 (.node 32514379903 491 (.node 32493266983 79 .tip .tip) .tip) (.node 32679826117 173 .tip .tip)))) (.node 32749121533 2389 (.node 32745003007 163 (.node 32730251263 16661 (.node 32726354911 137 (.node 32681767423 211 .tip .tip) .tip) (.node 32744940511 3449 (.node 32732285983 31 .tip .tip) .tip)) (.node 32748875287 97 (.node 32745127927 251 (.node 32745062407 29 .tip .tip) .tip) (.node 32749121407 2953 (.node 32749059583 67931 .tip .tip) .tip))) (.node 34087092607 182803 (.node 33866579863 41 (.node 32827111171 190063 (.node 32749125631 353 .tip .tip) .tip) (.node 34087092541 41 (.node 34086946303 31 .tip .tip) .tip)) (.node 34119614047 37 (.node 34115449237 210209 (.node 34091033671 74887 .tip .tip) .tip) (.node 34172448703 33749 .tip .tip))))))) (.node 53108209663 71 (.node 41986108561 1049 (.node 37502395207 97 (.node 34481364991 367 (.node 34355412991 131 (.node 34229001727 211 (.node 34178607103 31 (.node 34178562727 61 .tip .tip) .tip) (.node 34355281951 53 (.node 34353184807 89519 .tip .tip) .tip)) (.node 34477016593 71 (.node 34359738367 31 (.node 34359670783 33773 .tip .tip) .tip) (.node 34481242111 1009 (.node 34477032487 2377 .tip .tip) .tip))) (.node 35681022631 37 (.node 35403357151 29 (.node 35403346261 4139 (.node 34508476543 29 .tip .tip) .tip) (.node 35681022463 157 (.node 35674936447 47 .tip .tip) .tip)) (.node 37213948423 43 (.node 35748834181 202061 (.node 35748832351 71 .tip .tip) .tip) (.node 37220777983 73 (.node 37220257663 31 .tip .tip) .tip)))) (.node 40001784607 29 (.node 37509132127 47 (.node 37506971647 79 (.node 37506940927 5779 (.node 37502460703 37 .tip .tip) .tip) (.node 37509060991 27551 (.node 37507039231 37 .tip .tip) .tip)) (.node 39700170661 2719 (.node 39699847807 137 (.node 39681904351 2081 .tip .tip) .tip) (.node 39712237567 97 (.node 39704725471 47 .tip .tip) .tip))) (.node 41663209183 60133 (.node 41332215703 1223 (.node 40024899583 31 (.node 40017765517 463 .tip .tip) .tip) (.node 41652503671 1327 (.node 41332249087 197 .tip .tip) .tip)) (.node 41681944573 131 (.node 41681944321 1709 (.node 41665298431 41 .tip .tip) .tip) (.node 41985988423 30763 .tip .tip))))) (.node 48485907583 257 (.node 43998641143 47279 (.node 42093371503 47 (.node 41993291551 229 (.node 41988245503 101 (.node 41988185431 859 .tip .tip) .tip) (.node 42010068511 491 (.node 42005020663 1103 .tip .tip) .tip)) (.node 43654901767 257 (.node 43626846943 71 (.node 43573358791 1453 .tip .tip) .tip) (.node 43981187071 653 (.node 43916460031 31 .tip .tip) .tip))) (.node 45866519191 43 (.node 45804421471 571 (.node 45801865183 41 (.node 45801815551 31 .tip .tip) .tip) (.node 45810188287 2053 (.node 45810120703 2111 .tip .tip) .tip)) (.node 46170533791 53 (.node 46162509823 857 (.node 45866519263 34673 .tip .tip) .tip) (.node 46170545401 7253 .tip .tip)))) (.node 50945523583 67 (.node 48867696091 37 (.node 48486055447 37 (.node 48485930761 79 (.node 48485930641 8431 .tip .tip) .tip) (.node 48839504071 8237 (.node 48839445631 41 .tip .tip) .tip)) (.node 50870484607 41 (.node 50870418943 139 (.node 48867835903 380327 .tip .tip) .tip) (.node 50945490943 29 (.node 50945458687 43 .tip .tip) .tip))) (.node 52801567831 1889617 (.node 51370784701 29 (.node 51346522663 29 (.node 51270780163 1181 .tip .tip) .tip) (.node 52691742721 61 (.node 51370784767 613 .tip .tip) .tip)) (.node 53107868167 953 (.node 53107127377 59 (.node 53106704383 11113 .tip .tip) .tip) (.node 53108125303 59 .tip .tip)))))) (.node 64986034873 67 (.node 55827705343 53 (.node 53217327103 24691 (.node 53210782111 911 (.node 53190052351 107 (.node 53186551807 83 (.node 53108277247 2089 .tip .tip) .tip) (.node 53210782087 3877 (.node 53210528383 111263 .tip .tip) .tip)) (.node 53217176773 59 (.node 53216908861 262583 (.node 53216804863 2069 .tip .tip) .tip) (.node 53217176863 198083 (.node 53217176791 4271 .tip .tip) .tip))) (.node 55391287717 61 (.node 53776911367 101 (.node 53776711633 41 (.node 53773731013 733 .tip .tip) .tip) (.node 55365066751 83 (.node 55365058687 383 .tip .tip) .tip)) (.node 55800910657 29 (.node 55398367231 1039 (.node 55397931367 31139 .tip .tip) .tip) (.node 55827679231 213589 .tip .tip)))) (.node 56444030557 92641 (.node 56010032887 127 (.node 55834464991 29 (.node 55827759103 149 (.node 55827705847 31 .tip .tip) .tip) (.node 56009936551 27779 (.node 55834574821 67 .tip .tip) .tip)) (.node 56428527487 5309 (.node 56425422847 151 (.node 56010113023 449 .tip .tip) .tip) (.node 56443923511 2053 (.node 56440276831 183959 .tip .tip) .tip))) (.node 64852882231 73 (.node 62172277303 37 (.node 56451137527 761 (.node 56451104767 61 .tip .tip) .tip) (.node 62661983491 61 (.node 62197035661 5503 .tip .tip) .tip)) (.node 64933084471 5701 (.node 64933046911 58189 (.node 64902307207 37 .tip .tip) .tip) (.node 64953253633 172001 .tip .tip))))) (.node 68239228927 50329 (.node 65498242687 2143 (.node 65464696831 29 (.node 65355805183 5743 (.node 65040461407 179 (.node 65039874103 83 .tip .tip) .tip) (.node 65464696447 23039 (.node 65363904967 1171 .tip .tip) .tip)) (.node 65497750453 83063 (.node 65496154111 1571 (.node 65487909127 29 .tip .tip) .tip) (.node 65498126263 827 (.node 65497751551 74381 .tip .tip) .tip))) (.node 68230818841 11719 (.node 68174185087 53 (.node 65654223871 37 (.node 65498243071 53 .tip .tip) .tip) (.node 68230638631 311 (.node 68182471711 43 .tip .tip) .tip)) (.node 68239033693 2269 (.node 68238703297 41 (.node 68230818847 43 .tip .tip) .tip) (.node 68239228087 439 .tip .tip)))) (.node 68719345663 20897 (.node 68458003111 31 (.node 68344885183 37 (.node 68344761637 251 (.node 68266491487 593 .tip .tip) .tip) (.node 68357192191 10099 (.node 68344896643 43 .tip .tip) .tip)) (.node 68706369631 139 (.node 68458047487 431 (.node 68458003441 41 .tip .tip) .tip) (.node 68710563871 373 (.node 68710301761 151 .tip .tip) .tip))) (.node 70805316223 43 (.node 68962746367 10513 (.node 68962549063 53 (.node 68883120127 163 .tip .tip) .tip) (.node 70805215057 37 (.node 68991274921 557 .tip .tip) .tip)) (.node 71362834303 31 (.node 71349872863 53327 (.node 70806714367 4457 .tip .tip) .tip) (.node 71364109951 77351 .tip .tip)))))))))) (.node 1627855511551 79 (.node 320198813041 47 (.node 158728198303 757 (.node 106434658303 113 (.node 91603730431 80527 (.node 83315621887 61 (.node 75013947391 15823 (.node 74441549311 113891 (.node 71497793533 647033 (.node 71497668607 71 (.node 71497650457 373 .tip .tip) .tip) (.node 74427896863 73 (.node 74374903807 27919 .tip .tip) .tip)) (.node 75004724887 15601 (.node 75004492237 18713 (.node 74946744343 7057 .tip .tip) .tip) (.node 75013506151 31 (.node 75004921471 47 .tip .tip) .tip))) (.node 79410230287 29 (.node 78789536383 139 (.node 75027136417 31 (.node 75014078437 67 .tip .tip) .tip) (.node 79364099047 73 (.node 79364053543 41 .tip .tip) .tip)) (.node 82786370341 1193 (.node 82664430781 89 (.node 79915733791 43 .tip .tip) .tip) (.node 83307249631 47 (.node 83305007551 43 .tip .tip) .tip)))) (.node 83986742143 9871 (.node 83621397721 67 (.node 83326418431 37 (.node 83326402813 89 (.node 83315654647 1747 .tip .tip) .tip) (.node 83438231551 7541 (.node 83330595847 31 .tip .tip) .tip)) (.node 83982516223 887 (.node 83982024703 967 (.node 83976410911 31 .tip .tip) .tip) (.node 83986082503 23561 (.node 83982546943 118691 .tip .tip) .tip))) (.node 87253835623 210113 (.node 84020137471 499 (.node 84020137087 443 (.node 84010041343 461 .tip .tip) .tip) (.node 87253512607 401 (.node 84359612263 29 .tip .tip) .tip)) (.node 87832249951 10607 (.node 87309696247 89 (.node 87253916377 53 .tip .tip) .tip) (.node 91016253373 1093 .tip .tip))))) (.node 102541534351 293 (.node 96972110887 12907 (.node 91732836343 31 (.node 91620245503 59 (.node 91620201823 467 (.node 91619674813 193 .tip .tip) .tip) (.node 91732219903 170827 (.node 91620368383 421559 .tip .tip) .tip)) (.node 92341615231 53 (.node 92324843551 349 (.node 91733094367 39863 .tip .tip) .tip) (.node 96971737087 29 (.node 96915836287 59 .tip .tip) .tip))) (.node 101740838623 593 (.node 101722209607 14639 (.node 97734926143 29 (.node 97718624383 17971 .tip .tip) .tip) (.node 101740193761 83 (.node 101728424431 67 .tip .tip) .tip)) (.node 101741232127 199 (.node 101740969471 71 (.node 101740838911 37 .tip .tip) .tip) (.node 101890917343 73 .tip .tip)))) (.node 105603006463 96823 (.node 102728933953 47 (.node 102680215711 67 (.node 102542148607 149867 (.node 102542050783 168409 .tip .tip) .tip) (.node 102693208063 43 (.node 102680755711 3259 .tip .tip) .tip)) (.node 105386705023 101 (.node 105383485447 1723 (.node 102741569407 73 .tip .tip) .tip) (.node 105602097151 71 (.node 105589642261 97 .tip .tip) .tip))) (.node 106216521727 239 (.node 106202980831 53 (.node 105603135487 911 (.node 105603134233 3361 .tip .tip) .tip) (.node 106212598423 53 (.node 106203064381 1069 .tip .tip) .tip)) (.node 106434353791 337 (.node 106421056663 263 (.node 106373101951 499 .tip .tip) .tip) (.node 106434443593 193 .tip .tip)))))) (.node 130996237303 15641 (.node 112899435007 53 (.node 111655411711 620663 (.node 111060458287 613 (.node 110795889151 71 (.node 110782575487 541 (.node 107547462271 48989 .tip .tip) .tip) (.node 110796734437 193373 (.node 110796733447 3181 .tip .tip) .tip)) (.node 111602038783 179 (.node 111588416503 149 (.node 111244185181 139 .tip .tip) .tip) (.node 111655092223 631 (.node 111648702463 37 .tip .tip) .tip))) (.node 112020152641 31 (.node 111955144897 31 (.node 111668295847 15217 (.node 111668271103 461 .tip .tip) .tip) (.node 112020065791 53 (.node 111969853783 337 .tip .tip) .tip)) (.node 112880520901 70627 (.node 112836681343 71 (.node 112020161023 59 .tip .tip) .tip) (.node 112888062367 143729 .tip .tip)))) (.node 129865693183 2749 (.node 124344394423 113 (.node 112902275071 29 (.node 112902201343 2689 (.node 112901386777 15259 .tip .tip) .tip) (.node 119449407487 317 (.node 119449308931 557 .tip .tip) .tip)) (.node 124394161663 41 (.node 124344554623 173 (.node 124344494551 139 .tip .tip) .tip) (.node 125323968127 59 (.node 124577645791 28867 .tip .tip) .tip))) (.node 130727034631 2819 (.node 129866334181 1693 (.node 129866294143 6709 (.node 129866083807 9491 .tip .tip) .tip) (.node 129956482783 29 (.node 129906507013 1637 .tip .tip) .tip)) (.node 130980511741 277 (.node 130980495361 3041 (.node 130929393151 199 .tip .tip) .tip) (.node 130995501151 112997 .tip .tip))))) (.node 137766240223 358079 (.node 136532977663 24407 (.node 136348370167 67 (.node 135412219903 67 (.node 135324054001 103 (.node 130996477951 48121 .tip .tip) .tip) (.node 136340240383 34883 (.node 136340238367 210437 .tip .tip) .tip)) (.node 136461796951 41 (.node 136461637687 67 (.node 136364168977 569 .tip .tip) .tip) (.node 136515535831 53 (.node 136478197543 53 .tip .tip) .tip))) (.node 137421651967 28627 (.node 136915920223 73 (.node 136915899103 53 (.node 136689941503 631 .tip .tip) .tip) (.node 137421127807 619 (.node 136916006911 3739 .tip .tip) .tip)) (.node 137437904893 31 (.node 137437642753 89 (.node 137421914143 7817 .tip .tip) .tip) (.node 137438953471 223 .tip .tip)))) (.node 148855875583 29 (.node 142995336727 607 (.node 141613385047 149 (.node 141610632703 197 (.node 137994174463 397 .tip .tip) .tip) (.node 142728495103 432449 (.node 142724090527 29 .tip .tip) .tip)) (.node 142995587071 13043 (.node 142995582973 1607 (.node 142995580927 521 .tip .tip) .tip) (.node 148749811711 79 (.node 148749807487 47 .tip .tip) .tip))) (.node 150027894271 43 (.node 149920940023 29 (.node 148882817023 239 (.node 148855901791 41 .tip .tip) .tip) (.node 150027727693 2777 (.node 150009666847 223 .tip .tip) .tip)) (.node 150053322751 43 (.node 150036528511 263 (.node 150036243967 421 .tip .tip) .tip) (.node 158586273841 61 .tip .tip))))))) (.node 221593033063 296921 (.node 184682184703 89 (.node 168019441663 13697 (.node 166631309311 71413 (.node 165328863103 397 (.node 160071062071 71 (.node 160009079071 71 (.node 158820436891 1151 .tip .tip) .tip) (.node 160099724401 53 (.node 160099409023 1063 .tip .tip) .tip)) (.node 165572952031 29 (.node 165329076223 83 (.node 165328996351 213091 .tip .tip) .tip) (.node 166610332927 37 (.node 166610014687 107 .tip .tip) .tip))) (.node 167944434247 1597 (.node 166661191441 66089 (.node 166652866591 89 (.node 166640213581 24499 .tip .tip) .tip) (.node 167942724721 2143 (.node 166727252983 691 .tip .tip) .tip)) (.node 167972160001 709 (.node 167965097983 47 (.node 167963729041 2473 .tip .tip) .tip) (.node 167973484543 22037 (.node 167973156193 1439 .tip .tip) .tip)))) (.node 183207264223 73 (.node 168719439871 19697 (.node 168040264927 41 (.node 168040114687 163 (.node 168039273343 59 .tip .tip) .tip) (.node 168719329693 127 (.node 168040274047 151 .tip .tip) .tip)) (.node 175665337543 53 (.node 175643391031 11777 (.node 174619392511 105983 .tip .tip) .tip) (.node 175924748287 61 (.node 175924745533 73 .tip .tip) .tip))) (.node 183466194943 31 (.node 183359527711 211 (.node 183217683853 14389 (.node 183217336297 251 .tip .tip) .tip) (.node 183466193233 271 (.node 183466076767 577 .tip .tip) .tip)) (.node 184660785151 31 (.node 184649676097 99089 (.node 184627322911 47 .tip .tip) .tip) (.node 184682135167 1429 .tip .tip))))) (.node 205369376767 73351 (.node 195470784367 12553 (.node 195357782527 167 (.node 193943473687 191 (.node 193943472223 8821 (.node 184683241471 97 .tip .tip) .tip) (.node 193943723053 167 (.node 193943723047 283 .tip .tip) .tip)) (.node 195446363383 2909 (.node 195370422271 37 (.node 195358293007 852211 .tip .tip) .tip) (.node 195469805683 29 (.node 195446736703 13829 .tip .tip) .tip))) (.node 203651448823 113341 (.node 203481939967 37 (.node 203481938431 35771 (.node 203456838751 97 .tip .tip) .tip) (.node 203482462207 223 (.node 203482076143 863 .tip .tip) .tip)) (.node 205084284991 73 (.node 205084101631 56957 (.node 203780540113 263 .tip .tip) .tip) (.node 205361496061 16189 .tip .tip)))) (.node 212433108991 1759 (.node 210773410303 1097 (.node 205485901057 92809 (.node 205483138807 229 (.node 205481579551 36251 .tip .tip) .tip) (.node 210773207101 59 (.node 210769313791 8563 .tip .tip) .tip)) (.node 212405961247 71 (.node 212402983423 12487 (.node 211204401553 37 .tip .tip) .tip) (.node 212426553343 223 (.node 212426209777 47 .tip .tip) .tip))) (.node 221565150847 2423 (.node 212868885631 40031 (.node 212867635447 56737 (.node 212843128447 47 .tip .tip) .tip) (.node 215107645471 227 (.node 212868887191 43 .tip .tip) .tip)) (.node 221591762047 29 (.node 221591725471 41 (.node 221591718841 43 .tip .tip) .tip) (.node 221592834943 37 .tip .tip)))))) (.node 272680484863 31 (.node 250647933967 419 (.node 223337859967 47 (.node 223310397517 306239 (.node 223176833023 821 (.node 222488511127 97 (.node 222161078527 10789 .tip .tip) .tip) (.node 223309332583 607 (.node 223204081663 331 .tip .tip) .tip)) (.node 223336535341 167 (.node 223310774143 61 (.node 223310716927 181 .tip .tip) .tip) (.node 223337659903 67 (.node 223336535551 503 .tip .tip) .tip))) (.node 225703012351 73 (.node 223994167063 869249 (.node 223869737023 941 (.node 223338299287 37 .tip .tip) .tip) (.node 224040121567 467 (.node 224039746207 6563 .tip .tip) .tip)) (.node 238898812903 307 (.node 225802452991 43 (.node 225775694047 11257 .tip .tip) .tip) (.node 248688788863 8543 .tip .tip)))) (.node 259946184703 727 (.node 259411528927 181 (.node 251134920703 691 (.node 250748076031 83 (.node 250716032341 2302661 .tip .tip) .tip) (.node 258129543703 139 (.node 257703427441 761 .tip .tip) .tip)) (.node 259811975167 31 (.node 259795845151 29 (.node 259623815167 47 .tip .tip) .tip) (.node 259945673401 3217 (.node 259912965313 652243 .tip .tip) .tip))) (.node 261961023487 1201 (.node 261841485823 41 (.node 261454139263 95231 (.node 260461310023 73 .tip .tip) .tip) (.node 261858785791 227 (.node 261857736703 853 .tip .tip) .tip)) (.node 261992970487 47 (.node 261992505343 4451 (.node 261992480767 54493 .tip .tip) .tip) (.node 262616889631 41 .tip .tip))))) (.node 276122206207 269 (.node 274841993473 4507 (.node 273065965111 10253 (.node 272954813191 1709 (.node 272954768137 49391 (.node 272923275367 19997 .tip .tip) .tip) (.node 273031071871 61 (.node 272956912351 197 .tip .tip) .tip)) (.node 273379178623 12919 (.node 273065967583 127 (.node 273065965951 41 .tip .tip) .tip) (.node 274827567103 677 (.node 273379878943 47 .tip .tip) .tip))) (.node 275816259967 271 (.node 274877120383 1511 (.node 274875736063 79 (.node 274842190087 347 .tip .tip) .tip) (.node 275532480511 1607 (.node 275532474367 1447 .tip .tip) .tip)) (.node 275987996653 157 (.node 275850985471 43 (.node 275849805823 31 .tip .tip) .tip) (.node 275987996671 1049 .tip .tip)))) (.node 300055789567 2131 (.node 300017968951 32441 (.node 285991167487 167 (.node 285991167463 317 (.node 285877715863 89 .tip .tip) .tip) (.node 299842402303 296911 (.node 297766223527 37 .tip .tip) .tip)) (.node 300019145281 59 (.node 300018541237 167 (.node 300018017041 43 .tip .tip) .tip) (.node 300055741543 43 (.node 300054024607 11471 .tip .tip) .tip))) (.node 319662935167 311 (.node 300110833663 9719 (.node 300110249503 41 (.node 300056313751 5209 .tip .tip) .tip) (.node 319630124377 197 (.node 300110839807 7547 .tip .tip) .tip)) (.node 320160066601 37 (.node 320159150503 29 (.node 319670974561 181 .tip .tip) .tip) (.node 320198542717 1447 .tip .tip)))))))) (.node 666644765767 73 (.node 448080263101 1019 (.node 406963354591 853 (.node 349238784991 1072301 (.node 333279791401 593 (.node 330658152421 6389 (.node 330657726463 31 (.node 330657723127 617 (.node 320199454423 59 .tip .tip) .tip) (.node 330658150783 59 (.node 330658045951 131 .tip .tip) .tip)) (.node 333220030207 241 (.node 333201465367 23549 (.node 331145691103 347 .tip .tip) .tip) (.node 333261665047 547 (.node 333259996567 236783 .tip .tip) .tip))) (.node 336080548351 521 (.node 335946312391 541 (.node 335929555231 1439 (.node 335905483453 227 .tip .tip) .tip) (.node 336078621181 41 (.node 335946973183 587 .tip .tip) .tip)) (.node 337438683871 12577 (.node 336081190903 113 (.node 336080549863 43 .tip .tip) .tip) (.node 349015665511 5113 (.node 348586901503 263 .tip .tip) .tip)))) (.node 369299374207 191 (.node 364065013471 251 (.node 351328999633 79 (.node 351286782751 41 (.node 349529252383 281 .tip .tip) .tip) (.node 351988433023 1531 (.node 351849496447 43 .tip .tip) .tip)) (.node 366481506217 2039 (.node 366414921727 587 (.node 366414462943 659 .tip .tip) .tip) (.node 369252884863 37 (.node 366932377453 113 .tip .tip) .tip))) (.node 387663343201 59 (.node 369364281343 277 (.node 369364269991 487 (.node 369320689663 136739 .tip .tip) .tip) (.node 369366130687 59 (.node 369364363903 1721 .tip .tip) .tip)) (.node 406960775047 31 (.node 406912920487 587 (.node 406888838431 31 .tip .tip) .tip) (.node 406963103713 281 .tip .tip))))) (.node 426582032941 61 (.node 422412541951 131 (.node 410721122113 47 (.node 407302897663 61 (.node 406964928511 65581 (.node 406963355647 47 .tip .tip) .tip) (.node 410720862847 18047 (.node 407755620343 36277 .tip .tip) .tip)) (.node 410963159071 181 (.node 410737970113 53 (.node 410723022847 236507 .tip .tip) .tip) (.node 422358850513 32261 (.node 410966294527 193 .tip .tip) .tip))) (.node 425737415167 29 (.node 425520418783 37 (.node 424864120831 103 (.node 424853110783 47 .tip .tip) .tip) (.node 425685811303 61 (.node 425685039103 13063 .tip .tip) .tip)) (.node 425737795807 149 (.node 425737774591 101 (.node 425737771237 179 .tip .tip) .tip) (.node 425738553343 853 .tip .tip)))) (.node 446621646781 463 (.node 443186065873 3559 (.node 443130301741 593 (.node 430189847623 43 (.node 430189839073 31 .tip .tip) .tip) (.node 443183523841 1307 (.node 443130301951 40933 .tip .tip) .tip)) (.node 446353670143 29 (.node 444241833151 509 (.node 443186937343 829 .tip .tip) .tip) (.node 446621548543 569263 (.node 446621433823 41 .tip .tip) .tip))) (.node 446673190903 461 (.node 446673183391 47 (.node 446673158143 31 (.node 446621646847 29 .tip .tip) .tip) (.node 446673190783 1435339 (.node 446673183421 572879 .tip .tip) .tip)) (.node 446675746687 41 (.node 446675746303 239 (.node 446675720191 199 .tip .tip) .tip) (.node 446676598783 367 .tip .tip)))))) (.node 546131935231 31 (.node 523715477503 59 (.node 515191008223 83 (.node 451609100287 139 (.node 451604774911 107 (.node 448080611581 68597 (.node 448080610567 137 .tip .tip) .tip) (.node 451608804343 131 (.node 451608211993 6229 .tip .tip) .tip)) (.node 501232768411 31 (.node 497576290303 947 (.node 497377572721 5519 .tip .tip) .tip) (.node 502234571647 73 (.node 501432064687 14243 .tip .tip) .tip))) (.node 520324120471 353 (.node 518760714061 61 (.node 518760713047 43 (.node 515406854257 66373 .tip .tip) .tip) (.node 519892369153 167 (.node 519218457661 41 .tip .tip) .tip)) (.node 522910772221 79 (.node 522908138527 89 (.node 520324120543 47 .tip .tip) .tip) (.node 522911270911 347731 .tip .tip)))) (.node 523986010111 47 (.node 523982004607 157483 (.node 523717572607 1879 (.node 523717443583 643 (.node 523716575743 29 .tip .tip) .tip) (.node 523981887487 83 (.node 523921981447 47 .tip .tip) .tip)) (.node 523985911807 223 (.node 523984953343 29 (.node 523983962113 16561 .tip .tip) .tip) (.node 523985944543 151 (.node 523985942527 22643 .tip .tip) .tip))) (.node 545844067807 71 (.node 545360953471 109537 (.node 541296216007 4027 (.node 525024040543 6659 .tip .tip) .tip) (.node 545456538751 4093 (.node 545391140863 181 .tip .tip) .tip)) (.node 545913826417 37 (.node 545913824767 47 (.node 545847188197 6469 .tip .tip) .tip) (.node 546062143327 887 .tip .tip))))) (.node 600039371671 61 (.node 551976653737 1289 (.node 549655150591 18719 (.node 546857713663 347 (.node 546759753823 2729 (.node 546757652863 127 .tip .tip) .tip) (.node 549650826007 43 (.node 547526631121 31 .tip .tip) .tip)) (.node 549751611391 18583 (.node 549684510853 1451 (.node 549684363793 1109 .tip .tip) .tip) (.node 551701970431 6073 (.node 551064952831 31 .tip .tip) .tip))) (.node 595524122623 59 (.node 571982323711 138283 (.node 570913275817 326189 (.node 566453539501 1747 .tip .tip) .tip) (.node 594999767071 557 (.node 594999246847 1833763 .tip .tip) .tip)) (.node 600038667391 107 (.node 600038323327 8089 (.node 600037082527 223 .tip .tip) .tip) (.node 600038799463 2801 .tip .tip)))) (.node 639045613567 211 (.node 600111579103 41 (.node 600108005191 431 (.node 600107906137 59 (.node 600107787073 3643 .tip .tip) .tip) (.node 600111546367 757 (.node 600110434513 5209 .tip .tip) .tip)) (.node 600221679487 43 (.node 600221674111 137 (.node 600112627711 15383 .tip .tip) .tip) (.node 634913599687 29 (.node 634910469631 15923 .tip .tip) .tip))) (.node 666520103167 149 (.node 661315451263 139 (.node 661315446271 41 (.node 640397621077 61 .tip .tip) .tip) (.node 666519889921 41 (.node 662291382271 17021 .tip .tip) .tip)) (.node 666525231121 53 (.node 666523926223 65003 (.node 666523330303 255181 .tip .tip) .tip) (.node 666611351551 313 .tip .tip))))))) (.node 1004469223423 167 (.node 821546713087 29 (.node 738594324001 167 (.node 703978274743 41 (.node 672160458751 67 (.node 671809364983 809 (.node 671773222837 161087 (.node 666644774911 29 .tip .tip) .tip) (.node 671892664831 709879 (.node 671811928063 199 .tip .tip) .tip)) (.node 673493944063 739 (.node 672162381823 53 (.node 672161059711 521 .tip .tip) .tip) (.node 703976855041 61 (.node 703698982057 97 .tip .tip) .tip))) (.node 732960566017 17359 (.node 732828925951 53 (.node 732736193401 257 (.node 728130027007 3079 .tip .tip) .tip) (.node 732957223861 11597 (.node 732869345191 263 .tip .tip) .tip)) (.node 733864787881 47 (.node 733438428703 251 (.node 732961570903 72421 .tip .tip) .tip) (.node 738509995903 37 (.node 738509291647 29 .tip .tip) .tip)))) (.node 815523719167 181 (.node 781431130111 53 (.node 738728726431 3389 (.node 738639970303 47 (.node 738598044031 4991303 .tip .tip) .tip) (.node 738732921853 78437 (.node 738732261031 1543 .tip .tip) .tip)) (.node 813921287953 59 (.node 813825843007 71 (.node 781883137471 29 .tip .tip) .tip) (.node 813927759871 561083 (.node 813925158853 727061 .tip .tip) .tip))) (.node 821540249311 7879 (.node 820332274051 31 (.node 820235485183 89 (.node 820233920503 97 .tip .tip) .tip) (.node 821445251383 12197 (.node 820337139967 173 .tip .tip) .tip)) (.node 821546647423 89 (.node 821544362623 127 (.node 821540432941 371071 .tip .tip) .tip) (.node 821546712823 41 .tip .tip))))) (.node 888644314111 653 (.node 851470567141 739 (.node 849725940361 71 (.node 849623844973 797 (.node 821932589047 103 (.node 821932555231 221623 .tip .tip) .tip) (.node 849704600881 37 (.node 849624515071 239 .tip .tip) .tip)) (.node 849732435967 6659 (.node 849731354623 48539 (.node 849730863103 139 .tip .tip) .tip) (.node 851470541791 863 (.node 851368454143 89 .tip .tip) .tip))) (.node 851477258623 107 (.node 851475548767 137 (.node 851475542527 11279 (.node 851475542143 2411 .tip .tip) .tip) (.node 851477239807 94261 (.node 851475549151 43 .tip .tip) .tip)) (.node 860430581887 79 (.node 860379698173 101 (.node 851477264383 787 .tip .tip) .tip) (.node 886373875711 59 .tip .tip)))) (.node 902693442817 89 (.node 893242867711 509 (.node 893187916087 79 (.node 892813772287 29 (.node 889954044823 17341 .tip .tip) .tip) (.node 893241590071 31 (.node 893241393361 8501 .tip .tip) .tip)) (.node 893350641247 173 (.node 893244145663 3463 (.node 893243285503 37 .tip .tip) .tip) (.node 893353197151 47 (.node 893351493631 37 .tip .tip) .tip))) (.node 995152570591 43 (.node 903217608703 330859 (.node 903209811967 5701 (.node 902693453821 82889 .tip .tip) .tip) (.node 903218200447 43 (.node 903218198527 193 .tip .tip) .tip)) (.node 1002864129367 8933 (.node 1002463624531 439 (.node 996621166591 3251 .tip .tip) .tip) (.node 1002989434543 63103 .tip .tip)))))) (.node 1260637441543 593 (.node 1091827647871 41 (.node 1047963774943 733 (.node 1045816541983 83 (.node 1039183380607 5171 (.node 1037646115711 199 (.node 1037521428127 2833 .tip .tip) .tip) (.node 1045692882943 229 (.node 1040648241151 71 .tip .tip) .tip)) (.node 1047428957191 113 (.node 1045822479487 7207 (.node 1045821544447 193 .tip .tip) .tip) (.node 1047840997633 53 (.node 1047838097407 31531 .tip .tip) .tip))) (.node 1090919547391 353 (.node 1047971881981 53 (.node 1047971881951 3251 (.node 1047969923071 29 .tip .tip) .tip) (.node 1090913337343 163 (.node 1083297757183 2939 .tip .tip) .tip)) (.node 1091819072551 47 (.node 1091693101567 71 (.node 1091690218111 187463 .tip .tip) .tip) (.node 1091824539103 14657 .tip .tip)))) (.node 1103953307581 509 (.node 1095328055167 43 (.node 1092263870437 43 (.node 1092263860447 26479 (.node 1091827662847 10099 .tip .tip) .tip) (.node 1093518355471 29 (.node 1093518162943 197 .tip .tip) .tip)) (.node 1099369006081 1171 (.node 1099368760351 43 (.node 1099301619253 577007 .tip .tip) .tip) (.node 1099375247623 61 (.node 1099371118591 1423 .tip .tip) .tip))) (.node 1200075598207 164147 (.node 1143964696471 29 (.node 1143962407327 29 (.node 1141826551807 5903 .tip .tip) .tip) (.node 1191064894111 41 (.node 1190847217663 43 .tip .tip) .tip)) (.node 1200434182687 983 (.node 1200433877473 29 (.node 1200225255007 1061 .tip .tip) .tip) (.node 1200443359231 229 .tip .tip))))) (.node 1407956505607 43 (.node 1333222694911 53 (.node 1322630902111 67 (.node 1280794170871 251 (.node 1278683906047 31 (.node 1270791586681 179 .tip .tip) .tip) (.node 1322630892031 709 (.node 1280797835263 165541 .tip .tip) .tip)) (.node 1332882139201 88663 (.node 1322636004247 3823 (.node 1322630902423 41 .tip .tip) .tip) (.node 1333119165607 419 (.node 1333049950207 31 .tip .tip) .tip))) (.node 1344320916877 31 (.node 1343720751103 1531 (.node 1343618729983 1601 (.node 1333289533567 137 .tip .tip) .tip) (.node 1344314487223 37 (.node 1343784048127 6257 .tip .tip) .tip)) (.node 1405147131007 53 (.node 1396955139973 7867 (.node 1396955139967 51151 .tip .tip) .tip) (.node 1407953699077 4366303 .tip .tip)))) (.node 1551547789381 59 (.node 1467729566647 163 (.node 1465658114047 2801 (.node 1465657851871 331 (.node 1465646669821 7109 .tip .tip) .tip) (.node 1466876862463 75209 (.node 1465659686401 457 .tip .tip) .tip)) (.node 1477188648007 257 (.node 1477017878911 61 (.node 1477014356863 29 .tip .tip) .tip) (.node 1551546687367 8353 (.node 1550752939201 673 .tip .tip) .tip))) (.node 1627653157573 397 (.node 1563770700031 97 (.node 1551553774213 57467 (.node 1551547789471 293 .tip .tip) .tip) (.node 1627651685251 107 (.node 1627651681951 41 .tip .tip) .tip)) (.node 1627853418493 67 (.node 1627654710013 83 (.node 1627654709983 79 .tip .tip) .tip) (.node 1627854733303 41 .tip .tip))))))))) (.node 11817568704511 71 (.node 4189740572671 71 (.node 2379996987391 38543 (.node 2081034478273 113 (.node 1772747735167 929 (.node 1699460009623 31 (.node 1643093425663 277 (.node 1640672812543 101749 (.node 1630256758021 83 (.node 1630122549247 41 .tip .tip) .tip) (.node 1642942398463 704303 (.node 1642892091391 379 .tip .tip) .tip)) (.node 1686187280383 409 (.node 1643865110527 37 (.node 1643852636287 3851 .tip .tip) .tip) (.node 1699431317503 2976409 (.node 1689650185081 97 .tip .tip) .tip))) (.node 1702951098367 191 (.node 1702941081997 373 (.node 1701051920641 106871 (.node 1699464856351 83 .tip .tip) .tip) (.node 1702951097503 103 (.node 1702951084951 194309 .tip .tip) .tip)) (.node 1702954532863 3769 (.node 1702954479607 43 (.node 1702951124983 7001 .tip .tip) .tip) (.node 1720759396351 3307 (.node 1707009780943 1012289 .tip .tip) .tip)))) (.node 1792323616513 80627 (.node 1786692337663 37 (.node 1785632620543 151 (.node 1785632129023 499507 (.node 1779908088997 73 .tip .tip) .tip) (.node 1786692282751 103 (.node 1786692282733 137 .tip .tip) .tip)) (.node 1786701283327 85363 (.node 1786701283321 41 (.node 1786692737023 233341 .tip .tip) .tip) (.node 1792322442271 7853 (.node 1786702986751 29 .tip .tip) .tip))) (.node 1895916047383 29 (.node 1806419615743 977 (.node 1806419099647 604529 (.node 1805386907647 2879 .tip .tip) .tip) (.node 1806436397047 29 (.node 1806434828287 106451 .tip .tip) .tip)) (.node 2075302127263 113 (.node 2004931073647 40387 (.node 1911190519807 47 .tip .tip) .tip) (.node 2079569412607 39239 .tip .tip))))) (.node 2181826155007 179 (.node 2095683994111 677 (.node 2091644958967 1753 (.node 2091381776383 1316831 (.node 2083690479217 2731 (.node 2081296482277 457 .tip .tip) .tip) (.node 2091643087921 733 (.node 2091632554111 167 .tip .tip) .tip)) (.node 2094870298111 191089 (.node 2094604191751 47 (.node 2094486653983 691 .tip .tip) .tip) (.node 2095680192511 37 (.node 2095676192767 181 .tip .tip) .tip))) (.node 2095943763967 137 (.node 2095939917823 103 (.node 2095927549951 227 (.node 2095923855391 2539 .tip .tip) .tip) (.node 2095943763943 47 (.node 2095940040703 29 .tip .tip) .tip)) (.node 2100935115007 331 (.node 2095944040447 1187 (.node 2095943770111 1427 .tip .tip) .tip) (.node 2181573922687 877 .tip .tip)))) (.node 2198729132161 137 (.node 2183388752791 6599 (.node 2182234006417 4397 (.node 2181837143047 2207017 (.node 2181826703647 180751 .tip .tip) .tip) (.node 2183386203007 191 (.node 2183380436197 1487 .tip .tip) .tip)) (.node 2190656110207 7577 (.node 2184527642623 31 (.node 2184511041751 31 .tip .tip) .tip) (.node 2198725462111 6337 (.node 2198616277783 41 .tip .tip) .tip))) (.node 2206798413823 79 (.node 2198746431487 61 (.node 2198740140823 24169 (.node 2198734899223 31 .tip .tip) .tip) (.node 2199023255551 13367 (.node 2199006478303 26627 .tip .tip) .tip)) (.node 2283651518461 157 (.node 2265807424261 398543 (.node 2207906615293 67 .tip .tip) .tip) (.node 2287929393151 107 .tip .tip)))))) (.node 3255293936053 203051 (.node 2796233953993 101 (.node 2649167216767 23509 (.node 2400450510847 1303 (.node 2400153293311 5099 (.node 2400148329877 29 (.node 2379999068287 199 .tip .tip) .tip) (.node 2400444219391 293 (.node 2400154669567 29 .tip .tip) .tip)) (.node 2561280532813 953 (.node 2539654398751 883 (.node 2400886717951 13331 .tip .tip) .tip) (.node 2645261785087 1471 (.node 2561590484311 73 .tip .tip) .tip))) (.node 2688305936383 227 (.node 2667636047743 20681 (.node 2666445865471 353 (.node 2666100948991 1423 .tip .tip) .tip) (.node 2687575752703 3593 (.node 2667644452237 4957 .tip .tip) .tip)) (.node 2693975716183 9181 (.node 2688628974463 29 (.node 2688628290871 37 .tip .tip) .tip) (.node 2790799209943 19457 .tip .tip)))) (.node 2954394817567 1627 (.node 2930944773607 37 (.node 2815566674407 191 (.node 2810631956581 41 (.node 2810299591711 1264763 .tip .tip) .tip) (.node 2912520108031 149 (.node 2815907464063 1297 .tip .tip) .tip)) (.node 2931489958783 103 (.node 2931478780423 29 (.node 2931316219903 73 .tip .tip) .tip) (.node 2954377296007 20509 (.node 2954028713983 149 .tip .tip) .tip))) (.node 3103106996971 73 (.node 2954929044127 211969 (.node 2954914905727 509 (.node 2954914162687 59 .tip .tip) .tip) (.node 3103095555583 79 (.node 3101306761207 274019 .tip .tip) .tip)) (.node 3127532549887 2295179 (.node 3127517590003 410629 (.node 3125724520447 25423 .tip .tip) .tip) (.node 3127541094463 61 .tip .tip))))) (.node 3573385527241 47 (.node 3398495578903 201953 (.node 3281355014143 3209 (.node 3255711035383 2678167 (.node 3255709466623 5527 (.node 3255309420031 1531 .tip .tip) .tip) (.node 3255711039487 53 (.node 3255711039103 89527 .tip .tip) .tip)) (.node 3287730220927 239 (.node 3286160997247 107 (.node 3285783936991 29 .tip .tip) .tip) (.node 3398390542423 127 (.node 3372375601351 31 .tip .tip) .tip))) (.node 3441518712607 14143 (.node 3405490057183 29 (.node 3404163350143 107 (.node 3398929743871 163 .tip .tip) .tip) (.node 3405902196607 79 (.node 3405882268567 859 .tip .tip) .tip)) (.node 3572972386303 619 (.node 3572965573447 59 (.node 3570829328383 83 .tip .tip) .tip) (.node 3572973174367 273047 .tip .tip)))) (.node 4009854498127 29 (.node 3610773771271 8231 (.node 3584635939327 107 (.node 3573405759487 53 (.node 3573402566647 31 .tip .tip) .tip) (.node 3584644892671 1277 (.node 3584642104831 9277 .tip .tip) .tip)) (.node 3612411101983 29761 (.node 3611227062271 1009 (.node 3610773807103 1499 .tip .tip) .tip) (.node 3612842878993 45119 (.node 3612831308353 113 .tip .tip) .tip))) (.node 4158607445023 1889 (.node 4011969216511 53 (.node 4010366992381 83 (.node 4010366943487 3583 .tip .tip) .tip) (.node 4153747661311 9433 (.node 4017876572557 619 .tip .tip) .tip)) (.node 4183289917951 379 (.node 4162592907511 167 (.node 4162581055333 293 .tip .tip) .tip) (.node 4183298146303 23911 .tip .tip))))))) (.node 7145942941183 107 (.node 5290530438751 929 (.node 4397484474367 41 (.node 4366773367423 1124087 (.node 4346026098703 71 (.node 4191854971063 134683 (.node 4191372377623 29 (.node 4191352385503 113 .tip .tip) .tip) (.node 4191888078943 79 (.node 4191887532031 1153 .tip .tip) .tip)) (.node 4363652309503 2293 (.node 4363652305951 145177 (.node 4363129124863 107 .tip .tip) .tip) (.node 4366760872447 43 (.node 4363678189567 42643 .tip .tip) .tip))) (.node 4374073433347 131 (.node 4369022083477 29 (.node 4367310651391 853 (.node 4367310591463 29 .tip .tip) .tip) (.node 4374064744831 101 (.node 4369055481751 79 .tip .tip) .tip)) (.node 4381312220671 254491 (.node 4381312220407 23021 (.node 4381312220287 9743 .tip .tip) .tip) (.node 4397449875781 101 (.node 4397241073663 401 .tip .tip) .tip)))) (.node 4800309338623 281 (.node 4398012891133 4421 (.node 4397509640191 503 (.node 4397492864521 168943 (.node 4397492862967 41 .tip .tip) .tip) (.node 4398012882943 2297 (.node 4398011908063 31 .tip .tip) .tip)) (.node 4567221665791 2207 (.node 4408519688191 282683 (.node 4398012956671 311 .tip .tip) .tip) (.node 4575858679807 37 (.node 4567303036927 41 .tip .tip) .tip))) (.node 5083166407687 431 (.node 4801668406033 28001 (.node 4800901020031 136601 (.node 4800864393727 7681 .tip .tip) .tip) (.node 5081615573791 2551 (.node 5042549766103 3049 .tip .tip) .tip)) (.node 5122561065631 59 (.node 5122273985677 23971 (.node 5114735592991 47 .tip .tip) .tip) (.node 5290528735231 241 .tip .tip))))) (.node 6510617912983 3388171 (.node 5862631407103 47 (.node 5332890779647 109 (.node 5332201849021 53 (.node 5332159945087 71 (.node 5290544016781 43 .tip .tip) .tip) (.node 5332890681343 41 (.node 5332201849087 61 .tip .tip) .tip)) (.node 5374839008977 311677 (.node 5374495391743 1025551 (.node 5335272095743 47 .tip .tip) .tip) (.node 5629591943167 2207 (.node 5377288797823 2789 .tip .tip) .tip))) (.node 6202613522407 53 (.node 5908754592031 107 (.node 5908046157823 1657 (.node 5862631407487 31 .tip .tip) .tip) (.node 5909863374847 613 (.node 5908789987327 113 .tip .tip) .tip)) (.node 6206215096831 1201 (.node 6206191157527 857 (.node 6206186749471 2243 .tip .tip) .tip) (.node 6510606741007 47 .tip .tip)))) (.node 6797807522893 1231 (.node 6520490196991 10457 (.node 6511413690367 71 (.node 6511406513701 15923 (.node 6511395061063 37 .tip .tip) .tip) (.node 6511438856191 563 (.node 6511422078463 37 .tip .tip) .tip)) (.node 6796990773247 37 (.node 6575561375743 89 (.node 6562710025231 59 .tip .tip) .tip) (.node 6797711899207 61 (.node 6796996120063 317 .tip .tip) .tip))) (.node 6811804732927 109 (.node 6807875477503 395119 (.node 6804207682567 29 (.node 6797846380543 83 .tip .tip) .tip) (.node 6811764537343 47 (.node 6810980114431 1583 .tip .tip) .tip)) (.node 7141649813761 3583 (.node 6883037585407 31 (.node 6811818068863 163 .tip .tip) .tip) (.node 7145912270821 215447 .tip .tip)))))) (.node 8794952173663 37 (.node 8325185929183 2767 (.node 7224353337727 313 (.node 7146771052543 911 (.node 7145946349183 2851 (.node 7145946348703 83 (.node 7145946348511 53 .tip .tip) .tip) (.node 7146770530303 43 (.node 7146757423207 209647 .tip .tip) .tip)) (.node 7169284210687 101 (.node 7169284209631 3098453 (.node 7146805133311 67 .tip .tip) .tip) (.node 7221547531537 467 (.node 7169289785311 41 .tip .tip) .tip))) (.node 8301232259071 139 (.node 7225745560447 43 (.node 7225739313151 4441 (.node 7224829700887 59 .tip .tip) .tip) (.node 7958051485921 41077 (.node 7958041223623 277 .tip .tip) .tip)) (.node 8325185927551 571 (.node 8318277762943 103 (.node 8310389787421 263129 .tip .tip) .tip) (.node 8325185929111 47 .tip .tip)))) (.node 8383759253503 1907377 (.node 8378458259461 3089 (.node 8366579835871 50159 (.node 8366572355551 29 (.node 8366532460543 5323 .tip .tip) .tip) (.node 8377946832901 11909 (.node 8366596288711 137 .tip .tip) .tip)) (.node 8382723983383 37 (.node 8382719197381 101527 (.node 8379447640063 29 .tip .tip) .tip) (.node 8383712073727 569729 (.node 8383709942143 607 .tip .tip) .tip))) (.node 8727348576223 137 (.node 8725775255551 103 (.node 8383776161791 3885499 (.node 8383775064031 43 .tip .tip) .tip) (.node 8727306814591 39503 (.node 8726295690751 5939 .tip .tip) .tip)) (.node 8738110910461 241141 (.node 8734621182943 241 (.node 8727373541407 24023 .tip .tip) .tip) (.node 8762624440831 541 .tip .tip))))) (.node 10581055766527 43391 (.node 9601785266173 744817 (.node 9148086907543 47 (.node 8796093022207 431 (.node 8796075720703 47 (.node 8796023816191 20333 .tip .tip) .tip) (.node 9134606073847 241 (.node 8817039373327 53 .tip .tip) .tip)) (.node 9600620791423 569 (.node 9519987679231 8707 (.node 9151717572607 103043 .tip .tip) .tip) (.node 9601785233407 37 (.node 9601701332581 31 .tip .tip) .tip))) (.node 10246353346951 31 (.node 10164509774701 421 (.node 9601802043391 277 (.node 9601802040037 1082387 .tip .tip) .tip) (.node 10229471248351 47 (.node 10229471186047 21277 .tip .tip) .tip)) (.node 10246382680063 47 (.node 10246382361727 1087 (.node 10246361937247 191 .tip .tip) .tip) (.node 10581047140351 479 .tip .tip)))) (.node 10754567340031 37 (.node 10670577808951 471589 (.node 10664321650687 67 (.node 10581088044283 19249 (.node 10581088033783 211 .tip .tip) .tip) (.node 10665783461887 389 (.node 10664479387423 2459 .tip .tip) .tip)) (.node 10750218560503 239 (.node 10748980596733 80369 (.node 10748949839743 181 .tip .tip) .tip) (.node 10754513163487 653267 (.node 10750272380017 43 .tip .tip) .tip))) (.node 11723779094431 31 (.node 10754598104167 9067 (.node 10754577595903 29 (.node 10754576955391 89 .tip .tip) .tip) (.node 11263629680671 113 (.node 10754598109183 2753 .tip .tip) .tip)) (.node 11817509184031 2141 (.node 11735014897663 6397 (.node 11725255131103 105173 .tip .tip) .tip) (.node 11817512353663 2221 .tip .tip)))))))) (.node 57772380340351 29 (.node 26045654693887 473867 (.node 17476088333911 793711 (.node 14291892697471 2383 (.node 13123742695423 1319 (.node 12508567275583 17203 (.node 11819657002921 433 (.node 11817602514943 31 (.node 11817579270271 283 .tip .tip) .tip) (.node 12412430193223 179 (.node 12405227044831 229 .tip .tip) .tip)) (.node 13022827347967 186481 (.node 13022800607857 33359 (.node 13021237680127 131 .tip .tip) .tip) (.node 13042037424127 11527 (.node 13022844157951 61 .tip .tip) .tip))) (.node 13623597258751 29 (.node 13151097667711 3793 (.node 13144747409407 59 (.node 13125394239487 31 .tip .tip) .tip) (.node 13623528655861 101653 (.node 13595615045791 18846493 .tip .tip) .tip)) (.node 13623635836927 37 (.node 13623608674303 199 (.node 13623597277183 1108801 .tip .tip) .tip) (.node 14291862293791 232091 (.node 13623636137983 227 .tip .tip) .tip)))) (.node 14338568421367 59 (.node 14293610259967 41 (.node 14293538668543 661 (.node 14293538261887 26497 (.node 14291892699031 211 .tip .tip) .tip) (.node 14293541896063 137 (.node 14293538701207 269 .tip .tip) .tip)) (.node 14293623898111 7927 (.node 14293623894013 51263 (.node 14293623037951 2311333 .tip .tip) .tip) (.node 14338568421343 107 (.node 14338568419327 433 .tip .tip) .tip))) (.node 16758962290687 29 (.node 14451481739263 433 (.node 14443095261151 111637 (.node 14338579570687 26407 .tip .tip) .tip) (.node 16650371630047 83 (.node 14451491120887 79 .tip .tip) .tip)) (.node 17454712758271 521 (.node 16767518769151 43 (.node 16767504343423 89 .tip .tip) .tip) (.node 17469242392561 29 .tip .tip))))) (.node 21162114940927 59 (.node 18268885581823 29 (.node 17589799503127 37 (.node 17496258979327 89 (.node 17496244847623 43 (.node 17476221820927 4049 .tip .tip) .tip) (.node 17588825908063 59 (.node 17525248881631 1997 .tip .tip) .tip)) (.node 17592001495423 97 (.node 17590038560767 587 (.node 17590021781503 6947 .tip .tip) .tip) (.node 17592152489983 67 (.node 17592017223943 211 .tip .tip) .tip))) (.node 20449459633663 89 (.node 19203570532351 3511 (.node 19203457574911 349 (.node 19203452424103 73 .tip .tip) .tip) (.node 20332665630751 131 (.node 20170199064703 54421 .tip .tip) .tip)) (.node 21162094438783 103 (.node 21161950078957 41 (.node 20492706733951 233 .tip .tip) .tip) (.node 21162114940663 89 .tip .tip)))) (.node 23454782849023 139 (.node 21500605988863 2029 (.node 21332632537087 2734133 (.node 21328807396087 149 (.node 21328807395967 89 .tip .tip) .tip) (.node 21500436460231 4799 (.node 21499398324223 2333 .tip .tip) .tip)) (.node 22527304792063 41 (.node 22527304786303 1717363 (.node 22527240298951 29 .tip .tip) .tip) (.node 23454715744351 59 (.node 23450554982431 181 .tip .tip) .tip))) (.node 23635205018881 31 (.node 23635018368127 67 (.node 23632297332733 29 (.node 23470029799423 223 .tip .tip) .tip) (.node 23635159949311 67 (.node 23635024707583 809 .tip .tip) .tip)) (.node 25863633976777 41 (.node 24824764630111 43 (.node 24824746997887 37 .tip .tip) .tip) (.node 26045626054807 1013 .tip .tip)))))) (.node 35180077105153 13691 (.node 33462108422143 97 (.node 28587247788031 1777 (.node 26289461264383 1231 (.node 26045675732863 9041 (.node 26045654761471 41 (.node 26045654695903 353 .tip .tip) .tip) (.node 26250765000703 5749 (.node 26045704193983 29 .tip .tip) .tip)) (.node 27247217573887 105389 (.node 27187963092991 1483 (.node 26978970509311 409 .tip .tip) .tip) (.node 28587220533247 1447 (.node 28583785398271 2168473 .tip .tip) .tip))) (.node 32095753731583 359 (.node 28886190522367 367 (.node 28886190126151 2427547 (.node 28677136838527 9349 .tip .tip) .tip) (.node 32082935499007 41 (.node 28902713851903 353 .tip .tip) .tip)) (.node 33273110601727 47 (.node 33268859559937 18749 (.node 32143015139551 283 .tip .tip) .tip) (.node 33300648377593 29 .tip .tip)))) (.node 33535100256127 31 (.node 33517924646911 47 (.node 33466289422207 31 (.node 33466289420287 349 (.node 33466289406751 43 .tip .tip) .tip) (.node 33515709661183 338777 (.node 33466385154847 991 .tip .tip) .tip)) (.node 33535008702463 31 (.node 33530819083903 37 (.node 33530818068613 157 .tip .tip) .tip) (.node 33535098355711 281 (.node 33535040651263 3511 .tip .tip) .tip))) (.node 35177929637887 559201 (.node 34909494165631 89 (.node 34909427597311 181 (.node 34909219520257 1217977 .tip .tip) .tip) (.node 35050497763327 1061 (.node 34938484781047 277 .tip .tip) .tip)) (.node 35179959689311 937 (.node 35179942916191 2178263 (.node 35179842253183 349 .tip .tip) .tip) (.node 35180043567103 149 .tip .tip))))) (.node 44702564478973 107 (.node 40917884992561 857 (.node 38113892113111 89 (.node 35268157493311 1499 (.node 35268156981247 661 (.node 35184095264767 31013 .tip .tip) .tip) (.node 38079985092607 231067 (.node 36606796462183 3631 .tip .tip) .tip)) (.node 38407140933631 139 (.node 38406837739873 149 (.node 38114001158143 27631 .tip .tip) .tip) (.node 40340398128343 4349 (.node 38407208173567 107 .tip .tip) .tip))) (.node 42995963131903 37 (.node 42657614791801 101 (.node 42324188954623 43 (.node 40917884993407 181 .tip .tip) .tip) (.node 42657614791927 193 (.node 42657614791807 73 .tip .tip) .tip)) (.node 43001212043263 109 (.node 43001127985663 29 (.node 43000872960511 212593 .tip .tip) .tip) (.node 43018063591423 2837 .tip .tip)))) (.node 52574661115903 59 (.node 47270274818047 53 (.node 46901109964927 29 (.node 45054608179453 1759 (.node 45054518722687 2087 .tip .tip) .tip) (.node 47270036692231 2659 (.node 47264594665471 4463 .tip .tip) .tip)) (.node 52091376238591 109 (.node 52091376238567 114067 (.node 52084950720511 89 .tip .tip) .tip) (.node 52574557704001 157 (.node 52091376631807 1049 .tip .tip) .tip))) (.node 57174441039871 673 (.node 54494437863391 47 (.node 54494389035007 127 (.node 54487840882687 173 .tip .tip) .tip) (.node 57174154804831 53 (.node 57174153101311 6763 .tip .tip) .tip)) (.node 57174604120063 21841 (.node 57174495592447 5387 (.node 57174441066367 46649 .tip .tip) .tip) (.node 57320962546801 137 .tip .tip))))))) (.node 210315941740543 41 (.node 94540073472511 101 (.node 70359885807487 7129 (.node 67069946102017 43 (.node 63664575130843 2251 (.node 57794826701791 4871 (.node 57772381044607 6373 (.node 57772381044583 67 .tip .tip) .tip) (.node 63664329768967 173 (.node 57805964836237 835441 .tip .tip) .tip)) (.node 67061638234111 227 (.node 66491481053407 41 (.node 64286025160927 6133 .tip .tip) .tip) (.node 67069679537023 5076949 (.node 67061955952897 103 .tip .tip) .tip))) (.node 69810066030337 79 (.node 67070200901623 709 (.node 67070073995263 271 (.node 67070015307781 11897 .tip .tip) .tip) (.node 67070209263103 449 (.node 67070207197183 227 .tip .tip) .tip)) (.node 70100995505143 37 (.node 69985035917311 2129 (.node 69904887283711 47 .tip .tip) .tip) (.node 70359531457297 1326551 (.node 70355857178623 269 .tip .tip) .tip)))) (.node 84648459763711 109 (.node 76814282129407 41 (.node 70368207306751 37 (.node 70368190529023 29 (.node 70368188432383 73523 .tip .tip) .tip) (.node 76804905123871 31 (.node 70527299960581 39359 .tip .tip) .tip)) (.node 81970826775583 229 (.node 81960742529023 316571 (.node 81330662523007 43 .tip .tip) .tip) (.node 84648377761687 271 (.node 81971060332543 58967 .tip .tip) .tip))) (.node 86036784349183 43 (.node 86002260049921 1709 (.node 85709352826861 4019 (.node 85440857636863 24683 .tip .tip) .tip) (.node 86036107951501 71 (.node 86002425135103 2239049 .tip .tip) .tip)) (.node 93818414214913 71 (.node 93802219929601 43 (.node 86036784833407 37 .tip .tip) .tip) (.node 93818862977407 4862911 .tip .tip))))) (.node 139612404088831 59 (.node 114348991053823 53 (.node 104327843151871 73 (.node 104182719709183 281927 (.node 104182514786641 373 (.node 103454535907111 178103 .tip .tip) .tip) (.node 104182752739327 109 (.node 104182752477151 179083 .tip .tip) .tip)) (.node 114335141592151 109 (.node 108988229246773 901063 (.node 105130065682177 599 .tip .tip) .tip) (.node 114348336871807 11497 (.node 114335141593087 2927 .tip .tip) .tip))) (.node 128503712628481 397 (.node 114708547371007 97 (.node 114349209288703 3326593 (.node 114349209235453 8652781 .tip .tip) .tip) (.node 127328659577983 47981 (.node 115530547312183 4919 .tip .tip) .tip)) (.node 134140150153213 173 (.node 134071698587647 41 (.node 133848433426423 101 .tip .tip) .tip) (.node 134140401803263 618619 .tip .tip)))) (.node 153628832640607 96331 (.node 140719771615231 41 (.node 139753940844031 199 (.node 139636878081031 137 (.node 139636873790461 503 .tip .tip) .tip) (.node 140719503179263 3623821 (.node 140719067108383 29 .tip .tip) .tip)) (.node 140737488355327 2351 (.node 140736412516351 31 (.node 140719771664767 31 .tip .tip) .tip) (.node 153609932662783 79 (.node 146427481148383 111271 .tip .tip) .tip))) (.node 172004850190111 239 (.node 169297408538623 37 (.node 163941653551231 71 (.node 162661325045887 6001043 .tip .tip) .tip) (.node 172003491842047 43 (.node 171983689547743 31 .tip .tip) .tip)) (.node 187760238362623 547 (.node 180218434158583 43 (.node 172073569746943 67 .tip .tip) .tip) (.node 189080146768927 1931 .tip .tip)))))) (.node 559015763376127 59 (.node 341260918335487 311 (.node 231219818655313 109 (.node 228697764265471 229 (.node 217977738788863 9749 (.node 217531235139583 449 (.node 215831764072447 2039 .tip .tip) .tip) (.node 228696612405223 283 (.node 228696612189943 11467 .tip .tip) .tip)) (.node 229417094741503 2017 (.node 228698418470911 479 (.node 228697982304223 53 .tip .tip) .tip) (.node 231089524178431 131 (.node 231089521361407 131 .tip .tip) .tip))) (.node 281438125829191 401 (.node 268278718005313 6857 (.node 231223859314687 816271 (.node 231221644754941 1709 .tip .tip) .tip) (.node 281437391299153 20743 (.node 281421214529023 6197 .tip .tip) .tip)) (.node 307257128517631 14629 (.node 281440348534783 62903 (.node 281439006359551 5779 .tip .tip) .tip) (.node 338593511046751 59 .tip .tip)))) (.node 416732082552703 537023 (.node 378116757323743 61 (.node 344006983363711 51001 (.node 343966394875903 97 (.node 341322120593407 139 .tip .tip) .tip) (.node 375276525584383 41 (.node 344009040199687 101 .tip .tip) .tip)) (.node 413818143628447 984877 (.node 378163280302111 9689 (.node 378162559188991 10771 .tip .tip) .tip) (.node 416730475003903 31 (.node 416729619451447 150889 .tip .tip) .tip))) (.node 462179048197687 179 (.node 457395528531967 2579 (.node 457393224384511 73 (.node 420631916969983 131 .tip .tip) .tip) (.node 458834189484031 103 (.node 458568268951543 61 .tip .tip) .tip)) (.node 532811899363327 1499 (.node 532810374041503 1488901 (.node 462179048197693 242447 .tip .tip) .tip) (.node 536560591961983 20479 .tip .tip))))) (.node 1125758172397633 137 (.node 833460950269951 167 (.node 655766614204927 877 (.node 562948342546423 316321 (.node 562945524236287 3229 (.node 562880697073663 308813 .tip .tip) .tip) (.node 614515330562431 163 (.node 562949953421311 127 .tip .tip) .tip)) (.node 720873730871263 67 (.node 688292309762047 2757851 (.node 677189634821983 1627 .tip .tip) .tip) (.node 756326560692223 53 (.node 750417759698941 53 .tip .tip) .tip))) (.node 914681132738047 1519807 (.node 863327056289791 73 (.node 841256328032017 9323683 (.node 833462019817087 67 .tip .tip) .tip) (.node 914680930893823 443 (.node 870015503366143 1760203 .tip .tip) .tip)) (.node 1063729892787511 107 (.node 924358096713343 89 (.node 914791056637951 368911 .tip .tip) .tip) (.node 1073123348709343 41 .tip .tip)))) (.node 4467844225941631 5437 (.node 1376578034924941 2803 (.node 1365288482373631 5867539 (.node 1125896685092863 1381 (.node 1125758172921853 79 .tip .tip) .tip) (.node 1376038802161663 41 (.node 1376036160798751 727 .tip .tip) .tip)) (.node 2251516345843711 175811 (.node 2234207626600447 83 (.node 1848716192790751 5923 .tip .tip) .tip) (.node 2730087346683901 31723 (.node 2251795517669377 269 .tip .tip) .tip))) (.node 72057594004373503 31 (.node 9007128110956543 127 (.node 8936759922589567 779111 (.node 5504155141537783 331 .tip .tip) .tip) (.node 43681397546942431 79 (.node 9007199254740991 6361 .tip .tip) .tip)) (.node 174725590187769727 504181 (.node 142988158761433087 6359 (.node 88066482264604663 757 .tip .tip) .tip) (.node 184543675103043583 29 .tip .tip)))))))))))

private def notPrimeFast (ct : DivTree) (p : ℕ) : Bool :=
  match Nat.beq p 47 with
  | true => true
  | false =>
  match Nat.beq p 103 with
  | true => true
  | false =>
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

private lemma beq_false_of_ne {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false :=
  Bool.eq_false_iff.mpr fun hm => h (Nat.eq_of_beq_eq_true hm)

private lemma notPrimeFast_false_of_prime (ct : DivTree) {p : ℕ} (hp : p.Prime)
    (h47 : p ≠ 47) (h103 : p ≠ 103) :
    notPrimeFast ct p = false := by
  unfold notPrimeFast
  rw [beq_false_of_ne h47, beq_false_of_ne h103, blt_false_of_le hp.two_le]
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


private def skip_H4_0 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_H4_0 :
    checkGrahamMersCut compTreeH4 skip_H4_0 137384871 134217728 158393972183537577514500096 154742504910672534496608256
      1152921504606846976 62 12 58032299652497139799719630172667161769023176541361900093228338642944 56694479236811688087409078427182757337728377536924693290105065000907 0 [67108351, 776221, 499423, 262111, 43, 13, 313, 1048573] 67108352 = true := by
  decide +kernel

private def skip_H4_1 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 58032299652497139799719630172667161769023176541361900093228338642944 56694479236811688087409078427182757337728377536924693290105065000907 0 [67108351, 776221, 499423, 262111, 43, 13, 313, 1048573] 67108352 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_H4_1 :
    checkGrahamMersCut compTreeH4 skip_H4_1 137384871 134217728 158393972183537577514500096 154742504910672534496608256
      1152921504606846976 62 15 864755249130497792580566278436805626951220267506522885455872 844820031963111239127438527392555918081318635543953289659957 0 [1048573, 131071, 313, 13, 43, 262111, 499423, 776221] 1048574 = true := by
  decide +kernel

private def skip_H4_2 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 864755249130497792580566278436805626951220267506522885455872 844820031963111239127438527392555918081318635543953289659957 0 [1048573, 131071, 313, 13, 43, 262111, 499423, 776221] 1048574 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_H4_2 :
    checkGrahamMersCut compTreeH4 skip_H4_2 137384871 134217728 158393972183537577514500096 154742504910672534496608256
      1152921504606846976 62 17 2026461031840399350169101233474728359886848 1979753206517780921755036799701201413226067 0 [499423, 262111, 43, 13, 313, 131071, 388111] 499424 = true := by
  decide +kernel

private def skip_H4_3 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 2026461031840399350169101233474728359886848 1979753206517780921755036799701201413226067 0 [499423, 262111, 43, 13, 313, 131071, 388111] 499424 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_H4_3 :
    checkGrahamMersCut compTreeH4 skip_H4_3 137384871 134217728 158393972183537577514500096 154742504910672534496608256
      1152921504606846976 62 16 4057596414750591381609816976105930752 3964080962466247893579264070139343629 0 [388111, 131071, 313, 13, 43, 15607, 262111] 388112 = true := by
  decide +kernel

private def skip_H4_4 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 4057596414750591381609816976105930752 3964080962466247893579264070139343629 0 [388111, 131071, 313, 13, 43, 15607, 262111] 388112 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_H4_4 :
    checkGrahamMersCut compTreeH4 skip_H4_4 137384871 134217728 158393972183537577514500096 154742504910672534496608256
      1152921504606846976 62 17 10454704865478499457913738756096 10213781527620314532644692034339 0 [262111, 15607, 191, 127, 43, 13, 313, 131071] 262112 = true := by
  decide +kernel

private def skip_H4_5 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_H4_5 :
    checkGrahamMersCut compTreeH4 skip_H4_5 137384871 134217728 158393972183537577514500096 154742504910672534496608256
      1152921504606846976 62 14 32765569952226764818219008 32010573164695596670297349 0 [107671, 8191, 13, 127, 191, 15607] 107672 = true := by
  decide +kernel

private def skip_H4_6 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 10454704865478499457913738756096 10213781527620314532644692034339 0 [262111, 15607, 191, 127, 43, 13, 313, 131071] 262112 n d v3 tops H with | true => true | false => match matchState 32765569952226764818219008 32010573164695596670297349 0 [107671, 8191, 13, 127, 191, 15607] 107672 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_H4_6 :
    checkGrahamMersCut compTreeH4 skip_H4_6 137384871 134217728 158393972183537577514500096 154742504910672534496608256
      1152921504606846976 62 16 304309104987617624064 297299859430074919619 0 [15607, 191, 127, 43, 13, 313, 8191] 15608 = true := by
  decide +kernel

private def skip_H4_7 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_H4_7 :
    checkGrahamMersCut compTreeH4 skip_H4_7 137384871 134217728 158393972183537577514500096 154742504910672534496608256
      1152921504606846976 62 14 1125678982275800993632488079346368512 1099731191997554799324976058290727639 0 [249727, 107671, 13, 127, 191, 16381, 131071] 249728 = true := by
  decide +kernel

private def skip_H4_8 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 1125678982275800993632488079346368512 1099731191997554799324976058290727639 0 [249727, 107671, 13, 127, 191, 16381, 131071] 249728 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_H4_8 :
    checkGrahamMersCut compTreeH4 skip_H4_8 137384871 134217728 158393972183537577514500096 154742504910672534496608256
      1152921504606846976 62 17 34390413054675734319071232 33598077722232239960026967 0 [107671, 13, 127, 191, 1951, 16381] 107672 = true := by
  decide +kernel

private def skip_H4_9 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_H4_9 :
    checkGrahamMersCut compTreeH4 skip_H4_9 137384871 134217728 158393972183537577514500096 154742504910672534496608256
      1152921504606846976 62 13 4933803968717723422162944 4820287555913062575656891 0 [19861, 8191, 43, 61, 127, 2503] 19862 = true := by
  decide +kernel

private def skip_H4_10 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 4933803968717723422162944 4820287555913062575656891 0 [19861, 8191, 43, 61, 127, 2503] 19862 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_H4_10 :
    checkGrahamMersCut compTreeH4 skip_H4_10 137384871 134217728 158393972183537577514500096 154742504910672534496608256
      1152921504606846976 62 17 248404187328452493312 242701150793669129231 0 [9931, 2503, 127, 61, 43, 8191] 9932 = true := by
  decide +kernel

private def skip_H4_11 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_H4_11 :
    checkGrahamMersCut compTreeH4 skip_H4_11 137384871 134217728 158393972183537577514500096 154742504910672534496608256
      1152921504606846976 62 13 56800918479755239991458129704225063889888098644782456007294976 55491484291862541875096872744212080250479116559016806558823353 0 [5591041, 131071, 13, 61, 191, 2503, 262111, 1048573] 5591042 = true := by
  decide +kernel

private def skip_H4_12 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 56800918479755239991458129704225063889888098644782456007294976 55491484291862541875096872744212080250479116559016806558823353 0 [5591041, 131071, 13, 61, 191, 2503, 262111, 1048573] 5591042 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_H4_12 :
    checkGrahamMersCut compTreeH4 skip_H4_12 137384871 134217728 158393972183537577514500096 154742504910672534496608256
      1152921504606846976 62 17 2599958763129811458231780635570243320676352 2540024974218952590590026174349325853886393 0 [1048573, 262111, 2503, 191, 127, 61, 13, 5503, 131071] 1048574 = true := by
  decide +kernel

private def skip_H4_13 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_H4_13 :
    checkGrahamMersCut compTreeH4 skip_H4_13 137384871 134217728 158393972183537577514500096 154742504910672534496608256
      1152921504606846976 62 14 2363291189852219820563132328550858752 2308815005208103367678996488276958573 0 [499711, 131071, 5503, 13, 127, 191, 2503, 262111] 499712 = true := by
  decide +kernel

private def skip_H4_14 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_H4_14 :
    checkGrahamMersCut compTreeH4 skip_H4_14 137384871 134217728 158393972183537577514500096 154742504910672534496608256
      1152921504606846976 62 18 1835500588891050723213367728408625152 1793189464483115653114025919104559773 0 [388111, 131071, 5503, 13, 61, 2503, 262111] 388112 = true := by
  decide +kernel

private def skip_H4_15 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_H4_15 :
    checkGrahamMersCut compTreeH4 skip_H4_15 137384871 134217728 158393972183537577514500096 154742504910672534496608256
      1152921504606846976 62 15 7501861834711921815636938074202986533139547081016806900238385152 7328920979678796244613182582175355387404762041574422431963042119 0 [82018303, 4194271, 524221, 5503, 13, 61, 127, 191, 16777183] 82018304 = true := by
  decide +kernel

private def skip_H4_16 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_H4_16 :
    checkGrahamMersCut compTreeH4 skip_H4_16 137384871 134217728 158393972183537577514500096 154742504910672534496608256
      1152921504606846976 62 16 174356828914263141019083208265057956377655802937816907776 170337377750326270477757415577717749956322084976617569177 0 [31981567, 524287, 2503, 191, 127, 13, 5503, 524221, 4194271] 31981568 = true := by
  decide +kernel

private def skip_H4_17 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_H4_17 :
    checkGrahamMersCut compTreeH4 skip_H4_17 137384871 134217728 158393972183537577514500096 154742504910672534496608256
      1152921504606846976 62 13 182930315653580306943112019276376417755143658308135550976 178713220005027645584027890433984765690145012128192999777 0 [33554167, 524287, 2503, 191, 127, 61, 13, 5503, 524221] 33554168 = true := by
  decide +kernel

private def skip_H4_18 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 7501861834711921815636938074202986533139547081016806900238385152 7328920979678796244613182582175355387404762041574422431963042119 0 [82018303, 4194271, 524221, 5503, 13, 61, 127, 191, 16777183] 82018304 n d v3 tops H with | true => true | false => match matchState 174356828914263141019083208265057956377655802937816907776 170337377750326270477757415577717749956322084976617569177 0 [31981567, 524287, 2503, 191, 127, 13, 5503, 524221, 4194271] 31981568 n d v3 tops H with | true => true | false => match matchState 182930315653580306943112019276376417755143658308135550976 178713220005027645584027890433984765690145012128192999777 0 [33554167, 524287, 2503, 191, 127, 61, 13, 5503, 524221] 33554168 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_H4_18 :
    checkGrahamMersCut compTreeH4 skip_H4_18 137384871 134217728 158393972183537577514500096 154742504910672534496608256
      1152921504606846976 62 15 5451791135264635586944430250107122839557328863232 5326111061109865894868672806986529145251765961831 0 [4194271, 524221, 5503, 13, 61, 127, 191, 2503, 524287] 4194272 = true := by
  decide +kernel

private def skip_H4_19 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_H4_19 :
    checkGrahamMersCut compTreeH4 skip_H4_19 137384871 134217728 158393972183537577514500096 154742504910672534496608256
      1152921504606846976 62 16 1418879625387274810886308097925261394182144 1386170763139345800404570443058438793814433 0 [572311, 2503, 191, 127, 61, 131071, 524221] 572312 = true := by
  decide +kernel

private def skip_H4_20 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 5451791135264635586944430250107122839557328863232 5326111061109865894868672806986529145251765961831 0 [4194271, 524221, 5503, 13, 61, 127, 191, 2503, 524287] 4194272 n d v3 tops H with | true => true | false => match matchState 1418879625387274810886308097925261394182144 1386170763139345800404570443058438793814433 0 [572311, 2503, 191, 127, 61, 131071, 524221] 572312 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_H4_20 :
    checkGrahamMersCut compTreeH4 skip_H4_20 137384871 134217728 158393972183537577514500096 154742504910672534496608256
      1152921504606846976 62 16 2479206491192347549739142457130483712 2422058571544747174883184917044122503 0 [524221, 131071, 5503, 13, 61, 127, 191, 2503] 524222 = true := by
  decide +kernel

private def skip_H4_21 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 2599958763129811458231780635570243320676352 2540024974218952590590026174349325853886393 0 [1048573, 262111, 2503, 191, 127, 61, 13, 5503, 131071] 1048574 n d v3 tops H with | true => true | false => match matchState 2363291189852219820563132328550858752 2308815005208103367678996488276958573 0 [499711, 131071, 5503, 13, 127, 191, 2503, 262111] 499712 n d v3 tops H with | true => true | false => match matchState 1835500588891050723213367728408625152 1793189464483115653114025919104559773 0 [388111, 131071, 5503, 13, 61, 2503, 262111] 388112 n d v3 tops H with | true => true | false => match matchState 2479206491192347549739142457130483712 2422058571544747174883184917044122503 0 [524221, 131071, 5503, 13, 61, 127, 191, 2503] 524222 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_H4_21 :
    checkGrahamMersCut compTreeH4 skip_H4_21 137384871 134217728 158393972183537577514500096 154742504910672534496608256
      1152921504606846976 62 20 4729306460225529546144844087296 4620300544130714288216582161043 0 [262111, 2503, 191, 127, 61, 13, 5503, 131071] 262112 = true := by
  decide +kernel

private def skip_H4_22 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_H4_22 :
    checkGrahamMersCut compTreeH4 skip_H4_22 137384871 134217728 158393972183537577514500096 154742504910672534496608256
      1152921504606846976 62 9 564631857623237690445850819049421415880433992945739798234320848551936 551615366150691577920763880843708451057897249638283506724061697370203 0 [42967423, 1048573, 776221, 2503, 13, 1048447, 4194271] 42967424 = true := by
  decide +kernel

private def skip_H4_23 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_H4_23 :
    checkGrahamMersCut compTreeH4 skip_H4_23 137384871 134217728 158393972183537577514500096 154742504910672534496608256
      1152921504606846976 62 10 376319313213527634155577542229780612009003318926776085416450994397297294833508748886016 367643998422863336580163084903843834482403565411214926355690927741098060830398987513011 0 [2147477503, 33554167, 2503, 61, 13, 5503, 1048447, 397425151] 2147477504 = true := by
  decide +kernel

private def skip_H4_24 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_H4_24 :
    checkGrahamMersCut compTreeH4 skip_H4_24 137384871 134217728 158393972183537577514500096 154742504910672534496608256
      1152921504606846976 62 9 358680371599418106548904014852047743339267874544809243029575545645867718882409377169408 350411688524649741582899620755714356158477143813242729416287838786523469342391805764787 0 [2046820351, 33554167, 1048573, 2503, 13, 5503, 1048447, 397425151] 2046820352 = true := by
  decide +kernel

private def skip_H4_25 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 376319313213527634155577542229780612009003318926776085416450994397297294833508748886016 367643998422863336580163084903843834482403565411214926355690927741098060830398987513011 0 [2147477503, 33554167, 2503, 61, 13, 5503, 1048447, 397425151] 2147477504 n d v3 tops H with | true => true | false => match matchState 358680371599418106548904014852047743339267874544809243029575545645867718882409377169408 350411688524649741582899620755714356158477143813242729416287838786523469342391805764787 0 [2046820351, 33554167, 1048573, 2503, 13, 5503, 1048447, 397425151] 2046820352 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_H4_25 :
    checkGrahamMersCut compTreeH4 skip_H4_25 137384871 134217728 158393972183537577514500096 154742504910672534496608256
      1152921504606846976 62 15 175237837189249379981201210399166356999008320660282961183676732195140748181504 171198067457875174108477300730001563365576065553416382567659861413271373781837 0 [397425151, 1048447, 5503, 13, 61, 2503, 1048573, 33554167] 397425152 = true := by
  decide +kernel

private def skip_H4_26 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 175237837189249379981201210399166356999008320660282961183676732195140748181504 171198067457875174108477300730001563365576065553416382567659861413271373781837 0 [397425151, 1048447, 5503, 13, 61, 2503, 1048573, 33554167] 397425152 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_H4_26 :
    checkGrahamMersCut compTreeH4 skip_H4_26 137384871 134217728 158393972183537577514500096 154742504910672534496608256
      1152921504606846976 62 11 440932931162971235351508931168921983576440377533737374487251204964352 430768075515872859562623153485325248994057916463913937262767401988787 0 [33554167, 1048573, 776221, 2503, 61, 13, 5503, 1048447] 33554168 = true := by
  decide +kernel

private def skip_H4_27 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 564631857623237690445850819049421415880433992945739798234320848551936 551615366150691577920763880843708451057897249638283506724061697370203 0 [42967423, 1048573, 776221, 2503, 13, 1048447, 4194271] 42967424 n d v3 tops H with | true => true | false => match matchState 440932931162971235351508931168921983576440377533737374487251204964352 430768075515872859562623153485325248994057916463913937262767401988787 0 [33554167, 1048573, 776221, 2503, 61, 13, 5503, 1048447] 33554168 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_H4_27 :
    checkGrahamMersCut compTreeH4 skip_H4_27 137384871 134217728 158393972183537577514500096 154742504910672534496608256
      1152921504606846976 62 17 3133065465530581785635786234611965212881951190534848512 3060839523808220514842382571130453540618916903955751291 0 [1048573, 776221, 2503, 61, 13, 5503, 131071, 1048447] 1048574 = true := by
  decide +kernel

private def skip_H4_28 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_H4_28 :
    checkGrahamMersCut compTreeH4 skip_H4_28 137384871 134217728 158393972183537577514500096 154742504910672534496608256
      1152921504606846976 62 20 3849323730994044806288360558367605054767104 3760594459532684477264121689651342218999427 0 [1048447, 388111, 2503, 61, 13, 5503, 131071, 524287] 1048448 = true := by
  decide +kernel

private def skip_H4_29 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_H4_29 :
    checkGrahamMersCut compTreeH4 skip_H4_29 137384871 134217728 158393972183537577514500096 154742504910672534496608256
      1152921504606846976 62 17 2203014163132663771176504207880480784103870824448 2152229575729610185867506748326049316697781065797 0 [1048447, 524287, 131071, 61, 2503, 388111, 572311] 1048448 = true := by
  decide +kernel

private def skip_H4_30 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_H4_30 :
    checkGrahamMersCut compTreeH4 skip_H4_30 137384871 134217728 158393972183537577514500096 154742504910672534496608256
      1152921504606846976 62 13 2405096368568813971786481160183978295597436239872 2349653505805445712141721462101289712239083960671 0 [1144621, 524287, 131071, 61, 2503, 8191, 388111] 1144622 = true := by
  decide +kernel

private def skip_H4_31 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 2203014163132663771176504207880480784103870824448 2152229575729610185867506748326049316697781065797 0 [1048447, 524287, 131071, 61, 2503, 388111, 572311] 1048448 n d v3 tops H with | true => true | false => match matchState 2405096368568813971786481160183978295597436239872 2349653505805445712141721462101289712239083960671 0 [1144621, 524287, 131071, 61, 2503, 8191, 388111] 1144622 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_H4_31 :
    checkGrahamMersCut compTreeH4 skip_H4_31 137384871 134217728 158393972183537577514500096 154742504910672534496608256
      1152921504606846976 62 17 2101214521972156722294767320725949960421376 2052778610391951320255107552719450116885051 0 [572311, 388111, 8191, 2503, 61, 131071, 524287] 572312 = true := by
  decide +kernel

private def skip_H4_32 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 3133065465530581785635786234611965212881951190534848512 3060839523808220514842382571130453540618916903955751291 0 [1048573, 776221, 2503, 61, 13, 5503, 131071, 1048447] 1048574 n d v3 tops H with | true => true | false => match matchState 3849323730994044806288360558367605054767104 3760594459532684477264121689651342218999427 0 [1048447, 388111, 2503, 61, 13, 5503, 131071, 524287] 1048448 n d v3 tops H with | true => true | false => match matchState 2101214521972156722294767320725949960421376 2052778610391951320255107552719450116885051 0 [572311, 388111, 8191, 2503, 61, 131071, 524287] 572312 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_H4_32 :
    checkGrahamMersCut compTreeH4 skip_H4_32 137384871 134217728 158393972183537577514500096 154742504910672534496608256
      1152921504606846976 62 17 3671449352751919796011209481412149248 3586823615817189116153817684300057341 0 [524287, 131071, 5503, 13, 61, 2503, 8191, 388111] 524288 = true := by
  decide +kernel

private def skip_H4_33 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_H4_33 :
    checkGrahamMersCut compTreeH4 skip_H4_33 137384871 134217728 158393972183537577514500096 154742504910672534496608256
      1152921504606846976 62 11 17313550810712352190223569308622919213721786148899087639099052174344192 16914420420769031163143672421953269544803602573528358251529604869676297 0 [67108351, 2096893, 524287, 388111, 2503, 13, 5503, 63963007] 67108352 = true := by
  decide +kernel

private def skip_H4_34 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_H4_34 :
    checkGrahamMersCut compTreeH4 skip_H4_34 137384871 134217728 158393972183537577514500096 154742504910672534496608256
      1152921504606846976 62 13 270680684853225667408005097393526571072482803637050459526529024 264440669913611646856184738499759236535011597774450445263300471 0 [67108351, 499711, 5503, 13, 2503, 388111, 524287, 2096893] 67108352 = true := by
  decide +kernel

private def skip_H4_35 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 17313550810712352190223569308622919213721786148899087639099052174344192 16914420420769031163143672421953269544803602573528358251529604869676297 0 [67108351, 2096893, 524287, 388111, 2503, 13, 5503, 63963007] 67108352 n d v3 tops H with | true => true | false => match matchState 270680684853225667408005097393526571072482803637050459526529024 264440669913611646856184738499759236535011597774450445263300471 0 [67108351, 499711, 5503, 13, 2503, 388111, 524287, 2096893] 67108352 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_H4_35 :
    checkGrahamMersCut compTreeH4 skip_H4_35 137384871 134217728 158393972183537577514500096 154742504910672534496608256
      1152921504606846976 62 15 4033487290124866535360682041387733244775297173696806912 3940503170963203176549290244067526507021631298531690121 0 [2096893, 524287, 388111, 2503, 13, 5503, 131071, 499711] 2096894 = true := by
  decide +kernel

private def skip_H4_36 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_H4_36 :
    checkGrahamMersCut compTreeH4 skip_H4_36 137384871 134217728 158393972183537577514500096 154742504910672534496608256
      1152921504606846976 62 19 1562887023963278096069975000466181533916320497664 1526858128528271072235346150657783613311352054213 0 [851863, 499711, 131071, 5503, 2503, 388111, 524287] 851864 = true := by
  decide +kernel

private def skip_H4_37 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_H4_37 :
    checkGrahamMersCut compTreeH4 skip_H4_37 137384871 134217728 158393972183537577514500096 154742504910672534496608256
      1152921504606846976 62 14 1424109120135166705351591492083079414812216655872 1391279282448402031737019478965203858024296163671 0 [776221, 499711, 131071, 5503, 13, 2503, 8191, 524287] 776222 = true := by
  decide +kernel

private def skip_H4_38 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_H4_38 :
    checkGrahamMersCut compTreeH4 skip_H4_38 137384871 134217728 158393972183537577514500096 154742504910672534496608256
      1152921504606846976 62 17 1923784428342165376525452379885551961046331162624 1879436257244738629365324728546355619108617650423 0 [1048573, 499711, 131071, 5503, 13, 2503, 8191, 388111] 1048574 = true := by
  decide +kernel

private def skip_H4_39 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_H4_39 :
    checkGrahamMersCut compTreeH4 skip_H4_39 137384871 134217728 158393972183537577514500096 154742504910672534496608256
      1152921504606846976 62 13 2002720091254711875937200102566921056026624 1956554429496768728188950041250286841670203 0 [572311, 388111, 8191, 2503, 131071, 499711] 572312 = true := by
  decide +kernel

private def skip_H4_40 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 4033487290124866535360682041387733244775297173696806912 3940503170963203176549290244067526507021631298531690121 0 [2096893, 524287, 388111, 2503, 13, 5503, 131071, 499711] 2096894 n d v3 tops H with | true => true | false => match matchState 1562887023963278096069975000466181533916320497664 1526858128528271072235346150657783613311352054213 0 [851863, 499711, 131071, 5503, 2503, 388111, 524287] 851864 n d v3 tops H with | true => true | false => match matchState 1424109120135166705351591492083079414812216655872 1391279282448402031737019478965203858024296163671 0 [776221, 499711, 131071, 5503, 13, 2503, 8191, 524287] 776222 n d v3 tops H with | true => true | false => match matchState 1923784428342165376525452379885551961046331162624 1879436257244738629365324728546355619108617650423 0 [1048573, 499711, 131071, 5503, 13, 2503, 8191, 388111] 1048574 n d v3 tops H with | true => true | false => match matchState 2002720091254711875937200102566921056026624 1956554429496768728188950041250286841670203 0 [572311, 388111, 8191, 2503, 131071, 499711] 572312 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_H4_40 :
    checkGrahamMersCut compTreeH4 skip_H4_40 137384871 134217728 158393972183537577514500096 154742504910672534496608256
      1152921504606846976 62 19 3499350164341673555573184036970954752 3418690938138125474067334091517176573 0 [499711, 131071, 5503, 13, 2503, 8191, 388111] 499712 = true := by
  decide +kernel

private def skip_H4_41 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_H4_41 :
    checkGrahamMersCut compTreeH4 skip_H4_41 137384871 134217728 158393972183537577514500096 154742504910672534496608256
      1152921504606846976 62 17 9016341067376616944524219908096 8808539150238270685621727009843 0 [499711, 8191, 2503, 191, 127, 13, 5503, 131071] 499712 = true := by
  decide +kernel

private def skip_H4_42 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_H4_42 :
    checkGrahamMersCut compTreeH4 skip_H4_42 137384871 134217728 158393972183537577514500096 154742504910672534496608256
      1152921504606846976 62 14 36081744844249950760992768 35250364643061503217466733 0 [262111, 5503, 13, 61, 127, 191, 2503] 262112 = true := by
  decide +kernel

private def skip_H4_43 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 4729306460225529546144844087296 4620300544130714288216582161043 0 [262111, 2503, 191, 127, 61, 13, 5503, 131071] 262112 n d v3 tops H with | true => true | false => match matchState 3671449352751919796011209481412149248 3586823615817189116153817684300057341 0 [524287, 131071, 5503, 13, 61, 2503, 8191, 388111] 524288 n d v3 tops H with | true => true | false => match matchState 3499350164341673555573184036970954752 3418690938138125474067334091517176573 0 [499711, 131071, 5503, 13, 2503, 8191, 388111] 499712 n d v3 tops H with | true => true | false => match matchState 9016341067376616944524219908096 8808539150238270685621727009843 0 [499711, 8191, 2503, 191, 127, 13, 5503, 131071] 499712 n d v3 tops H with | true => true | false => match matchState 36081744844249950760992768 35250364643061503217466733 0 [262111, 5503, 13, 61, 127, 191, 2503] 262112 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_H4_43 :
    checkGrahamMersCut compTreeH4 skip_H4_43 137384871 134217728 158393972183537577514500096 154742504910672534496608256
      1152921504606846976 62 18 137657737319351844864 134486399437877476403 0 [8191, 2503, 191, 127, 61, 13, 5503] 8192 = true := by
  decide +kernel

private def skip_H4_44 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 248404187328452493312 242701150793669129231 0 [9931, 2503, 127, 61, 43, 8191] 9932 n d v3 tops H with | true => true | false => match matchState 137657737319351844864 134486399437877476403 0 [8191, 2503, 191, 127, 61, 13, 5503] 8192 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_H4_44 :
    checkGrahamMersCut compTreeH4 skip_H4_44 137384871 134217728 158393972183537577514500096 154742504910672534496608256
      1152921504606846976 62 18 3053038338048 2983609132211 0 [2503, 191, 127, 61, 43, 13] 2504 = true := by
  decide +kernel

private def skip_H4_45 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_H4_45 :
    checkGrahamMersCut compTreeH4 skip_H4_45 137384871 134217728 158393972183537577514500096 154742504910672534496608256
      1152921504606846976 62 15 18455357746765022292781813614186715938816 18029965707753527372323495026421386110801 0 [249727, 8221, 127, 1663, 8191, 20023] 249728 = true := by
  decide +kernel

private def skip_H4_46 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_H4_46 :
    checkGrahamMersCut compTreeH4 skip_H4_46 137384871 134217728 158393972183537577514500096 154742504910672534496608256
      1152921504606846976 62 13 19370558086077946899048671875167015665664 18924074455805679053875166100863486666993 0 [262111, 8221, 1951, 127, 1663, 20023] 262112 = true := by
  decide +kernel

private def skip_H4_47 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 18455357746765022292781813614186715938816 18029965707753527372323495026421386110801 0 [249727, 8221, 127, 1663, 8191, 20023] 249728 n d v3 tops H with | true => true | false => match matchState 19370558086077946899048671875167015665664 18924074455805679053875166100863486666993 0 [262111, 8221, 1951, 127, 1663, 20023] 262112 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_H4_47 :
    checkGrahamMersCut compTreeH4 skip_H4_47 137384871 134217728 158393972183537577514500096 154742504910672534496608256
      1152921504606846976 62 16 73901836184829183322582223916367872 72198703815580723639508323194614063 0 [20023, 8191, 1663, 127, 1951, 8221] 20024 = true := by
  decide +kernel

private def skip_H4_48 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 73901836184829183322582223916367872 72198703815580723639508323194614063 0 [20023, 8191, 1663, 127, 1951, 8221] 20024 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_H4_48 :
    checkGrahamMersCut compTreeH4 skip_H4_48 137384871 134217728 158393972183537577514500096 154742504910672534496608256
      1152921504606846976 62 21 5217792 5124323 0 [257, 127, 61, 13, 157] 258 = true := by
  decide +kernel

private def skip_H4_49 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_H4_49 :
    checkGrahamMersCut compTreeH4 skip_H4_49 137384871 134217728 158393972183537577514500096 154742504910672534496608256
      1152921504606846976 62 19 1858100031302096388247125931912593408 1815296581020428075756494531621180631 0 [50647, 20023, 127, 43, 8191, 48991] 50648 = true := by
  decide +kernel

private def skip_H4_50 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_H4_50 :
    checkGrahamMersCut compTreeH4 skip_H4_50 137384871 134217728 158393972183537577514500096 154742504910672534496608256
      1152921504606846976 62 19 37926600900189753189237547597824 37053674777416833209293432092041 0 [50647, 8191, 1531, 43, 127, 20023] 50648 = true := by
  decide +kernel

private def skip_H4_51 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_H4_51 :
    checkGrahamMersCut compTreeH4 skip_H4_51 137384871 134217728 158393972183537577514500096 154742504910672534496608256
      1152921504606846976 62 17 612629218601897964846710784 598533995744435377391143541 0 [16381, 2503, 487, 127, 43, 13, 1531] 16382 = true := by
  decide +kernel

private def skip_H4_52 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_H4_52 :
    checkGrahamMersCut compTreeH4 skip_H4_52 137384871 134217728 158393972183537577514500096 154742504910672534496608256
      1152921504606846976 62 20 25125763414000133996544 24547710859591544961113 0 [5503, 1531, 13, 127, 487, 2503] 5504 = true := by
  decide +kernel

private def skip_H4_53 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_H4_53 :
    checkGrahamMersCut compTreeH4 skip_H4_53 137384871 134217728 158393972183537577514500096 154742504910672534496608256
      1152921504606846976 62 12 3033610635838488576 2963759001428032991 0 [1663, 487, 313, 127, 43, 1531] 1664 = true := by
  decide +kernel

private def skip_H4_54 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_H4_54 :
    checkGrahamMersCut compTreeH4 skip_H4_54 137384871 134217728 158393972183537577514500096 154742504910672534496608256
      1152921504606846976 62 21 6019821105492000768 5882963598144279557 0 [3301, 487, 313, 43, 1531] 3302 = true := by
  decide +kernel

private def skip_H4_55 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_H4_55 :
    checkGrahamMersCut compTreeH4 skip_H4_55 137384871 134217728 158393972183537577514500096 154742504910672534496608256
      1152921504606846976 62 14 3058650450278748972029792083251710083989504 2988145990967770073361708908744477706670949 0 [318007, 131071, 6121, 13, 43, 487, 262111] 318008 = true := by
  decide +kernel

private def skip_H4_56 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_H4_56 :
    checkGrahamMersCut compTreeH4 skip_H4_56 137384871 134217728 158393972183537577514500096 154742504910672534496608256
      1152921504606846976 62 13 8686921622089107754925678734081594230195571719711818092904448 8486662245288223844373426759962308310440121264382595418848553 0 [4194271, 524287, 487, 313, 127, 43, 13, 524221, 783487] 4194272 = true := by
  decide +kernel

private def skip_H4_57 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_H4_57 :
    checkGrahamMersCut compTreeH4 skip_H4_57 137384871 134217728 158393972183537577514500096 154742504910672534496608256
      1152921504606846976 62 16 2142196206625119249322997316607616113200586126969012224 2092812801110762086333379463869741466586807240185558263 0 [810367, 524221, 131071, 6121, 43, 127, 313, 524287] 810368 = true := by
  decide +kernel

private def skip_H4_58 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_H4_58 :
    checkGrahamMersCut compTreeH4 skip_H4_58 137384871 134217728 158393972183537577514500096 154742504910672534496608256
      1152921504606846976 62 13 65812942435486976584186372224600765615664204298698884111100765274112 64295752484827499804209376832945124875172137914930493208213986582029 0 [13782007, 1048573, 524221, 131071, 6121, 13, 127, 487] 13782008 = true := by
  decide +kernel

private def skip_H4_59 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_H4_59 :
    checkGrahamMersCut compTreeH4 skip_H4_59 137384871 134217728 158393972183537577514500096 154742504910672534496608256
      1152921504606846976 62 14 4309552182960695181155345272521671168881865145466497571749888 4210203843581790927212153301486321196232749144908616537336001 0 [1554733, 487, 313, 43, 13, 131071, 524221, 1048573] 1554734 = true := by
  decide +kernel

private def skip_H4_60 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 65812942435486976584186372224600765615664204298698884111100765274112 64295752484827499804209376832945124875172137914930493208213986582029 0 [13782007, 1048573, 524221, 131071, 6121, 13, 127, 487] 13782008 n d v3 tops H with | true => true | false => match matchState 4309552182960695181155345272521671168881865145466497571749888 4210203843581790927212153301486321196232749144908616537336001 0 [1554733, 487, 313, 43, 13, 131071, 524221, 1048573] 1554734 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_H4_60 :
    checkGrahamMersCut compTreeH4 skip_H4_60 137384871 134217728 158393972183537577514500096 154742504910672534496608256
      1152921504606846976 62 14 2771890357424932613009907336252806698047296286996037632 2707991560983005395275042918292929523096730528591479397 0 [1048573, 524221, 131071, 6121, 13, 43, 127, 313, 487] 1048574 = true := by
  decide +kernel

private def skip_H4_61 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 8686921622089107754925678734081594230195571719711818092904448 8486662245288223844373426759962308310440121264382595418848553 0 [4194271, 524287, 487, 313, 127, 43, 13, 524221, 783487] 4194272 n d v3 tops H with | true => true | false => match matchState 2142196206625119249322997316607616113200586126969012224 2092812801110762086333379463869741466586807240185558263 0 [810367, 524221, 131071, 6121, 43, 127, 313, 524287] 810368 n d v3 tops H with | true => true | false => match matchState 2771890357424932613009907336252806698047296286996037632 2707991560983005395275042918292929523096730528591479397 0 [1048573, 524221, 131071, 6121, 13, 43, 127, 313, 487] 1048574 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_H4_61 :
    checkGrahamMersCut compTreeH4 skip_H4_61 137384871 134217728 158393972183537577514500096 154742504910672534496608256
      1152921504606846976 62 15 5042048804891783677188629422738981294964736 4925831442487477934849699553314671840144247 0 [524221, 131071, 6121, 13, 43, 127, 313, 487] 524222 = true := by
  decide +kernel

private def skip_H4_62 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 3058650450278748972029792083251710083989504 2988145990967770073361708908744477706670949 0 [318007, 131071, 6121, 13, 43, 487, 262111] 318008 n d v3 tops H with | true => true | false => match matchState 5042048804891783677188629422738981294964736 4925831442487477934849699553314671840144247 0 [524221, 131071, 6121, 13, 43, 127, 313, 487] 524222 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_H4_62 :
    checkGrahamMersCut compTreeH4 skip_H4_62 137384871 134217728 158393972183537577514500096 154742504910672534496608256
      1152921504606846976 62 17 9618155676205469585764484174145650688 9396478665462615833493315897903120707 0 [262111, 487, 313, 127, 43, 13, 6121, 131071] 262112 = true := by
  decide +kernel

private def skip_H4_63 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_H4_63 :
    checkGrahamMersCut compTreeH4 skip_H4_63 137384871 134217728 158393972183537577514500096 154742504910672534496608256
      1152921504606846976 62 17 7434079304853720906784879661398622208 7262732236780359482521696384631286467 0 [202591, 8191, 313, 127, 43, 6121, 131071] 202592 = true := by
  decide +kernel

private def skip_H4_64 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_H4_64 :
    checkGrahamMersCut compTreeH4 skip_H4_64 137384871 134217728 158393972183537577514500096 154742504910672534496608256
      1152921504606846976 62 12 30143782792063872501810645172224 29449099434709751156049909476837 0 [107671, 6121, 13, 127, 487, 8191] 107672 = true := by
  decide +kernel

private def skip_H4_65 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_H4_65 :
    checkGrahamMersCut compTreeH4 skip_H4_65 137384871 134217728 158393972183537577514500096 154742504910672534496608256
      1152921504606846976 62 10 73380704316753155408969758408704 71689989894504625992731541667517 0 [262111, 6121, 13, 43, 127, 313, 487] 262112 = true := by
  decide +kernel

private def skip_H4_66 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 9618155676205469585764484174145650688 9396478665462615833493315897903120707 0 [262111, 487, 313, 127, 43, 13, 6121, 131071] 262112 n d v3 tops H with | true => true | false => match matchState 7434079304853720906784879661398622208 7262732236780359482521696384631286467 0 [202591, 8191, 313, 127, 43, 6121, 131071] 202592 n d v3 tops H with | true => true | false => match matchState 30143782792063872501810645172224 29449099434709751156049909476837 0 [107671, 6121, 13, 127, 487, 8191] 107672 n d v3 tops H with | true => true | false => match matchState 73380704316753155408969758408704 71689989894504625992731541667517 0 [262111, 6121, 13, 43, 127, 313, 487] 262112 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_H4_66 :
    checkGrahamMersCut compTreeH4 skip_H4_66 137384871 134217728 158393972183537577514500096 154742504910672534496608256
      1152921504606846976 62 21 279959346831709938533793792 273510039237211051778565347 0 [8191, 487, 313, 127, 43, 13, 6121] 8192 = true := by
  decide +kernel

private def skip_H4_67 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 279959346831709938533793792 273510039237211051778565347 0 [8191, 487, 313, 127, 43, 13, 6121] 8192 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_H4_67 :
    checkGrahamMersCut compTreeH4 skip_H4_67 137384871 134217728 158393972183537577514500096 154742504910672534496608256
      1152921504606846976 62 18 5582281109938372608 5455241312911129877 0 [3061, 487, 313, 127, 43, 13] 3062 = true := by
  decide +kernel

private def skip_H4_68 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_H4_68 :
    checkGrahamMersCut compTreeH4 skip_H4_68 137384871 134217728 158393972183537577514500096 154742504910672534496608256
      1152921504606846976 62 16 1980163600416768 1935832136791661 0 [1663, 383, 43, 127, 313, 487] 1664 = true := by
  decide +kernel

private def skip_H4_69 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_H4_69 :
    checkGrahamMersCut compTreeH4 skip_H4_69 137384871 134217728 158393972183537577514500096 154742504910672534496608256
      1152921504606846976 62 21 9812906124252502738639120875535992708548001792 9587212229934250008526110374193400507763019107 0 [16381, 12241, 2503, 127, 1117, 15607] 16382 = true := by
  decide +kernel

private def skip_H4_70 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 9812906124252502738639120875535992708548001792 9587212229934250008526110374193400507763019107 0 [16381, 12241, 2503, 127, 1117, 15607] 16382 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_H4_70 :
    checkGrahamMersCut compTreeH4 skip_H4_70 137384871 134217728 158393972183537577514500096 154742504910672534496608256
      1152921504606846976 62 26 2726275448832 2669928664577 0 [1117, 313, 127, 61, 383] 1118 = true := by
  decide +kernel

private def skip_H4_71 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_H4_71 :
    checkGrahamMersCut compTreeH4 skip_H4_71 137384871 134217728 158393972183537577514500096 154742504910672534496608256
      1152921504606846976 62 17 3735826464768 3659499360311 0 [1531, 313, 127, 61, 43, 13] 1532 = true := by
  decide +kernel

private def skip_H4_72 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 1858100031302096388247125931912593408 1815296581020428075756494531621180631 0 [50647, 20023, 127, 43, 8191, 48991] 50648 n d v3 tops H with | true => true | false => match matchState 37926600900189753189237547597824 37053674777416833209293432092041 0 [50647, 8191, 1531, 43, 127, 20023] 50648 n d v3 tops H with | true => true | false => match matchState 612629218601897964846710784 598533995744435377391143541 0 [16381, 2503, 487, 127, 43, 13, 1531] 16382 n d v3 tops H with | true => true | false => match matchState 25125763414000133996544 24547710859591544961113 0 [5503, 1531, 13, 127, 487, 2503] 5504 n d v3 tops H with | true => true | false => match matchState 3033610635838488576 2963759001428032991 0 [1663, 487, 313, 127, 43, 1531] 1664 n d v3 tops H with | true => true | false => match matchState 6019821105492000768 5882963598144279557 0 [3301, 487, 313, 43, 1531] 3302 n d v3 tops H with | true => true | false => match matchState 5582281109938372608 5455241312911129877 0 [3061, 487, 313, 127, 43, 13] 3062 n d v3 tops H with | true => true | false => match matchState 1980163600416768 1935832136791661 0 [1663, 383, 43, 127, 313, 487] 1664 n d v3 tops H with | true => true | false => match matchState 2726275448832 2669928664577 0 [1117, 313, 127, 61, 383] 1118 n d v3 tops H with | true => true | false => match matchState 3735826464768 3659499360311 0 [1531, 313, 127, 61, 43, 13] 1532 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_H4_72 :
    checkGrahamMersCut compTreeH4 skip_H4_72 137384871 134217728 158393972183537577514500096 154742504910672534496608256
      1152921504606846976 62 22 2438529024 2390267381 0 [383, 13, 43, 61, 127, 313] 384 = true := by
  decide +kernel

private def skip_H4_73 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 304309104987617624064 297299859430074919619 0 [15607, 191, 127, 43, 13, 313, 8191] 15608 n d v3 tops H with | true => true | false => match matchState 34390413054675734319071232 33598077722232239960026967 0 [107671, 13, 127, 191, 1951, 16381] 107672 n d v3 tops H with | true => true | false => match matchState 3053038338048 2983609132211 0 [2503, 191, 127, 61, 43, 13] 2504 n d v3 tops H with | true => true | false => match matchState 5217792 5124323 0 [257, 127, 61, 13, 157] 258 n d v3 tops H with | true => true | false => match matchState 2438529024 2390267381 0 [383, 13, 43, 61, 127, 313] 384 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_H4_73 :
    checkGrahamMersCut compTreeH4 skip_H4_73 137384871 134217728 158393972183537577514500096 154742504910672534496608256
      1152921504606846976 62 22 20224 19939 1 [157, 13, 43, 61, 127] 158 = true := by
  decide +kernel

private def skip_H4_74 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 20224 19939 1 [157, 13, 43, 61, 127] 158 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_H4_74 :
    checkGrahamMersCut compTreeH4 skip_H4_74 137384871 134217728 158393972183537577514500096 154742504910672534496608256
      1152921504606846976 62 8 1 1 1 [13, 43, 61, 79] 37 = true := by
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
        H ≤ p → p + 1 ≤ hMax1 → p.Prime → p ≠ 47 → p ≠ 103 →
        step (n * (p + 1)) (d * p) v3Next (p :: kept) (p + 1) = true
  | 0, _, _, _, _, hk, _, _, _, _, _, _ => by omega
  | kf + 1, val2, hchk, k, p, hk, hp1, hHp, hple, hppr, hp47, hp103 => by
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
      rw [hpeq, hveq, blt_false_of_le hHp, notPrimeFast_false_of_prime ct hppr hp47 hp103] at hchk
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
        k' p (by omega) hp1' hHp hple hppr hp47 hp103

private lemma checkPow3_sound (ct : DivTree) (step : ℕ → ℕ → ℕ → List ℕ → ℕ → Bool)
    (n d v3 H hMax1 kFuel : ℕ) (kept : List ℕ) :
    ∀ (rem j val3 : ℕ),
      checkPow3 ct step n d v3 H hMax1 kFuel kept rem j val3 = true →
      ∀ (jOff k p : ℕ), jOff ≤ rem → 1 ≤ k → k < kFuel → 0 < val3 →
        p + 1 = val3 * 3 ^ jOff * 2 ^ k →
        H ≤ p → p + 1 ≤ hMax1 → p.Prime → p ≠ 47 → p ≠ 103 →
        step (n * (p + 1)) (d * p) (v3 - (j + jOff)) (p :: kept) (p + 1) = true
  | 0, j, val3, hchk, jOff, k, p, hjOff, hk1, hkf, hval3, hp1, hHp, hple, hppr, hp47, hp103 => by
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
      (k - 1 - kj) p (by omega) hp1'' hHp hple hppr hp47 hp103
  | rem + 1, j, val3, hchk, jOff, k, p, hjOff, hk1, hkf, hval3, hp1, hHp, hple, hppr, hp47, hp103 => by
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
        (k - 1 - kj) p (by omega) hp1'' hHp hple hppr hp47 hp103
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
        jOff' k p (by omega) hk1 hkf (by omega) hp1' hHp hple hppr hp47 hp103

private lemma checkSubs_sound (ct : DivTree) (step : ℕ → ℕ → ℕ → List ℕ → ℕ → Bool)
    (n d v3 H hMax1 kFuel : ℕ) :
    ∀ (qs : List ℕ) (prodVal : ℕ) (kept : List ℕ),
      checkSubs ct step n d v3 H hMax1 kFuel qs prodVal kept = true →
      qs.Nodup → kept.Nodup → Disjoint qs.toFinset kept.toFinset →
      (∀ x ∈ qs, 0 < x) → 0 < prodVal →
      ∀ (U : Finset ℕ) (j k p : ℕ),
        U ⊆ qs.toFinset → j ≤ v3 → 1 ≤ k → k < kFuel →
        p + 1 = prodVal * (∏ x ∈ U, x) * 3 ^ j * 2 ^ k →
        H ≤ p → p + 1 ≤ hMax1 → p.Prime → p ≠ 47 → p ≠ 103 →
        ∃ kept' : List ℕ,
          kept'.Nodup ∧ kept'.toFinset = (qs.toFinset \ U) ∪ kept.toFinset ∧
          step (n * (p + 1)) (d * p) (v3 - j) (p :: kept') (p + 1) = true
  | [], prodVal, kept, hchk, _, hkept_nd, _, _, hprod, U, j, k, p, hUsub, hj, hk1, hkf, hp1, hHp, hple, hppr, hp47, hp103 => by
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
      j k p hj hk1 hkf hprod hp1 hHp hple hppr hp47 hp103
  | q :: qs, prodVal, kept, hchk, hqs_nd, hkept_nd, hdisj, hpos, hprod, U, j, k, p, hUsub, hj, hk1, hkf, hp1, hHp, hple, hppr, hp47, hp103 => by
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
          hUsub' hj hk1 hkf hp1' hHp hple hppr hp47 hp103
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
          hUsub' hj hk1 hkf hp1 hHp hple hppr hp47 hp103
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
    (∀ p ∈ rem, p.Prime ∧ 5 ≤ p ∧ H ≤ p ∧ p ≠ 47 ∧ p ≠ 103) →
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
        (∀ p ∈ rem, p.Prime ∧ 5 ≤ p ∧ H ≤ p ∧ p ≠ 47 ∧ p ≠ 103) →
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
    have hrem_Heff : ∀ p ∈ rem, p.Prime ∧ 5 ≤ p ∧ Heff ≤ p ∧ p ≠ 47 ∧ p ≠ 103 := by
      intro p hp
      refine ⟨(hrem p hp).1, (hrem p hp).2.1, ?_, (hrem p hp).2.2.2.1, (hrem p hp).2.2.2.2⟩
      dsimp [Heff]; cases h : Nat.blt H hTgt
      · exact (hrem p hp).2.2.1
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
      have hp0_Heff := (hrem_Heff p0 hp0_mem).2.2.1
      have hp0_47 := (hrem_Heff p0 hp0_mem).2.2.2.1
      have hp0_103 := (hrem_Heff p0 hp0_mem).2.2.2.2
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
            exact hcontra_mers Heff le_rfl (by omega) (fun p hp => (hrem_Heff p hp).2.2.1) hineq_eff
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
          Nat.zero_lt_one U j k p0 hU_sub hj_le hk_ge1 hk_lt hp0_fac hp0_Heff hp0_le_hMax hp0_pr hp0_47 hp0_103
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
      have hrem' : ∀ p ∈ rem.erase p0, p.Prime ∧ 5 ≤ p ∧ p0 + 1 ≤ p ∧ p ≠ 47 ∧ p ≠ 103 := by
        intro p hp
        have hpm := Finset.mem_of_mem_erase hp
        have hne := Finset.ne_of_mem_erase hp
        have hle := rem.min'_le p hpm
        exact ⟨(hrem p hpm).1, (hrem p hpm).2.1, by omega, (hrem p hpm).2.2.2.1, (hrem p hpm).2.2.2.2⟩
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
          exact hcontra_mers Heff le_rfl (Nat.blt_eq.mp h1) (fun p hp => (hrem_Heff p hp).2.2.1) (Nat.blt_eq.mp hpr)
      · rw [hm0] at hpr
        have hm_eq0 : m = 0 := Nat.eq_of_beq_eq_true hm0
        have hlt := Nat.blt_eq.mp hpr
        have h1 : nM * (Heff - 1) * loDen < loNum * dM * (Heff - 2 * m - 1) := by
          rw [hm_eq0]; simp only [mul_zero, Nat.sub_zero]
          have hH1 : 0 < Heff - 1 := by omega
          calc nM * (Heff - 1) * loDen = (nM * loDen) * (Heff - 1) := by ring
            _ < (loNum * dM) * (Heff - 1) := Nat.mul_lt_mul_of_pos_right hlt hH1
            _ = loNum * dM * (Heff - 1) := by ring
        exact hcontra_mers Heff le_rfl (by omega) (fun p hp => (hrem_Heff p hp).2.2.1) h1





private lemma hconst_H4 :
    0 < 137384871 ∧ 0 < 134217728 ∧ 0 < 158393972183537577514500096 ∧ 0 < 154742504910672534496608256 ∧ 1152921504606846976 ≤ 2 ^ (62 - 1) ∧ 1 ≤ 62 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma valid_H4_0 :
    StateValid 137384871 134217728 158393972183537577514500096 154742504910672534496608256 58032299652497139799719630172667161769023176541361900093228338642944 56694479236811688087409078427182757337728377536924693290105065000907 0 [67108351, 776221, 499423, 262111, 43, 13, 313, 1048573] 67108352 :=
  checkGrahamMersCut_sound compTreeH4 skip_H4_0 137384871 134217728 158393972183537577514500096 154742504910672534496608256
    1152921504606846976 62 hconst_H4.1 hconst_H4.2.1 hconst_H4.2.2.1 hconst_H4.2.2.2.1 hconst_H4.2.2.2.2.1 hconst_H4.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 12 58032299652497139799719630172667161769023176541361900093228338642944 56694479236811688087409078427182757337728377536924693290105065000907 0 [67108351, 776221, 499423, 262111, 43, 13, 313, 1048573] 67108352 kernel_H4_0

private lemma valid_H4_1 :
    StateValid 137384871 134217728 158393972183537577514500096 154742504910672534496608256 864755249130497792580566278436805626951220267506522885455872 844820031963111239127438527392555918081318635543953289659957 0 [1048573, 131071, 313, 13, 43, 262111, 499423, 776221] 1048574 :=
  checkGrahamMersCut_sound compTreeH4 skip_H4_1 137384871 134217728 158393972183537577514500096 154742504910672534496608256
    1152921504606846976 62 hconst_H4.1 hconst_H4.2.1 hconst_H4.2.2.1 hconst_H4.2.2.2.1 hconst_H4.2.2.2.2.1 hconst_H4.2.2.2.2.2
    (by
      intro n d v3 tops H hs
      unfold skip_H4_1 at hs
      cases hm0 : matchState 58032299652497139799719630172667161769023176541361900093228338642944 56694479236811688087409078427182757337728377536924693290105065000907 0 [67108351, 776221, 499423, 262111, 43, 13, 313, 1048573] 67108352 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm0; exact valid_H4_0
      rw [hm0] at hs
      exact Bool.noConfusion hs) 15 864755249130497792580566278436805626951220267506522885455872 844820031963111239127438527392555918081318635543953289659957 0 [1048573, 131071, 313, 13, 43, 262111, 499423, 776221] 1048574 kernel_H4_1

private lemma valid_H4_2 :
    StateValid 137384871 134217728 158393972183537577514500096 154742504910672534496608256 2026461031840399350169101233474728359886848 1979753206517780921755036799701201413226067 0 [499423, 262111, 43, 13, 313, 131071, 388111] 499424 :=
  checkGrahamMersCut_sound compTreeH4 skip_H4_2 137384871 134217728 158393972183537577514500096 154742504910672534496608256
    1152921504606846976 62 hconst_H4.1 hconst_H4.2.1 hconst_H4.2.2.1 hconst_H4.2.2.2.1 hconst_H4.2.2.2.2.1 hconst_H4.2.2.2.2.2
    (by
      intro n d v3 tops H hs
      unfold skip_H4_2 at hs
      cases hm1 : matchState 864755249130497792580566278436805626951220267506522885455872 844820031963111239127438527392555918081318635543953289659957 0 [1048573, 131071, 313, 13, 43, 262111, 499423, 776221] 1048574 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm1; exact valid_H4_1
      rw [hm1] at hs
      exact Bool.noConfusion hs) 17 2026461031840399350169101233474728359886848 1979753206517780921755036799701201413226067 0 [499423, 262111, 43, 13, 313, 131071, 388111] 499424 kernel_H4_2

private lemma valid_H4_3 :
    StateValid 137384871 134217728 158393972183537577514500096 154742504910672534496608256 4057596414750591381609816976105930752 3964080962466247893579264070139343629 0 [388111, 131071, 313, 13, 43, 15607, 262111] 388112 :=
  checkGrahamMersCut_sound compTreeH4 skip_H4_3 137384871 134217728 158393972183537577514500096 154742504910672534496608256
    1152921504606846976 62 hconst_H4.1 hconst_H4.2.1 hconst_H4.2.2.1 hconst_H4.2.2.2.1 hconst_H4.2.2.2.2.1 hconst_H4.2.2.2.2.2
    (by
      intro n d v3 tops H hs
      unfold skip_H4_3 at hs
      cases hm2 : matchState 2026461031840399350169101233474728359886848 1979753206517780921755036799701201413226067 0 [499423, 262111, 43, 13, 313, 131071, 388111] 499424 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm2; exact valid_H4_2
      rw [hm2] at hs
      exact Bool.noConfusion hs) 16 4057596414750591381609816976105930752 3964080962466247893579264070139343629 0 [388111, 131071, 313, 13, 43, 15607, 262111] 388112 kernel_H4_3

private lemma valid_H4_4 :
    StateValid 137384871 134217728 158393972183537577514500096 154742504910672534496608256 10454704865478499457913738756096 10213781527620314532644692034339 0 [262111, 15607, 191, 127, 43, 13, 313, 131071] 262112 :=
  checkGrahamMersCut_sound compTreeH4 skip_H4_4 137384871 134217728 158393972183537577514500096 154742504910672534496608256
    1152921504606846976 62 hconst_H4.1 hconst_H4.2.1 hconst_H4.2.2.1 hconst_H4.2.2.2.1 hconst_H4.2.2.2.2.1 hconst_H4.2.2.2.2.2
    (by
      intro n d v3 tops H hs
      unfold skip_H4_4 at hs
      cases hm3 : matchState 4057596414750591381609816976105930752 3964080962466247893579264070139343629 0 [388111, 131071, 313, 13, 43, 15607, 262111] 388112 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm3; exact valid_H4_3
      rw [hm3] at hs
      exact Bool.noConfusion hs) 17 10454704865478499457913738756096 10213781527620314532644692034339 0 [262111, 15607, 191, 127, 43, 13, 313, 131071] 262112 kernel_H4_4

private lemma valid_H4_5 :
    StateValid 137384871 134217728 158393972183537577514500096 154742504910672534496608256 32765569952226764818219008 32010573164695596670297349 0 [107671, 8191, 13, 127, 191, 15607] 107672 :=
  checkGrahamMersCut_sound compTreeH4 skip_H4_5 137384871 134217728 158393972183537577514500096 154742504910672534496608256
    1152921504606846976 62 hconst_H4.1 hconst_H4.2.1 hconst_H4.2.2.1 hconst_H4.2.2.2.1 hconst_H4.2.2.2.2.1 hconst_H4.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 14 32765569952226764818219008 32010573164695596670297349 0 [107671, 8191, 13, 127, 191, 15607] 107672 kernel_H4_5

private lemma valid_H4_6 :
    StateValid 137384871 134217728 158393972183537577514500096 154742504910672534496608256 304309104987617624064 297299859430074919619 0 [15607, 191, 127, 43, 13, 313, 8191] 15608 :=
  checkGrahamMersCut_sound compTreeH4 skip_H4_6 137384871 134217728 158393972183537577514500096 154742504910672534496608256
    1152921504606846976 62 hconst_H4.1 hconst_H4.2.1 hconst_H4.2.2.1 hconst_H4.2.2.2.1 hconst_H4.2.2.2.2.1 hconst_H4.2.2.2.2.2
    (by
      intro n d v3 tops H hs
      unfold skip_H4_6 at hs
      cases hm4 : matchState 10454704865478499457913738756096 10213781527620314532644692034339 0 [262111, 15607, 191, 127, 43, 13, 313, 131071] 262112 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm4; exact valid_H4_4
      rw [hm4] at hs
      cases hm5 : matchState 32765569952226764818219008 32010573164695596670297349 0 [107671, 8191, 13, 127, 191, 15607] 107672 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm5; exact valid_H4_5
      rw [hm5] at hs
      exact Bool.noConfusion hs) 16 304309104987617624064 297299859430074919619 0 [15607, 191, 127, 43, 13, 313, 8191] 15608 kernel_H4_6

private lemma valid_H4_7 :
    StateValid 137384871 134217728 158393972183537577514500096 154742504910672534496608256 1125678982275800993632488079346368512 1099731191997554799324976058290727639 0 [249727, 107671, 13, 127, 191, 16381, 131071] 249728 :=
  checkGrahamMersCut_sound compTreeH4 skip_H4_7 137384871 134217728 158393972183537577514500096 154742504910672534496608256
    1152921504606846976 62 hconst_H4.1 hconst_H4.2.1 hconst_H4.2.2.1 hconst_H4.2.2.2.1 hconst_H4.2.2.2.2.1 hconst_H4.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 14 1125678982275800993632488079346368512 1099731191997554799324976058290727639 0 [249727, 107671, 13, 127, 191, 16381, 131071] 249728 kernel_H4_7

private lemma valid_H4_8 :
    StateValid 137384871 134217728 158393972183537577514500096 154742504910672534496608256 34390413054675734319071232 33598077722232239960026967 0 [107671, 13, 127, 191, 1951, 16381] 107672 :=
  checkGrahamMersCut_sound compTreeH4 skip_H4_8 137384871 134217728 158393972183537577514500096 154742504910672534496608256
    1152921504606846976 62 hconst_H4.1 hconst_H4.2.1 hconst_H4.2.2.1 hconst_H4.2.2.2.1 hconst_H4.2.2.2.2.1 hconst_H4.2.2.2.2.2
    (by
      intro n d v3 tops H hs
      unfold skip_H4_8 at hs
      cases hm7 : matchState 1125678982275800993632488079346368512 1099731191997554799324976058290727639 0 [249727, 107671, 13, 127, 191, 16381, 131071] 249728 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm7; exact valid_H4_7
      rw [hm7] at hs
      exact Bool.noConfusion hs) 17 34390413054675734319071232 33598077722232239960026967 0 [107671, 13, 127, 191, 1951, 16381] 107672 kernel_H4_8

private lemma valid_H4_9 :
    StateValid 137384871 134217728 158393972183537577514500096 154742504910672534496608256 4933803968717723422162944 4820287555913062575656891 0 [19861, 8191, 43, 61, 127, 2503] 19862 :=
  checkGrahamMersCut_sound compTreeH4 skip_H4_9 137384871 134217728 158393972183537577514500096 154742504910672534496608256
    1152921504606846976 62 hconst_H4.1 hconst_H4.2.1 hconst_H4.2.2.1 hconst_H4.2.2.2.1 hconst_H4.2.2.2.2.1 hconst_H4.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 13 4933803968717723422162944 4820287555913062575656891 0 [19861, 8191, 43, 61, 127, 2503] 19862 kernel_H4_9

private lemma valid_H4_10 :
    StateValid 137384871 134217728 158393972183537577514500096 154742504910672534496608256 248404187328452493312 242701150793669129231 0 [9931, 2503, 127, 61, 43, 8191] 9932 :=
  checkGrahamMersCut_sound compTreeH4 skip_H4_10 137384871 134217728 158393972183537577514500096 154742504910672534496608256
    1152921504606846976 62 hconst_H4.1 hconst_H4.2.1 hconst_H4.2.2.1 hconst_H4.2.2.2.1 hconst_H4.2.2.2.2.1 hconst_H4.2.2.2.2.2
    (by
      intro n d v3 tops H hs
      unfold skip_H4_10 at hs
      cases hm9 : matchState 4933803968717723422162944 4820287555913062575656891 0 [19861, 8191, 43, 61, 127, 2503] 19862 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm9; exact valid_H4_9
      rw [hm9] at hs
      exact Bool.noConfusion hs) 17 248404187328452493312 242701150793669129231 0 [9931, 2503, 127, 61, 43, 8191] 9932 kernel_H4_10

private lemma valid_H4_11 :
    StateValid 137384871 134217728 158393972183537577514500096 154742504910672534496608256 56800918479755239991458129704225063889888098644782456007294976 55491484291862541875096872744212080250479116559016806558823353 0 [5591041, 131071, 13, 61, 191, 2503, 262111, 1048573] 5591042 :=
  checkGrahamMersCut_sound compTreeH4 skip_H4_11 137384871 134217728 158393972183537577514500096 154742504910672534496608256
    1152921504606846976 62 hconst_H4.1 hconst_H4.2.1 hconst_H4.2.2.1 hconst_H4.2.2.2.1 hconst_H4.2.2.2.2.1 hconst_H4.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 13 56800918479755239991458129704225063889888098644782456007294976 55491484291862541875096872744212080250479116559016806558823353 0 [5591041, 131071, 13, 61, 191, 2503, 262111, 1048573] 5591042 kernel_H4_11

private lemma valid_H4_12 :
    StateValid 137384871 134217728 158393972183537577514500096 154742504910672534496608256 2599958763129811458231780635570243320676352 2540024974218952590590026174349325853886393 0 [1048573, 262111, 2503, 191, 127, 61, 13, 5503, 131071] 1048574 :=
  checkGrahamMersCut_sound compTreeH4 skip_H4_12 137384871 134217728 158393972183537577514500096 154742504910672534496608256
    1152921504606846976 62 hconst_H4.1 hconst_H4.2.1 hconst_H4.2.2.1 hconst_H4.2.2.2.1 hconst_H4.2.2.2.2.1 hconst_H4.2.2.2.2.2
    (by
      intro n d v3 tops H hs
      unfold skip_H4_12 at hs
      cases hm11 : matchState 56800918479755239991458129704225063889888098644782456007294976 55491484291862541875096872744212080250479116559016806558823353 0 [5591041, 131071, 13, 61, 191, 2503, 262111, 1048573] 5591042 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm11; exact valid_H4_11
      rw [hm11] at hs
      exact Bool.noConfusion hs) 17 2599958763129811458231780635570243320676352 2540024974218952590590026174349325853886393 0 [1048573, 262111, 2503, 191, 127, 61, 13, 5503, 131071] 1048574 kernel_H4_12

private lemma valid_H4_13 :
    StateValid 137384871 134217728 158393972183537577514500096 154742504910672534496608256 2363291189852219820563132328550858752 2308815005208103367678996488276958573 0 [499711, 131071, 5503, 13, 127, 191, 2503, 262111] 499712 :=
  checkGrahamMersCut_sound compTreeH4 skip_H4_13 137384871 134217728 158393972183537577514500096 154742504910672534496608256
    1152921504606846976 62 hconst_H4.1 hconst_H4.2.1 hconst_H4.2.2.1 hconst_H4.2.2.2.1 hconst_H4.2.2.2.2.1 hconst_H4.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 14 2363291189852219820563132328550858752 2308815005208103367678996488276958573 0 [499711, 131071, 5503, 13, 127, 191, 2503, 262111] 499712 kernel_H4_13

private lemma valid_H4_14 :
    StateValid 137384871 134217728 158393972183537577514500096 154742504910672534496608256 1835500588891050723213367728408625152 1793189464483115653114025919104559773 0 [388111, 131071, 5503, 13, 61, 2503, 262111] 388112 :=
  checkGrahamMersCut_sound compTreeH4 skip_H4_14 137384871 134217728 158393972183537577514500096 154742504910672534496608256
    1152921504606846976 62 hconst_H4.1 hconst_H4.2.1 hconst_H4.2.2.1 hconst_H4.2.2.2.1 hconst_H4.2.2.2.2.1 hconst_H4.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 18 1835500588891050723213367728408625152 1793189464483115653114025919104559773 0 [388111, 131071, 5503, 13, 61, 2503, 262111] 388112 kernel_H4_14

private lemma valid_H4_15 :
    StateValid 137384871 134217728 158393972183537577514500096 154742504910672534496608256 7501861834711921815636938074202986533139547081016806900238385152 7328920979678796244613182582175355387404762041574422431963042119 0 [82018303, 4194271, 524221, 5503, 13, 61, 127, 191, 16777183] 82018304 :=
  checkGrahamMersCut_sound compTreeH4 skip_H4_15 137384871 134217728 158393972183537577514500096 154742504910672534496608256
    1152921504606846976 62 hconst_H4.1 hconst_H4.2.1 hconst_H4.2.2.1 hconst_H4.2.2.2.1 hconst_H4.2.2.2.2.1 hconst_H4.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 15 7501861834711921815636938074202986533139547081016806900238385152 7328920979678796244613182582175355387404762041574422431963042119 0 [82018303, 4194271, 524221, 5503, 13, 61, 127, 191, 16777183] 82018304 kernel_H4_15

private lemma valid_H4_16 :
    StateValid 137384871 134217728 158393972183537577514500096 154742504910672534496608256 174356828914263141019083208265057956377655802937816907776 170337377750326270477757415577717749956322084976617569177 0 [31981567, 524287, 2503, 191, 127, 13, 5503, 524221, 4194271] 31981568 :=
  checkGrahamMersCut_sound compTreeH4 skip_H4_16 137384871 134217728 158393972183537577514500096 154742504910672534496608256
    1152921504606846976 62 hconst_H4.1 hconst_H4.2.1 hconst_H4.2.2.1 hconst_H4.2.2.2.1 hconst_H4.2.2.2.2.1 hconst_H4.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 16 174356828914263141019083208265057956377655802937816907776 170337377750326270477757415577717749956322084976617569177 0 [31981567, 524287, 2503, 191, 127, 13, 5503, 524221, 4194271] 31981568 kernel_H4_16

private lemma valid_H4_17 :
    StateValid 137384871 134217728 158393972183537577514500096 154742504910672534496608256 182930315653580306943112019276376417755143658308135550976 178713220005027645584027890433984765690145012128192999777 0 [33554167, 524287, 2503, 191, 127, 61, 13, 5503, 524221] 33554168 :=
  checkGrahamMersCut_sound compTreeH4 skip_H4_17 137384871 134217728 158393972183537577514500096 154742504910672534496608256
    1152921504606846976 62 hconst_H4.1 hconst_H4.2.1 hconst_H4.2.2.1 hconst_H4.2.2.2.1 hconst_H4.2.2.2.2.1 hconst_H4.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 13 182930315653580306943112019276376417755143658308135550976 178713220005027645584027890433984765690145012128192999777 0 [33554167, 524287, 2503, 191, 127, 61, 13, 5503, 524221] 33554168 kernel_H4_17

private lemma valid_H4_18 :
    StateValid 137384871 134217728 158393972183537577514500096 154742504910672534496608256 5451791135264635586944430250107122839557328863232 5326111061109865894868672806986529145251765961831 0 [4194271, 524221, 5503, 13, 61, 127, 191, 2503, 524287] 4194272 :=
  checkGrahamMersCut_sound compTreeH4 skip_H4_18 137384871 134217728 158393972183537577514500096 154742504910672534496608256
    1152921504606846976 62 hconst_H4.1 hconst_H4.2.1 hconst_H4.2.2.1 hconst_H4.2.2.2.1 hconst_H4.2.2.2.2.1 hconst_H4.2.2.2.2.2
    (by
      intro n d v3 tops H hs
      unfold skip_H4_18 at hs
      cases hm15 : matchState 7501861834711921815636938074202986533139547081016806900238385152 7328920979678796244613182582175355387404762041574422431963042119 0 [82018303, 4194271, 524221, 5503, 13, 61, 127, 191, 16777183] 82018304 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm15; exact valid_H4_15
      rw [hm15] at hs
      cases hm16 : matchState 174356828914263141019083208265057956377655802937816907776 170337377750326270477757415577717749956322084976617569177 0 [31981567, 524287, 2503, 191, 127, 13, 5503, 524221, 4194271] 31981568 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm16; exact valid_H4_16
      rw [hm16] at hs
      cases hm17 : matchState 182930315653580306943112019276376417755143658308135550976 178713220005027645584027890433984765690145012128192999777 0 [33554167, 524287, 2503, 191, 127, 61, 13, 5503, 524221] 33554168 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm17; exact valid_H4_17
      rw [hm17] at hs
      exact Bool.noConfusion hs) 15 5451791135264635586944430250107122839557328863232 5326111061109865894868672806986529145251765961831 0 [4194271, 524221, 5503, 13, 61, 127, 191, 2503, 524287] 4194272 kernel_H4_18

private lemma valid_H4_19 :
    StateValid 137384871 134217728 158393972183537577514500096 154742504910672534496608256 1418879625387274810886308097925261394182144 1386170763139345800404570443058438793814433 0 [572311, 2503, 191, 127, 61, 131071, 524221] 572312 :=
  checkGrahamMersCut_sound compTreeH4 skip_H4_19 137384871 134217728 158393972183537577514500096 154742504910672534496608256
    1152921504606846976 62 hconst_H4.1 hconst_H4.2.1 hconst_H4.2.2.1 hconst_H4.2.2.2.1 hconst_H4.2.2.2.2.1 hconst_H4.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 16 1418879625387274810886308097925261394182144 1386170763139345800404570443058438793814433 0 [572311, 2503, 191, 127, 61, 131071, 524221] 572312 kernel_H4_19

private lemma valid_H4_20 :
    StateValid 137384871 134217728 158393972183537577514500096 154742504910672534496608256 2479206491192347549739142457130483712 2422058571544747174883184917044122503 0 [524221, 131071, 5503, 13, 61, 127, 191, 2503] 524222 :=
  checkGrahamMersCut_sound compTreeH4 skip_H4_20 137384871 134217728 158393972183537577514500096 154742504910672534496608256
    1152921504606846976 62 hconst_H4.1 hconst_H4.2.1 hconst_H4.2.2.1 hconst_H4.2.2.2.1 hconst_H4.2.2.2.2.1 hconst_H4.2.2.2.2.2
    (by
      intro n d v3 tops H hs
      unfold skip_H4_20 at hs
      cases hm18 : matchState 5451791135264635586944430250107122839557328863232 5326111061109865894868672806986529145251765961831 0 [4194271, 524221, 5503, 13, 61, 127, 191, 2503, 524287] 4194272 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm18; exact valid_H4_18
      rw [hm18] at hs
      cases hm19 : matchState 1418879625387274810886308097925261394182144 1386170763139345800404570443058438793814433 0 [572311, 2503, 191, 127, 61, 131071, 524221] 572312 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm19; exact valid_H4_19
      rw [hm19] at hs
      exact Bool.noConfusion hs) 16 2479206491192347549739142457130483712 2422058571544747174883184917044122503 0 [524221, 131071, 5503, 13, 61, 127, 191, 2503] 524222 kernel_H4_20

private lemma valid_H4_21 :
    StateValid 137384871 134217728 158393972183537577514500096 154742504910672534496608256 4729306460225529546144844087296 4620300544130714288216582161043 0 [262111, 2503, 191, 127, 61, 13, 5503, 131071] 262112 :=
  checkGrahamMersCut_sound compTreeH4 skip_H4_21 137384871 134217728 158393972183537577514500096 154742504910672534496608256
    1152921504606846976 62 hconst_H4.1 hconst_H4.2.1 hconst_H4.2.2.1 hconst_H4.2.2.2.1 hconst_H4.2.2.2.2.1 hconst_H4.2.2.2.2.2
    (by
      intro n d v3 tops H hs
      unfold skip_H4_21 at hs
      cases hm12 : matchState 2599958763129811458231780635570243320676352 2540024974218952590590026174349325853886393 0 [1048573, 262111, 2503, 191, 127, 61, 13, 5503, 131071] 1048574 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm12; exact valid_H4_12
      rw [hm12] at hs
      cases hm13 : matchState 2363291189852219820563132328550858752 2308815005208103367678996488276958573 0 [499711, 131071, 5503, 13, 127, 191, 2503, 262111] 499712 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm13; exact valid_H4_13
      rw [hm13] at hs
      cases hm14 : matchState 1835500588891050723213367728408625152 1793189464483115653114025919104559773 0 [388111, 131071, 5503, 13, 61, 2503, 262111] 388112 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm14; exact valid_H4_14
      rw [hm14] at hs
      cases hm20 : matchState 2479206491192347549739142457130483712 2422058571544747174883184917044122503 0 [524221, 131071, 5503, 13, 61, 127, 191, 2503] 524222 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm20; exact valid_H4_20
      rw [hm20] at hs
      exact Bool.noConfusion hs) 20 4729306460225529546144844087296 4620300544130714288216582161043 0 [262111, 2503, 191, 127, 61, 13, 5503, 131071] 262112 kernel_H4_21

private lemma valid_H4_22 :
    StateValid 137384871 134217728 158393972183537577514500096 154742504910672534496608256 564631857623237690445850819049421415880433992945739798234320848551936 551615366150691577920763880843708451057897249638283506724061697370203 0 [42967423, 1048573, 776221, 2503, 13, 1048447, 4194271] 42967424 :=
  checkGrahamMersCut_sound compTreeH4 skip_H4_22 137384871 134217728 158393972183537577514500096 154742504910672534496608256
    1152921504606846976 62 hconst_H4.1 hconst_H4.2.1 hconst_H4.2.2.1 hconst_H4.2.2.2.1 hconst_H4.2.2.2.2.1 hconst_H4.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 9 564631857623237690445850819049421415880433992945739798234320848551936 551615366150691577920763880843708451057897249638283506724061697370203 0 [42967423, 1048573, 776221, 2503, 13, 1048447, 4194271] 42967424 kernel_H4_22

private lemma valid_H4_23 :
    StateValid 137384871 134217728 158393972183537577514500096 154742504910672534496608256 376319313213527634155577542229780612009003318926776085416450994397297294833508748886016 367643998422863336580163084903843834482403565411214926355690927741098060830398987513011 0 [2147477503, 33554167, 2503, 61, 13, 5503, 1048447, 397425151] 2147477504 :=
  checkGrahamMersCut_sound compTreeH4 skip_H4_23 137384871 134217728 158393972183537577514500096 154742504910672534496608256
    1152921504606846976 62 hconst_H4.1 hconst_H4.2.1 hconst_H4.2.2.1 hconst_H4.2.2.2.1 hconst_H4.2.2.2.2.1 hconst_H4.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 10 376319313213527634155577542229780612009003318926776085416450994397297294833508748886016 367643998422863336580163084903843834482403565411214926355690927741098060830398987513011 0 [2147477503, 33554167, 2503, 61, 13, 5503, 1048447, 397425151] 2147477504 kernel_H4_23

private lemma valid_H4_24 :
    StateValid 137384871 134217728 158393972183537577514500096 154742504910672534496608256 358680371599418106548904014852047743339267874544809243029575545645867718882409377169408 350411688524649741582899620755714356158477143813242729416287838786523469342391805764787 0 [2046820351, 33554167, 1048573, 2503, 13, 5503, 1048447, 397425151] 2046820352 :=
  checkGrahamMersCut_sound compTreeH4 skip_H4_24 137384871 134217728 158393972183537577514500096 154742504910672534496608256
    1152921504606846976 62 hconst_H4.1 hconst_H4.2.1 hconst_H4.2.2.1 hconst_H4.2.2.2.1 hconst_H4.2.2.2.2.1 hconst_H4.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 9 358680371599418106548904014852047743339267874544809243029575545645867718882409377169408 350411688524649741582899620755714356158477143813242729416287838786523469342391805764787 0 [2046820351, 33554167, 1048573, 2503, 13, 5503, 1048447, 397425151] 2046820352 kernel_H4_24

private lemma valid_H4_25 :
    StateValid 137384871 134217728 158393972183537577514500096 154742504910672534496608256 175237837189249379981201210399166356999008320660282961183676732195140748181504 171198067457875174108477300730001563365576065553416382567659861413271373781837 0 [397425151, 1048447, 5503, 13, 61, 2503, 1048573, 33554167] 397425152 :=
  checkGrahamMersCut_sound compTreeH4 skip_H4_25 137384871 134217728 158393972183537577514500096 154742504910672534496608256
    1152921504606846976 62 hconst_H4.1 hconst_H4.2.1 hconst_H4.2.2.1 hconst_H4.2.2.2.1 hconst_H4.2.2.2.2.1 hconst_H4.2.2.2.2.2
    (by
      intro n d v3 tops H hs
      unfold skip_H4_25 at hs
      cases hm23 : matchState 376319313213527634155577542229780612009003318926776085416450994397297294833508748886016 367643998422863336580163084903843834482403565411214926355690927741098060830398987513011 0 [2147477503, 33554167, 2503, 61, 13, 5503, 1048447, 397425151] 2147477504 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm23; exact valid_H4_23
      rw [hm23] at hs
      cases hm24 : matchState 358680371599418106548904014852047743339267874544809243029575545645867718882409377169408 350411688524649741582899620755714356158477143813242729416287838786523469342391805764787 0 [2046820351, 33554167, 1048573, 2503, 13, 5503, 1048447, 397425151] 2046820352 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm24; exact valid_H4_24
      rw [hm24] at hs
      exact Bool.noConfusion hs) 15 175237837189249379981201210399166356999008320660282961183676732195140748181504 171198067457875174108477300730001563365576065553416382567659861413271373781837 0 [397425151, 1048447, 5503, 13, 61, 2503, 1048573, 33554167] 397425152 kernel_H4_25

private lemma valid_H4_26 :
    StateValid 137384871 134217728 158393972183537577514500096 154742504910672534496608256 440932931162971235351508931168921983576440377533737374487251204964352 430768075515872859562623153485325248994057916463913937262767401988787 0 [33554167, 1048573, 776221, 2503, 61, 13, 5503, 1048447] 33554168 :=
  checkGrahamMersCut_sound compTreeH4 skip_H4_26 137384871 134217728 158393972183537577514500096 154742504910672534496608256
    1152921504606846976 62 hconst_H4.1 hconst_H4.2.1 hconst_H4.2.2.1 hconst_H4.2.2.2.1 hconst_H4.2.2.2.2.1 hconst_H4.2.2.2.2.2
    (by
      intro n d v3 tops H hs
      unfold skip_H4_26 at hs
      cases hm25 : matchState 175237837189249379981201210399166356999008320660282961183676732195140748181504 171198067457875174108477300730001563365576065553416382567659861413271373781837 0 [397425151, 1048447, 5503, 13, 61, 2503, 1048573, 33554167] 397425152 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm25; exact valid_H4_25
      rw [hm25] at hs
      exact Bool.noConfusion hs) 11 440932931162971235351508931168921983576440377533737374487251204964352 430768075515872859562623153485325248994057916463913937262767401988787 0 [33554167, 1048573, 776221, 2503, 61, 13, 5503, 1048447] 33554168 kernel_H4_26

private lemma valid_H4_27 :
    StateValid 137384871 134217728 158393972183537577514500096 154742504910672534496608256 3133065465530581785635786234611965212881951190534848512 3060839523808220514842382571130453540618916903955751291 0 [1048573, 776221, 2503, 61, 13, 5503, 131071, 1048447] 1048574 :=
  checkGrahamMersCut_sound compTreeH4 skip_H4_27 137384871 134217728 158393972183537577514500096 154742504910672534496608256
    1152921504606846976 62 hconst_H4.1 hconst_H4.2.1 hconst_H4.2.2.1 hconst_H4.2.2.2.1 hconst_H4.2.2.2.2.1 hconst_H4.2.2.2.2.2
    (by
      intro n d v3 tops H hs
      unfold skip_H4_27 at hs
      cases hm22 : matchState 564631857623237690445850819049421415880433992945739798234320848551936 551615366150691577920763880843708451057897249638283506724061697370203 0 [42967423, 1048573, 776221, 2503, 13, 1048447, 4194271] 42967424 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm22; exact valid_H4_22
      rw [hm22] at hs
      cases hm26 : matchState 440932931162971235351508931168921983576440377533737374487251204964352 430768075515872859562623153485325248994057916463913937262767401988787 0 [33554167, 1048573, 776221, 2503, 61, 13, 5503, 1048447] 33554168 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm26; exact valid_H4_26
      rw [hm26] at hs
      exact Bool.noConfusion hs) 17 3133065465530581785635786234611965212881951190534848512 3060839523808220514842382571130453540618916903955751291 0 [1048573, 776221, 2503, 61, 13, 5503, 131071, 1048447] 1048574 kernel_H4_27

private lemma valid_H4_28 :
    StateValid 137384871 134217728 158393972183537577514500096 154742504910672534496608256 3849323730994044806288360558367605054767104 3760594459532684477264121689651342218999427 0 [1048447, 388111, 2503, 61, 13, 5503, 131071, 524287] 1048448 :=
  checkGrahamMersCut_sound compTreeH4 skip_H4_28 137384871 134217728 158393972183537577514500096 154742504910672534496608256
    1152921504606846976 62 hconst_H4.1 hconst_H4.2.1 hconst_H4.2.2.1 hconst_H4.2.2.2.1 hconst_H4.2.2.2.2.1 hconst_H4.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 20 3849323730994044806288360558367605054767104 3760594459532684477264121689651342218999427 0 [1048447, 388111, 2503, 61, 13, 5503, 131071, 524287] 1048448 kernel_H4_28

private lemma valid_H4_29 :
    StateValid 137384871 134217728 158393972183537577514500096 154742504910672534496608256 2203014163132663771176504207880480784103870824448 2152229575729610185867506748326049316697781065797 0 [1048447, 524287, 131071, 61, 2503, 388111, 572311] 1048448 :=
  checkGrahamMersCut_sound compTreeH4 skip_H4_29 137384871 134217728 158393972183537577514500096 154742504910672534496608256
    1152921504606846976 62 hconst_H4.1 hconst_H4.2.1 hconst_H4.2.2.1 hconst_H4.2.2.2.1 hconst_H4.2.2.2.2.1 hconst_H4.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 17 2203014163132663771176504207880480784103870824448 2152229575729610185867506748326049316697781065797 0 [1048447, 524287, 131071, 61, 2503, 388111, 572311] 1048448 kernel_H4_29

private lemma valid_H4_30 :
    StateValid 137384871 134217728 158393972183537577514500096 154742504910672534496608256 2405096368568813971786481160183978295597436239872 2349653505805445712141721462101289712239083960671 0 [1144621, 524287, 131071, 61, 2503, 8191, 388111] 1144622 :=
  checkGrahamMersCut_sound compTreeH4 skip_H4_30 137384871 134217728 158393972183537577514500096 154742504910672534496608256
    1152921504606846976 62 hconst_H4.1 hconst_H4.2.1 hconst_H4.2.2.1 hconst_H4.2.2.2.1 hconst_H4.2.2.2.2.1 hconst_H4.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 13 2405096368568813971786481160183978295597436239872 2349653505805445712141721462101289712239083960671 0 [1144621, 524287, 131071, 61, 2503, 8191, 388111] 1144622 kernel_H4_30

private lemma valid_H4_31 :
    StateValid 137384871 134217728 158393972183537577514500096 154742504910672534496608256 2101214521972156722294767320725949960421376 2052778610391951320255107552719450116885051 0 [572311, 388111, 8191, 2503, 61, 131071, 524287] 572312 :=
  checkGrahamMersCut_sound compTreeH4 skip_H4_31 137384871 134217728 158393972183537577514500096 154742504910672534496608256
    1152921504606846976 62 hconst_H4.1 hconst_H4.2.1 hconst_H4.2.2.1 hconst_H4.2.2.2.1 hconst_H4.2.2.2.2.1 hconst_H4.2.2.2.2.2
    (by
      intro n d v3 tops H hs
      unfold skip_H4_31 at hs
      cases hm29 : matchState 2203014163132663771176504207880480784103870824448 2152229575729610185867506748326049316697781065797 0 [1048447, 524287, 131071, 61, 2503, 388111, 572311] 1048448 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm29; exact valid_H4_29
      rw [hm29] at hs
      cases hm30 : matchState 2405096368568813971786481160183978295597436239872 2349653505805445712141721462101289712239083960671 0 [1144621, 524287, 131071, 61, 2503, 8191, 388111] 1144622 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm30; exact valid_H4_30
      rw [hm30] at hs
      exact Bool.noConfusion hs) 17 2101214521972156722294767320725949960421376 2052778610391951320255107552719450116885051 0 [572311, 388111, 8191, 2503, 61, 131071, 524287] 572312 kernel_H4_31

private lemma valid_H4_32 :
    StateValid 137384871 134217728 158393972183537577514500096 154742504910672534496608256 3671449352751919796011209481412149248 3586823615817189116153817684300057341 0 [524287, 131071, 5503, 13, 61, 2503, 8191, 388111] 524288 :=
  checkGrahamMersCut_sound compTreeH4 skip_H4_32 137384871 134217728 158393972183537577514500096 154742504910672534496608256
    1152921504606846976 62 hconst_H4.1 hconst_H4.2.1 hconst_H4.2.2.1 hconst_H4.2.2.2.1 hconst_H4.2.2.2.2.1 hconst_H4.2.2.2.2.2
    (by
      intro n d v3 tops H hs
      unfold skip_H4_32 at hs
      cases hm27 : matchState 3133065465530581785635786234611965212881951190534848512 3060839523808220514842382571130453540618916903955751291 0 [1048573, 776221, 2503, 61, 13, 5503, 131071, 1048447] 1048574 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm27; exact valid_H4_27
      rw [hm27] at hs
      cases hm28 : matchState 3849323730994044806288360558367605054767104 3760594459532684477264121689651342218999427 0 [1048447, 388111, 2503, 61, 13, 5503, 131071, 524287] 1048448 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm28; exact valid_H4_28
      rw [hm28] at hs
      cases hm31 : matchState 2101214521972156722294767320725949960421376 2052778610391951320255107552719450116885051 0 [572311, 388111, 8191, 2503, 61, 131071, 524287] 572312 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm31; exact valid_H4_31
      rw [hm31] at hs
      exact Bool.noConfusion hs) 17 3671449352751919796011209481412149248 3586823615817189116153817684300057341 0 [524287, 131071, 5503, 13, 61, 2503, 8191, 388111] 524288 kernel_H4_32

private lemma valid_H4_33 :
    StateValid 137384871 134217728 158393972183537577514500096 154742504910672534496608256 17313550810712352190223569308622919213721786148899087639099052174344192 16914420420769031163143672421953269544803602573528358251529604869676297 0 [67108351, 2096893, 524287, 388111, 2503, 13, 5503, 63963007] 67108352 :=
  checkGrahamMersCut_sound compTreeH4 skip_H4_33 137384871 134217728 158393972183537577514500096 154742504910672534496608256
    1152921504606846976 62 hconst_H4.1 hconst_H4.2.1 hconst_H4.2.2.1 hconst_H4.2.2.2.1 hconst_H4.2.2.2.2.1 hconst_H4.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 11 17313550810712352190223569308622919213721786148899087639099052174344192 16914420420769031163143672421953269544803602573528358251529604869676297 0 [67108351, 2096893, 524287, 388111, 2503, 13, 5503, 63963007] 67108352 kernel_H4_33

private lemma valid_H4_34 :
    StateValid 137384871 134217728 158393972183537577514500096 154742504910672534496608256 270680684853225667408005097393526571072482803637050459526529024 264440669913611646856184738499759236535011597774450445263300471 0 [67108351, 499711, 5503, 13, 2503, 388111, 524287, 2096893] 67108352 :=
  checkGrahamMersCut_sound compTreeH4 skip_H4_34 137384871 134217728 158393972183537577514500096 154742504910672534496608256
    1152921504606846976 62 hconst_H4.1 hconst_H4.2.1 hconst_H4.2.2.1 hconst_H4.2.2.2.1 hconst_H4.2.2.2.2.1 hconst_H4.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 13 270680684853225667408005097393526571072482803637050459526529024 264440669913611646856184738499759236535011597774450445263300471 0 [67108351, 499711, 5503, 13, 2503, 388111, 524287, 2096893] 67108352 kernel_H4_34

private lemma valid_H4_35 :
    StateValid 137384871 134217728 158393972183537577514500096 154742504910672534496608256 4033487290124866535360682041387733244775297173696806912 3940503170963203176549290244067526507021631298531690121 0 [2096893, 524287, 388111, 2503, 13, 5503, 131071, 499711] 2096894 :=
  checkGrahamMersCut_sound compTreeH4 skip_H4_35 137384871 134217728 158393972183537577514500096 154742504910672534496608256
    1152921504606846976 62 hconst_H4.1 hconst_H4.2.1 hconst_H4.2.2.1 hconst_H4.2.2.2.1 hconst_H4.2.2.2.2.1 hconst_H4.2.2.2.2.2
    (by
      intro n d v3 tops H hs
      unfold skip_H4_35 at hs
      cases hm33 : matchState 17313550810712352190223569308622919213721786148899087639099052174344192 16914420420769031163143672421953269544803602573528358251529604869676297 0 [67108351, 2096893, 524287, 388111, 2503, 13, 5503, 63963007] 67108352 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm33; exact valid_H4_33
      rw [hm33] at hs
      cases hm34 : matchState 270680684853225667408005097393526571072482803637050459526529024 264440669913611646856184738499759236535011597774450445263300471 0 [67108351, 499711, 5503, 13, 2503, 388111, 524287, 2096893] 67108352 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm34; exact valid_H4_34
      rw [hm34] at hs
      exact Bool.noConfusion hs) 15 4033487290124866535360682041387733244775297173696806912 3940503170963203176549290244067526507021631298531690121 0 [2096893, 524287, 388111, 2503, 13, 5503, 131071, 499711] 2096894 kernel_H4_35

private lemma valid_H4_36 :
    StateValid 137384871 134217728 158393972183537577514500096 154742504910672534496608256 1562887023963278096069975000466181533916320497664 1526858128528271072235346150657783613311352054213 0 [851863, 499711, 131071, 5503, 2503, 388111, 524287] 851864 :=
  checkGrahamMersCut_sound compTreeH4 skip_H4_36 137384871 134217728 158393972183537577514500096 154742504910672534496608256
    1152921504606846976 62 hconst_H4.1 hconst_H4.2.1 hconst_H4.2.2.1 hconst_H4.2.2.2.1 hconst_H4.2.2.2.2.1 hconst_H4.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 19 1562887023963278096069975000466181533916320497664 1526858128528271072235346150657783613311352054213 0 [851863, 499711, 131071, 5503, 2503, 388111, 524287] 851864 kernel_H4_36

private lemma valid_H4_37 :
    StateValid 137384871 134217728 158393972183537577514500096 154742504910672534496608256 1424109120135166705351591492083079414812216655872 1391279282448402031737019478965203858024296163671 0 [776221, 499711, 131071, 5503, 13, 2503, 8191, 524287] 776222 :=
  checkGrahamMersCut_sound compTreeH4 skip_H4_37 137384871 134217728 158393972183537577514500096 154742504910672534496608256
    1152921504606846976 62 hconst_H4.1 hconst_H4.2.1 hconst_H4.2.2.1 hconst_H4.2.2.2.1 hconst_H4.2.2.2.2.1 hconst_H4.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 14 1424109120135166705351591492083079414812216655872 1391279282448402031737019478965203858024296163671 0 [776221, 499711, 131071, 5503, 13, 2503, 8191, 524287] 776222 kernel_H4_37

private lemma valid_H4_38 :
    StateValid 137384871 134217728 158393972183537577514500096 154742504910672534496608256 1923784428342165376525452379885551961046331162624 1879436257244738629365324728546355619108617650423 0 [1048573, 499711, 131071, 5503, 13, 2503, 8191, 388111] 1048574 :=
  checkGrahamMersCut_sound compTreeH4 skip_H4_38 137384871 134217728 158393972183537577514500096 154742504910672534496608256
    1152921504606846976 62 hconst_H4.1 hconst_H4.2.1 hconst_H4.2.2.1 hconst_H4.2.2.2.1 hconst_H4.2.2.2.2.1 hconst_H4.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 17 1923784428342165376525452379885551961046331162624 1879436257244738629365324728546355619108617650423 0 [1048573, 499711, 131071, 5503, 13, 2503, 8191, 388111] 1048574 kernel_H4_38

private lemma valid_H4_39 :
    StateValid 137384871 134217728 158393972183537577514500096 154742504910672534496608256 2002720091254711875937200102566921056026624 1956554429496768728188950041250286841670203 0 [572311, 388111, 8191, 2503, 131071, 499711] 572312 :=
  checkGrahamMersCut_sound compTreeH4 skip_H4_39 137384871 134217728 158393972183537577514500096 154742504910672534496608256
    1152921504606846976 62 hconst_H4.1 hconst_H4.2.1 hconst_H4.2.2.1 hconst_H4.2.2.2.1 hconst_H4.2.2.2.2.1 hconst_H4.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 13 2002720091254711875937200102566921056026624 1956554429496768728188950041250286841670203 0 [572311, 388111, 8191, 2503, 131071, 499711] 572312 kernel_H4_39

private lemma valid_H4_40 :
    StateValid 137384871 134217728 158393972183537577514500096 154742504910672534496608256 3499350164341673555573184036970954752 3418690938138125474067334091517176573 0 [499711, 131071, 5503, 13, 2503, 8191, 388111] 499712 :=
  checkGrahamMersCut_sound compTreeH4 skip_H4_40 137384871 134217728 158393972183537577514500096 154742504910672534496608256
    1152921504606846976 62 hconst_H4.1 hconst_H4.2.1 hconst_H4.2.2.1 hconst_H4.2.2.2.1 hconst_H4.2.2.2.2.1 hconst_H4.2.2.2.2.2
    (by
      intro n d v3 tops H hs
      unfold skip_H4_40 at hs
      cases hm35 : matchState 4033487290124866535360682041387733244775297173696806912 3940503170963203176549290244067526507021631298531690121 0 [2096893, 524287, 388111, 2503, 13, 5503, 131071, 499711] 2096894 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm35; exact valid_H4_35
      rw [hm35] at hs
      cases hm36 : matchState 1562887023963278096069975000466181533916320497664 1526858128528271072235346150657783613311352054213 0 [851863, 499711, 131071, 5503, 2503, 388111, 524287] 851864 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm36; exact valid_H4_36
      rw [hm36] at hs
      cases hm37 : matchState 1424109120135166705351591492083079414812216655872 1391279282448402031737019478965203858024296163671 0 [776221, 499711, 131071, 5503, 13, 2503, 8191, 524287] 776222 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm37; exact valid_H4_37
      rw [hm37] at hs
      cases hm38 : matchState 1923784428342165376525452379885551961046331162624 1879436257244738629365324728546355619108617650423 0 [1048573, 499711, 131071, 5503, 13, 2503, 8191, 388111] 1048574 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm38; exact valid_H4_38
      rw [hm38] at hs
      cases hm39 : matchState 2002720091254711875937200102566921056026624 1956554429496768728188950041250286841670203 0 [572311, 388111, 8191, 2503, 131071, 499711] 572312 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm39; exact valid_H4_39
      rw [hm39] at hs
      exact Bool.noConfusion hs) 19 3499350164341673555573184036970954752 3418690938138125474067334091517176573 0 [499711, 131071, 5503, 13, 2503, 8191, 388111] 499712 kernel_H4_40

private lemma valid_H4_41 :
    StateValid 137384871 134217728 158393972183537577514500096 154742504910672534496608256 9016341067376616944524219908096 8808539150238270685621727009843 0 [499711, 8191, 2503, 191, 127, 13, 5503, 131071] 499712 :=
  checkGrahamMersCut_sound compTreeH4 skip_H4_41 137384871 134217728 158393972183537577514500096 154742504910672534496608256
    1152921504606846976 62 hconst_H4.1 hconst_H4.2.1 hconst_H4.2.2.1 hconst_H4.2.2.2.1 hconst_H4.2.2.2.2.1 hconst_H4.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 17 9016341067376616944524219908096 8808539150238270685621727009843 0 [499711, 8191, 2503, 191, 127, 13, 5503, 131071] 499712 kernel_H4_41

private lemma valid_H4_42 :
    StateValid 137384871 134217728 158393972183537577514500096 154742504910672534496608256 36081744844249950760992768 35250364643061503217466733 0 [262111, 5503, 13, 61, 127, 191, 2503] 262112 :=
  checkGrahamMersCut_sound compTreeH4 skip_H4_42 137384871 134217728 158393972183537577514500096 154742504910672534496608256
    1152921504606846976 62 hconst_H4.1 hconst_H4.2.1 hconst_H4.2.2.1 hconst_H4.2.2.2.1 hconst_H4.2.2.2.2.1 hconst_H4.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 14 36081744844249950760992768 35250364643061503217466733 0 [262111, 5503, 13, 61, 127, 191, 2503] 262112 kernel_H4_42

private lemma valid_H4_43 :
    StateValid 137384871 134217728 158393972183537577514500096 154742504910672534496608256 137657737319351844864 134486399437877476403 0 [8191, 2503, 191, 127, 61, 13, 5503] 8192 :=
  checkGrahamMersCut_sound compTreeH4 skip_H4_43 137384871 134217728 158393972183537577514500096 154742504910672534496608256
    1152921504606846976 62 hconst_H4.1 hconst_H4.2.1 hconst_H4.2.2.1 hconst_H4.2.2.2.1 hconst_H4.2.2.2.2.1 hconst_H4.2.2.2.2.2
    (by
      intro n d v3 tops H hs
      unfold skip_H4_43 at hs
      cases hm21 : matchState 4729306460225529546144844087296 4620300544130714288216582161043 0 [262111, 2503, 191, 127, 61, 13, 5503, 131071] 262112 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm21; exact valid_H4_21
      rw [hm21] at hs
      cases hm32 : matchState 3671449352751919796011209481412149248 3586823615817189116153817684300057341 0 [524287, 131071, 5503, 13, 61, 2503, 8191, 388111] 524288 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm32; exact valid_H4_32
      rw [hm32] at hs
      cases hm40 : matchState 3499350164341673555573184036970954752 3418690938138125474067334091517176573 0 [499711, 131071, 5503, 13, 2503, 8191, 388111] 499712 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm40; exact valid_H4_40
      rw [hm40] at hs
      cases hm41 : matchState 9016341067376616944524219908096 8808539150238270685621727009843 0 [499711, 8191, 2503, 191, 127, 13, 5503, 131071] 499712 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm41; exact valid_H4_41
      rw [hm41] at hs
      cases hm42 : matchState 36081744844249950760992768 35250364643061503217466733 0 [262111, 5503, 13, 61, 127, 191, 2503] 262112 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm42; exact valid_H4_42
      rw [hm42] at hs
      exact Bool.noConfusion hs) 18 137657737319351844864 134486399437877476403 0 [8191, 2503, 191, 127, 61, 13, 5503] 8192 kernel_H4_43

private lemma valid_H4_44 :
    StateValid 137384871 134217728 158393972183537577514500096 154742504910672534496608256 3053038338048 2983609132211 0 [2503, 191, 127, 61, 43, 13] 2504 :=
  checkGrahamMersCut_sound compTreeH4 skip_H4_44 137384871 134217728 158393972183537577514500096 154742504910672534496608256
    1152921504606846976 62 hconst_H4.1 hconst_H4.2.1 hconst_H4.2.2.1 hconst_H4.2.2.2.1 hconst_H4.2.2.2.2.1 hconst_H4.2.2.2.2.2
    (by
      intro n d v3 tops H hs
      unfold skip_H4_44 at hs
      cases hm10 : matchState 248404187328452493312 242701150793669129231 0 [9931, 2503, 127, 61, 43, 8191] 9932 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm10; exact valid_H4_10
      rw [hm10] at hs
      cases hm43 : matchState 137657737319351844864 134486399437877476403 0 [8191, 2503, 191, 127, 61, 13, 5503] 8192 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm43; exact valid_H4_43
      rw [hm43] at hs
      exact Bool.noConfusion hs) 18 3053038338048 2983609132211 0 [2503, 191, 127, 61, 43, 13] 2504 kernel_H4_44

private lemma valid_H4_45 :
    StateValid 137384871 134217728 158393972183537577514500096 154742504910672534496608256 18455357746765022292781813614186715938816 18029965707753527372323495026421386110801 0 [249727, 8221, 127, 1663, 8191, 20023] 249728 :=
  checkGrahamMersCut_sound compTreeH4 skip_H4_45 137384871 134217728 158393972183537577514500096 154742504910672534496608256
    1152921504606846976 62 hconst_H4.1 hconst_H4.2.1 hconst_H4.2.2.1 hconst_H4.2.2.2.1 hconst_H4.2.2.2.2.1 hconst_H4.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 15 18455357746765022292781813614186715938816 18029965707753527372323495026421386110801 0 [249727, 8221, 127, 1663, 8191, 20023] 249728 kernel_H4_45

private lemma valid_H4_46 :
    StateValid 137384871 134217728 158393972183537577514500096 154742504910672534496608256 19370558086077946899048671875167015665664 18924074455805679053875166100863486666993 0 [262111, 8221, 1951, 127, 1663, 20023] 262112 :=
  checkGrahamMersCut_sound compTreeH4 skip_H4_46 137384871 134217728 158393972183537577514500096 154742504910672534496608256
    1152921504606846976 62 hconst_H4.1 hconst_H4.2.1 hconst_H4.2.2.1 hconst_H4.2.2.2.1 hconst_H4.2.2.2.2.1 hconst_H4.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 13 19370558086077946899048671875167015665664 18924074455805679053875166100863486666993 0 [262111, 8221, 1951, 127, 1663, 20023] 262112 kernel_H4_46

private lemma valid_H4_47 :
    StateValid 137384871 134217728 158393972183537577514500096 154742504910672534496608256 73901836184829183322582223916367872 72198703815580723639508323194614063 0 [20023, 8191, 1663, 127, 1951, 8221] 20024 :=
  checkGrahamMersCut_sound compTreeH4 skip_H4_47 137384871 134217728 158393972183537577514500096 154742504910672534496608256
    1152921504606846976 62 hconst_H4.1 hconst_H4.2.1 hconst_H4.2.2.1 hconst_H4.2.2.2.1 hconst_H4.2.2.2.2.1 hconst_H4.2.2.2.2.2
    (by
      intro n d v3 tops H hs
      unfold skip_H4_47 at hs
      cases hm45 : matchState 18455357746765022292781813614186715938816 18029965707753527372323495026421386110801 0 [249727, 8221, 127, 1663, 8191, 20023] 249728 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm45; exact valid_H4_45
      rw [hm45] at hs
      cases hm46 : matchState 19370558086077946899048671875167015665664 18924074455805679053875166100863486666993 0 [262111, 8221, 1951, 127, 1663, 20023] 262112 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm46; exact valid_H4_46
      rw [hm46] at hs
      exact Bool.noConfusion hs) 16 73901836184829183322582223916367872 72198703815580723639508323194614063 0 [20023, 8191, 1663, 127, 1951, 8221] 20024 kernel_H4_47

private lemma valid_H4_48 :
    StateValid 137384871 134217728 158393972183537577514500096 154742504910672534496608256 5217792 5124323 0 [257, 127, 61, 13, 157] 258 :=
  checkGrahamMersCut_sound compTreeH4 skip_H4_48 137384871 134217728 158393972183537577514500096 154742504910672534496608256
    1152921504606846976 62 hconst_H4.1 hconst_H4.2.1 hconst_H4.2.2.1 hconst_H4.2.2.2.1 hconst_H4.2.2.2.2.1 hconst_H4.2.2.2.2.2
    (by
      intro n d v3 tops H hs
      unfold skip_H4_48 at hs
      cases hm47 : matchState 73901836184829183322582223916367872 72198703815580723639508323194614063 0 [20023, 8191, 1663, 127, 1951, 8221] 20024 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm47; exact valid_H4_47
      rw [hm47] at hs
      exact Bool.noConfusion hs) 21 5217792 5124323 0 [257, 127, 61, 13, 157] 258 kernel_H4_48

private lemma valid_H4_49 :
    StateValid 137384871 134217728 158393972183537577514500096 154742504910672534496608256 1858100031302096388247125931912593408 1815296581020428075756494531621180631 0 [50647, 20023, 127, 43, 8191, 48991] 50648 :=
  checkGrahamMersCut_sound compTreeH4 skip_H4_49 137384871 134217728 158393972183537577514500096 154742504910672534496608256
    1152921504606846976 62 hconst_H4.1 hconst_H4.2.1 hconst_H4.2.2.1 hconst_H4.2.2.2.1 hconst_H4.2.2.2.2.1 hconst_H4.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 19 1858100031302096388247125931912593408 1815296581020428075756494531621180631 0 [50647, 20023, 127, 43, 8191, 48991] 50648 kernel_H4_49

private lemma valid_H4_50 :
    StateValid 137384871 134217728 158393972183537577514500096 154742504910672534496608256 37926600900189753189237547597824 37053674777416833209293432092041 0 [50647, 8191, 1531, 43, 127, 20023] 50648 :=
  checkGrahamMersCut_sound compTreeH4 skip_H4_50 137384871 134217728 158393972183537577514500096 154742504910672534496608256
    1152921504606846976 62 hconst_H4.1 hconst_H4.2.1 hconst_H4.2.2.1 hconst_H4.2.2.2.1 hconst_H4.2.2.2.2.1 hconst_H4.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 19 37926600900189753189237547597824 37053674777416833209293432092041 0 [50647, 8191, 1531, 43, 127, 20023] 50648 kernel_H4_50

private lemma valid_H4_51 :
    StateValid 137384871 134217728 158393972183537577514500096 154742504910672534496608256 612629218601897964846710784 598533995744435377391143541 0 [16381, 2503, 487, 127, 43, 13, 1531] 16382 :=
  checkGrahamMersCut_sound compTreeH4 skip_H4_51 137384871 134217728 158393972183537577514500096 154742504910672534496608256
    1152921504606846976 62 hconst_H4.1 hconst_H4.2.1 hconst_H4.2.2.1 hconst_H4.2.2.2.1 hconst_H4.2.2.2.2.1 hconst_H4.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 17 612629218601897964846710784 598533995744435377391143541 0 [16381, 2503, 487, 127, 43, 13, 1531] 16382 kernel_H4_51

private lemma valid_H4_52 :
    StateValid 137384871 134217728 158393972183537577514500096 154742504910672534496608256 25125763414000133996544 24547710859591544961113 0 [5503, 1531, 13, 127, 487, 2503] 5504 :=
  checkGrahamMersCut_sound compTreeH4 skip_H4_52 137384871 134217728 158393972183537577514500096 154742504910672534496608256
    1152921504606846976 62 hconst_H4.1 hconst_H4.2.1 hconst_H4.2.2.1 hconst_H4.2.2.2.1 hconst_H4.2.2.2.2.1 hconst_H4.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 20 25125763414000133996544 24547710859591544961113 0 [5503, 1531, 13, 127, 487, 2503] 5504 kernel_H4_52

private lemma valid_H4_53 :
    StateValid 137384871 134217728 158393972183537577514500096 154742504910672534496608256 3033610635838488576 2963759001428032991 0 [1663, 487, 313, 127, 43, 1531] 1664 :=
  checkGrahamMersCut_sound compTreeH4 skip_H4_53 137384871 134217728 158393972183537577514500096 154742504910672534496608256
    1152921504606846976 62 hconst_H4.1 hconst_H4.2.1 hconst_H4.2.2.1 hconst_H4.2.2.2.1 hconst_H4.2.2.2.2.1 hconst_H4.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 12 3033610635838488576 2963759001428032991 0 [1663, 487, 313, 127, 43, 1531] 1664 kernel_H4_53

private lemma valid_H4_54 :
    StateValid 137384871 134217728 158393972183537577514500096 154742504910672534496608256 6019821105492000768 5882963598144279557 0 [3301, 487, 313, 43, 1531] 3302 :=
  checkGrahamMersCut_sound compTreeH4 skip_H4_54 137384871 134217728 158393972183537577514500096 154742504910672534496608256
    1152921504606846976 62 hconst_H4.1 hconst_H4.2.1 hconst_H4.2.2.1 hconst_H4.2.2.2.1 hconst_H4.2.2.2.2.1 hconst_H4.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 21 6019821105492000768 5882963598144279557 0 [3301, 487, 313, 43, 1531] 3302 kernel_H4_54

private lemma valid_H4_55 :
    StateValid 137384871 134217728 158393972183537577514500096 154742504910672534496608256 3058650450278748972029792083251710083989504 2988145990967770073361708908744477706670949 0 [318007, 131071, 6121, 13, 43, 487, 262111] 318008 :=
  checkGrahamMersCut_sound compTreeH4 skip_H4_55 137384871 134217728 158393972183537577514500096 154742504910672534496608256
    1152921504606846976 62 hconst_H4.1 hconst_H4.2.1 hconst_H4.2.2.1 hconst_H4.2.2.2.1 hconst_H4.2.2.2.2.1 hconst_H4.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 14 3058650450278748972029792083251710083989504 2988145990967770073361708908744477706670949 0 [318007, 131071, 6121, 13, 43, 487, 262111] 318008 kernel_H4_55

private lemma valid_H4_56 :
    StateValid 137384871 134217728 158393972183537577514500096 154742504910672534496608256 8686921622089107754925678734081594230195571719711818092904448 8486662245288223844373426759962308310440121264382595418848553 0 [4194271, 524287, 487, 313, 127, 43, 13, 524221, 783487] 4194272 :=
  checkGrahamMersCut_sound compTreeH4 skip_H4_56 137384871 134217728 158393972183537577514500096 154742504910672534496608256
    1152921504606846976 62 hconst_H4.1 hconst_H4.2.1 hconst_H4.2.2.1 hconst_H4.2.2.2.1 hconst_H4.2.2.2.2.1 hconst_H4.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 13 8686921622089107754925678734081594230195571719711818092904448 8486662245288223844373426759962308310440121264382595418848553 0 [4194271, 524287, 487, 313, 127, 43, 13, 524221, 783487] 4194272 kernel_H4_56

private lemma valid_H4_57 :
    StateValid 137384871 134217728 158393972183537577514500096 154742504910672534496608256 2142196206625119249322997316607616113200586126969012224 2092812801110762086333379463869741466586807240185558263 0 [810367, 524221, 131071, 6121, 43, 127, 313, 524287] 810368 :=
  checkGrahamMersCut_sound compTreeH4 skip_H4_57 137384871 134217728 158393972183537577514500096 154742504910672534496608256
    1152921504606846976 62 hconst_H4.1 hconst_H4.2.1 hconst_H4.2.2.1 hconst_H4.2.2.2.1 hconst_H4.2.2.2.2.1 hconst_H4.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 16 2142196206625119249322997316607616113200586126969012224 2092812801110762086333379463869741466586807240185558263 0 [810367, 524221, 131071, 6121, 43, 127, 313, 524287] 810368 kernel_H4_57

private lemma valid_H4_58 :
    StateValid 137384871 134217728 158393972183537577514500096 154742504910672534496608256 65812942435486976584186372224600765615664204298698884111100765274112 64295752484827499804209376832945124875172137914930493208213986582029 0 [13782007, 1048573, 524221, 131071, 6121, 13, 127, 487] 13782008 :=
  checkGrahamMersCut_sound compTreeH4 skip_H4_58 137384871 134217728 158393972183537577514500096 154742504910672534496608256
    1152921504606846976 62 hconst_H4.1 hconst_H4.2.1 hconst_H4.2.2.1 hconst_H4.2.2.2.1 hconst_H4.2.2.2.2.1 hconst_H4.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 13 65812942435486976584186372224600765615664204298698884111100765274112 64295752484827499804209376832945124875172137914930493208213986582029 0 [13782007, 1048573, 524221, 131071, 6121, 13, 127, 487] 13782008 kernel_H4_58

private lemma valid_H4_59 :
    StateValid 137384871 134217728 158393972183537577514500096 154742504910672534496608256 4309552182960695181155345272521671168881865145466497571749888 4210203843581790927212153301486321196232749144908616537336001 0 [1554733, 487, 313, 43, 13, 131071, 524221, 1048573] 1554734 :=
  checkGrahamMersCut_sound compTreeH4 skip_H4_59 137384871 134217728 158393972183537577514500096 154742504910672534496608256
    1152921504606846976 62 hconst_H4.1 hconst_H4.2.1 hconst_H4.2.2.1 hconst_H4.2.2.2.1 hconst_H4.2.2.2.2.1 hconst_H4.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 14 4309552182960695181155345272521671168881865145466497571749888 4210203843581790927212153301486321196232749144908616537336001 0 [1554733, 487, 313, 43, 13, 131071, 524221, 1048573] 1554734 kernel_H4_59

private lemma valid_H4_60 :
    StateValid 137384871 134217728 158393972183537577514500096 154742504910672534496608256 2771890357424932613009907336252806698047296286996037632 2707991560983005395275042918292929523096730528591479397 0 [1048573, 524221, 131071, 6121, 13, 43, 127, 313, 487] 1048574 :=
  checkGrahamMersCut_sound compTreeH4 skip_H4_60 137384871 134217728 158393972183537577514500096 154742504910672534496608256
    1152921504606846976 62 hconst_H4.1 hconst_H4.2.1 hconst_H4.2.2.1 hconst_H4.2.2.2.1 hconst_H4.2.2.2.2.1 hconst_H4.2.2.2.2.2
    (by
      intro n d v3 tops H hs
      unfold skip_H4_60 at hs
      cases hm58 : matchState 65812942435486976584186372224600765615664204298698884111100765274112 64295752484827499804209376832945124875172137914930493208213986582029 0 [13782007, 1048573, 524221, 131071, 6121, 13, 127, 487] 13782008 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm58; exact valid_H4_58
      rw [hm58] at hs
      cases hm59 : matchState 4309552182960695181155345272521671168881865145466497571749888 4210203843581790927212153301486321196232749144908616537336001 0 [1554733, 487, 313, 43, 13, 131071, 524221, 1048573] 1554734 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm59; exact valid_H4_59
      rw [hm59] at hs
      exact Bool.noConfusion hs) 14 2771890357424932613009907336252806698047296286996037632 2707991560983005395275042918292929523096730528591479397 0 [1048573, 524221, 131071, 6121, 13, 43, 127, 313, 487] 1048574 kernel_H4_60

private lemma valid_H4_61 :
    StateValid 137384871 134217728 158393972183537577514500096 154742504910672534496608256 5042048804891783677188629422738981294964736 4925831442487477934849699553314671840144247 0 [524221, 131071, 6121, 13, 43, 127, 313, 487] 524222 :=
  checkGrahamMersCut_sound compTreeH4 skip_H4_61 137384871 134217728 158393972183537577514500096 154742504910672534496608256
    1152921504606846976 62 hconst_H4.1 hconst_H4.2.1 hconst_H4.2.2.1 hconst_H4.2.2.2.1 hconst_H4.2.2.2.2.1 hconst_H4.2.2.2.2.2
    (by
      intro n d v3 tops H hs
      unfold skip_H4_61 at hs
      cases hm56 : matchState 8686921622089107754925678734081594230195571719711818092904448 8486662245288223844373426759962308310440121264382595418848553 0 [4194271, 524287, 487, 313, 127, 43, 13, 524221, 783487] 4194272 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm56; exact valid_H4_56
      rw [hm56] at hs
      cases hm57 : matchState 2142196206625119249322997316607616113200586126969012224 2092812801110762086333379463869741466586807240185558263 0 [810367, 524221, 131071, 6121, 43, 127, 313, 524287] 810368 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm57; exact valid_H4_57
      rw [hm57] at hs
      cases hm60 : matchState 2771890357424932613009907336252806698047296286996037632 2707991560983005395275042918292929523096730528591479397 0 [1048573, 524221, 131071, 6121, 13, 43, 127, 313, 487] 1048574 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm60; exact valid_H4_60
      rw [hm60] at hs
      exact Bool.noConfusion hs) 15 5042048804891783677188629422738981294964736 4925831442487477934849699553314671840144247 0 [524221, 131071, 6121, 13, 43, 127, 313, 487] 524222 kernel_H4_61

private lemma valid_H4_62 :
    StateValid 137384871 134217728 158393972183537577514500096 154742504910672534496608256 9618155676205469585764484174145650688 9396478665462615833493315897903120707 0 [262111, 487, 313, 127, 43, 13, 6121, 131071] 262112 :=
  checkGrahamMersCut_sound compTreeH4 skip_H4_62 137384871 134217728 158393972183537577514500096 154742504910672534496608256
    1152921504606846976 62 hconst_H4.1 hconst_H4.2.1 hconst_H4.2.2.1 hconst_H4.2.2.2.1 hconst_H4.2.2.2.2.1 hconst_H4.2.2.2.2.2
    (by
      intro n d v3 tops H hs
      unfold skip_H4_62 at hs
      cases hm55 : matchState 3058650450278748972029792083251710083989504 2988145990967770073361708908744477706670949 0 [318007, 131071, 6121, 13, 43, 487, 262111] 318008 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm55; exact valid_H4_55
      rw [hm55] at hs
      cases hm61 : matchState 5042048804891783677188629422738981294964736 4925831442487477934849699553314671840144247 0 [524221, 131071, 6121, 13, 43, 127, 313, 487] 524222 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm61; exact valid_H4_61
      rw [hm61] at hs
      exact Bool.noConfusion hs) 17 9618155676205469585764484174145650688 9396478665462615833493315897903120707 0 [262111, 487, 313, 127, 43, 13, 6121, 131071] 262112 kernel_H4_62

private lemma valid_H4_63 :
    StateValid 137384871 134217728 158393972183537577514500096 154742504910672534496608256 7434079304853720906784879661398622208 7262732236780359482521696384631286467 0 [202591, 8191, 313, 127, 43, 6121, 131071] 202592 :=
  checkGrahamMersCut_sound compTreeH4 skip_H4_63 137384871 134217728 158393972183537577514500096 154742504910672534496608256
    1152921504606846976 62 hconst_H4.1 hconst_H4.2.1 hconst_H4.2.2.1 hconst_H4.2.2.2.1 hconst_H4.2.2.2.2.1 hconst_H4.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 17 7434079304853720906784879661398622208 7262732236780359482521696384631286467 0 [202591, 8191, 313, 127, 43, 6121, 131071] 202592 kernel_H4_63

private lemma valid_H4_64 :
    StateValid 137384871 134217728 158393972183537577514500096 154742504910672534496608256 30143782792063872501810645172224 29449099434709751156049909476837 0 [107671, 6121, 13, 127, 487, 8191] 107672 :=
  checkGrahamMersCut_sound compTreeH4 skip_H4_64 137384871 134217728 158393972183537577514500096 154742504910672534496608256
    1152921504606846976 62 hconst_H4.1 hconst_H4.2.1 hconst_H4.2.2.1 hconst_H4.2.2.2.1 hconst_H4.2.2.2.2.1 hconst_H4.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 12 30143782792063872501810645172224 29449099434709751156049909476837 0 [107671, 6121, 13, 127, 487, 8191] 107672 kernel_H4_64

private lemma valid_H4_65 :
    StateValid 137384871 134217728 158393972183537577514500096 154742504910672534496608256 73380704316753155408969758408704 71689989894504625992731541667517 0 [262111, 6121, 13, 43, 127, 313, 487] 262112 :=
  checkGrahamMersCut_sound compTreeH4 skip_H4_65 137384871 134217728 158393972183537577514500096 154742504910672534496608256
    1152921504606846976 62 hconst_H4.1 hconst_H4.2.1 hconst_H4.2.2.1 hconst_H4.2.2.2.1 hconst_H4.2.2.2.2.1 hconst_H4.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 10 73380704316753155408969758408704 71689989894504625992731541667517 0 [262111, 6121, 13, 43, 127, 313, 487] 262112 kernel_H4_65

private lemma valid_H4_66 :
    StateValid 137384871 134217728 158393972183537577514500096 154742504910672534496608256 279959346831709938533793792 273510039237211051778565347 0 [8191, 487, 313, 127, 43, 13, 6121] 8192 :=
  checkGrahamMersCut_sound compTreeH4 skip_H4_66 137384871 134217728 158393972183537577514500096 154742504910672534496608256
    1152921504606846976 62 hconst_H4.1 hconst_H4.2.1 hconst_H4.2.2.1 hconst_H4.2.2.2.1 hconst_H4.2.2.2.2.1 hconst_H4.2.2.2.2.2
    (by
      intro n d v3 tops H hs
      unfold skip_H4_66 at hs
      cases hm62 : matchState 9618155676205469585764484174145650688 9396478665462615833493315897903120707 0 [262111, 487, 313, 127, 43, 13, 6121, 131071] 262112 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm62; exact valid_H4_62
      rw [hm62] at hs
      cases hm63 : matchState 7434079304853720906784879661398622208 7262732236780359482521696384631286467 0 [202591, 8191, 313, 127, 43, 6121, 131071] 202592 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm63; exact valid_H4_63
      rw [hm63] at hs
      cases hm64 : matchState 30143782792063872501810645172224 29449099434709751156049909476837 0 [107671, 6121, 13, 127, 487, 8191] 107672 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm64; exact valid_H4_64
      rw [hm64] at hs
      cases hm65 : matchState 73380704316753155408969758408704 71689989894504625992731541667517 0 [262111, 6121, 13, 43, 127, 313, 487] 262112 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm65; exact valid_H4_65
      rw [hm65] at hs
      exact Bool.noConfusion hs) 21 279959346831709938533793792 273510039237211051778565347 0 [8191, 487, 313, 127, 43, 13, 6121] 8192 kernel_H4_66

private lemma valid_H4_67 :
    StateValid 137384871 134217728 158393972183537577514500096 154742504910672534496608256 5582281109938372608 5455241312911129877 0 [3061, 487, 313, 127, 43, 13] 3062 :=
  checkGrahamMersCut_sound compTreeH4 skip_H4_67 137384871 134217728 158393972183537577514500096 154742504910672534496608256
    1152921504606846976 62 hconst_H4.1 hconst_H4.2.1 hconst_H4.2.2.1 hconst_H4.2.2.2.1 hconst_H4.2.2.2.2.1 hconst_H4.2.2.2.2.2
    (by
      intro n d v3 tops H hs
      unfold skip_H4_67 at hs
      cases hm66 : matchState 279959346831709938533793792 273510039237211051778565347 0 [8191, 487, 313, 127, 43, 13, 6121] 8192 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm66; exact valid_H4_66
      rw [hm66] at hs
      exact Bool.noConfusion hs) 18 5582281109938372608 5455241312911129877 0 [3061, 487, 313, 127, 43, 13] 3062 kernel_H4_67

private lemma valid_H4_68 :
    StateValid 137384871 134217728 158393972183537577514500096 154742504910672534496608256 1980163600416768 1935832136791661 0 [1663, 383, 43, 127, 313, 487] 1664 :=
  checkGrahamMersCut_sound compTreeH4 skip_H4_68 137384871 134217728 158393972183537577514500096 154742504910672534496608256
    1152921504606846976 62 hconst_H4.1 hconst_H4.2.1 hconst_H4.2.2.1 hconst_H4.2.2.2.1 hconst_H4.2.2.2.2.1 hconst_H4.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 16 1980163600416768 1935832136791661 0 [1663, 383, 43, 127, 313, 487] 1664 kernel_H4_68

private lemma valid_H4_69 :
    StateValid 137384871 134217728 158393972183537577514500096 154742504910672534496608256 9812906124252502738639120875535992708548001792 9587212229934250008526110374193400507763019107 0 [16381, 12241, 2503, 127, 1117, 15607] 16382 :=
  checkGrahamMersCut_sound compTreeH4 skip_H4_69 137384871 134217728 158393972183537577514500096 154742504910672534496608256
    1152921504606846976 62 hconst_H4.1 hconst_H4.2.1 hconst_H4.2.2.1 hconst_H4.2.2.2.1 hconst_H4.2.2.2.2.1 hconst_H4.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 21 9812906124252502738639120875535992708548001792 9587212229934250008526110374193400507763019107 0 [16381, 12241, 2503, 127, 1117, 15607] 16382 kernel_H4_69

private lemma valid_H4_70 :
    StateValid 137384871 134217728 158393972183537577514500096 154742504910672534496608256 2726275448832 2669928664577 0 [1117, 313, 127, 61, 383] 1118 :=
  checkGrahamMersCut_sound compTreeH4 skip_H4_70 137384871 134217728 158393972183537577514500096 154742504910672534496608256
    1152921504606846976 62 hconst_H4.1 hconst_H4.2.1 hconst_H4.2.2.1 hconst_H4.2.2.2.1 hconst_H4.2.2.2.2.1 hconst_H4.2.2.2.2.2
    (by
      intro n d v3 tops H hs
      unfold skip_H4_70 at hs
      cases hm69 : matchState 9812906124252502738639120875535992708548001792 9587212229934250008526110374193400507763019107 0 [16381, 12241, 2503, 127, 1117, 15607] 16382 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm69; exact valid_H4_69
      rw [hm69] at hs
      exact Bool.noConfusion hs) 26 2726275448832 2669928664577 0 [1117, 313, 127, 61, 383] 1118 kernel_H4_70

private lemma valid_H4_71 :
    StateValid 137384871 134217728 158393972183537577514500096 154742504910672534496608256 3735826464768 3659499360311 0 [1531, 313, 127, 61, 43, 13] 1532 :=
  checkGrahamMersCut_sound compTreeH4 skip_H4_71 137384871 134217728 158393972183537577514500096 154742504910672534496608256
    1152921504606846976 62 hconst_H4.1 hconst_H4.2.1 hconst_H4.2.2.1 hconst_H4.2.2.2.1 hconst_H4.2.2.2.2.1 hconst_H4.2.2.2.2.2
    (fun _ _ _ _ _ h => Bool.noConfusion h) 17 3735826464768 3659499360311 0 [1531, 313, 127, 61, 43, 13] 1532 kernel_H4_71

private lemma valid_H4_72 :
    StateValid 137384871 134217728 158393972183537577514500096 154742504910672534496608256 2438529024 2390267381 0 [383, 13, 43, 61, 127, 313] 384 :=
  checkGrahamMersCut_sound compTreeH4 skip_H4_72 137384871 134217728 158393972183537577514500096 154742504910672534496608256
    1152921504606846976 62 hconst_H4.1 hconst_H4.2.1 hconst_H4.2.2.1 hconst_H4.2.2.2.1 hconst_H4.2.2.2.2.1 hconst_H4.2.2.2.2.2
    (by
      intro n d v3 tops H hs
      unfold skip_H4_72 at hs
      cases hm49 : matchState 1858100031302096388247125931912593408 1815296581020428075756494531621180631 0 [50647, 20023, 127, 43, 8191, 48991] 50648 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm49; exact valid_H4_49
      rw [hm49] at hs
      cases hm50 : matchState 37926600900189753189237547597824 37053674777416833209293432092041 0 [50647, 8191, 1531, 43, 127, 20023] 50648 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm50; exact valid_H4_50
      rw [hm50] at hs
      cases hm51 : matchState 612629218601897964846710784 598533995744435377391143541 0 [16381, 2503, 487, 127, 43, 13, 1531] 16382 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm51; exact valid_H4_51
      rw [hm51] at hs
      cases hm52 : matchState 25125763414000133996544 24547710859591544961113 0 [5503, 1531, 13, 127, 487, 2503] 5504 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm52; exact valid_H4_52
      rw [hm52] at hs
      cases hm53 : matchState 3033610635838488576 2963759001428032991 0 [1663, 487, 313, 127, 43, 1531] 1664 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm53; exact valid_H4_53
      rw [hm53] at hs
      cases hm54 : matchState 6019821105492000768 5882963598144279557 0 [3301, 487, 313, 43, 1531] 3302 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm54; exact valid_H4_54
      rw [hm54] at hs
      cases hm67 : matchState 5582281109938372608 5455241312911129877 0 [3061, 487, 313, 127, 43, 13] 3062 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm67; exact valid_H4_67
      rw [hm67] at hs
      cases hm68 : matchState 1980163600416768 1935832136791661 0 [1663, 383, 43, 127, 313, 487] 1664 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm68; exact valid_H4_68
      rw [hm68] at hs
      cases hm70 : matchState 2726275448832 2669928664577 0 [1117, 313, 127, 61, 383] 1118 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm70; exact valid_H4_70
      rw [hm70] at hs
      cases hm71 : matchState 3735826464768 3659499360311 0 [1531, 313, 127, 61, 43, 13] 1532 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm71; exact valid_H4_71
      rw [hm71] at hs
      exact Bool.noConfusion hs) 22 2438529024 2390267381 0 [383, 13, 43, 61, 127, 313] 384 kernel_H4_72

private lemma valid_H4_73 :
    StateValid 137384871 134217728 158393972183537577514500096 154742504910672534496608256 20224 19939 1 [157, 13, 43, 61, 127] 158 :=
  checkGrahamMersCut_sound compTreeH4 skip_H4_73 137384871 134217728 158393972183537577514500096 154742504910672534496608256
    1152921504606846976 62 hconst_H4.1 hconst_H4.2.1 hconst_H4.2.2.1 hconst_H4.2.2.2.1 hconst_H4.2.2.2.2.1 hconst_H4.2.2.2.2.2
    (by
      intro n d v3 tops H hs
      unfold skip_H4_73 at hs
      cases hm6 : matchState 304309104987617624064 297299859430074919619 0 [15607, 191, 127, 43, 13, 313, 8191] 15608 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm6; exact valid_H4_6
      rw [hm6] at hs
      cases hm8 : matchState 34390413054675734319071232 33598077722232239960026967 0 [107671, 13, 127, 191, 1951, 16381] 107672 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm8; exact valid_H4_8
      rw [hm8] at hs
      cases hm44 : matchState 3053038338048 2983609132211 0 [2503, 191, 127, 61, 43, 13] 2504 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm44; exact valid_H4_44
      rw [hm44] at hs
      cases hm48 : matchState 5217792 5124323 0 [257, 127, 61, 13, 157] 258 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm48; exact valid_H4_48
      rw [hm48] at hs
      cases hm72 : matchState 2438529024 2390267381 0 [383, 13, 43, 61, 127, 313] 384 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm72; exact valid_H4_72
      rw [hm72] at hs
      exact Bool.noConfusion hs) 22 20224 19939 1 [157, 13, 43, 61, 127] 158 kernel_H4_73

private lemma valid_H4_74 :
    StateValid 137384871 134217728 158393972183537577514500096 154742504910672534496608256 1 1 1 [13, 43, 61, 79] 37 :=
  checkGrahamMersCut_sound compTreeH4 skip_H4_74 137384871 134217728 158393972183537577514500096 154742504910672534496608256
    1152921504606846976 62 hconst_H4.1 hconst_H4.2.1 hconst_H4.2.2.1 hconst_H4.2.2.2.1 hconst_H4.2.2.2.2.1 hconst_H4.2.2.2.2.2
    (by
      intro n d v3 tops H hs
      unfold skip_H4_74 at hs
      cases hm73 : matchState 20224 19939 1 [157, 13, 43, 61, 127] 158 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm73; exact valid_H4_73
      rw [hm73] at hs
      exact Bool.noConfusion hs) 8 1 1 1 [13, 43, 61, 79] 37 kernel_H4_74


/- ### Reduction from `H4` to `checkGrahamMers_sound` -/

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
theorem solve_H4 :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H4_R1_H3_R1_H1_R1.H4 := by
  classical
  intro U _ hU hsub hdvd hhi hlo h19 h29 h47 _ h103
  have hUpos : ∀ p ∈ U, 0 < p := fun p hp => (hU p hp).1.pos
  obtain ⟨hclU, huniqU, hv3U⟩ := ledger_facts (fun p hp => ⟨(hU p hp).1, (hU p hp).2.1⟩) hdvd
  let K : Finset ℕ := {5, 7, 11, 13, 31, 43, 61, 79}
  let rem := U \ K
  have hrem_spec : ∀ p ∈ rem, p.Prime ∧ 5 ≤ p ∧ 37 ≤ p ∧ p ≠ 47 ∧ p ≠ 103 := by
    intro p hp
    obtain ⟨hpU, hpK⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hpr, hgt3, hnex⟩ := hU p hpU
    have hne4 : p ≠ 4 := fun h => absurd (h ▸ hpr) (by decide)
    have hne4 : p ≠ 4 := fun h => absurd (h ▸ hpr) (by decide)
    have hne4 : p ≠ 4 := fun h => absurd (h ▸ hpr) (by decide)
    refine ⟨hpr, by omega, ?_, fun h => h47 (h ▸ hpU), fun h => h103 (h ▸ hpU)⟩
    by_contra hlt; push Not at hlt
    have hnot5 : p ≠ 5 := fun h => hpK (by subst h; decide)
    have hnot7 : p ≠ 7 := fun h => hpK (by subst h; decide)
    have hnot11 : p ≠ 11 := fun h => hpK (by subst h; decide)
    have hnot13 : p ≠ 13 := fun h => hpK (by subst h; decide)
    have hnot31 : p ≠ 31 := fun h => hpK (by subst h; decide)
    have hnot17 : p ≠ 17 := fun h => hnex (by subst h; decide)
    have hnot23 : p ≠ 23 := fun h => hnex (by subst h; decide)
    have hnot19 : p ≠ 19 := fun h => h19 (h ▸ hpU)
    have hnot29 : p ≠ 29 := fun h => h29 (h ▸ hpU)
    interval_cases p <;> first | omega | exact absurd hpr (by decide)
  have hno5 := not_dvd_rem_of_used hsub huniqU (k := 79) (q := 5) (by decide) (by norm_num) (by decide) (by decide)
  have hno7 := not_dvd_rem_of_used hsub huniqU (k := 13) (q := 7) (by decide) (by norm_num) (by decide) (by decide)
  have hno11 := not_dvd_rem_of_used hsub huniqU (k := 43) (q := 11) (by decide) (by norm_num) (by decide) (by decide)
  have hno31 := not_dvd_rem_of_used hsub huniqU (k := 61) (q := 31) (by decide) (by norm_num) (by decide) (by decide)
  have hdisj : Disjoint ([13, 43, 61, 79] : List ℕ).toFinset rem := by
    rw [Finset.disjoint_left]; intro x hx hxr
    have hxK : x ∈ K := by
      simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> decide
    exact (Finset.mem_sdiff.mp hxr).2 hxK
  have huniq : ∀ x ∈ ([13, 43, 61, 79] : List ℕ).toFinset ∪ rem,
      (∑ p ∈ rem, (p + 1).factorization x) ≤ 1 := by
    intro x hx
    have hleU : (∑ p ∈ rem, (p + 1).factorization x) ≤ ∑ p ∈ U, (p + 1).factorization x :=
      Finset.sum_le_sum_of_subset Finset.sdiff_subset
    rcases Finset.mem_union.mp hx with hxt | hxr
    · have hx_pr : x.Prime ∧ 3 < x := by
        simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hxt
        rcases hxt with rfl | rfl | rfl | rfl <;> norm_num
      have h1 := huniqU x hx_pr.1 hx_pr.2; split_ifs at h1 <;> omega
    · have h1 := huniqU x (hrem_spec x hxr).1 (by have := (hrem_spec x hxr).2.1; omega)
      split_ifs at h1 <;> omega
  have hclosed : ∀ p ∈ rem, ∀ l : ℕ, l.Prime → 3 < l → l ∣ p + 1 →
      l ∈ ([13, 43, 61, 79] : List ℕ).toFinset ∪ rem := by
    intro p hp l hlpr hl3 hld
    have hlU := hclU p (Finset.mem_sdiff.mp hp).1 l hlpr hl3 hld
    by_cases hlK : l ∈ K
    · simp only [K, Finset.mem_insert, Finset.mem_singleton] at hlK
      rcases hlK with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd hld (hno5 p hp)
      · exact absurd hld (hno7 p hp)
      · exact absurd hld (hno11 p hp)
      · exact Finset.mem_union_left _ (by decide)
      · exact absurd hld (hno31 p hp)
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
    dsimp [K]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
    omega
  have hv3' : (∑ p ∈ rem, (p + 1).factorization 3) ≤ 1 := by
    have hsplit := Finset.sum_sdiff (f := fun p => (p + 1).factorization 3) hsub
    dsimp only [rem, K] at *; omega
  obtain ⟨hlb, hub⟩ := ratio_bounds_sub hsub hUpos hhi hlo
  have hK_id : (∏ p ∈ K, p) = 32150753635 := by decide
  have hK_succ : (∏ p ∈ K, (p + 1)) = 56316395520 := by decide
  rw [hK_id, hK_succ] at hlb hub
  have hlo_cmp : ((158393972183537577514500096 : ℚ) / (154742504910672534496608256 : ℚ)) ≤
      (((459 * 32150753635 : ℕ) : ℚ) / ((256 * 56316395520 : ℕ) : ℚ)) *
        (((2 : ℚ) ^ 90 - 1) / (2 : ℚ) ^ 90) := by norm_num
  have hhi_eq : (((459 * 32150753635 : ℕ) : ℚ) / ((256 * 56316395520 : ℕ) : ℚ)) =
      (137384871 : ℚ) / (134217728 : ℚ) := by norm_num
  exact valid_H4_74 rem Nat.zero_lt_one Nat.zero_lt_one (by norm_num)
    (by decide) hdisj
    (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl | rfl | rfl <;> norm_num)
    hrem_spec huniq hclosed hv3'
    (by simpa using hlo_cmp.trans hlb) (by rw [hhi_eq] at hub; simpa using hub)

end OMA.P_L133_H4

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H4_R1_H3_R1_H1_R1.H4 :=
  OMA.P_L133_H4.solve_H4
