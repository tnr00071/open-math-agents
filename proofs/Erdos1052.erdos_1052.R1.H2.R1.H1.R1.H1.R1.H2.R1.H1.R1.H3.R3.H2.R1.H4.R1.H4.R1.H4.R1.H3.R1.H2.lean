import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1
import Mathlib

/-!
Proof of `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R3.H2.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2`:
No prime support `S` containing `281` and `q ∈ {7873, 18541}` with `∑ v₃(r+1) = 2` and closed
under `{31, 47, 71, 73, 127}` lies in the interval `[U * 2^424/(2^424+1), U)`.
Proved via universal forest-peeling, exact Mersenne-gap lower bounds `nextMers`, Bernoulli
linearization, and a bottom-up chunked kernel-verified Graham search.
-/

namespace OMA.P_L226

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

private def compTree7873 : DivTree :=
  (.node 1177541863 53 (.node 9306103 43 (.node 1195903 331 (.node 41317 79 (.node 12247 37 (.node 3071 37 (.node 2263 31 .tip .tip) (.node 3503 31 .tip .tip)) (.node 32761 181 (.node 24487 47 .tip .tip) .tip)) (.node 163957 127 (.node 74743 41 (.node 49141 157 .tip .tip) (.node 108607 67 .tip .tip)) (.node 318931 43 (.node 195847 151 .tip .tip) .tip))) (.node 2392063 41 (.node 2096767 233 (.node 1566841 29 (.node 1275727 787 .tip .tip) (.node 1737727 59 .tip .tip)) (.node 2299903 29 (.node 2235931 47 .tip .tip) .tip)) (.node 3475447 29 (.node 3133693 79 (.node 3133687 577 .tip .tip) .tip) (.node 8388607 47 (.node 3476443 419 .tip .tip) .tip)))) (.node 169818367 73 (.node 33554431 31 (.node 16777087 71 (.node 12534751 113 (.node 12534733 449 .tip .tip) (.node 13901791 1217 .tip .tip)) (.node 25069567 1307 (.node 17887171 29 .tip .tip) .tip)) (.node 134193151 1381 (.node 100277887 1777 (.node 67096573 397 .tip .tip) .tip) (.node 141459817 227 (.node 134216671 229 .tip .tip) .tip))) (.node 595586623 41 (.node 326586367 457 (.node 297795583 821 (.node 219944041 431 .tip .tip) (.node 326583811 1277 .tip .tip)) (.node 572389501 29 (.node 536870911 233 .tip .tip) .tip)) (.node 1073545183 1483 (.node 879776167 631 (.node 595590031 61 .tip .tip) .tip) (.node 1144779007 19009 (.node 1073733631 8941 .tip .tip) .tip))))) (.node 17179738111 61 (.node 4710194407 149 (.node 2354670463 19507 (.node 2063826943 53 (.node 1306345471 89 (.node 1177548601 223 .tip .tip) (.node 1779921151 41 .tip .tip)) (.node 2263357087 179 (.node 2147090431 7247 .tip .tip) .tip)) (.node 4294959103 59 (.node 2717093887 6203 (.node 2449211383 41 .tip .tip) (.node 3519104671 21773 .tip .tip)) (.node 4707601351 53 (.node 4294967293 9241 .tip .tip) .tip))) (.node 9529440511 50053 (.node 8588296201 61 (.node 4898422783 1129 (.node 4710203383 2447 .tip .tip) (.node 7319455687 5261 .tip .tip)) (.node 9529383427 73 (.node 9420406783 733 .tip .tip) .tip)) (.node 12835567543 41 (.node 10744001503 37 (.node 9796826881 1511 .tip .tip) .tip) (.node 17176690693 263 (.node 14076418687 991 .tip .tip) .tip)))) (.node 75363110527 41 (.node 36632928127 2539 (.node 29277822733 101 (.node 25670779633 61 (.node 19055427583 233 .tip .tip) (.node 25671135103 348731 .tip .tip)) (.node 34359738367 31 (.node 34353184807 89519 .tip .tip) .tip)) (.node 58555645471 43 (.node 39187307527 59 (.node 38117762047 45893 .tip .tip) .tip) (.node 68719345663 20897 (.node 68706369631 139 .tip .tip) .tip))) (.node 150725358583 101 (.node 137437904893 31 (.node 78374764543 41 (.node 75363254143 14923 .tip .tip) (.node 137437642753 89 .tip .tip)) (.node 146531712511 823309 (.node 137438953471 223 .tip .tip) .tip)) (.node 225222699007 67 (.node 171904024063 233 (.node 156749230111 47387 .tip .tip) .tip) (.node 549655150591 18719 (.node 410732474143 41 .tip .tip) .tip))))))

private def compTree18541 : DivTree :=
  (.node 152452145023 26777 (.node 4859818591 43 (.node 134216701 31 (.node 4603903 31 (.node 318931 43 (.node 53947 73 (.node 24487 47 (.node 13483 97 (.node 3071 37 (.node 2263 31 .tip .tip) (.node 12247 37 .tip .tip)) (.node 15871 59 (.node 15853 83 .tip .tip) .tip)) (.node 47561 199 (.node 32761 181 (.node 24511 127 .tip .tip) .tip) (.node 49141 157 (.node 47603 181 .tip .tip) .tip))) (.node 215581 193 (.node 108607 67 (.node 98303 197 (.node 95167 59 .tip .tip) (.node 107803 67 .tip .tip)) (.node 195847 151 (.node 108671 271 .tip .tip) .tip)) (.node 281443 431 (.node 253663 29 (.node 217543 83 .tip .tip) .tip) (.node 318091 31 (.node 287743 59 .tip .tip) .tip)))) (.node 2096767 233 (.node 1015543 211 (.node 563383 29 (.node 392191 173 (.node 380671 151 .tip .tip) (.node 507391 67 .tip .tip)) (.node 862327 31 (.node 593311 29 .tip .tip) .tip)) (.node 1522687 349 (.node 1276831 107 (.node 1275727 787 .tip .tip) .tip) (.node 1566973 373 (.node 1566841 29 .tip .tip) .tip))) (.node 3133951 379 (.node 3133567 37 (.node 2299903 29 (.node 2251267 67 .tip .tip) (.node 2553721 163 .tip .tip)) (.node 3133693 79 (.node 3133687 577 .tip .tip) .tip)) (.node 4058623 1367 (.node 3476443 419 (.node 3145213 761 .tip .tip) .tip) (.node 4490077 59 (.node 4193767 41 .tip .tip) .tip))))) (.node 33550303 29 (.node 15252001 547 (.node 9206683 53 (.node 8388607 47 (.node 5107261 113 (.node 5089471 29 .tip .tip) (.node 8387551 137 .tip .tip)) (.node 9013021 53 (.node 9005071 53 .tip .tip) .tip)) (.node 12144163 499 (.node 9306103 43 (.node 9273343 167 .tip .tip) .tip) (.node 12534751 113 (.node 12534733 449 .tip .tip) .tip))) (.node 18026023 29 (.node 17817517 433 (.node 16775167 1531 (.node 16775071 1447 .tip .tip) (.node 16777087 71 .tip .tip)) (.node 17960311 149 (.node 17819761 31 .tip .tip) .tip)) (.node 26720851 53 (.node 25069567 1307 (.node 18544423 41 .tip .tip) .tip) (.node 33550207 761 (.node 28404811 43 .tip .tip) .tip)))) (.node 72103621 647 (.node 50323423 4099 (.node 37971943 173 (.node 36020287 79 (.node 33554431 31 .tip .tip) (.node 36047551 29 .tip .tip)) (.node 50321407 2213 (.node 50139007 53 .tip .tip) .tip)) (.node 64987063 53 (.node 61008007 6121 (.node 50323453 197 .tip .tip) .tip) (.node 71270071 97 (.node 67100287 29 .tip .tip) .tip))) (.node 111245923 3061 (.node 81717247 61 (.node 81431551 43 (.node 75943927 439 .tip .tip) .tip) (.node 110374903 103 (.node 100277887 1777 .tip .tip) .tip)) (.node 129990583 37 (.node 129989623 2239 (.node 129972223 373 .tip .tip) .tip) (.node 134216671 229 (.node 134200831 41 .tip .tip) .tip)))))) (.node 1177541863 53 (.node 570151591 10091 (.node 285116191 37 (.node 200556541 331 (.node 144207247 9421 (.node 142558111 67 (.node 142537897 523 .tip .tip) (.node 143682493 139 .tip .tip)) (.node 162718207 5503 (.node 148373503 14401 .tip .tip) .tip)) (.node 259948543 67 (.node 244032031 31 (.node 219944041 431 .tip .tip) .tip) (.node 285113977 53 (.node 285080287 811 .tip .tip) .tip))) (.node 326868991 31 (.node 303775711 47 (.node 297795583 821 (.node 288416767 149 .tip .tip) (.node 303738661 37 .tip .tip)) (.node 326586367 457 (.node 326583811 1277 .tip .tip) .tip)) (.node 444984823 103 (.node 401113087 47 (.node 401111551 2269 .tip .tip) .tip) (.node 536870911 233 (.node 536803327 5197 .tip .tip) .tip)))) (.node 802226167 191 (.node 595590031 61 (.node 576828991 73 (.node 576751711 47 (.node 570232447 1429 .tip .tip) (.node 576760831 293 .tip .tip)) (.node 595586623 41 (.node 576833251 743 .tip .tip) .tip)) (.node 776952817 47 (.node 653172703 58439 (.node 607551481 389 .tip .tip) .tip) (.node 802225663 71 (.node 802128247 6599 .tip .tip) .tip))) (.node 1140321151 29 (.node 1073604607 43 (.node 879776167 631 (.node 805175263 5059 .tip .tip) (.node 1039793023 79 .tip .tip)) (.node 1073733631 8941 (.node 1073733613 29 .tip .tip) .tip)) (.node 1153667071 577 (.node 1153520527 41 (.node 1149441823 47 .tip .tip) .tip) (.node 1177541503 163 (.node 1176686023 28001 .tip .tip) .tip))))) (.node 2696009443 229 (.node 2079834103 4021 (.node 1610350591 839 (.node 1306336351 127 (.node 1214954647 43661 (.node 1177548601 223 .tip .tip) (.node 1215102463 59 .tip .tip)) (.node 1553921503 61 (.node 1306345471 89 .tip .tip) .tip)) (.node 1815683047 251 (.node 1779921151 41 (.node 1765998463 42863 .tip .tip) .tip) (.node 2079588673 25463 (.node 2079586303 281 .tip .tip) .tip))) (.node 2373976063 31 (.node 2354811961 643 (.node 2147466751 31 (.node 2147213311 71 .tip .tip) (.node 2353668703 9181 .tip .tip)) (.node 2373969271 73 (.node 2355094957 67 .tip .tip) .tip)) (.node 2530404241 1949 (.node 2382362623 37 (.node 2382357853 43 .tip .tip) .tip) (.node 2665157503 499 (.node 2612688697 3373 .tip .tip) .tip)))) (.node 4294959103 59 (.node 3519138361 43 (.node 3208904701 89 (.node 3208512991 29 (.node 3107811271 173 .tip .tip) (.node 3208896511 44699 .tip .tip)) (.node 3519104671 21773 (.node 3220701151 79 .tip .tip) .tip)) (.node 4294418431 37 (.node 4159698943 79 (.node 3904512511 79 .tip .tip) .tip) (.node 4294443007 33601 (.node 4294436863 21407 .tip .tip) .tip))) (.node 4614082111 1109 (.node 4561827847 31 (.node 4561823647 37 (.node 4294967293 9241 .tip .tip) .tip) (.node 4597834777 59 (.node 4561857337 167 .tip .tip) .tip)) (.node 4709621677 1069 (.node 4614668287 107 (.node 4614631807 131 .tip .tip) .tip) (.node 4710203383 2447 (.node 4710194407 149 .tip .tip) .tip))))))) (.node 36494591047 499 (.node 17177673727 73 (.node 9529440511 50053 (.node 8589868927 761 (.node 8318289943 181 (.node 5373031207 227 (.node 4860408823 36979 (.node 4860374821 73 .tip .tip) (.node 5225345407 139 .tip .tip)) (.node 7038254263 197 (.node 6417743743 163 .tip .tip) .tip)) (.node 8319401983 353 (.node 8319378181 101 (.node 8318320903 53 .tip .tip) .tip) (.node 8589867007 43 (.node 8588869633 1447 .tip .tip) .tip))) (.node 9420379831 107 (.node 9229263583 61 (.node 9123647761 83 (.node 9122505751 103 .tip .tip) (.node 9195663877 101 .tip .tip)) (.node 9419247847 139 (.node 9419191303 62129 .tip .tip) .tip)) (.node 9528259063 383 (.node 9495877087 701 (.node 9420406783 733 .tip .tip) .tip) (.node 9529383427 73 (.node 9528295423 7207 .tip .tip) .tip)))) (.node 12835594333 184879 (.node 10450763263 29 (.node 9720823807 3011 (.node 9720817663 149 (.node 9719600101 55889 .tip .tip) (.node 9720823711 14071 .tip .tip)) (.node 10450691071 179 (.node 10450680847 31 .tip .tip) .tip)) (.node 12835520881 1471 (.node 11826636421 29 (.node 10784032087 2797 .tip .tip) .tip) (.node 12835586047 37 (.node 12835567543 41 .tip .tip) .tip))) (.node 14126210233 41 (.node 14076418687 991 (.node 12835618813 131 (.node 12835618687 74713 .tip .tip) (.node 12882804223 229 .tip .tip)) (.node 14076506281 1979 (.node 14076464503 2657 .tip .tip) .tip)) (.node 16638677023 233 (.node 15616186447 683 (.node 14239514623 67 .tip .tip) .tip) (.node 17177640967 67 (.node 16638772231 1009 .tip .tip) .tip))))) (.node 25668087553 811 (.node 18989381503 127 (.node 18458526607 701 (.node 18247311391 1549 (.node 17179738111 61 (.node 17179737823 59 .tip .tip) (.node 17179820023 29 .tip .tip)) (.node 18391339111 421 (.node 18247438333 31 .tip .tip) .tip)) (.node 18458662927 53 (.node 18458527741 43 (.node 18458527231 29 .tip .tip) .tip) (.node 18829341697 257 (.node 18458664061 269 .tip .tip) .tip))) (.node 19441647487 3911 (.node 19439274367 5209 (.node 19058879887 31 (.node 19058767423 4421 .tip .tip) (.node 19058900863 47 .tip .tip)) (.node 19441645567 31 (.node 19441639423 241 .tip .tip) .tip)) (.node 21321111703 1667 (.node 19441647607 41 (.node 19441647583 151 .tip .tip) .tip) (.node 25668079453 31 (.node 21568068733 59 .tip .tip) .tip)))) (.node 33273513991 31 (.node 28478956543 4139 (.node 25671172063 5059 (.node 25671135103 348731 (.node 25670779633 61 .tip .tip) (.node 25671139327 4909 .tip .tip)) (.node 28252366573 29 (.node 25765609213 41 .tip .tip) .tip)) (.node 33272889343 59 (.node 33269161543 29 (.node 31236046201 1021 .tip .tip) .tip) (.node 33273498121 37 (.node 33273380863 69383 .tip .tip) .tip))) (.node 34359670783 33773 (.node 33277607863 26597 (.node 33277589503 68699 (.node 33277512727 150889 .tip .tip) .tip) (.node 34355412991 131 (.node 34355281951 53 .tip .tip) .tip)) (.node 36490023007 4003 (.node 36490022983 179 (.node 34359738367 31 .tip .tip) .tip) (.node 36494589181 59 (.node 36494586937 61 .tip .tip) .tip)))))) (.node 75363106033 1877 (.node 49725361183 29 (.node 38878511653 167 (.node 37983508351 821 (.node 37676883583 79 (.node 36917297023 211 (.node 36917054431 17791 .tip .tip) (.node 36917328127 39509 .tip .tip)) (.node 37681519327 41 (.node 37681330663 3631 .tip .tip) .tip)) (.node 38117725693 67 (.node 38117725663 53 (.node 38112963583 79 .tip .tip) .tip) (.node 38117801983 53 (.node 38117762047 45893 .tip .tip) .tip))) (.node 42642502093 89 (.node 41803055101 1181 (.node 40486467871 29 (.node 38883295207 29 .tip .tip) (.node 41802764287 43 .tip .tip)) (.node 42642502087 42709 (.node 42642493111 107 .tip .tip) .tip)) (.node 43136151103 47 (.node 43136128351 937 (.node 43130890003 4889 .tip .tip) .tip) (.node 49725289777 9187 (.node 43136155063 31 .tip .tip) .tip)))) (.node 68710301761 151 (.node 58101820453 199 (.node 56306105983 47659 (.node 51335914087 83 (.node 51335487793 51839 .tip .tip) (.node 51342475231 263 .tip .tip)) (.node 58101264223 10837 (.node 56957831263 29 .tip .tip) .tip)) (.node 66554691583 80909 (.node 66546710623 41 (.node 66546700333 283 .tip .tip) .tip) (.node 66555215743 67 (.node 66555183103 317 .tip .tip) .tip))) (.node 73834110967 1993 (.node 72980553727 619 (.node 68719345663 20897 (.node 68710563871 373 .tip .tip) (.node 72978896071 821 .tip .tip)) (.node 73834106431 877 (.node 73825313791 1499 .tip .tip) .tip)) (.node 75317390593 263 (.node 75317366791 29 (.node 73834651711 83 .tip .tip) .tip) (.node 75362729983 29 (.node 75353946847 2749 .tip .tip) .tip))))) (.node 113914951453 16831 (.node 77766590431 7699 (.node 76235067421 3821 (.node 75967086463 37 (.node 75363254143 14923 (.node 75363110527 41 .tip .tip) (.node 75966634087 43 .tip .tip)) (.node 76226297863 227 (.node 76226290423 30773 .tip .tip) .tip)) (.node 77757097471 2087 (.node 77756652487 173 (.node 76235519551 29 .tip .tip) .tip) (.node 77766589951 5333 (.node 77765997151 317 .tip .tip) .tip))) (.node 102684167071 829 (.node 86272310143 131 (.node 83606110207 31 (.node 83605526527 107 .tip .tip) (.node 85968499327 193 .tip .tip)) (.node 102672006193 41 (.node 99438044821 105269 .tip .tip) .tip)) (.node 102684950527 29 (.node 102684949501 81049 (.node 102684656743 41 .tip .tip) .tip) (.node 112612068223 39569 (.node 112611618103 107 .tip .tip) .tip)))) (.node 137438953471 223 (.node 133110169921 43 (.node 133074803143 107 (.node 116203418413 79 (.node 116203270087 1913 .tip .tip) (.node 116203715071 2053 .tip .tip)) (.node 133093134463 1439 (.node 133092639103 13477 .tip .tip) .tip)) (.node 137421914143 7817 (.node 137421651967 28627 (.node 137421127807 619 .tip .tip) .tip) (.node 137437904893 31 (.node 137437642753 89 .tip .tip) .tip))) (.node 147669254143 43 (.node 147668217343 283 (.node 147650772991 31 (.node 145978347751 983 .tip .tip) .tip) (.node 147668221951 53 (.node 147668217727 41 .tip .tip) .tip)) (.node 150725358583 101 (.node 150707060863 12251 (.node 147669258271 43 .tip .tip) .tip) (.node 152451854263 719 (.node 150726077311 2047547 .tip .tip) .tip)))))))) (.node 3285878399281 8179 (.node 682275287041 1301 (.node 334421880391 29 (.node 227832088573 37861 (.node 205343656351 709 (.node 167212076671 347933 (.node 161945871487 997 (.node 152470175743 29 (.node 152470134847 420757 .tip .tip) (.node 155533179391 37 .tip .tip)) (.node 167211057151 191 (.node 167211052543 47 .tip .tip) .tip)) (.node 172544622463 137 (.node 172544622307 173 (.node 172544549887 571 .tip .tip) .tip) (.node 205343523841 43 (.node 198874656241 7489 .tip .tip) .tip))) (.node 220656853567 34631 (.node 205369900927 121421 (.node 205369376767 73351 (.node 205344831487 66701 .tip .tip) (.node 205369509343 41 .tip .tip)) (.node 206124873727 167 (.node 206124867583 923453 .tip .tip) .tip)) (.node 225224100511 401 (.node 225222699007 67 (.node 225220936321 37 .tip .tip) .tip) (.node 227832088543 239 (.node 225224998783 101 .tip .tip) .tip)))) (.node 295336255033 149 (.node 274842190087 347 (.node 266218765303 47 (.node 232406503093 971 (.node 227832233983 227 .tip .tip) (.node 266149098583 31 .tip .tip)) (.node 274841993473 4507 (.node 266220101821 229153 .tip .tip) .tip)) (.node 291956713471 714227 (.node 274877120383 1511 (.node 274875736063 79 .tip .tip) .tip) (.node 295301255167 1367 (.node 291956982271 53 .tip .tip) .tip))) (.node 311026609951 449 (.node 304940269687 359 (.node 301450625023 761 (.node 301269467167 17033 .tip .tip) (.node 301452442111 16073 .tip .tip)) (.node 304942413823 937 (.node 304940342143 241 .tip .tip) .tip)) (.node 311028389887 460987 (.node 311028258823 233 (.node 311027203261 97 .tip .tip) .tip) (.node 311066361343 31 (.node 311063988607 227 .tip .tip) .tip))))) (.node 583913456767 827 (.node 464814860287 1379981 (.node 410738161663 41 (.node 397799834881 795649 (.node 345089245183 67 (.node 334424151097 263 .tip .tip) (.node 397752179287 251 .tip .tip)) (.node 410737970113 53 (.node 410736570487 193 .tip .tip) .tip)) (.node 452095606783 5923 (.node 450445714183 103 (.node 410739802111 53 .tip .tip) .tip) (.node 455664467683 101 (.node 455664177151 997 .tip .tip) .tip))) (.node 549684510853 1451 (.node 532437530623 55381 (.node 532370413621 23609 (.node 532369491223 15101 .tip .tip) (.node 532437499903 3697 .tip .tip)) (.node 549684363793 1109 (.node 532437537823 9439 .tip .tip) .tip)) (.node 583909364767 3041 (.node 583840368127 197 (.node 549751611391 18583 .tip .tip) .tip) (.node 583913426911 547 (.node 583913424697 131 .tip .tip) .tip)))) (.node 609880539391 691 (.node 602827380997 8893 (.node 590677033087 19421 (.node 590603091943 397 (.node 590602659193 578467 .tip .tip) (.node 590676752383 52721 .tip .tip)) (.node 602534187841 41 (.node 602453370517 67 .tip .tip) .tip)) (.node 602901290623 139 (.node 602900689927 29 (.node 602831574781 41 .tip .tip) .tip) (.node 609807417343 131 (.node 602901425383 43 .tip .tip) .tip))) (.node 668762566201 71483 (.node 622127828887 61 (.node 622054406527 5693 (.node 609885355747 919 .tip .tip) .tip) (.node 622132723327 157 (.node 622132329463 29 .tip .tip) .tip)) (.node 668844228607 571 (.node 668843778751 193 (.node 668763407887 269 .tip .tip) .tip) (.node 668848880527 37 (.node 668848306591 1439 .tip .tip) .tip)))))) (.node 1380356980663 137 (.node 1167826853887 359 (.node 900899420671 182209 (.node 821476458493 97 (.node 821379325951 2243 (.node 795498624967 41 (.node 690178053007 83 .tip .tip) (.node 821367804703 1801913 .tip .tip)) (.node 821476327423 1987 (.node 821468865367 31 .tip .tip) .tip)) (.node 900883745287 31 (.node 875604113431 397 (.node 821479596031 67 .tip .tip) .tip) (.node 900896397553 59 (.node 900890796031 71 .tip .tip) .tip))) (.node 1064875065343 163 (.node 1064746189951 653 (.node 1064744060167 37 (.node 911321982763 409 .tip .tip) (.node 1064746156801 308801 .tip .tip)) (.node 1064872018711 31 (.node 1064749236223 2801 .tip .tip) .tip)) (.node 1099369021951 29 (.node 1099368760351 43 (.node 1064880407287 1188667 .tip .tip) .tip) (.node 1099375247623 61 (.node 1099371118591 1423 .tip .tip) .tip)))) (.node 1219761078751 59 (.node 1205663149567 160697 (.node 1181345771071 37 (.node 1177026175873 71 (.node 1167827929087 617 .tip .tip) (.node 1181206183903 211 .tip .tip)) (.node 1205657974783 20551 (.node 1205077868671 173 .tip .tip) .tip)) (.node 1205808618493 101 (.node 1205802848521 167381 (.node 1205800229911 37 .tip .tip) .tip) (.node 1219760357383 397867 (.node 1205809768447 2273 .tip .tip) .tip))) (.node 1295403552943 163 (.node 1244265434623 1789 (.node 1219770712063 12889 (.node 1219767336961 7549 .tip .tip) (.node 1244264658943 2081 .tip .tip)) (.node 1244265446911 47 (.node 1244265439231 109 .tip .tip) .tip)) (.node 1337696613247 631 (.node 1337696613151 29 (.node 1337693936143 173 .tip .tip) .tip) (.node 1364559777337 461 (.node 1337697763327 97 .tip .tip) .tip))))) (.node 2199006478303 26627 (.node 1801785889663 31 (.node 1642942398463 704303 (.node 1642748202373 29 (.node 1591202987383 251 (.node 1591199371261 373 .tip .tip) (.node 1642745057047 67 .tip .tip)) (.node 1642940120113 541 (.node 1642939297567 31 .tip .tip) .tip)) (.node 1642954507903 31 (.node 1642952916991 199 (.node 1642942431223 607 .tip .tip) .tip) (.node 1801780269361 877 (.node 1642959208447 37 .tip .tip) .tip))) (.node 2129766907903 523 (.node 2129490151423 79 (.node 1822657839103 149 (.node 1801792795111 12071 .tip .tip) (.node 1859254694623 67 .tip .tip)) (.node 2129760814591 31 (.node 2129749610503 149 .tip .tip) .tip)) (.node 2198734899223 31 (.node 2198729132161 137 (.node 2198725462111 6337 .tip .tip) .tip) (.node 2198746431487 61 (.node 2198740140823 24169 .tip .tip) .tip)))) (.node 2488227102721 71 (.node 2411624136703 20563 (.node 2411309523991 59 (.node 2335635174097 149 (.node 2199023255551 13367 .tip .tip) (.node 2410136751367 61 .tip .tip)) (.node 2411617236991 37 (.node 2411326299127 1933 .tip .tip) .tip)) (.node 2439239205121 14549 (.node 2439232225543 59 (.node 2439229668223 6607 .tip .tip) .tip) (.node 2439541422991 167 (.node 2439532347397 163 .tip .tip) .tip))) (.node 2675393226487 151 (.node 2675050264807 47 (.node 2488530893311 97 (.node 2488530870271 107 .tip .tip) .tip) (.node 2675393226367 73 (.node 2675376848887 61 .tip .tip) .tip)) (.node 2729121279601 85109 (.node 2729121257143 463 (.node 2729101148167 37 .tip .tip) .tip) (.node 3285517303807 83 (.node 3285496381471 31 .tip .tip) .tip))))))) (.node 19513904334871 59 (.node 7207145226271 100741 (.node 4822652598271 137 (.node 4259521629151 31 (.node 3603574913023 31 (.node 3285918414847 330427 (.node 3285910028287 2246581 (.node 3285906918661 47 .tip .tip) (.node 3285918384127 349 .tip .tip)) (.node 3603563184127 37 (.node 3285918416383 137 .tip .tip) .tip)) (.node 3718518857821 6547 (.node 3645313417183 31 (.node 3603597682687 41 .tip .tip) .tip) (.node 4259500244863 383 (.node 4258984759807 37 .tip .tip) .tip))) (.node 4398012891133 4421 (.node 4397509640191 503 (.node 4397490767377 37 (.node 4397484474367 41 .tip .tip) (.node 4397492862967 41 .tip .tip)) (.node 4398012882943 2297 (.node 4398011908063 31 .tip .tip) .tip)) (.node 4725383084287 8929 (.node 4671274630657 41 (.node 4398012956671 311 .tip .tip) .tip) (.node 4725416232967 211 (.node 4725413938177 29 .tip .tip) .tip)))) (.node 5350753697791 41 (.node 4878459336703 1051 (.node 4823211474943 29 (.node 4823210524543 311 (.node 4823210000383 4871 .tip .tip) (.node 4823211394087 1481 .tip .tip)) (.node 4823248271161 17419 (.node 4823239073791 47 .tip .tip) .tip)) (.node 4879069347847 37 (.node 4879068889087 63241 (.node 4879068886807 139 .tip .tip) .tip) (.node 4977061787647 5717 (.node 4977059692543 1877 .tip .tip) .tip))) (.node 6571820056441 599 (.node 6571021012741 313 (.node 6364797485047 1913651 (.node 5350786417567 59 .tip .tip) (.node 6570980228191 89 .tip .tip)) (.node 6571807521823 55579 (.node 6571786692607 229 .tip .tip) .tip)) (.node 6571836768127 5281 (.node 6571836768121 2467 (.node 6571820056447 827 .tip .tip) .tip) (.node 7207121077447 59 (.node 6571836833791 445447 .tip .tip) .tip))))) (.node 9646477572607 143261 (.node 8796075720703 47 (.node 8519000520703 193 (.node 8517995208703 367 (.node 7995431617933 47 (.node 7290626834431 487 .tip .tip) (.node 8517952481341 311 .tip .tip)) (.node 8519000489983 797 (.node 8519000343361 49547 .tip .tip) .tip)) (.node 8519067613183 42293 (.node 8519050875007 443 (.node 8519043258367 41 .tip .tip) .tip) (.node 8796023816191 20333 (.node 8794952173663 37 .tip .tip) .tip))) (.node 9645282197503 217661 (.node 9342614828857 43 (.node 9342614256103 324097 (.node 8796093022207 431 .tip .tip) (.node 9342614256127 307 .tip .tip)) (.node 9450765934591 463 (.node 9342688407817 229 .tip .tip) .tip)) (.node 9646468947967 79 (.node 9646422806143 33829 (.node 9645305196511 10499 .tip .tip) .tip) (.node 9646477572541 11813 (.node 9646477572343 29 .tip .tip) .tip)))) (.node 17038001045503 251 (.node 13141884875263 587 (.node 10700201059231 103 (.node 9954123480823 433 (.node 9758157307903 313 .tip .tip) (.node 9954123481087 7657613 .tip .tip)) (.node 10701572907007 1229 (.node 10701572905951 461 .tip .tip) .tip)) (.node 13143640113151 29 (.node 13143640112887 89 (.node 13143583634581 293 .tip .tip) .tip) (.node 14414342360863 499 (.node 13143673536247 59 .tip .tip) .tip))) (.node 17592152489983 67 (.node 17590003961983 43 (.node 17038093328401 113 (.node 17038086508801 203821 .tip .tip) .tip) (.node 17590038560767 587 (.node 17590021781503 6947 .tip .tip) .tip)) (.node 19292937886951 1429 (.node 18901655752711 113 (.node 18899224553281 29 .tip .tip) .tip) (.node 19292993060863 97 (.node 19292955144703 211 .tip .tip) .tip)))))) (.node 156130516926463 79 (.node 52574158557121 29009 (.node 35179873706503 99793 (.node 21403145811967 1049 (.node 19908246962143 367 (.node 19908234543103 53 (.node 19516331393023 29 .tip .tip) (.node 19908246961663 79 .tip .tip)) (.node 21403145670271 123217 (.node 19908247150591 67 .tip .tip) .tip)) (.node 29162202889201 7229 (.node 26287347335167 18899 (.node 26287272126463 977 .tip .tip) .tip) (.node 34076173033471 79 (.node 34075902501637 199 .tip .tip) .tip))) (.node 39032517558367 29 (.node 37803029995777 523 (.node 35180077105153 13691 (.node 35179875803263 53 .tip .tip) (.node 35184095264767 31013 .tip .tip)) (.node 38581220786047 47 (.node 37803063738367 115769 .tip .tip) .tip)) (.node 42806291628031 9901 (.node 39032662767871 937 (.node 39032552456257 1351913 .tip .tip) .tip) (.node 52574054388511 67 (.node 50918365606663 53 .tip .tip) .tip)))) (.node 101837799686143 3907 (.node 75596898213127 53 (.node 70359550289023 131 (.node 52574694662143 61 (.node 52574661115903 59 .tip .tip) (.node 68143290682903 571 .tip .tip)) (.node 74740918359097 85643 (.node 70359885807487 7129 .tip .tip) .tip)) (.node 79632988602367 61 (.node 79632988504063 173 (.node 78055349387263 774217 .tip .tip) .tip) (.node 85612583247871 13397 (.node 85560528667777 599 .tip .tip) .tip))) (.node 140736412516351 31 (.node 140718695911687 619 (.node 136303739996167 137 (.node 105148969385983 37 .tip .tip) .tip) (.node 140719771615231 41 (.node 140719503179263 3623821 .tip .tip) .tip)) (.node 154324883144191 1407851 (.node 154324515160063 3539 (.node 140737488355327 2351 .tip .tip) .tip) (.node 154343641161727 8783 (.node 154343641160671 3253 .tip .tip) .tip))))) (.node 814693849706623 193 (.node 312221397678991 29 (.node 281439543229951 1279661 (.node 233298427587583 37649 (.node 210298241806207 3389 (.node 159265975697407 97 .tip .tip) (.node 210298241810431 3623 .tip .tip)) (.node 272610164084767 103399 (.node 264014729372893 3863 .tip .tip) .tip)) (.node 302424517394431 2417581 (.node 298963689857281 61 (.node 298963673436391 181 .tip .tip) .tip) (.node 308687889354367 53 (.node 308687888973823 223 .tip .tip) .tip))) (.node 545214959984671 7159 (.node 342242114671111 37 (.node 318531951394303 29 (.node 312221724869623 97 .tip .tip) (.node 318531951394807 157 .tip .tip)) (.node 420597557362687 1301 (.node 342450626830303 43 .tip .tip) .tip)) (.node 562945649016823 43 (.node 562878012852223 107 (.node 545220328423423 167 .tip .tip) .tip) (.node 637063902789631 569 (.node 562949953421311 127 .tip .tip) .tip)))) (.node 2469498258570751 14536429 (.node 1274127805579231 43 (.node 1125758172921853 79 (.node 841192967241727 61 (.node 841192967224573 1551919 .tip .tip) (.node 1125758172397633 137 .tip .tip)) (.node 1234751557417471 2851 (.node 1195854693745567 419 .tip .tip) .tip)) (.node 1682385934449151 73 (.node 1682385933700033 1759 (.node 1369801331965951 462643 .tip .tip) .tip) (.node 2251516345843711 175811 (.node 2180864125435903 8147 .tip .tip) .tip))) (.node 9991095195828223 1613 (.node 9006065383374847 227 (.node 4996176539320321 258673 (.node 2498088270823423 43 .tip .tip) .tip) (.node 9877993034283007 67713409 (.node 9007199254740991 6361 .tip .tip) .tip)) (.node 36024261533499391 2417 (.node 34893826006974463 521 (.node 20386044888727423 1601 .tip .tip) .tip) (.node 39969412333174783 3877 (.node 39511972137132031 29 .tip .tip) .tip)))))))))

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


private def skip_7873_0 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_7873_0 :
    checkGrahamMersCut compTree7873 skip_7873_0 8840608493109 8796093022208 2488410069705883409662869504 2475880078570769345891270656
      281474976710656 50 28 1 1 1 [71, 73, 281, 7873] 282 = true := by
  decide +kernel


private def skip_18541_0 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_18541_0 :
    checkGrahamMersCut compTree18541 skip_18541_0 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216
      1152921504606846976 62 16 5245552403766286755697916551511527299548625565470082983788544 5218762664447486989530123944112405769025188075577306007686249 0 [1048573, 391711, 143743, 71, 18541, 3967, 131071, 262111] 1048574 = true := by
  decide +kernel

private def skip_18541_1 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_18541_1 :
    checkGrahamMersCut compTree18541 skip_18541_1 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216
      1152921504606846976 62 15 5001928397376544277272415084856030956910210560204734464 4976387623184505782882764955417343842818344281766603479 0 [524221, 131071, 3967, 18541, 71, 143743, 391711] 524222 = true := by
  decide +kernel

private def skip_18541_2 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_18541_2 :
    checkGrahamMersCut compTree18541 skip_18541_2 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216
      1152921504606846976 62 16 7475116933149557002165704549996149502166087988479524864 7436952293293913645069157100036074347812449511877384279 0 [783421, 262111, 131071, 3967, 18541, 71, 143743] 783422 = true := by
  decide +kernel

private def skip_18541_3 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 5245552403766286755697916551511527299548625565470082983788544 5218762664447486989530123944112405769025188075577306007686249 0 [1048573, 391711, 143743, 71, 18541, 3967, 131071, 262111] 1048574 n d v3 tops H with | true => true | false => match matchState 5001928397376544277272415084856030956910210560204734464 4976387623184505782882764955417343842818344281766603479 0 [524221, 131071, 3967, 18541, 71, 143743, 391711] 524222 n d v3 tops H with | true => true | false => match matchState 7475116933149557002165704549996149502166087988479524864 7436952293293913645069157100036074347812449511877384279 0 [783421, 262111, 131071, 3967, 18541, 71, 143743] 783422 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_18541_3 :
    checkGrahamMersCut compTree18541 skip_18541_3 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216
      1152921504606846976 62 16 9541622437395882426285838985880086980153848102912 9492919251965308110287006730782139293958739313699 0 [391711, 143743, 71, 18541, 3967, 131071, 262111] 391712 = true := by
  decide +kernel

private def skip_18541_4 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_18541_4 :
    checkGrahamMersCut compTree18541 skip_18541_4 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216
      1152921504606846976 62 14 7542599576577142805769755094929484552699891556434769354948608 7504083847672638293874857128788644901640395804496589893736261 0 [1126627, 524221, 143743, 12241, 18541, 131071, 524287] 1126628 = true := by
  decide +kernel

private def skip_18541_5 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_18541_5 :
    checkGrahamMersCut compTree18541 skip_18541_5 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216
      1152921504606846976 62 19 7020040162688838676490567586559706784637640897347688714993664 6984192383464661643758973079914910392213017041051211052677339 0 [1048573, 524221, 143743, 12241, 71, 18541, 3967, 131071] 1048574 = true := by
  decide +kernel

private def skip_18541_6 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 7542599576577142805769755094929484552699891556434769354948608 7504083847672638293874857128788644901640395804496589893736261 0 [1126627, 524221, 143743, 12241, 18541, 131071, 524287] 1126628 n d v3 tops H with | true => true | false => match matchState 7020040162688838676490567586559706784637640897347688714993664 6984192383464661643758973079914910392213017041051211052677339 0 [1048573, 524221, 143743, 12241, 71, 18541, 3967, 131071] 1048574 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_18541_6 :
    checkGrahamMersCut compTree18541 skip_18541_6 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216
      1152921504606846976 62 18 12769403024100727772629929858814718356624792092672 12704232516279874149265057543488295817116048009289 0 [524221, 143743, 12241, 71, 18541, 3967, 131071] 524222 = true := by
  decide +kernel

private def skip_18541_7 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_18541_7 :
    checkGrahamMersCut compTree18541 skip_18541_7 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216
      1152921504606846976 62 17 21988822026170048289903512521389840541931187942305017224443294400425895502282752 21876519006900707005595943912177703285266543333604453409911129153263704473168397 0 [1163263, 1048573, 783421, 131071, 3967, 18541, 1048447, 1149943] 1163264 = true := by
  decide +kernel

private def skip_18541_8 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_18541_8 :
    checkGrahamMersCut compTree18541 skip_18541_8 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216
      1152921504606846976 62 17 18519426139968338770321207406934372963776741215378104173188981462784802816 18424857796106243522119180528976127822109821275019348739230696229668766991 0 [1126627, 1048447, 143743, 18541, 131071, 783421, 1048573] 1126628 = true := by
  decide +kernel

private def skip_18541_9 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 21988822026170048289903512521389840541931187942305017224443294400425895502282752 21876519006900707005595943912177703285266543333604453409911129153263704473168397 0 [1163263, 1048573, 783421, 131071, 3967, 18541, 1048447, 1149943] 1163264 n d v3 tops H with | true => true | false => match matchState 18519426139968338770321207406934372963776741215378104173188981462784802816 18424857796106243522119180528976127822109821275019348739230696229668766991 0 [1126627, 1048447, 143743, 18541, 131071, 783421, 1048573] 1126628 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_18541_9 :
    checkGrahamMersCut compTree18541 skip_18541_9 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216
      1152921504606846976 62 18 16437924621053567610889492722473054960267933351006813405302354870272 16353999856302257554735667198616869489289553041973384926182930312933 0 [1048573, 783421, 131071, 3967, 18541, 71, 143743, 1048447] 1048574 = true := by
  decide +kernel

private def skip_18541_10 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 16437924621053567610889492722473054960267933351006813405302354870272 16353999856302257554735667198616869489289553041973384926182930312933 0 [1048573, 783421, 131071, 3967, 18541, 71, 143743, 1048447] 1048574 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_18541_10 :
    checkGrahamMersCut compTree18541 skip_18541_10 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216
      1152921504606846976 62 21 15676456426588459766205811628433524920766615757215812527587328 15596434255223296379685217146175678268741950290512329543277321 0 [1048447, 524287, 143743, 71, 18541, 3967, 131071, 783421] 1048448 = true := by
  decide +kernel

private def skip_18541_11 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 15676456426588459766205811628433524920766615757215812527587328 15596434255223296379685217146175678268741950290512329543277321 0 [1048447, 524287, 143743, 71, 18541, 3967, 131071, 783421] 1048448 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_18541_11 :
    checkGrahamMersCut compTree18541 skip_18541_11 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216
      1152921504606846976 62 21 36402844728192079821930468600751155918667776 36217172312361206169474027151787369831707709 0 [391711, 131071, 8191, 3967, 18541, 71, 143743] 391712 = true := by
  decide +kernel

private def skip_18541_12 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_18541_12 :
    checkGrahamMersCut compTree18541 skip_18541_12 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216
      1152921504606846976 62 14 83504833282928543511676881994468967743380039894851441085897649422336 83078289114835888846196415761471341910868147934230376699499729125757 0 [16248703, 524287, 262111, 18541, 1123, 131071, 391711, 1163263] 16248704 = true := by
  decide +kernel

private def skip_18541_13 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_18541_13 :
    checkGrahamMersCut compTree18541 skip_18541_13 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216
      1152921504606846976 62 15 4417330799731244690102330953166490384252628070421233664 4394771043111043442786687572511662337914813786829953079 0 [524221, 126943, 18541, 71, 1123, 131071, 391711] 524222 = true := by
  decide +kernel

private def skip_18541_14 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_18541_14 :
    checkGrahamMersCut compTree18541 skip_18541_14 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216
      1152921504606846976 62 12 9713794628446878789123412489688788737830032981494594887735335452672 9664176147905350822679260072214646178782275820103015494235527899333 0 [1566847, 126943, 18541, 71, 1123, 131071, 524221, 1048573] 1566848 = true := by
  decide +kernel

private def skip_18541_15 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 9713794628446878789123412489688788737830032981494594887735335452672 9664176147905350822679260072214646178782275820103015494235527899333 0 [1566847, 126943, 18541, 71, 1123, 131071, 524221, 1048573] 1566848 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_18541_15 :
    checkGrahamMersCut compTree18541 skip_18541_15 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216
      1152921504606846976 62 15 6199576875642614209625574714132314517955815102354915657252864 6167913106962805444743015796829330610316307731452410793290939 0 [1048573, 524221, 131071, 12241, 1123, 71, 18541, 126943] 1048574 = true := by
  decide +kernel

private def skip_18541_16 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 6199576875642614209625574714132314517955815102354915657252864 6167913106962805444743015796829330610316307731452410793290939 0 [1048573, 524221, 131071, 12241, 1123, 71, 18541, 126943] 1048574 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_18541_16 :
    checkGrahamMersCut compTree18541 skip_18541_16 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216
      1152921504606846976 62 18 11276986152405963284510893087693229679592731574272 11219422081869141899989246083239077630995335302889 0 [524221, 131071, 12241, 1123, 71, 18541, 126943] 524222 = true := by
  decide +kernel

private def skip_18541_17 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 83504833282928543511676881994468967743380039894851441085897649422336 83078289114835888846196415761471341910868147934230376699499729125757 0 [16248703, 524287, 262111, 18541, 1123, 131071, 391711, 1163263] 16248704 n d v3 tops H with | true => true | false => match matchState 4417330799731244690102330953166490384252628070421233664 4394771043111043442786687572511662337914813786829953079 0 [524221, 126943, 18541, 71, 1123, 131071, 391711] 524222 n d v3 tops H with | true => true | false => match matchState 11276986152405963284510893087693229679592731574272 11219422081869141899989246083239077630995335302889 0 [524221, 131071, 12241, 1123, 71, 18541, 126943] 524222 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_18541_17 :
    checkGrahamMersCut compTree18541 skip_18541_17 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216
      1152921504606846976 62 24 21511852139753698403559738217192772679499776 21402084391638530123725005452355166296266909 0 [262111, 126943, 18541, 71, 1123, 12241, 131071] 262112 = true := by
  decide +kernel

private def skip_18541_18 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_18541_18 :
    checkGrahamMersCut compTree18541 skip_18541_18 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216
      1152921504606846976 62 15 12368798695907022493285164041168631664168063205376 12305634477863636645339135986293452626054112900099 0 [1048447, 131071, 12241, 71, 18541, 126943, 143743] 1048448 = true := by
  decide +kernel

private def skip_18541_19 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_18541_19 :
    checkGrahamMersCut compTree18541 skip_18541_19 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216
      1152921504606846976 62 12 13566171948981833218260051693701185915200447971328 13496894195298325919050960185384909101902666277531 0 [1149943, 131071, 12241, 71, 18541, 8191, 126943] 1149944 = true := by
  decide +kernel

private def skip_18541_20 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_18541_20 :
    checkGrahamMersCut compTree18541 skip_18541_20 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216
      1152921504606846976 62 17 16886814218457327605350771491274085409534624224886178693985322366777950208 16800567711524137634624952323009543123035994980717466381868399888441289979 0 [1163263, 1048447, 131071, 1123, 18541, 126943, 783421, 1048573] 1163264 = true := by
  decide +kernel

private def skip_18541_21 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 16886814218457327605350771491274085409534624224886178693985322366777950208 16800567711524137634624952323009543123035994980717466381868399888441289979 0 [1163263, 1048447, 131071, 1123, 18541, 126943, 783421, 1048573] 1163264 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_18541_21 :
    checkGrahamMersCut compTree18541 skip_18541_21 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216
      1152921504606846976 62 23 32148282510404715194478666282097024828440576 31984281007409533645266492481229305695209309 0 [391711, 126943, 8191, 18541, 71, 1123, 131071] 391712 = true := by
  decide +kernel

private def skip_18541_22 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_18541_22 :
    checkGrahamMersCut compTree18541 skip_18541_22 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216
      1152921504606846976 62 18 35256368417172358558007365463666952033533952 35076534892142949964305921437460186376440797 0 [391711, 126943, 8191, 18541, 71, 143743] 391712 = true := by
  decide +kernel

private def skip_18541_23 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 35256368417172358558007365463666952033533952 35076534892142949964305921437460186376440797 0 [391711, 126943, 8191, 18541, 71, 143743] 391712 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_18541_23 :
    checkGrahamMersCut compTree18541 skip_18541_23 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216
      1152921504606846976 62 18 90005842091057610075788756697948880896 89546974407517149031571544933535658627 0 [143743, 12241, 71, 18541, 8191, 126943] 143744 = true := by
  decide +kernel

private def skip_18541_24 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 21511852139753698403559738217192772679499776 21402084391638530123725005452355166296266909 0 [262111, 126943, 18541, 71, 1123, 12241, 131071] 262112 n d v3 tops H with | true => true | false => match matchState 12368798695907022493285164041168631664168063205376 12305634477863636645339135986293452626054112900099 0 [1048447, 131071, 12241, 71, 18541, 126943, 143743] 1048448 n d v3 tops H with | true => true | false => match matchState 13566171948981833218260051693701185915200447971328 13496894195298325919050960185384909101902666277531 0 [1149943, 131071, 12241, 71, 18541, 8191, 126943] 1149944 n d v3 tops H with | true => true | false => match matchState 32148282510404715194478666282097024828440576 31984281007409533645266492481229305695209309 0 [391711, 126943, 8191, 18541, 71, 1123, 131071] 391712 n d v3 tops H with | true => true | false => match matchState 90005842091057610075788756697948880896 89546974407517149031571544933535658627 0 [143743, 12241, 71, 18541, 8191, 126943] 143744 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_18541_24 :
    checkGrahamMersCut compTree18541 skip_18541_24 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216
      1152921504606846976 62 19 626153732267486713016117241053184 622965809865643189801044537358589 0 [126943, 8191, 18541, 71, 1123, 12241] 126944 = true := by
  decide +kernel

private def skip_18541_25 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_18541_25 :
    checkGrahamMersCut compTree18541 skip_18541_25 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216
      1152921504606846976 62 14 709020056805029068532492726697984 705410888410681558113259848384989 0 [143743, 8191, 3967, 18541, 71, 12241] 143744 = true := by
  decide +kernel

private def skip_18541_26 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_18541_26 :
    checkGrahamMersCut compTree18541 skip_18541_26 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216
      1152921504606846976 62 16 16594818631379192220694148948617137028595712 16510102315369782811387934812733150862154901 0 [262111, 97927, 3967, 18541, 71, 1123, 131071] 262112 = true := by
  decide +kernel

private def skip_18541_27 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 16594818631379192220694148948617137028595712 16510102315369782811387934812733150862154901 0 [262111, 97927, 3967, 18541, 71, 1123, 131071] 262112 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_18541_27 :
    checkGrahamMersCut compTree18541 skip_18541_27 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216
      1152921504606846976 62 17 483031751744788558988548723703808 480571381349998350816089807314421 0 [97927, 8191, 3967, 18541, 71, 1123] 97928 = true := by
  decide +kernel

private def skip_18541_28 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_18541_28 :
    checkGrahamMersCut compTree18541 skip_18541_28 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216
      1152921504606846976 62 16 35256368417172358558007365463666952033533952 35076404340613044627327244218670394930403767 0 [391711, 131071, 7933, 18541, 71, 143743] 391712 = true := by
  decide +kernel

private def skip_18541_29 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_18541_29 :
    checkGrahamMersCut compTree18541 skip_18541_29 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216
      1152921504606846976 62 14 467819081828998099000872262434816 465434350903374058970094059507423 0 [97927, 7933, 18541, 71, 1123] 97928 = true := by
  decide +kernel

private def skip_18541_30 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 35256368417172358558007365463666952033533952 35076404340613044627327244218670394930403767 0 [391711, 131071, 7933, 18541, 71, 143743] 391712 n d v3 tops H with | true => true | false => match matchState 467819081828998099000872262434816 465434350903374058970094059507423 0 [97927, 7933, 18541, 71, 1123] 97928 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_18541_30 :
    checkGrahamMersCut compTree18541 skip_18541_30 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216
      1152921504606846976 62 19 390228219301040662511616 388274692819676657313689 0 [7933, 18541, 71, 1123, 6121] 7934 = true := by
  decide +kernel

private def skip_18541_31 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 9541622437395882426285838985880086980153848102912 9492919251965308110287006730782139293958739313699 0 [391711, 143743, 71, 18541, 3967, 131071, 262111] 391712 n d v3 tops H with | true => true | false => match matchState 12769403024100727772629929858814718356624792092672 12704232516279874149265057543488295817116048009289 0 [524221, 143743, 12241, 71, 18541, 3967, 131071] 524222 n d v3 tops H with | true => true | false => match matchState 36402844728192079821930468600751155918667776 36217172312361206169474027151787369831707709 0 [391711, 131071, 8191, 3967, 18541, 71, 143743] 391712 n d v3 tops H with | true => true | false => match matchState 626153732267486713016117241053184 622965809865643189801044537358589 0 [126943, 8191, 18541, 71, 1123, 12241] 126944 n d v3 tops H with | true => true | false => match matchState 709020056805029068532492726697984 705410888410681558113259848384989 0 [143743, 8191, 3967, 18541, 71, 12241] 143744 n d v3 tops H with | true => true | false => match matchState 483031751744788558988548723703808 480571381349998350816089807314421 0 [97927, 8191, 3967, 18541, 71, 1123] 97928 n d v3 tops H with | true => true | false => match matchState 390228219301040662511616 388274692819676657313689 0 [7933, 18541, 71, 1123, 6121] 7934 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_18541_31 :
    checkGrahamMersCut compTree18541 skip_18541_31 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216
      1152921504606846976 62 22 2024703750144 2015658946619 0 [3061, 1123, 31, 71, 18541] 3062 = true := by
  decide +kernel

private def skip_18541_32 (_ _ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_18541_32 :
    checkGrahamMersCut compTree18541 skip_18541_32 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216
      1152921504606846976 62 22 8534681554944 8493661317311 0 [6737, 18541, 283, 3967] 6738 = true := by
  decide +kernel

private def skip_18541_33 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 8534681554944 8493661317311 0 [6737, 18541, 283, 3967] 6738 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_18541_33 :
    checkGrahamMersCut compTree18541 skip_18541_33 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216
      1152921504606846976 62 26 1266649088 1260748303 1 [3967, 283, 18541, 1123] 3968 = true := by
  decide +kernel

private def skip_18541_34 (n d v3 : ℕ) (tops : List ℕ) (H : ℕ) : Bool :=
  match matchState 2024703750144 2015658946619 0 [3061, 1123, 31, 71, 18541] 3062 n d v3 tops H with | true => true | false => match matchState 1266649088 1260748303 1 [3967, 283, 18541, 1123] 3968 n d v3 tops H with | true => true | false => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem kernel_18541_34 :
    checkGrahamMersCut compTree18541 skip_18541_34 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216
      1152921504606846976 62 22 1 1 1 [31, 71, 281, 18541] 282 = true := by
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





private lemma valid_7873_0 :
    StateValid 8840608493109 8796093022208 2488410069705883409662869504 2475880078570769345891270656 1 1 1 [71, 73, 281, 7873] 282 :=
  checkGrahamMersCut_sound compTree7873 skip_7873_0 8840608493109 8796093022208 2488410069705883409662869504 2475880078570769345891270656
    281474976710656 50 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ _ _ _ _ h => Bool.noConfusion h) 28 1 1 1 [71, 73, 281, 7873] 282 kernel_7873_0


private lemma valid_18541_0 :
    StateValid 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216 5245552403766286755697916551511527299548625565470082983788544 5218762664447486989530123944112405769025188075577306007686249 0 [1048573, 391711, 143743, 71, 18541, 3967, 131071, 262111] 1048574 :=
  checkGrahamMersCut_sound compTree18541 skip_18541_0 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216
    1152921504606846976 62 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ _ _ _ _ h => Bool.noConfusion h) 16 5245552403766286755697916551511527299548625565470082983788544 5218762664447486989530123944112405769025188075577306007686249 0 [1048573, 391711, 143743, 71, 18541, 3967, 131071, 262111] 1048574 kernel_18541_0

private lemma valid_18541_1 :
    StateValid 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216 5001928397376544277272415084856030956910210560204734464 4976387623184505782882764955417343842818344281766603479 0 [524221, 131071, 3967, 18541, 71, 143743, 391711] 524222 :=
  checkGrahamMersCut_sound compTree18541 skip_18541_1 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216
    1152921504606846976 62 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ _ _ _ _ h => Bool.noConfusion h) 15 5001928397376544277272415084856030956910210560204734464 4976387623184505782882764955417343842818344281766603479 0 [524221, 131071, 3967, 18541, 71, 143743, 391711] 524222 kernel_18541_1

private lemma valid_18541_2 :
    StateValid 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216 7475116933149557002165704549996149502166087988479524864 7436952293293913645069157100036074347812449511877384279 0 [783421, 262111, 131071, 3967, 18541, 71, 143743] 783422 :=
  checkGrahamMersCut_sound compTree18541 skip_18541_2 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216
    1152921504606846976 62 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ _ _ _ _ h => Bool.noConfusion h) 16 7475116933149557002165704549996149502166087988479524864 7436952293293913645069157100036074347812449511877384279 0 [783421, 262111, 131071, 3967, 18541, 71, 143743] 783422 kernel_18541_2

private lemma valid_18541_3 :
    StateValid 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216 9541622437395882426285838985880086980153848102912 9492919251965308110287006730782139293958739313699 0 [391711, 143743, 71, 18541, 3967, 131071, 262111] 391712 :=
  checkGrahamMersCut_sound compTree18541 skip_18541_3 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216
    1152921504606846976 62 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by
      intro n d v3 tops H hs
      unfold skip_18541_3 at hs
      cases hm0 : matchState 5245552403766286755697916551511527299548625565470082983788544 5218762664447486989530123944112405769025188075577306007686249 0 [1048573, 391711, 143743, 71, 18541, 3967, 131071, 262111] 1048574 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm0; exact valid_18541_0
      rw [hm0] at hs
      cases hm1 : matchState 5001928397376544277272415084856030956910210560204734464 4976387623184505782882764955417343842818344281766603479 0 [524221, 131071, 3967, 18541, 71, 143743, 391711] 524222 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm1; exact valid_18541_1
      rw [hm1] at hs
      cases hm2 : matchState 7475116933149557002165704549996149502166087988479524864 7436952293293913645069157100036074347812449511877384279 0 [783421, 262111, 131071, 3967, 18541, 71, 143743] 783422 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm2; exact valid_18541_2
      rw [hm2] at hs
      exact Bool.noConfusion hs) 16 9541622437395882426285838985880086980153848102912 9492919251965308110287006730782139293958739313699 0 [391711, 143743, 71, 18541, 3967, 131071, 262111] 391712 kernel_18541_3

private lemma valid_18541_4 :
    StateValid 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216 7542599576577142805769755094929484552699891556434769354948608 7504083847672638293874857128788644901640395804496589893736261 0 [1126627, 524221, 143743, 12241, 18541, 131071, 524287] 1126628 :=
  checkGrahamMersCut_sound compTree18541 skip_18541_4 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216
    1152921504606846976 62 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ _ _ _ _ h => Bool.noConfusion h) 14 7542599576577142805769755094929484552699891556434769354948608 7504083847672638293874857128788644901640395804496589893736261 0 [1126627, 524221, 143743, 12241, 18541, 131071, 524287] 1126628 kernel_18541_4

private lemma valid_18541_5 :
    StateValid 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216 7020040162688838676490567586559706784637640897347688714993664 6984192383464661643758973079914910392213017041051211052677339 0 [1048573, 524221, 143743, 12241, 71, 18541, 3967, 131071] 1048574 :=
  checkGrahamMersCut_sound compTree18541 skip_18541_5 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216
    1152921504606846976 62 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ _ _ _ _ h => Bool.noConfusion h) 19 7020040162688838676490567586559706784637640897347688714993664 6984192383464661643758973079914910392213017041051211052677339 0 [1048573, 524221, 143743, 12241, 71, 18541, 3967, 131071] 1048574 kernel_18541_5

private lemma valid_18541_6 :
    StateValid 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216 12769403024100727772629929858814718356624792092672 12704232516279874149265057543488295817116048009289 0 [524221, 143743, 12241, 71, 18541, 3967, 131071] 524222 :=
  checkGrahamMersCut_sound compTree18541 skip_18541_6 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216
    1152921504606846976 62 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by
      intro n d v3 tops H hs
      unfold skip_18541_6 at hs
      cases hm4 : matchState 7542599576577142805769755094929484552699891556434769354948608 7504083847672638293874857128788644901640395804496589893736261 0 [1126627, 524221, 143743, 12241, 18541, 131071, 524287] 1126628 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm4; exact valid_18541_4
      rw [hm4] at hs
      cases hm5 : matchState 7020040162688838676490567586559706784637640897347688714993664 6984192383464661643758973079914910392213017041051211052677339 0 [1048573, 524221, 143743, 12241, 71, 18541, 3967, 131071] 1048574 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm5; exact valid_18541_5
      rw [hm5] at hs
      exact Bool.noConfusion hs) 18 12769403024100727772629929858814718356624792092672 12704232516279874149265057543488295817116048009289 0 [524221, 143743, 12241, 71, 18541, 3967, 131071] 524222 kernel_18541_6

private lemma valid_18541_7 :
    StateValid 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216 21988822026170048289903512521389840541931187942305017224443294400425895502282752 21876519006900707005595943912177703285266543333604453409911129153263704473168397 0 [1163263, 1048573, 783421, 131071, 3967, 18541, 1048447, 1149943] 1163264 :=
  checkGrahamMersCut_sound compTree18541 skip_18541_7 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216
    1152921504606846976 62 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ _ _ _ _ h => Bool.noConfusion h) 17 21988822026170048289903512521389840541931187942305017224443294400425895502282752 21876519006900707005595943912177703285266543333604453409911129153263704473168397 0 [1163263, 1048573, 783421, 131071, 3967, 18541, 1048447, 1149943] 1163264 kernel_18541_7

private lemma valid_18541_8 :
    StateValid 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216 18519426139968338770321207406934372963776741215378104173188981462784802816 18424857796106243522119180528976127822109821275019348739230696229668766991 0 [1126627, 1048447, 143743, 18541, 131071, 783421, 1048573] 1126628 :=
  checkGrahamMersCut_sound compTree18541 skip_18541_8 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216
    1152921504606846976 62 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ _ _ _ _ h => Bool.noConfusion h) 17 18519426139968338770321207406934372963776741215378104173188981462784802816 18424857796106243522119180528976127822109821275019348739230696229668766991 0 [1126627, 1048447, 143743, 18541, 131071, 783421, 1048573] 1126628 kernel_18541_8

private lemma valid_18541_9 :
    StateValid 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216 16437924621053567610889492722473054960267933351006813405302354870272 16353999856302257554735667198616869489289553041973384926182930312933 0 [1048573, 783421, 131071, 3967, 18541, 71, 143743, 1048447] 1048574 :=
  checkGrahamMersCut_sound compTree18541 skip_18541_9 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216
    1152921504606846976 62 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by
      intro n d v3 tops H hs
      unfold skip_18541_9 at hs
      cases hm7 : matchState 21988822026170048289903512521389840541931187942305017224443294400425895502282752 21876519006900707005595943912177703285266543333604453409911129153263704473168397 0 [1163263, 1048573, 783421, 131071, 3967, 18541, 1048447, 1149943] 1163264 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm7; exact valid_18541_7
      rw [hm7] at hs
      cases hm8 : matchState 18519426139968338770321207406934372963776741215378104173188981462784802816 18424857796106243522119180528976127822109821275019348739230696229668766991 0 [1126627, 1048447, 143743, 18541, 131071, 783421, 1048573] 1126628 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm8; exact valid_18541_8
      rw [hm8] at hs
      exact Bool.noConfusion hs) 18 16437924621053567610889492722473054960267933351006813405302354870272 16353999856302257554735667198616869489289553041973384926182930312933 0 [1048573, 783421, 131071, 3967, 18541, 71, 143743, 1048447] 1048574 kernel_18541_9

private lemma valid_18541_10 :
    StateValid 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216 15676456426588459766205811628433524920766615757215812527587328 15596434255223296379685217146175678268741950290512329543277321 0 [1048447, 524287, 143743, 71, 18541, 3967, 131071, 783421] 1048448 :=
  checkGrahamMersCut_sound compTree18541 skip_18541_10 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216
    1152921504606846976 62 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by
      intro n d v3 tops H hs
      unfold skip_18541_10 at hs
      cases hm9 : matchState 16437924621053567610889492722473054960267933351006813405302354870272 16353999856302257554735667198616869489289553041973384926182930312933 0 [1048573, 783421, 131071, 3967, 18541, 71, 143743, 1048447] 1048574 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm9; exact valid_18541_9
      rw [hm9] at hs
      exact Bool.noConfusion hs) 21 15676456426588459766205811628433524920766615757215812527587328 15596434255223296379685217146175678268741950290512329543277321 0 [1048447, 524287, 143743, 71, 18541, 3967, 131071, 783421] 1048448 kernel_18541_10

private lemma valid_18541_11 :
    StateValid 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216 36402844728192079821930468600751155918667776 36217172312361206169474027151787369831707709 0 [391711, 131071, 8191, 3967, 18541, 71, 143743] 391712 :=
  checkGrahamMersCut_sound compTree18541 skip_18541_11 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216
    1152921504606846976 62 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by
      intro n d v3 tops H hs
      unfold skip_18541_11 at hs
      cases hm10 : matchState 15676456426588459766205811628433524920766615757215812527587328 15596434255223296379685217146175678268741950290512329543277321 0 [1048447, 524287, 143743, 71, 18541, 3967, 131071, 783421] 1048448 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm10; exact valid_18541_10
      rw [hm10] at hs
      exact Bool.noConfusion hs) 21 36402844728192079821930468600751155918667776 36217172312361206169474027151787369831707709 0 [391711, 131071, 8191, 3967, 18541, 71, 143743] 391712 kernel_18541_11

private lemma valid_18541_12 :
    StateValid 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216 83504833282928543511676881994468967743380039894851441085897649422336 83078289114835888846196415761471341910868147934230376699499729125757 0 [16248703, 524287, 262111, 18541, 1123, 131071, 391711, 1163263] 16248704 :=
  checkGrahamMersCut_sound compTree18541 skip_18541_12 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216
    1152921504606846976 62 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ _ _ _ _ h => Bool.noConfusion h) 14 83504833282928543511676881994468967743380039894851441085897649422336 83078289114835888846196415761471341910868147934230376699499729125757 0 [16248703, 524287, 262111, 18541, 1123, 131071, 391711, 1163263] 16248704 kernel_18541_12

private lemma valid_18541_13 :
    StateValid 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216 4417330799731244690102330953166490384252628070421233664 4394771043111043442786687572511662337914813786829953079 0 [524221, 126943, 18541, 71, 1123, 131071, 391711] 524222 :=
  checkGrahamMersCut_sound compTree18541 skip_18541_13 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216
    1152921504606846976 62 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ _ _ _ _ h => Bool.noConfusion h) 15 4417330799731244690102330953166490384252628070421233664 4394771043111043442786687572511662337914813786829953079 0 [524221, 126943, 18541, 71, 1123, 131071, 391711] 524222 kernel_18541_13

private lemma valid_18541_14 :
    StateValid 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216 9713794628446878789123412489688788737830032981494594887735335452672 9664176147905350822679260072214646178782275820103015494235527899333 0 [1566847, 126943, 18541, 71, 1123, 131071, 524221, 1048573] 1566848 :=
  checkGrahamMersCut_sound compTree18541 skip_18541_14 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216
    1152921504606846976 62 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ _ _ _ _ h => Bool.noConfusion h) 12 9713794628446878789123412489688788737830032981494594887735335452672 9664176147905350822679260072214646178782275820103015494235527899333 0 [1566847, 126943, 18541, 71, 1123, 131071, 524221, 1048573] 1566848 kernel_18541_14

private lemma valid_18541_15 :
    StateValid 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216 6199576875642614209625574714132314517955815102354915657252864 6167913106962805444743015796829330610316307731452410793290939 0 [1048573, 524221, 131071, 12241, 1123, 71, 18541, 126943] 1048574 :=
  checkGrahamMersCut_sound compTree18541 skip_18541_15 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216
    1152921504606846976 62 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by
      intro n d v3 tops H hs
      unfold skip_18541_15 at hs
      cases hm14 : matchState 9713794628446878789123412489688788737830032981494594887735335452672 9664176147905350822679260072214646178782275820103015494235527899333 0 [1566847, 126943, 18541, 71, 1123, 131071, 524221, 1048573] 1566848 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm14; exact valid_18541_14
      rw [hm14] at hs
      exact Bool.noConfusion hs) 15 6199576875642614209625574714132314517955815102354915657252864 6167913106962805444743015796829330610316307731452410793290939 0 [1048573, 524221, 131071, 12241, 1123, 71, 18541, 126943] 1048574 kernel_18541_15

private lemma valid_18541_16 :
    StateValid 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216 11276986152405963284510893087693229679592731574272 11219422081869141899989246083239077630995335302889 0 [524221, 131071, 12241, 1123, 71, 18541, 126943] 524222 :=
  checkGrahamMersCut_sound compTree18541 skip_18541_16 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216
    1152921504606846976 62 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by
      intro n d v3 tops H hs
      unfold skip_18541_16 at hs
      cases hm15 : matchState 6199576875642614209625574714132314517955815102354915657252864 6167913106962805444743015796829330610316307731452410793290939 0 [1048573, 524221, 131071, 12241, 1123, 71, 18541, 126943] 1048574 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm15; exact valid_18541_15
      rw [hm15] at hs
      exact Bool.noConfusion hs) 18 11276986152405963284510893087693229679592731574272 11219422081869141899989246083239077630995335302889 0 [524221, 131071, 12241, 1123, 71, 18541, 126943] 524222 kernel_18541_16

private lemma valid_18541_17 :
    StateValid 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216 21511852139753698403559738217192772679499776 21402084391638530123725005452355166296266909 0 [262111, 126943, 18541, 71, 1123, 12241, 131071] 262112 :=
  checkGrahamMersCut_sound compTree18541 skip_18541_17 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216
    1152921504606846976 62 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by
      intro n d v3 tops H hs
      unfold skip_18541_17 at hs
      cases hm12 : matchState 83504833282928543511676881994468967743380039894851441085897649422336 83078289114835888846196415761471341910868147934230376699499729125757 0 [16248703, 524287, 262111, 18541, 1123, 131071, 391711, 1163263] 16248704 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm12; exact valid_18541_12
      rw [hm12] at hs
      cases hm13 : matchState 4417330799731244690102330953166490384252628070421233664 4394771043111043442786687572511662337914813786829953079 0 [524221, 126943, 18541, 71, 1123, 131071, 391711] 524222 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm13; exact valid_18541_13
      rw [hm13] at hs
      cases hm16 : matchState 11276986152405963284510893087693229679592731574272 11219422081869141899989246083239077630995335302889 0 [524221, 131071, 12241, 1123, 71, 18541, 126943] 524222 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm16; exact valid_18541_16
      rw [hm16] at hs
      exact Bool.noConfusion hs) 24 21511852139753698403559738217192772679499776 21402084391638530123725005452355166296266909 0 [262111, 126943, 18541, 71, 1123, 12241, 131071] 262112 kernel_18541_17

private lemma valid_18541_18 :
    StateValid 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216 12368798695907022493285164041168631664168063205376 12305634477863636645339135986293452626054112900099 0 [1048447, 131071, 12241, 71, 18541, 126943, 143743] 1048448 :=
  checkGrahamMersCut_sound compTree18541 skip_18541_18 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216
    1152921504606846976 62 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ _ _ _ _ h => Bool.noConfusion h) 15 12368798695907022493285164041168631664168063205376 12305634477863636645339135986293452626054112900099 0 [1048447, 131071, 12241, 71, 18541, 126943, 143743] 1048448 kernel_18541_18

private lemma valid_18541_19 :
    StateValid 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216 13566171948981833218260051693701185915200447971328 13496894195298325919050960185384909101902666277531 0 [1149943, 131071, 12241, 71, 18541, 8191, 126943] 1149944 :=
  checkGrahamMersCut_sound compTree18541 skip_18541_19 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216
    1152921504606846976 62 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ _ _ _ _ h => Bool.noConfusion h) 12 13566171948981833218260051693701185915200447971328 13496894195298325919050960185384909101902666277531 0 [1149943, 131071, 12241, 71, 18541, 8191, 126943] 1149944 kernel_18541_19

private lemma valid_18541_20 :
    StateValid 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216 16886814218457327605350771491274085409534624224886178693985322366777950208 16800567711524137634624952323009543123035994980717466381868399888441289979 0 [1163263, 1048447, 131071, 1123, 18541, 126943, 783421, 1048573] 1163264 :=
  checkGrahamMersCut_sound compTree18541 skip_18541_20 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216
    1152921504606846976 62 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ _ _ _ _ h => Bool.noConfusion h) 17 16886814218457327605350771491274085409534624224886178693985322366777950208 16800567711524137634624952323009543123035994980717466381868399888441289979 0 [1163263, 1048447, 131071, 1123, 18541, 126943, 783421, 1048573] 1163264 kernel_18541_20

private lemma valid_18541_21 :
    StateValid 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216 32148282510404715194478666282097024828440576 31984281007409533645266492481229305695209309 0 [391711, 126943, 8191, 18541, 71, 1123, 131071] 391712 :=
  checkGrahamMersCut_sound compTree18541 skip_18541_21 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216
    1152921504606846976 62 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by
      intro n d v3 tops H hs
      unfold skip_18541_21 at hs
      cases hm20 : matchState 16886814218457327605350771491274085409534624224886178693985322366777950208 16800567711524137634624952323009543123035994980717466381868399888441289979 0 [1163263, 1048447, 131071, 1123, 18541, 126943, 783421, 1048573] 1163264 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm20; exact valid_18541_20
      rw [hm20] at hs
      exact Bool.noConfusion hs) 23 32148282510404715194478666282097024828440576 31984281007409533645266492481229305695209309 0 [391711, 126943, 8191, 18541, 71, 1123, 131071] 391712 kernel_18541_21

private lemma valid_18541_22 :
    StateValid 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216 35256368417172358558007365463666952033533952 35076534892142949964305921437460186376440797 0 [391711, 126943, 8191, 18541, 71, 143743] 391712 :=
  checkGrahamMersCut_sound compTree18541 skip_18541_22 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216
    1152921504606846976 62 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ _ _ _ _ h => Bool.noConfusion h) 18 35256368417172358558007365463666952033533952 35076534892142949964305921437460186376440797 0 [391711, 126943, 8191, 18541, 71, 143743] 391712 kernel_18541_22

private lemma valid_18541_23 :
    StateValid 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216 90005842091057610075788756697948880896 89546974407517149031571544933535658627 0 [143743, 12241, 71, 18541, 8191, 126943] 143744 :=
  checkGrahamMersCut_sound compTree18541 skip_18541_23 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216
    1152921504606846976 62 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by
      intro n d v3 tops H hs
      unfold skip_18541_23 at hs
      cases hm22 : matchState 35256368417172358558007365463666952033533952 35076534892142949964305921437460186376440797 0 [391711, 126943, 8191, 18541, 71, 143743] 391712 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm22; exact valid_18541_22
      rw [hm22] at hs
      exact Bool.noConfusion hs) 18 90005842091057610075788756697948880896 89546974407517149031571544933535658627 0 [143743, 12241, 71, 18541, 8191, 126943] 143744 kernel_18541_23

private lemma valid_18541_24 :
    StateValid 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216 626153732267486713016117241053184 622965809865643189801044537358589 0 [126943, 8191, 18541, 71, 1123, 12241] 126944 :=
  checkGrahamMersCut_sound compTree18541 skip_18541_24 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216
    1152921504606846976 62 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by
      intro n d v3 tops H hs
      unfold skip_18541_24 at hs
      cases hm17 : matchState 21511852139753698403559738217192772679499776 21402084391638530123725005452355166296266909 0 [262111, 126943, 18541, 71, 1123, 12241, 131071] 262112 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm17; exact valid_18541_17
      rw [hm17] at hs
      cases hm18 : matchState 12368798695907022493285164041168631664168063205376 12305634477863636645339135986293452626054112900099 0 [1048447, 131071, 12241, 71, 18541, 126943, 143743] 1048448 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm18; exact valid_18541_18
      rw [hm18] at hs
      cases hm19 : matchState 13566171948981833218260051693701185915200447971328 13496894195298325919050960185384909101902666277531 0 [1149943, 131071, 12241, 71, 18541, 8191, 126943] 1149944 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm19; exact valid_18541_19
      rw [hm19] at hs
      cases hm21 : matchState 32148282510404715194478666282097024828440576 31984281007409533645266492481229305695209309 0 [391711, 126943, 8191, 18541, 71, 1123, 131071] 391712 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm21; exact valid_18541_21
      rw [hm21] at hs
      cases hm23 : matchState 90005842091057610075788756697948880896 89546974407517149031571544933535658627 0 [143743, 12241, 71, 18541, 8191, 126943] 143744 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm23; exact valid_18541_23
      rw [hm23] at hs
      exact Bool.noConfusion hs) 19 626153732267486713016117241053184 622965809865643189801044537358589 0 [126943, 8191, 18541, 71, 1123, 12241] 126944 kernel_18541_24

private lemma valid_18541_25 :
    StateValid 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216 709020056805029068532492726697984 705410888410681558113259848384989 0 [143743, 8191, 3967, 18541, 71, 12241] 143744 :=
  checkGrahamMersCut_sound compTree18541 skip_18541_25 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216
    1152921504606846976 62 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ _ _ _ _ h => Bool.noConfusion h) 14 709020056805029068532492726697984 705410888410681558113259848384989 0 [143743, 8191, 3967, 18541, 71, 12241] 143744 kernel_18541_25

private lemma valid_18541_26 :
    StateValid 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216 16594818631379192220694148948617137028595712 16510102315369782811387934812733150862154901 0 [262111, 97927, 3967, 18541, 71, 1123, 131071] 262112 :=
  checkGrahamMersCut_sound compTree18541 skip_18541_26 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216
    1152921504606846976 62 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ _ _ _ _ h => Bool.noConfusion h) 16 16594818631379192220694148948617137028595712 16510102315369782811387934812733150862154901 0 [262111, 97927, 3967, 18541, 71, 1123, 131071] 262112 kernel_18541_26

private lemma valid_18541_27 :
    StateValid 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216 483031751744788558988548723703808 480571381349998350816089807314421 0 [97927, 8191, 3967, 18541, 71, 1123] 97928 :=
  checkGrahamMersCut_sound compTree18541 skip_18541_27 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216
    1152921504606846976 62 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by
      intro n d v3 tops H hs
      unfold skip_18541_27 at hs
      cases hm26 : matchState 16594818631379192220694148948617137028595712 16510102315369782811387934812733150862154901 0 [262111, 97927, 3967, 18541, 71, 1123, 131071] 262112 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm26; exact valid_18541_26
      rw [hm26] at hs
      exact Bool.noConfusion hs) 17 483031751744788558988548723703808 480571381349998350816089807314421 0 [97927, 8191, 3967, 18541, 71, 1123] 97928 kernel_18541_27

private lemma valid_18541_28 :
    StateValid 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216 35256368417172358558007365463666952033533952 35076404340613044627327244218670394930403767 0 [391711, 131071, 7933, 18541, 71, 143743] 391712 :=
  checkGrahamMersCut_sound compTree18541 skip_18541_28 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216
    1152921504606846976 62 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ _ _ _ _ h => Bool.noConfusion h) 16 35256368417172358558007365463666952033533952 35076404340613044627327244218670394930403767 0 [391711, 131071, 7933, 18541, 71, 143743] 391712 kernel_18541_28

private lemma valid_18541_29 :
    StateValid 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216 467819081828998099000872262434816 465434350903374058970094059507423 0 [97927, 7933, 18541, 71, 1123] 97928 :=
  checkGrahamMersCut_sound compTree18541 skip_18541_29 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216
    1152921504606846976 62 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ _ _ _ _ h => Bool.noConfusion h) 14 467819081828998099000872262434816 465434350903374058970094059507423 0 [97927, 7933, 18541, 71, 1123] 97928 kernel_18541_29

private lemma valid_18541_30 :
    StateValid 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216 390228219301040662511616 388274692819676657313689 0 [7933, 18541, 71, 1123, 6121] 7934 :=
  checkGrahamMersCut_sound compTree18541 skip_18541_30 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216
    1152921504606846976 62 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by
      intro n d v3 tops H hs
      unfold skip_18541_30 at hs
      cases hm28 : matchState 35256368417172358558007365463666952033533952 35076404340613044627327244218670394930403767 0 [391711, 131071, 7933, 18541, 71, 143743] 391712 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm28; exact valid_18541_28
      rw [hm28] at hs
      cases hm29 : matchState 467819081828998099000872262434816 465434350903374058970094059507423 0 [97927, 7933, 18541, 71, 1123] 97928 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm29; exact valid_18541_29
      rw [hm29] at hs
      exact Bool.noConfusion hs) 19 390228219301040662511616 388274692819676657313689 0 [7933, 18541, 71, 1123, 6121] 7934 kernel_18541_30

private lemma valid_18541_31 :
    StateValid 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216 2024703750144 2015658946619 0 [3061, 1123, 31, 71, 18541] 3062 :=
  checkGrahamMersCut_sound compTree18541 skip_18541_31 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216
    1152921504606846976 62 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by
      intro n d v3 tops H hs
      unfold skip_18541_31 at hs
      cases hm3 : matchState 9541622437395882426285838985880086980153848102912 9492919251965308110287006730782139293958739313699 0 [391711, 143743, 71, 18541, 3967, 131071, 262111] 391712 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm3; exact valid_18541_3
      rw [hm3] at hs
      cases hm6 : matchState 12769403024100727772629929858814718356624792092672 12704232516279874149265057543488295817116048009289 0 [524221, 143743, 12241, 71, 18541, 3967, 131071] 524222 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm6; exact valid_18541_6
      rw [hm6] at hs
      cases hm11 : matchState 36402844728192079821930468600751155918667776 36217172312361206169474027151787369831707709 0 [391711, 131071, 8191, 3967, 18541, 71, 143743] 391712 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm11; exact valid_18541_11
      rw [hm11] at hs
      cases hm24 : matchState 626153732267486713016117241053184 622965809865643189801044537358589 0 [126943, 8191, 18541, 71, 1123, 12241] 126944 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm24; exact valid_18541_24
      rw [hm24] at hs
      cases hm25 : matchState 709020056805029068532492726697984 705410888410681558113259848384989 0 [143743, 8191, 3967, 18541, 71, 12241] 143744 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm25; exact valid_18541_25
      rw [hm25] at hs
      cases hm27 : matchState 483031751744788558988548723703808 480571381349998350816089807314421 0 [97927, 8191, 3967, 18541, 71, 1123] 97928 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm27; exact valid_18541_27
      rw [hm27] at hs
      cases hm30 : matchState 390228219301040662511616 388274692819676657313689 0 [7933, 18541, 71, 1123, 6121] 7934 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm30; exact valid_18541_30
      rw [hm30] at hs
      exact Bool.noConfusion hs) 22 2024703750144 2015658946619 0 [3061, 1123, 31, 71, 18541] 3062 kernel_18541_31

private lemma valid_18541_32 :
    StateValid 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216 8534681554944 8493661317311 0 [6737, 18541, 283, 3967] 6738 :=
  checkGrahamMersCut_sound compTree18541 skip_18541_32 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216
    1152921504606846976 62 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ _ _ _ _ h => Bool.noConfusion h) 22 8534681554944 8493661317311 0 [6737, 18541, 283, 3967] 6738 kernel_18541_32

private lemma valid_18541_33 :
    StateValid 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216 1266649088 1260748303 1 [3967, 283, 18541, 1123] 3968 :=
  checkGrahamMersCut_sound compTree18541 skip_18541_33 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216
    1152921504606846976 62 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by
      intro n d v3 tops H hs
      unfold skip_18541_33 at hs
      cases hm32 : matchState 8534681554944 8493661317311 0 [6737, 18541, 283, 3967] 6738 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm32; exact valid_18541_32
      rw [hm32] at hs
      exact Bool.noConfusion hs) 26 1266649088 1260748303 1 [3967, 283, 18541, 1123] 3968 kernel_18541_33

private lemma valid_18541_34 :
    StateValid 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216 1 1 1 [31, 71, 281, 18541] 282 :=
  checkGrahamMersCut_sound compTree18541 skip_18541_34 8841254546391 8796093022208 10193272494237238077587630063616 10141204801825835220769718665216
    1152921504606846976 62 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by
      intro n d v3 tops H hs
      unfold skip_18541_34 at hs
      cases hm31 : matchState 2024703750144 2015658946619 0 [3061, 1123, 31, 71, 18541] 3062 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm31; exact valid_18541_31
      rw [hm31] at hs
      cases hm33 : matchState 1266649088 1260748303 1 [3967, 283, 18541, 1123] 3968 n d v3 tops H
      swap
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchState_eq hm33; exact valid_18541_33
      rw [hm33] at hs
      exact Bool.noConfusion hs) 22 1 1 1 [31, 71, 281, 18541] 282 kernel_18541_34


/- ### Connect `L226` Hypotheses to `checkGrahamMers_sound` -/

private lemma uniq_from_not_sq_dvd {S rem : Finset ℕ} (hsub : rem ⊆ S) {q : ℕ}
    (hq : q.Prime) (hnsq : ¬ q ^ 2 ∣ ∏ r ∈ S, (r + 1)) :
    (∑ p ∈ rem, (p + 1).factorization q) ≤ 1 := by
  have hS_pos : 0 < ∏ r ∈ S, (r + 1) := Finset.prod_pos fun r _ => Nat.succ_pos r
  have hlt2 : (∏ r ∈ S, (r + 1)).factorization q < 2 := by
    by_contra hge; push Not at hge
    exact hnsq ((hq.pow_dvd_iff_le_factorization hS_pos.ne').mpr hge)
  rw [Nat.factorization_prod (fun r _ => Nat.succ_ne_zero r), Finsupp.finsetSum_apply] at hlt2
  have hle := Finset.sum_le_sum_of_subset (f := fun r => (r + 1).factorization q) hsub
  simp only [Nat.succ_eq_add_one] at hlt2
  omega

private lemma not_dvd_rem_of_dvd_erased {S rem : Finset ℕ} {x q : ℕ}
    (hxS : x ∈ S) (hx_not : x ∉ rem) (hsub : rem ⊆ S) (hq : q.Prime)
    (hxq : q ∣ x + 1) (hnsq : ¬ q ^ 2 ∣ ∏ r ∈ S, (r + 1)) :
    ∀ p ∈ rem, ¬ q ∣ p + 1 := by
  intro p hp hqp
  have hS_pos : 0 < ∏ r ∈ S, (r + 1) := Finset.prod_pos fun r _ => Nat.succ_pos r
  have hlt2 : (∏ r ∈ S, (r + 1)).factorization q < 2 := by
    by_contra hge; push Not at hge
    exact hnsq ((hq.pow_dvd_iff_le_factorization hS_pos.ne').mpr hge)
  rw [Nat.factorization_prod (fun r _ => Nat.succ_ne_zero r), Finsupp.finsetSum_apply] at hlt2
  have hne : x ≠ p := fun h => hx_not (h ▸ hp)
  have hpair : ({x, p} : Finset ℕ) ⊆ S := by
    intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl; exact hxS; exact hsub hp
  have hsum := Finset.sum_le_sum_of_subset (f := fun y => (y + 1).factorization q) hpair
  rw [Finset.sum_pair hne] at hsum
  have hv1 : 1 ≤ (x + 1).factorization q := hq.factorization_pos_of_dvd (by omega) hxq
  have hv2 : 1 ≤ (p + 1).factorization q := hq.factorization_pos_of_dvd (by omega) hqp
  simp only [Nat.succ_eq_add_one] at hlt2
  omega

private lemma ratio_bounds_l226 {S rem : Finset ℕ} {q : ℕ}
    (h281 : 281 ∈ S) (hqS : q ∈ S) (hqne : q ≠ 281) (hrem_eq : rem = (S.erase 281).erase q)
    (hSpos : ∀ r ∈ S, 0 < r)
    (hlo : 257 * 8631514233 * (∏ r ∈ S, r) * 2 ^ 424 ≤ 2 ^ 41 * (∏ r ∈ S, (r + 1)) * (2 ^ 424 + 1))
    (hhi : 2 ^ 41 * (∏ r ∈ S, (r + 1)) < 257 * 8631514233 * (∏ r ∈ S, r)) :
    (((257 * 8631514233 * 281 * q : ℕ) : ℚ) / ((2 ^ 41 * 282 * (q + 1) : ℕ) : ℚ)) *
      ((2 : ℚ) ^ 100 / ((2 : ℚ) ^ 100 + 1)) ≤ ∏ r ∈ rem, (((r : ℚ) + 1) / (r : ℚ)) ∧
    (∏ r ∈ rem, (((r : ℚ) + 1) / (r : ℚ))) <
      (((257 * 8631514233 * 281 * q : ℕ) : ℚ) / ((2 ^ 41 * 282 * (q + 1) : ℕ) : ℚ)) := by
  have hqe : q ∈ S.erase 281 := Finset.mem_erase.mpr ⟨hqne, hqS⟩
  have hS_succ : ∏ r ∈ S, (r + 1) = 282 * (q + 1) * ∏ r ∈ rem, (r + 1) := by
    rw [hrem_eq, ← Finset.mul_prod_erase S (fun r => r + 1) h281,
        ← Finset.mul_prod_erase (S.erase 281) (fun r => r + 1) hqe]
    ring
  have hS_id : ∏ r ∈ S, r = 281 * q * ∏ r ∈ rem, r := by
    rw [hrem_eq, ← Finset.mul_prod_erase S (fun r => r) h281,
        ← Finset.mul_prod_erase (S.erase 281) (fun r => r) hqe]
    ring
  have hrem_sub : rem ⊆ S := by
    rw [hrem_eq]; exact (Finset.erase_subset q _).trans (Finset.erase_subset 281 S)
  have hP_pos : (0 : ℚ) < ∏ r ∈ rem, (r : ℚ) :=
    Finset.prod_pos fun r hr => Nat.cast_pos.mpr (hSpos r (hrem_sub hr))
  have hq_pos : 0 < q := hSpos q hqS
  have hD_pos : (0 : ℚ) < ((2 ^ 41 * 282 * (q + 1) : ℕ) : ℚ) := by positivity
  have hprod_div : ∏ r ∈ rem, (((r : ℚ) + 1) / (r : ℚ)) =
      (∏ r ∈ rem, ((r : ℚ) + 1)) / (∏ r ∈ rem, (r : ℚ)) := by
    rw [Finset.prod_div_distrib]
  rw [hprod_div]
  constructor
  · have hloQ : ((257 * 8631514233 * 281 * q : ℕ) : ℚ) * (∏ r ∈ rem, (r : ℚ)) * (2 : ℚ) ^ 424 ≤
        ((2 ^ 41 * 282 * (q + 1) : ℕ) : ℚ) * (∏ r ∈ rem, ((r : ℚ) + 1)) * ((2 : ℚ) ^ 424 + 1) := by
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
    have hstep : (((257 * 8631514233 * 281 * q : ℕ) : ℚ) / ((2 ^ 41 * 282 * (q + 1) : ℕ) : ℚ)) *
        ((2 : ℚ) ^ 424 / ((2 : ℚ) ^ 424 + 1)) ≤ (∏ r ∈ rem, ((r : ℚ) + 1)) / (∏ r ∈ rem, (r : ℚ)) := by
      rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hD_pos (by positivity)) hP_pos]
      linarith
    exact (mul_le_mul_of_nonneg_left h424 (by positivity)).trans hstep
  · have hhiQ : ((2 ^ 41 * 282 * (q + 1) : ℕ) : ℚ) * (∏ r ∈ rem, ((r : ℚ) + 1)) <
        ((257 * 8631514233 * 281 * q : ℕ) : ℚ) * (∏ r ∈ rem, (r : ℚ)) := by
      have h : ((2 ^ 41 * (∏ r ∈ S, (r + 1)) : ℕ) : ℚ) <
          ((257 * 8631514233 * (∏ r ∈ S, r) : ℕ) : ℚ) := by exact_mod_cast hhi
      rw [hS_succ, hS_id] at h
      push_cast at h ⊢
      linarith
    rw [div_lt_div_iff₀ hP_pos hD_pos]
    linarith

set_option maxHeartbeats 800000 in
theorem solve_H2 :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1.H2 := by
  classical
  intro S hS h281 hcl hsq hsp hv3 ⟨q, hqS, _, hq_cases⟩ hlo hhi
  have hSpos : ∀ r ∈ S, 0 < r := fun r hr => (hS r hr).1.pos
  have h281_v3 : (281 + 1 : ℕ).factorization 3 = 1 := by
    have : (282 : ℕ) = 3 * 94 := by decide
    rw [show 281 + 1 = 282 by decide, this, Nat.factorization_mul (by decide) (by decide),
        Finsupp.add_apply, Nat.prime_three.factorization, Finsupp.single_apply,
        Nat.factorization_eq_zero_of_not_dvd (by decide)]
    simp
  rcases hq_cases with rfl | rfl
  · -- Case q = 7873
    let rem := (S.erase 281).erase 7873
    have hrem_sub : rem ⊆ S := (Finset.erase_subset 7873 _).trans (Finset.erase_subset 281 S)
    have h281_not : 281 ∉ rem := fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase h)).1 rfl
    have h7873_not : 7873 ∉ rem := Finset.notMem_erase 7873 _
    have hrem_spec : ∀ p ∈ rem, p.Prime ∧ 5 ≤ p ∧ 282 ≤ p := by
      intro p hp
      have hpS := hrem_sub hp
      have hpne281 : p ≠ 281 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hp)).1
      have hge := (hS p hpS).2.1
      exact ⟨(hS p hpS).1, by omega, by omega⟩
    have hno47 := not_dvd_rem_of_dvd_erased h281 h281_not hrem_sub (by norm_num) (by decide : 47 ∣ 281 + 1)
      (hsp 47 (by decide)).2
    have hno31 := not_dvd_rem_of_dvd_erased hqS h7873_not hrem_sub (by norm_num) (by decide : 31 ∣ 7873 + 1)
      (hsp 31 (by decide)).2
    have hno127 := not_dvd_rem_of_dvd_erased hqS h7873_not hrem_sub (by norm_num) (by decide : 127 ∣ 7873 + 1)
      (hsp 127 (by decide)).2
    have hdisj : Disjoint ([71, 73, 281, 7873] : List ℕ).toFinset rem := by
      rw [Finset.disjoint_left]; intro x hx hxr
      simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · have := (hrem_spec 71 hxr).2.2; omega
      · have := (hrem_spec 73 hxr).2.2; omega
      · exact h281_not hxr
      · exact h7873_not hxr
    have huniq : ∀ x ∈ ([71, 73, 281, 7873] : List ℕ).toFinset ∪ rem,
        (∑ p ∈ rem, (p + 1).factorization x) ≤ 1 := by
      intro x hx
      rcases Finset.mem_union.mp hx with hxt | hxr
      · simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hxt
        rcases hxt with rfl | rfl | rfl | rfl
        · exact uniq_from_not_sq_dvd hrem_sub (by norm_num) (hsp 71 (by decide)).2
        · exact uniq_from_not_sq_dvd hrem_sub (by norm_num) (hsp 73 (by decide)).2
        · exact uniq_from_not_sq_dvd hrem_sub (by norm_num) (hsq 281 h281)
        · exact uniq_from_not_sq_dvd hrem_sub (by norm_num) (hsq 7873 hqS)
      · exact uniq_from_not_sq_dvd hrem_sub (hrem_spec x hxr).1 (hsq x (hrem_sub hxr))
    have hclosed : ∀ p ∈ rem, ∀ l : ℕ, l.Prime → 3 < l → l ∣ p + 1 →
        l ∈ ([71, 73, 281, 7873] : List ℕ).toFinset ∪ rem := by
      intro p hp l hlpr hl3 hld
      rcases hcl p (hrem_sub hp) l hlpr hld with hconst | hlS
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hconst
        rcases hconst with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · omega
        · omega
        · exact absurd hld (hno31 p hp)
        · exact absurd hld (hno47 p hp)
        · exact Finset.mem_union_left _ (by decide)
        · exact Finset.mem_union_left _ (by decide)
        · exact absurd hld (hno127 p hp)
      · by_cases h1 : l = 281
        · subst h1; exact Finset.mem_union_left _ (by decide)
        · by_cases h2 : l = 7873
          · subst h2; exact Finset.mem_union_left _ (by decide)
          · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hlS⟩⟩)
    have hv3' : (∑ p ∈ rem, (p + 1).factorization 3) ≤ 1 := by
      have hsub1 : rem ⊆ S.erase 281 := Finset.erase_subset 7873 _
      have hs1 := Finset.sum_le_sum_of_subset (f := fun p => (p + 1).factorization 3) hsub1
      have hs2 := Finset.sum_erase_add S (fun p => (p + 1).factorization 3) h281
      omega
    obtain ⟨hlb, hub⟩ := ratio_bounds_l226 h281 hqS (by decide) rfl hSpos hlo hhi
    have hlo_cmp : ((2488410069705883409662869504 : ℚ) / (2475880078570769345891270656 : ℚ)) ≤
        (((257 * 8631514233 * 281 * 7873 : ℕ) : ℚ) / ((2 ^ 41 * 282 * (7873 + 1) : ℕ) : ℚ)) *
          ((2 : ℚ) ^ 100 / ((2 : ℚ) ^ 100 + 1)) := by
      norm_num
    have hhi_eq : (((257 * 8631514233 * 281 * 7873 : ℕ) : ℚ) / ((2 ^ 41 * 282 * (7873 + 1) : ℕ) : ℚ)) =
        (8840608493109 : ℚ) / (8796093022208 : ℚ) := by
      norm_num
    exact valid_7873_0 rem Nat.zero_lt_one Nat.zero_lt_one (by norm_num)
      (by decide) hdisj
      (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl | rfl | rfl <;> norm_num)
      hrem_spec huniq hclosed hv3'
      (by simpa using hlo_cmp.trans hlb) (by rw [hhi_eq] at hub; simpa using hub)
  · -- Case q = 18541
    let rem := (S.erase 281).erase 18541
    have hrem_sub : rem ⊆ S := (Finset.erase_subset 18541 _).trans (Finset.erase_subset 281 S)
    have h281_not : 281 ∉ rem := fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase h)).1 rfl
    have h18541_not : 18541 ∉ rem := Finset.notMem_erase 18541 _
    have hrem_spec : ∀ p ∈ rem, p.Prime ∧ 5 ≤ p ∧ 282 ≤ p := by
      intro p hp
      have hpS := hrem_sub hp
      have hpne281 : p ≠ 281 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hp)).1
      have hge := (hS p hpS).2.1
      exact ⟨(hS p hpS).1, by omega, by omega⟩
    have hno47 := not_dvd_rem_of_dvd_erased h281 h281_not hrem_sub (by norm_num) (by decide : 47 ∣ 281 + 1)
      (hsp 47 (by decide)).2
    have hno73 := not_dvd_rem_of_dvd_erased hqS h18541_not hrem_sub (by norm_num) (by decide : 73 ∣ 18541 + 1)
      (hsp 73 (by decide)).2
    have hno127 := not_dvd_rem_of_dvd_erased hqS h18541_not hrem_sub (by norm_num) (by decide : 127 ∣ 18541 + 1)
      (hsp 127 (by decide)).2
    have hdisj : Disjoint ([31, 71, 281, 18541] : List ℕ).toFinset rem := by
      rw [Finset.disjoint_left]; intro x hx hxr
      simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · have := (hrem_spec 31 hxr).2.2; omega
      · have := (hrem_spec 71 hxr).2.2; omega
      · exact h281_not hxr
      · exact h18541_not hxr
    have huniq : ∀ x ∈ ([31, 71, 281, 18541] : List ℕ).toFinset ∪ rem,
        (∑ p ∈ rem, (p + 1).factorization x) ≤ 1 := by
      intro x hx
      rcases Finset.mem_union.mp hx with hxt | hxr
      · simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hxt
        rcases hxt with rfl | rfl | rfl | rfl
        · exact uniq_from_not_sq_dvd hrem_sub (by norm_num) (hsp 31 (by decide)).2
        · exact uniq_from_not_sq_dvd hrem_sub (by norm_num) (hsp 71 (by decide)).2
        · exact uniq_from_not_sq_dvd hrem_sub (by norm_num) (hsq 281 h281)
        · exact uniq_from_not_sq_dvd hrem_sub (by norm_num) (hsq 18541 hqS)
      · exact uniq_from_not_sq_dvd hrem_sub (hrem_spec x hxr).1 (hsq x (hrem_sub hxr))
    have hclosed : ∀ p ∈ rem, ∀ l : ℕ, l.Prime → 3 < l → l ∣ p + 1 →
        l ∈ ([31, 71, 281, 18541] : List ℕ).toFinset ∪ rem := by
      intro p hp l hlpr hl3 hld
      rcases hcl p (hrem_sub hp) l hlpr hld with hconst | hlS
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hconst
        rcases hconst with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · omega
        · omega
        · exact Finset.mem_union_left _ (by decide)
        · exact absurd hld (hno47 p hp)
        · exact Finset.mem_union_left _ (by decide)
        · exact absurd hld (hno73 p hp)
        · exact absurd hld (hno127 p hp)
      · by_cases h1 : l = 281
        · subst h1; exact Finset.mem_union_left _ (by decide)
        · by_cases h2 : l = 18541
          · subst h2; exact Finset.mem_union_left _ (by decide)
          · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hlS⟩⟩)
    have hv3' : (∑ p ∈ rem, (p + 1).factorization 3) ≤ 1 := by
      have hsub1 : rem ⊆ S.erase 281 := Finset.erase_subset 18541 _
      have hs1 := Finset.sum_le_sum_of_subset (f := fun p => (p + 1).factorization 3) hsub1
      have hs2 := Finset.sum_erase_add S (fun p => (p + 1).factorization 3) h281
      omega
    obtain ⟨hlb, hub⟩ := ratio_bounds_l226 h281 hqS (by decide) rfl hSpos hlo hhi
    have hlo_cmp : ((10193272494237238077587630063616 : ℚ) / (10141204801825835220769718665216 : ℚ)) ≤
        (((257 * 8631514233 * 281 * 18541 : ℕ) : ℚ) / ((2 ^ 41 * 282 * (18541 + 1) : ℕ) : ℚ)) *
          ((2 : ℚ) ^ 100 / ((2 : ℚ) ^ 100 + 1)) := by
      norm_num
    have hhi_eq : (((257 * 8631514233 * 281 * 18541 : ℕ) : ℚ) / ((2 ^ 41 * 282 * (18541 + 1) : ℕ) : ℚ)) =
        (8841254546391 : ℚ) / (8796093022208 : ℚ) := by
      norm_num
    exact valid_18541_34 rem Nat.zero_lt_one Nat.zero_lt_one (by norm_num)
      (by decide) hdisj
      (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl | rfl | rfl <;> norm_num)
      hrem_spec huniq hclosed hv3'
      (by simpa using hlo_cmp.trans hlb) (by rw [hhi_eq] at hub; simpa using hub)

end OMA.P_L226

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1.H2 :=
  OMA.P_L226.solve_H2
