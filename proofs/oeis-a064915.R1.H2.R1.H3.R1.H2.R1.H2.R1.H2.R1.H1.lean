import OMAReductions.R_oeis_a064915_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib

namespace Cert064915

private theorem pr_7 : Nat.Prime 7 := by norm_num
private theorem pr_11 : Nat.Prime 11 := by norm_num
private theorem pr_13 : Nat.Prime 13 := by norm_num
private theorem pr_17 : Nat.Prime 17 := by norm_num
private theorem pr_19 : Nat.Prime 19 := by norm_num
private theorem pr_23 : Nat.Prime 23 := by norm_num
private theorem pr_29 : Nat.Prime 29 := by norm_num
private theorem pr_37 : Nat.Prime 37 := by norm_num
private theorem pr_41 : Nat.Prime 41 := by norm_num
private theorem pr_43 : Nat.Prime 43 := by norm_num
private theorem pr_13697 : Nat.Prime 13697 := by norm_num
private theorem pr_14851 : Nat.Prime 14851 := by norm_num
private theorem pr_15053 : Nat.Prime 15053 := by norm_num
private theorem pr_15061 : Nat.Prime 15061 := by norm_num
private theorem pr_15077 : Nat.Prime 15077 := by norm_num
private theorem pr_15107 : Nat.Prime 15107 := by norm_num
private theorem pr_15121 : Nat.Prime 15121 := by norm_num
private theorem pr_15137 : Nat.Prime 15137 := by norm_num
private theorem pr_15227 : Nat.Prime 15227 := by norm_num
private theorem pr_15241 : Nat.Prime 15241 := by norm_num
private theorem pr_15287 : Nat.Prime 15287 := by norm_num
private theorem pr_15359 : Nat.Prime 15359 := by norm_num
private theorem pr_15361 : Nat.Prime 15361 := by norm_num
private theorem pr_15377 : Nat.Prime 15377 := by norm_num
private theorem pr_15383 : Nat.Prime 15383 := by norm_num
private theorem pr_15391 : Nat.Prime 15391 := by norm_num
private theorem pr_15427 : Nat.Prime 15427 := by norm_num
private theorem pr_15467 : Nat.Prime 15467 := by norm_num
private theorem pr_15497 : Nat.Prime 15497 := by norm_num
private theorem pr_15511 : Nat.Prime 15511 := by norm_num
private theorem pr_15527 : Nat.Prime 15527 := by norm_num
private theorem pr_15559 : Nat.Prime 15559 := by norm_num
private theorem pr_15647 : Nat.Prime 15647 := by norm_num
private theorem pr_15661 : Nat.Prime 15661 := by norm_num
private theorem pr_15667 : Nat.Prime 15667 := by norm_num
private theorem pr_15683 : Nat.Prime 15683 := by norm_num
private theorem pr_15737 : Nat.Prime 15737 := by norm_num
private theorem pr_15767 : Nat.Prime 15767 := by norm_num
private theorem pr_15787 : Nat.Prime 15787 := by norm_num
private theorem pr_15797 : Nat.Prime 15797 := by norm_num
private theorem pr_15887 : Nat.Prime 15887 := by norm_num
private theorem pr_15913 : Nat.Prime 15913 := by norm_num
private theorem pr_16007 : Nat.Prime 16007 := by norm_num
private theorem pr_16067 : Nat.Prime 16067 := by norm_num
private theorem pr_16073 : Nat.Prime 16073 := by norm_num
private theorem pr_16097 : Nat.Prime 16097 := by norm_num
private theorem pr_16103 : Nat.Prime 16103 := by norm_num
private theorem pr_16111 : Nat.Prime 16111 := by norm_num
private theorem pr_16127 : Nat.Prime 16127 := by norm_num
private theorem pr_16141 : Nat.Prime 16141 := by norm_num
private theorem pr_16187 : Nat.Prime 16187 := by norm_num
private theorem pr_16189 : Nat.Prime 16189 := by norm_num
private theorem pr_16217 : Nat.Prime 16217 := by norm_num
private theorem pr_16223 : Nat.Prime 16223 := by norm_num
private theorem pr_16229 : Nat.Prime 16229 := by norm_num
private theorem pr_16369 : Nat.Prime 16369 := by norm_num
private theorem pr_16381 : Nat.Prime 16381 := by norm_num
private theorem pr_16417 : Nat.Prime 16417 := by norm_num
private theorem pr_16427 : Nat.Prime 16427 := by norm_num
private theorem pr_16433 : Nat.Prime 16433 := by norm_num
private theorem pr_16487 : Nat.Prime 16487 := by norm_num
private theorem pr_16547 : Nat.Prime 16547 := by norm_num
private theorem pr_16561 : Nat.Prime 16561 := by norm_num
private theorem pr_16573 : Nat.Prime 16573 := by norm_num
private theorem pr_16607 : Nat.Prime 16607 := by norm_num
private theorem pr_16651 : Nat.Prime 16651 := by norm_num
private theorem pr_16657 : Nat.Prime 16657 := by norm_num
private theorem pr_16673 : Nat.Prime 16673 := by norm_num
private theorem pr_16703 : Nat.Prime 16703 := by norm_num
private theorem pr_16763 : Nat.Prime 16763 := by norm_num
private theorem pr_16787 : Nat.Prime 16787 := by norm_num
private theorem pr_16937 : Nat.Prime 16937 := by norm_num
private theorem pr_16981 : Nat.Prime 16981 := by norm_num
private theorem pr_17027 : Nat.Prime 17027 := by norm_num
private theorem pr_17041 : Nat.Prime 17041 := by norm_num
private theorem pr_17077 : Nat.Prime 17077 := by norm_num
private theorem pr_17117 : Nat.Prime 17117 := by norm_num
private theorem pr_17207 : Nat.Prime 17207 := by norm_num
private theorem pr_17327 : Nat.Prime 17327 := by norm_num
private theorem pr_17341 : Nat.Prime 17341 := by norm_num
private theorem pr_17387 : Nat.Prime 17387 := by norm_num
private theorem pr_17417 : Nat.Prime 17417 := by norm_num
private theorem pr_17477 : Nat.Prime 17477 := by norm_num
private theorem pr_17491 : Nat.Prime 17491 := by norm_num
private theorem pr_17573 : Nat.Prime 17573 := by norm_num
private theorem pr_17581 : Nat.Prime 17581 := by norm_num
private theorem pr_17597 : Nat.Prime 17597 := by norm_num
private theorem pr_17627 : Nat.Prime 17627 := by norm_num
private theorem pr_17657 : Nat.Prime 17657 := by norm_num
private theorem pr_17737 : Nat.Prime 17737 := by norm_num
private theorem pr_17747 : Nat.Prime 17747 := by norm_num
private theorem pr_17807 : Nat.Prime 17807 := by norm_num
private theorem pr_17837 : Nat.Prime 17837 := by norm_num
private theorem pr_17903 : Nat.Prime 17903 := by norm_num
private theorem pr_17911 : Nat.Prime 17911 := by norm_num
private theorem pr_17957 : Nat.Prime 17957 := by norm_num
private theorem pr_17971 : Nat.Prime 17971 := by norm_num
private theorem pr_17977 : Nat.Prime 17977 := by norm_num
private theorem pr_17987 : Nat.Prime 17987 := by norm_num
private theorem pr_18043 : Nat.Prime 18043 := by norm_num
private theorem pr_18047 : Nat.Prime 18047 := by norm_num
private theorem pr_18077 : Nat.Prime 18077 := by norm_num
private theorem pr_18121 : Nat.Prime 18121 := by norm_num
private theorem pr_18143 : Nat.Prime 18143 := by norm_num
private theorem pr_18181 : Nat.Prime 18181 := by norm_num
private theorem pr_18211 : Nat.Prime 18211 := by norm_num
private theorem pr_18233 : Nat.Prime 18233 := by norm_num
private theorem pr_18257 : Nat.Prime 18257 := by norm_num
private theorem pr_18287 : Nat.Prime 18287 := by norm_num
private theorem pr_18301 : Nat.Prime 18301 := by norm_num
private theorem pr_18413 : Nat.Prime 18413 := by norm_num
private theorem pr_18433 : Nat.Prime 18433 := by norm_num
private theorem pr_18439 : Nat.Prime 18439 := by norm_num
private theorem pr_18451 : Nat.Prime 18451 := by norm_num
private theorem pr_18481 : Nat.Prime 18481 := by norm_num
private theorem pr_18541 : Nat.Prime 18541 := by norm_num
private theorem pr_18587 : Nat.Prime 18587 := by norm_num
private theorem pr_18617 : Nat.Prime 18617 := by norm_num
private theorem pr_18637 : Nat.Prime 18637 := by norm_num
private theorem pr_18661 : Nat.Prime 18661 := by norm_num
private theorem pr_18691 : Nat.Prime 18691 := by norm_num
private theorem pr_18713 : Nat.Prime 18713 := by norm_num
private theorem pr_18773 : Nat.Prime 18773 := by norm_num
private theorem pr_18797 : Nat.Prime 18797 := by norm_num
private theorem pr_18803 : Nat.Prime 18803 := by norm_num
private theorem pr_18899 : Nat.Prime 18899 := by norm_num
private theorem pr_18917 : Nat.Prime 18917 := by norm_num
private theorem pr_18947 : Nat.Prime 18947 := by norm_num
private theorem pr_18959 : Nat.Prime 18959 := by norm_num
private theorem pr_19013 : Nat.Prime 19013 := by norm_num
private theorem pr_19037 : Nat.Prime 19037 := by norm_num
private theorem pr_19051 : Nat.Prime 19051 := by norm_num
private theorem pr_19073 : Nat.Prime 19073 := by norm_num
private theorem pr_19081 : Nat.Prime 19081 := by norm_num
private theorem pr_19141 : Nat.Prime 19141 := by norm_num
private theorem pr_19157 : Nat.Prime 19157 := by norm_num
private theorem pr_19417 : Nat.Prime 19417 := by norm_num
private theorem pr_19427 : Nat.Prime 19427 := by norm_num
private theorem pr_19441 : Nat.Prime 19441 := by norm_num
private theorem pr_19457 : Nat.Prime 19457 := by norm_num
private theorem pr_19463 : Nat.Prime 19463 := by norm_num
private theorem pr_19471 : Nat.Prime 19471 := by norm_num
private theorem pr_19477 : Nat.Prime 19477 := by norm_num
private theorem pr_19553 : Nat.Prime 19553 := by norm_num
private theorem pr_19577 : Nat.Prime 19577 := by norm_num
private theorem pr_19603 : Nat.Prime 19603 := by norm_num
private theorem pr_19681 : Nat.Prime 19681 := by norm_num
private theorem pr_19697 : Nat.Prime 19697 := by norm_num
private theorem pr_19727 : Nat.Prime 19727 := by norm_num
private theorem pr_19861 : Nat.Prime 19861 := by norm_num
private theorem pr_19891 : Nat.Prime 19891 := by norm_num
private theorem pr_19937 : Nat.Prime 19937 := by norm_num
private theorem pr_19979 : Nat.Prime 19979 := by norm_num
private theorem pr_19997 : Nat.Prime 19997 := by norm_num
private theorem pr_20011 : Nat.Prime 20011 := by norm_num
private theorem pr_20071 : Nat.Prime 20071 := by norm_num
private theorem pr_20107 : Nat.Prime 20107 := by norm_num
private theorem pr_20117 : Nat.Prime 20117 := by norm_num
private theorem pr_20123 : Nat.Prime 20123 := by norm_num
private theorem pr_20147 : Nat.Prime 20147 := by norm_num
private theorem pr_20177 : Nat.Prime 20177 := by norm_num
private theorem pr_20297 : Nat.Prime 20297 := by norm_num
private theorem pr_20327 : Nat.Prime 20327 := by norm_num
private theorem pr_20341 : Nat.Prime 20341 := by norm_num
private theorem pr_20357 : Nat.Prime 20357 := by norm_num
private theorem pr_20393 : Nat.Prime 20393 := by norm_num
private theorem pr_20477 : Nat.Prime 20477 := by norm_num
private theorem pr_20483 : Nat.Prime 20483 := by norm_num
private theorem pr_20507 : Nat.Prime 20507 := by norm_num
private theorem pr_20549 : Nat.Prime 20549 := by norm_num
private theorem pr_20627 : Nat.Prime 20627 := by norm_num
private theorem pr_20641 : Nat.Prime 20641 := by norm_num
private theorem pr_20663 : Nat.Prime 20663 := by norm_num
private theorem pr_20693 : Nat.Prime 20693 := by norm_num
private theorem pr_20717 : Nat.Prime 20717 := by norm_num
private theorem pr_20731 : Nat.Prime 20731 := by norm_num
private theorem pr_20747 : Nat.Prime 20747 := by norm_num
private theorem pr_20749 : Nat.Prime 20749 := by norm_num
private theorem pr_20753 : Nat.Prime 20753 := by norm_num
private theorem pr_20807 : Nat.Prime 20807 := by norm_num
private theorem pr_20873 : Nat.Prime 20873 := by norm_num
private theorem pr_20897 : Nat.Prime 20897 := by norm_num
private theorem pr_20939 : Nat.Prime 20939 := by norm_num
private theorem pr_21001 : Nat.Prime 21001 := by norm_num
private theorem pr_21017 : Nat.Prime 21017 := by norm_num
private theorem pr_21061 : Nat.Prime 21061 := by norm_num
private theorem pr_21107 : Nat.Prime 21107 := by norm_num
private theorem pr_21143 : Nat.Prime 21143 := by norm_num
private theorem pr_21227 : Nat.Prime 21227 := by norm_num
private theorem pr_21317 : Nat.Prime 21317 := by norm_num
private theorem pr_21347 : Nat.Prime 21347 := by norm_num
private theorem pr_21377 : Nat.Prime 21377 := by norm_num
private theorem pr_21397 : Nat.Prime 21397 := by norm_num
private theorem pr_21407 : Nat.Prime 21407 := by norm_num
private theorem pr_21467 : Nat.Prime 21467 := by norm_num
private theorem pr_21481 : Nat.Prime 21481 := by norm_num
private theorem pr_21529 : Nat.Prime 21529 := by norm_num
private theorem pr_21557 : Nat.Prime 21557 := by norm_num
private theorem pr_21587 : Nat.Prime 21587 := by norm_num
private theorem pr_21601 : Nat.Prime 21601 := by norm_num
private theorem pr_21617 : Nat.Prime 21617 := by norm_num
private theorem pr_21647 : Nat.Prime 21647 := by norm_num
private theorem pr_21661 : Nat.Prime 21661 := by norm_num
private theorem pr_21673 : Nat.Prime 21673 := by norm_num
private theorem pr_21713 : Nat.Prime 21713 := by norm_num
private theorem pr_21727 : Nat.Prime 21727 := by norm_num
private theorem pr_21737 : Nat.Prime 21737 := by norm_num
private theorem pr_21751 : Nat.Prime 21751 := by norm_num
private theorem pr_21767 : Nat.Prime 21767 := by norm_num
private theorem pr_21803 : Nat.Prime 21803 := by norm_num
private theorem pr_21977 : Nat.Prime 21977 := by norm_num
private theorem pr_21991 : Nat.Prime 21991 := by norm_num
private theorem pr_22027 : Nat.Prime 22027 := by norm_num
private theorem pr_22037 : Nat.Prime 22037 := by norm_num
private theorem pr_22067 : Nat.Prime 22067 := by norm_num
private theorem pr_22079 : Nat.Prime 22079 := by norm_num
private theorem pr_22133 : Nat.Prime 22133 := by norm_num
private theorem pr_22157 : Nat.Prime 22157 := by norm_num
private theorem pr_22247 : Nat.Prime 22247 := by norm_num
private theorem pr_22277 : Nat.Prime 22277 := by norm_num
private theorem pr_22291 : Nat.Prime 22291 := by norm_num
private theorem pr_22307 : Nat.Prime 22307 := by norm_num
private theorem pr_22367 : Nat.Prime 22367 := by norm_num
private theorem pr_22381 : Nat.Prime 22381 := by norm_num
private theorem pr_22397 : Nat.Prime 22397 := by norm_num
private theorem pr_22409 : Nat.Prime 22409 := by norm_num
private theorem pr_22637 : Nat.Prime 22637 := by norm_num
private theorem pr_22651 : Nat.Prime 22651 := by norm_num
private theorem pr_22697 : Nat.Prime 22697 := by norm_num
private theorem pr_22727 : Nat.Prime 22727 := by norm_num
private theorem pr_22787 : Nat.Prime 22787 := by norm_num
private theorem pr_22817 : Nat.Prime 22817 := by norm_num
private theorem pr_22853 : Nat.Prime 22853 := by norm_num
private theorem pr_22877 : Nat.Prime 22877 := by norm_num
private theorem pr_22907 : Nat.Prime 22907 := by norm_num
private theorem pr_22937 : Nat.Prime 22937 := by norm_num
private theorem pr_23011 : Nat.Prime 23011 := by norm_num
private theorem pr_23027 : Nat.Prime 23027 := by norm_num
private theorem pr_23041 : Nat.Prime 23041 := by norm_num
private theorem pr_23053 : Nat.Prime 23053 := by norm_num
private theorem pr_23057 : Nat.Prime 23057 := by norm_num
private theorem pr_23071 : Nat.Prime 23071 := by norm_num
private theorem pr_23087 : Nat.Prime 23087 := by norm_num
private theorem pr_23117 : Nat.Prime 23117 := by norm_num
private theorem pr_23167 : Nat.Prime 23167 := by norm_num
private theorem pr_23227 : Nat.Prime 23227 := by norm_num
private theorem pr_23297 : Nat.Prime 23297 := by norm_num
private theorem pr_23311 : Nat.Prime 23311 := by norm_num
private theorem pr_23327 : Nat.Prime 23327 := by norm_num
private theorem pr_23357 : Nat.Prime 23357 := by norm_num
private theorem pr_23417 : Nat.Prime 23417 := by norm_num
private theorem pr_23447 : Nat.Prime 23447 := by norm_num
private theorem pr_23497 : Nat.Prime 23497 := by norm_num
private theorem pr_23537 : Nat.Prime 23537 := by norm_num
private theorem pr_23567 : Nat.Prime 23567 := by norm_num
private theorem pr_23581 : Nat.Prime 23581 := by norm_num
private theorem pr_23603 : Nat.Prime 23603 := by norm_num
private theorem pr_23627 : Nat.Prime 23627 := by norm_num
private theorem pr_23633 : Nat.Prime 23633 := by norm_num
private theorem pr_23671 : Nat.Prime 23671 := by norm_num
private theorem pr_23687 : Nat.Prime 23687 := by norm_num
private theorem pr_23747 : Nat.Prime 23747 := by norm_num
private theorem pr_23957 : Nat.Prime 23957 := by norm_num

private def P (n : ℕ) : Prop := (¬ 7 ∣ n) → ∃ q : ℕ, q.Prime ∧ (30*n-q*49).Prime
private theorem at_513 : P 513 := by intro _; exact ⟨11, pr_11, pr_14851⟩
private theorem at_514 : P 514 := by intro _; exact ⟨7, pr_7, pr_15077⟩
private theorem at_515 : P 515 := by intro _; exact ⟨7, pr_7, pr_15107⟩
private theorem at_516 : P 516 := by intro _; exact ⟨7, pr_7, pr_15137⟩
private theorem at_517 : P 517 := by intro _; exact ⟨37, pr_37, pr_13697⟩
private theorem at_518 : P 518 := by intro h; exact False.elim (h (by decide))
private theorem at_519 : P 519 := by intro _; exact ⟨7, pr_7, pr_15227⟩
private theorem at_520 : P 520 := by intro _; exact ⟨11, pr_11, pr_15061⟩
private theorem at_521 : P 521 := by intro _; exact ⟨7, pr_7, pr_15287⟩
private theorem at_522 : P 522 := by intro _; exact ⟨11, pr_11, pr_15121⟩
private theorem at_523 : P 523 := by intro _; exact ⟨13, pr_13, pr_15053⟩
private theorem at_524 : P 524 := by intro _; exact ⟨7, pr_7, pr_15377⟩
private theorem at_525 : P 525 := by intro h; exact False.elim (h (by decide))
private theorem at_526 : P 526 := by intro _; exact ⟨11, pr_11, pr_15241⟩
private theorem at_527 : P 527 := by intro _; exact ⟨7, pr_7, pr_15467⟩
private theorem at_528 : P 528 := by intro _; exact ⟨7, pr_7, pr_15497⟩
private theorem at_529 : P 529 := by intro _; exact ⟨7, pr_7, pr_15527⟩
private theorem at_530 : P 530 := by intro _; exact ⟨11, pr_11, pr_15361⟩
private theorem at_531 : P 531 := by intro _; exact ⟨11, pr_11, pr_15391⟩
private theorem at_532 : P 532 := by intro h; exact False.elim (h (by decide))
private theorem at_533 : P 533 := by intro _; exact ⟨7, pr_7, pr_15647⟩
private theorem at_534 : P 534 := by intro _; exact ⟨13, pr_13, pr_15383⟩
private theorem at_535 : P 535 := by intro _; exact ⟨11, pr_11, pr_15511⟩
private theorem at_536 : P 536 := by intro _; exact ⟨7, pr_7, pr_15737⟩
private theorem at_537 : P 537 := by intro _; exact ⟨7, pr_7, pr_15767⟩
private theorem at_538 : P 538 := by intro _; exact ⟨7, pr_7, pr_15797⟩
private theorem at_539 : P 539 := by intro h; exact False.elim (h (by decide))
private theorem at_540 : P 540 := by intro _; exact ⟨11, pr_11, pr_15661⟩
private theorem at_541 : P 541 := by intro _; exact ⟨7, pr_7, pr_15887⟩
private theorem at_542 : P 542 := by intro _; exact ⟨17, pr_17, pr_15427⟩
private theorem at_543 : P 543 := by intro _; exact ⟨19, pr_19, pr_15359⟩
private theorem at_544 : P 544 := by intro _; exact ⟨13, pr_13, pr_15683⟩
private theorem at_545 : P 545 := by intro _; exact ⟨7, pr_7, pr_16007⟩
private theorem at_546 : P 546 := by intro h; exact False.elim (h (by decide))
private theorem at_547 : P 547 := by intro _; exact ⟨7, pr_7, pr_16067⟩
private theorem at_548 : P 548 := by intro _; exact ⟨7, pr_7, pr_16097⟩
private theorem at_549 : P 549 := by intro _; exact ⟨7, pr_7, pr_16127⟩
private theorem at_550 : P 550 := by intro _; exact ⟨17, pr_17, pr_15667⟩
private theorem at_551 : P 551 := by intro _; exact ⟨7, pr_7, pr_16187⟩
private theorem at_552 : P 552 := by intro _; exact ⟨7, pr_7, pr_16217⟩
private theorem at_553 : P 553 := by intro h; exact False.elim (h (by decide))
private theorem at_554 : P 554 := by intro _; exact ⟨17, pr_17, pr_15787⟩
private theorem at_555 : P 555 := by intro _; exact ⟨11, pr_11, pr_16111⟩
private theorem at_556 : P 556 := by intro _; exact ⟨11, pr_11, pr_16141⟩
private theorem at_557 : P 557 := by intro _; exact ⟨13, pr_13, pr_16073⟩
private theorem at_558 : P 558 := by intro _; exact ⟨13, pr_13, pr_16103⟩
private theorem at_559 : P 559 := by intro _; exact ⟨7, pr_7, pr_16427⟩
private theorem at_560 : P 560 := by intro h; exact False.elim (h (by decide))
private theorem at_561 : P 561 := by intro _; exact ⟨7, pr_7, pr_16487⟩
private theorem at_562 : P 562 := by intro _; exact ⟨13, pr_13, pr_16223⟩
private theorem at_563 : P 563 := by intro _; exact ⟨7, pr_7, pr_16547⟩
private theorem at_564 : P 564 := by intro _; exact ⟨11, pr_11, pr_16381⟩
private theorem at_565 : P 565 := by intro _; exact ⟨7, pr_7, pr_16607⟩
private theorem at_566 : P 566 := by intro _; exact ⟨29, pr_29, pr_15559⟩
private theorem at_567 : P 567 := by intro h; exact False.elim (h (by decide))
private theorem at_568 : P 568 := by intro _; exact ⟨23, pr_23, pr_15913⟩
private theorem at_569 : P 569 := by intro _; exact ⟨13, pr_13, pr_16433⟩
private theorem at_570 : P 570 := by intro _; exact ⟨11, pr_11, pr_16561⟩
private theorem at_571 : P 571 := by intro _; exact ⟨7, pr_7, pr_16787⟩
private theorem at_572 : P 572 := by intro _; exact ⟨19, pr_19, pr_16229⟩
private theorem at_573 : P 573 := by intro _; exact ⟨11, pr_11, pr_16651⟩
private theorem at_574 : P 574 := by intro h; exact False.elim (h (by decide))
private theorem at_575 : P 575 := by intro _; exact ⟨17, pr_17, pr_16417⟩
private theorem at_576 : P 576 := by intro _; exact ⟨7, pr_7, pr_16937⟩
private theorem at_577 : P 577 := by intro _; exact ⟨13, pr_13, pr_16673⟩
private theorem at_578 : P 578 := by intro _; exact ⟨13, pr_13, pr_16703⟩
private theorem at_579 : P 579 := by intro _; exact ⟨7, pr_7, pr_17027⟩
private theorem at_580 : P 580 := by intro _; exact ⟨13, pr_13, pr_16763⟩
private theorem at_581 : P 581 := by intro h; exact False.elim (h (by decide))
private theorem at_582 : P 582 := by intro _; exact ⟨7, pr_7, pr_17117⟩
private theorem at_583 : P 583 := by intro _; exact ⟨17, pr_17, pr_16657⟩
private theorem at_584 : P 584 := by intro _; exact ⟨11, pr_11, pr_16981⟩
private theorem at_585 : P 585 := by intro _; exact ⟨7, pr_7, pr_17207⟩
private theorem at_586 : P 586 := by intro _; exact ⟨11, pr_11, pr_17041⟩
private theorem at_587 : P 587 := by intro _; exact ⟨29, pr_29, pr_16189⟩
private theorem at_588 : P 588 := by intro h; exact False.elim (h (by decide))
private theorem at_589 : P 589 := by intro _; exact ⟨7, pr_7, pr_17327⟩
private theorem at_590 : P 590 := by intro _; exact ⟨23, pr_23, pr_16573⟩
private theorem at_591 : P 591 := by intro _; exact ⟨7, pr_7, pr_17387⟩
private theorem at_592 : P 592 := by intro _; exact ⟨7, pr_7, pr_17417⟩
private theorem at_593 : P 593 := by intro _; exact ⟨29, pr_29, pr_16369⟩
private theorem at_594 : P 594 := by intro _; exact ⟨7, pr_7, pr_17477⟩
private theorem at_595 : P 595 := by intro h; exact False.elim (h (by decide))
private theorem at_596 : P 596 := by intro _; exact ⟨11, pr_11, pr_17341⟩
private theorem at_597 : P 597 := by intro _; exact ⟨17, pr_17, pr_17077⟩
private theorem at_598 : P 598 := by intro _; exact ⟨7, pr_7, pr_17597⟩
private theorem at_599 : P 599 := by intro _; exact ⟨7, pr_7, pr_17627⟩
private theorem at_600 : P 600 := by intro _; exact ⟨7, pr_7, pr_17657⟩
private theorem at_601 : P 601 := by intro _; exact ⟨11, pr_11, pr_17491⟩
private theorem at_602 : P 602 := by intro h; exact False.elim (h (by decide))
private theorem at_603 : P 603 := by intro _; exact ⟨7, pr_7, pr_17747⟩
private theorem at_604 : P 604 := by intro _; exact ⟨11, pr_11, pr_17581⟩
private theorem at_605 : P 605 := by intro _; exact ⟨7, pr_7, pr_17807⟩
private theorem at_606 : P 606 := by intro _; exact ⟨7, pr_7, pr_17837⟩
private theorem at_607 : P 607 := by intro _; exact ⟨13, pr_13, pr_17573⟩
private theorem at_608 : P 608 := by intro _; exact ⟨37, pr_37, pr_16427⟩
private theorem at_609 : P 609 := by intro h; exact False.elim (h (by decide))
private theorem at_610 : P 610 := by intro _; exact ⟨7, pr_7, pr_17957⟩
private theorem at_611 : P 611 := by intro _; exact ⟨7, pr_7, pr_17987⟩
private theorem at_612 : P 612 := by intro _; exact ⟨37, pr_37, pr_16547⟩
private theorem at_613 : P 613 := by intro _; exact ⟨7, pr_7, pr_18047⟩
private theorem at_614 : P 614 := by intro _; exact ⟨7, pr_7, pr_18077⟩
private theorem at_615 : P 615 := by intro _; exact ⟨11, pr_11, pr_17911⟩
private theorem at_616 : P 616 := by intro h; exact False.elim (h (by decide))
private theorem at_617 : P 617 := by intro _; exact ⟨11, pr_11, pr_17971⟩
private theorem at_618 : P 618 := by intro _; exact ⟨13, pr_13, pr_17903⟩
private theorem at_619 : P 619 := by intro _; exact ⟨17, pr_17, pr_17737⟩
private theorem at_620 : P 620 := by intro _; exact ⟨7, pr_7, pr_18257⟩
private theorem at_621 : P 621 := by intro _; exact ⟨7, pr_7, pr_18287⟩
private theorem at_622 : P 622 := by intro _; exact ⟨11, pr_11, pr_18121⟩
private theorem at_623 : P 623 := by intro h; exact False.elim (h (by decide))
private theorem at_624 : P 624 := by intro _; exact ⟨11, pr_11, pr_18181⟩
private theorem at_625 : P 625 := by intro _; exact ⟨11, pr_11, pr_18211⟩
private theorem at_626 : P 626 := by intro _; exact ⟨13, pr_13, pr_18143⟩
private theorem at_627 : P 627 := by intro _; exact ⟨17, pr_17, pr_17977⟩
private theorem at_628 : P 628 := by intro _; exact ⟨11, pr_11, pr_18301⟩
private theorem at_629 : P 629 := by intro _; exact ⟨13, pr_13, pr_18233⟩
private theorem at_630 : P 630 := by intro h; exact False.elim (h (by decide))
private theorem at_631 : P 631 := by intro _; exact ⟨7, pr_7, pr_18587⟩
private theorem at_632 : P 632 := by intro _; exact ⟨7, pr_7, pr_18617⟩
private theorem at_633 : P 633 := by intro _; exact ⟨11, pr_11, pr_18451⟩
private theorem at_634 : P 634 := by intro _; exact ⟨11, pr_11, pr_18481⟩
private theorem at_635 : P 635 := by intro _; exact ⟨13, pr_13, pr_18413⟩
private theorem at_636 : P 636 := by intro _; exact ⟨11, pr_11, pr_18541⟩
private theorem at_637 : P 637 := by intro h; exact False.elim (h (by decide))
private theorem at_638 : P 638 := by intro _; exact ⟨7, pr_7, pr_18797⟩
private theorem at_639 : P 639 := by intro _; exact ⟨23, pr_23, pr_18043⟩
private theorem at_640 : P 640 := by intro _; exact ⟨11, pr_11, pr_18661⟩
private theorem at_641 : P 641 := by intro _; exact ⟨11, pr_11, pr_18691⟩
private theorem at_642 : P 642 := by intro _; exact ⟨7, pr_7, pr_18917⟩
private theorem at_643 : P 643 := by intro _; exact ⟨7, pr_7, pr_18947⟩
private theorem at_644 : P 644 := by intro h; exact False.elim (h (by decide))
private theorem at_645 : P 645 := by intro _; exact ⟨13, pr_13, pr_18713⟩
private theorem at_646 : P 646 := by intro _; exact ⟨7, pr_7, pr_19037⟩
private theorem at_647 : P 647 := by intro _; exact ⟨13, pr_13, pr_18773⟩
private theorem at_648 : P 648 := by intro _; exact ⟨13, pr_13, pr_18803⟩
private theorem at_649 : P 649 := by intro _; exact ⟨17, pr_17, pr_18637⟩
private theorem at_650 : P 650 := by intro _; exact ⟨7, pr_7, pr_19157⟩
private theorem at_651 : P 651 := by intro h; exact False.elim (h (by decide))
private theorem at_652 : P 652 := by intro _; exact ⟨23, pr_23, pr_18433⟩
private theorem at_653 : P 653 := by intro _; exact ⟨11, pr_11, pr_19051⟩
private theorem at_654 : P 654 := by intro _; exact ⟨11, pr_11, pr_19081⟩
private theorem at_655 : P 655 := by intro _; exact ⟨13, pr_13, pr_19013⟩
private theorem at_656 : P 656 := by intro _; exact ⟨11, pr_11, pr_19141⟩
private theorem at_657 : P 657 := by intro _; exact ⟨13, pr_13, pr_19073⟩
private theorem at_658 : P 658 := by intro h; exact False.elim (h (by decide))
private theorem at_659 : P 659 := by intro _; exact ⟨7, pr_7, pr_19427⟩
private theorem at_660 : P 660 := by intro _; exact ⟨7, pr_7, pr_19457⟩
private theorem at_661 : P 661 := by intro _; exact ⟨19, pr_19, pr_18899⟩
private theorem at_662 : P 662 := by intro _; exact ⟨29, pr_29, pr_18439⟩
private theorem at_663 : P 663 := by intro _; exact ⟨19, pr_19, pr_18959⟩
private theorem at_664 : P 664 := by intro _; exact ⟨7, pr_7, pr_19577⟩
private theorem at_665 : P 665 := by intro h; exact False.elim (h (by decide))
private theorem at_666 : P 666 := by intro _; exact ⟨11, pr_11, pr_19441⟩
private theorem at_667 : P 667 := by intro _; exact ⟨11, pr_11, pr_19471⟩
private theorem at_668 : P 668 := by intro _; exact ⟨7, pr_7, pr_19697⟩
private theorem at_669 : P 669 := by intro _; exact ⟨7, pr_7, pr_19727⟩
private theorem at_670 : P 670 := by intro _; exact ⟨13, pr_13, pr_19463⟩
private theorem at_671 : P 671 := by intro _; exact ⟨41, pr_41, pr_18121⟩
private theorem at_672 : P 672 := by intro h; exact False.elim (h (by decide))
private theorem at_673 : P 673 := by intro _; exact ⟨13, pr_13, pr_19553⟩
private theorem at_674 : P 674 := by intro _; exact ⟨11, pr_11, pr_19681⟩
private theorem at_675 : P 675 := by intro _; exact ⟨17, pr_17, pr_19417⟩
private theorem at_676 : P 676 := by intro _; exact ⟨7, pr_7, pr_19937⟩
private theorem at_677 : P 677 := by intro _; exact ⟨17, pr_17, pr_19477⟩
private theorem at_678 : P 678 := by intro _; exact ⟨7, pr_7, pr_19997⟩
private theorem at_679 : P 679 := by intro h; exact False.elim (h (by decide))
private theorem at_680 : P 680 := by intro _; exact ⟨11, pr_11, pr_19861⟩
private theorem at_681 : P 681 := by intro _; exact ⟨11, pr_11, pr_19891⟩
private theorem at_682 : P 682 := by intro _; exact ⟨7, pr_7, pr_20117⟩
private theorem at_683 : P 683 := by intro _; exact ⟨7, pr_7, pr_20147⟩
private theorem at_684 : P 684 := by intro _; exact ⟨7, pr_7, pr_20177⟩
private theorem at_685 : P 685 := by intro _; exact ⟨11, pr_11, pr_20011⟩
private theorem at_686 : P 686 := by intro h; exact False.elim (h (by decide))
private theorem at_687 : P 687 := by intro _; exact ⟨11, pr_11, pr_20071⟩
private theorem at_688 : P 688 := by intro _; exact ⟨7, pr_7, pr_20297⟩
private theorem at_689 : P 689 := by intro _; exact ⟨7, pr_7, pr_20327⟩
private theorem at_690 : P 690 := by intro _; exact ⟨7, pr_7, pr_20357⟩
private theorem at_691 : P 691 := by intro _; exact ⟨23, pr_23, pr_19603⟩
private theorem at_692 : P 692 := by intro _; exact ⟨13, pr_13, pr_20123⟩
private theorem at_693 : P 693 := by intro h; exact False.elim (h (by decide))
private theorem at_694 : P 694 := by intro _; exact ⟨7, pr_7, pr_20477⟩
private theorem at_695 : P 695 := by intro _; exact ⟨7, pr_7, pr_20507⟩
private theorem at_696 : P 696 := by intro _; exact ⟨11, pr_11, pr_20341⟩
private theorem at_697 : P 697 := by intro _; exact ⟨19, pr_19, pr_19979⟩
private theorem at_698 : P 698 := by intro _; exact ⟨17, pr_17, pr_20107⟩
private theorem at_699 : P 699 := by intro _; exact ⟨7, pr_7, pr_20627⟩
private theorem at_700 : P 700 := by intro h; exact False.elim (h (by decide))
private theorem at_701 : P 701 := by intro _; exact ⟨13, pr_13, pr_20393⟩
private theorem at_702 : P 702 := by intro _; exact ⟨7, pr_7, pr_20717⟩
private theorem at_703 : P 703 := by intro _; exact ⟨7, pr_7, pr_20747⟩
private theorem at_704 : P 704 := by intro _; exact ⟨13, pr_13, pr_20483⟩
private theorem at_705 : P 705 := by intro _; exact ⟨7, pr_7, pr_20807⟩
private theorem at_706 : P 706 := by intro _; exact ⟨11, pr_11, pr_20641⟩
private theorem at_707 : P 707 := by intro h; exact False.elim (h (by decide))
private theorem at_708 : P 708 := by intro _; exact ⟨7, pr_7, pr_20897⟩
private theorem at_709 : P 709 := by intro _; exact ⟨11, pr_11, pr_20731⟩
private theorem at_710 : P 710 := by intro _; exact ⟨13, pr_13, pr_20663⟩
private theorem at_711 : P 711 := by intro _; exact ⟨13, pr_13, pr_20693⟩
private theorem at_712 : P 712 := by intro _; exact ⟨7, pr_7, pr_21017⟩
private theorem at_713 : P 713 := by intro _; exact ⟨13, pr_13, pr_20753⟩
private theorem at_714 : P 714 := by intro h; exact False.elim (h (by decide))
private theorem at_715 : P 715 := by intro _; exact ⟨7, pr_7, pr_21107⟩
private theorem at_716 : P 716 := by intro _; exact ⟨19, pr_19, pr_20549⟩
private theorem at_717 : P 717 := by intro _; exact ⟨13, pr_13, pr_20873⟩
private theorem at_718 : P 718 := by intro _; exact ⟨11, pr_11, pr_21001⟩
private theorem at_719 : P 719 := by intro _; exact ⟨7, pr_7, pr_21227⟩
private theorem at_720 : P 720 := by intro _; exact ⟨11, pr_11, pr_21061⟩
private theorem at_721 : P 721 := by intro h; exact False.elim (h (by decide))
private theorem at_722 : P 722 := by intro _; exact ⟨7, pr_7, pr_21317⟩
private theorem at_723 : P 723 := by intro _; exact ⟨7, pr_7, pr_21347⟩
private theorem at_724 : P 724 := by intro _; exact ⟨7, pr_7, pr_21377⟩
private theorem at_725 : P 725 := by intro _; exact ⟨7, pr_7, pr_21407⟩
private theorem at_726 : P 726 := by intro _; exact ⟨13, pr_13, pr_21143⟩
private theorem at_727 : P 727 := by intro _; exact ⟨7, pr_7, pr_21467⟩
private theorem at_728 : P 728 := by intro h; exact False.elim (h (by decide))
private theorem at_729 : P 729 := by intro _; exact ⟨19, pr_19, pr_20939⟩
private theorem at_730 : P 730 := by intro _; exact ⟨7, pr_7, pr_21557⟩
private theorem at_731 : P 731 := by intro _; exact ⟨7, pr_7, pr_21587⟩
private theorem at_732 : P 732 := by intro _; exact ⟨7, pr_7, pr_21617⟩
private theorem at_733 : P 733 := by intro _; exact ⟨7, pr_7, pr_21647⟩
private theorem at_734 : P 734 := by intro _; exact ⟨11, pr_11, pr_21481⟩
private theorem at_735 : P 735 := by intro h; exact False.elim (h (by decide))
private theorem at_736 : P 736 := by intro _; exact ⟨7, pr_7, pr_21737⟩
private theorem at_737 : P 737 := by intro _; exact ⟨7, pr_7, pr_21767⟩
private theorem at_738 : P 738 := by intro _; exact ⟨11, pr_11, pr_21601⟩
private theorem at_739 : P 739 := by intro _; exact ⟨29, pr_29, pr_20749⟩
private theorem at_740 : P 740 := by intro _; exact ⟨11, pr_11, pr_21661⟩
private theorem at_741 : P 741 := by intro _; exact ⟨17, pr_17, pr_21397⟩
private theorem at_742 : P 742 := by intro h; exact False.elim (h (by decide))
private theorem at_743 : P 743 := by intro _; exact ⟨11, pr_11, pr_21751⟩
private theorem at_744 : P 744 := by intro _; exact ⟨7, pr_7, pr_21977⟩
private theorem at_745 : P 745 := by intro _; exact ⟨13, pr_13, pr_21713⟩
private theorem at_746 : P 746 := by intro _; exact ⟨7, pr_7, pr_22037⟩
private theorem at_747 : P 747 := by intro _; exact ⟨7, pr_7, pr_22067⟩
private theorem at_748 : P 748 := by intro _; exact ⟨13, pr_13, pr_21803⟩
private theorem at_749 : P 749 := by intro h; exact False.elim (h (by decide))
private theorem at_750 : P 750 := by intro _; exact ⟨7, pr_7, pr_22157⟩
private theorem at_751 : P 751 := by intro _; exact ⟨11, pr_11, pr_21991⟩
private theorem at_752 : P 752 := by intro _; exact ⟨17, pr_17, pr_21727⟩
private theorem at_753 : P 753 := by intro _; exact ⟨7, pr_7, pr_22247⟩
private theorem at_754 : P 754 := by intro _; exact ⟨7, pr_7, pr_22277⟩
private theorem at_755 : P 755 := by intro _; exact ⟨7, pr_7, pr_22307⟩
private theorem at_756 : P 756 := by intro h; exact False.elim (h (by decide))
private theorem at_757 : P 757 := by intro _; exact ⟨7, pr_7, pr_22367⟩
private theorem at_758 : P 758 := by intro _; exact ⟨7, pr_7, pr_22397⟩
private theorem at_759 : P 759 := by intro _; exact ⟨13, pr_13, pr_22133⟩
private theorem at_760 : P 760 := by intro _; exact ⟨23, pr_23, pr_21673⟩
private theorem at_761 : P 761 := by intro _; exact ⟨11, pr_11, pr_22291⟩
private theorem at_762 : P 762 := by intro _; exact ⟨17, pr_17, pr_22027⟩
private theorem at_763 : P 763 := by intro h; exact False.elim (h (by decide))
private theorem at_764 : P 764 := by intro _; exact ⟨11, pr_11, pr_22381⟩
private theorem at_765 : P 765 := by intro _; exact ⟨29, pr_29, pr_21529⟩
private theorem at_766 : P 766 := by intro _; exact ⟨7, pr_7, pr_22637⟩
private theorem at_767 : P 767 := by intro _; exact ⟨19, pr_19, pr_22079⟩
private theorem at_768 : P 768 := by intro _; exact ⟨7, pr_7, pr_22697⟩
private theorem at_769 : P 769 := by intro _; exact ⟨7, pr_7, pr_22727⟩
private theorem at_770 : P 770 := by intro h; exact False.elim (h (by decide))
private theorem at_771 : P 771 := by intro _; exact ⟨7, pr_7, pr_22787⟩
private theorem at_772 : P 772 := by intro _; exact ⟨7, pr_7, pr_22817⟩
private theorem at_773 : P 773 := by intro _; exact ⟨11, pr_11, pr_22651⟩
private theorem at_774 : P 774 := by intro _; exact ⟨7, pr_7, pr_22877⟩
private theorem at_775 : P 775 := by intro _; exact ⟨7, pr_7, pr_22907⟩
private theorem at_776 : P 776 := by intro _; exact ⟨7, pr_7, pr_22937⟩
private theorem at_777 : P 777 := by intro h; exact False.elim (h (by decide))
private theorem at_778 : P 778 := by intro _; exact ⟨19, pr_19, pr_22409⟩
private theorem at_779 : P 779 := by intro _; exact ⟨7, pr_7, pr_23027⟩
private theorem at_780 : P 780 := by intro _; exact ⟨7, pr_7, pr_23057⟩
private theorem at_781 : P 781 := by intro _; exact ⟨7, pr_7, pr_23087⟩
private theorem at_782 : P 782 := by intro _; exact ⟨7, pr_7, pr_23117⟩
private theorem at_783 : P 783 := by intro _; exact ⟨13, pr_13, pr_22853⟩
private theorem at_784 : P 784 := by intro h; exact False.elim (h (by decide))
private theorem at_785 : P 785 := by intro _; exact ⟨11, pr_11, pr_23011⟩
private theorem at_786 : P 786 := by intro _; exact ⟨11, pr_11, pr_23041⟩
private theorem at_787 : P 787 := by intro _; exact ⟨11, pr_11, pr_23071⟩
private theorem at_788 : P 788 := by intro _; exact ⟨7, pr_7, pr_23297⟩
private theorem at_789 : P 789 := by intro _; exact ⟨7, pr_7, pr_23327⟩
private theorem at_790 : P 790 := by intro _; exact ⟨7, pr_7, pr_23357⟩
private theorem at_791 : P 791 := by intro h; exact False.elim (h (by decide))
private theorem at_792 : P 792 := by intro _; exact ⟨7, pr_7, pr_23417⟩
private theorem at_793 : P 793 := by intro _; exact ⟨7, pr_7, pr_23447⟩
private theorem at_794 : P 794 := by intro _; exact ⟨43, pr_43, pr_21713⟩
private theorem at_795 : P 795 := by intro _; exact ⟨11, pr_11, pr_23311⟩
private theorem at_796 : P 796 := by intro _; exact ⟨7, pr_7, pr_23537⟩
private theorem at_797 : P 797 := by intro _; exact ⟨7, pr_7, pr_23567⟩
private theorem at_798 : P 798 := by intro h; exact False.elim (h (by decide))
private theorem at_799 : P 799 := by intro _; exact ⟨7, pr_7, pr_23627⟩
private theorem at_800 : P 800 := by intro _; exact ⟨17, pr_17, pr_23167⟩
private theorem at_801 : P 801 := by intro _; exact ⟨7, pr_7, pr_23687⟩
private theorem at_802 : P 802 := by intro _; exact ⟨17, pr_17, pr_23227⟩
private theorem at_803 : P 803 := by intro _; exact ⟨7, pr_7, pr_23747⟩
private theorem at_804 : P 804 := by intro _; exact ⟨11, pr_11, pr_23581⟩
private theorem at_805 : P 805 := by intro h; exact False.elim (h (by decide))
private theorem at_806 : P 806 := by intro _; exact ⟨23, pr_23, pr_23053⟩
private theorem at_807 : P 807 := by intro _; exact ⟨11, pr_11, pr_23671⟩
private theorem at_808 : P 808 := by intro _; exact ⟨13, pr_13, pr_23603⟩
private theorem at_809 : P 809 := by intro _; exact ⟨13, pr_13, pr_23633⟩
private theorem at_810 : P 810 := by intro _; exact ⟨7, pr_7, pr_23957⟩
private theorem at_811 : P 811 := by intro _; exact ⟨17, pr_17, pr_23497⟩
private theorem at_812 : P 812 := by intro h; exact False.elim (h (by decide))

set_option maxRecDepth 1000000 in
private theorem block_0 (i : Fin 20) : P (513 + i.val) := by
  fin_cases i
  · exact at_513
  · exact at_514
  · exact at_515
  · exact at_516
  · exact at_517
  · exact at_518
  · exact at_519
  · exact at_520
  · exact at_521
  · exact at_522
  · exact at_523
  · exact at_524
  · exact at_525
  · exact at_526
  · exact at_527
  · exact at_528
  · exact at_529
  · exact at_530
  · exact at_531
  · exact at_532

set_option maxRecDepth 1000000 in
private theorem block_20 (i : Fin 20) : P (533 + i.val) := by
  fin_cases i
  · exact at_533
  · exact at_534
  · exact at_535
  · exact at_536
  · exact at_537
  · exact at_538
  · exact at_539
  · exact at_540
  · exact at_541
  · exact at_542
  · exact at_543
  · exact at_544
  · exact at_545
  · exact at_546
  · exact at_547
  · exact at_548
  · exact at_549
  · exact at_550
  · exact at_551
  · exact at_552

set_option maxRecDepth 1000000 in
private theorem block_40 (i : Fin 20) : P (553 + i.val) := by
  fin_cases i
  · exact at_553
  · exact at_554
  · exact at_555
  · exact at_556
  · exact at_557
  · exact at_558
  · exact at_559
  · exact at_560
  · exact at_561
  · exact at_562
  · exact at_563
  · exact at_564
  · exact at_565
  · exact at_566
  · exact at_567
  · exact at_568
  · exact at_569
  · exact at_570
  · exact at_571
  · exact at_572

set_option maxRecDepth 1000000 in
private theorem block_60 (i : Fin 20) : P (573 + i.val) := by
  fin_cases i
  · exact at_573
  · exact at_574
  · exact at_575
  · exact at_576
  · exact at_577
  · exact at_578
  · exact at_579
  · exact at_580
  · exact at_581
  · exact at_582
  · exact at_583
  · exact at_584
  · exact at_585
  · exact at_586
  · exact at_587
  · exact at_588
  · exact at_589
  · exact at_590
  · exact at_591
  · exact at_592

set_option maxRecDepth 1000000 in
private theorem block_80 (i : Fin 20) : P (593 + i.val) := by
  fin_cases i
  · exact at_593
  · exact at_594
  · exact at_595
  · exact at_596
  · exact at_597
  · exact at_598
  · exact at_599
  · exact at_600
  · exact at_601
  · exact at_602
  · exact at_603
  · exact at_604
  · exact at_605
  · exact at_606
  · exact at_607
  · exact at_608
  · exact at_609
  · exact at_610
  · exact at_611
  · exact at_612

set_option maxRecDepth 1000000 in
private theorem block_100 (i : Fin 20) : P (613 + i.val) := by
  fin_cases i
  · exact at_613
  · exact at_614
  · exact at_615
  · exact at_616
  · exact at_617
  · exact at_618
  · exact at_619
  · exact at_620
  · exact at_621
  · exact at_622
  · exact at_623
  · exact at_624
  · exact at_625
  · exact at_626
  · exact at_627
  · exact at_628
  · exact at_629
  · exact at_630
  · exact at_631
  · exact at_632

set_option maxRecDepth 1000000 in
private theorem block_120 (i : Fin 20) : P (633 + i.val) := by
  fin_cases i
  · exact at_633
  · exact at_634
  · exact at_635
  · exact at_636
  · exact at_637
  · exact at_638
  · exact at_639
  · exact at_640
  · exact at_641
  · exact at_642
  · exact at_643
  · exact at_644
  · exact at_645
  · exact at_646
  · exact at_647
  · exact at_648
  · exact at_649
  · exact at_650
  · exact at_651
  · exact at_652

set_option maxRecDepth 1000000 in
private theorem block_140 (i : Fin 20) : P (653 + i.val) := by
  fin_cases i
  · exact at_653
  · exact at_654
  · exact at_655
  · exact at_656
  · exact at_657
  · exact at_658
  · exact at_659
  · exact at_660
  · exact at_661
  · exact at_662
  · exact at_663
  · exact at_664
  · exact at_665
  · exact at_666
  · exact at_667
  · exact at_668
  · exact at_669
  · exact at_670
  · exact at_671
  · exact at_672

set_option maxRecDepth 1000000 in
private theorem block_160 (i : Fin 20) : P (673 + i.val) := by
  fin_cases i
  · exact at_673
  · exact at_674
  · exact at_675
  · exact at_676
  · exact at_677
  · exact at_678
  · exact at_679
  · exact at_680
  · exact at_681
  · exact at_682
  · exact at_683
  · exact at_684
  · exact at_685
  · exact at_686
  · exact at_687
  · exact at_688
  · exact at_689
  · exact at_690
  · exact at_691
  · exact at_692

set_option maxRecDepth 1000000 in
private theorem block_180 (i : Fin 20) : P (693 + i.val) := by
  fin_cases i
  · exact at_693
  · exact at_694
  · exact at_695
  · exact at_696
  · exact at_697
  · exact at_698
  · exact at_699
  · exact at_700
  · exact at_701
  · exact at_702
  · exact at_703
  · exact at_704
  · exact at_705
  · exact at_706
  · exact at_707
  · exact at_708
  · exact at_709
  · exact at_710
  · exact at_711
  · exact at_712

set_option maxRecDepth 1000000 in
private theorem block_200 (i : Fin 20) : P (713 + i.val) := by
  fin_cases i
  · exact at_713
  · exact at_714
  · exact at_715
  · exact at_716
  · exact at_717
  · exact at_718
  · exact at_719
  · exact at_720
  · exact at_721
  · exact at_722
  · exact at_723
  · exact at_724
  · exact at_725
  · exact at_726
  · exact at_727
  · exact at_728
  · exact at_729
  · exact at_730
  · exact at_731
  · exact at_732

set_option maxRecDepth 1000000 in
private theorem block_220 (i : Fin 20) : P (733 + i.val) := by
  fin_cases i
  · exact at_733
  · exact at_734
  · exact at_735
  · exact at_736
  · exact at_737
  · exact at_738
  · exact at_739
  · exact at_740
  · exact at_741
  · exact at_742
  · exact at_743
  · exact at_744
  · exact at_745
  · exact at_746
  · exact at_747
  · exact at_748
  · exact at_749
  · exact at_750
  · exact at_751
  · exact at_752

set_option maxRecDepth 1000000 in
private theorem block_240 (i : Fin 20) : P (753 + i.val) := by
  fin_cases i
  · exact at_753
  · exact at_754
  · exact at_755
  · exact at_756
  · exact at_757
  · exact at_758
  · exact at_759
  · exact at_760
  · exact at_761
  · exact at_762
  · exact at_763
  · exact at_764
  · exact at_765
  · exact at_766
  · exact at_767
  · exact at_768
  · exact at_769
  · exact at_770
  · exact at_771
  · exact at_772

set_option maxRecDepth 1000000 in
private theorem block_260 (i : Fin 20) : P (773 + i.val) := by
  fin_cases i
  · exact at_773
  · exact at_774
  · exact at_775
  · exact at_776
  · exact at_777
  · exact at_778
  · exact at_779
  · exact at_780
  · exact at_781
  · exact at_782
  · exact at_783
  · exact at_784
  · exact at_785
  · exact at_786
  · exact at_787
  · exact at_788
  · exact at_789
  · exact at_790
  · exact at_791
  · exact at_792

set_option maxRecDepth 1000000 in
private theorem block_280 (i : Fin 20) : P (793 + i.val) := by
  fin_cases i
  · exact at_793
  · exact at_794
  · exact at_795
  · exact at_796
  · exact at_797
  · exact at_798
  · exact at_799
  · exact at_800
  · exact at_801
  · exact at_802
  · exact at_803
  · exact at_804
  · exact at_805
  · exact at_806
  · exact at_807
  · exact at_808
  · exact at_809
  · exact at_810
  · exact at_811
  · exact at_812

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem proof : OMA.R_oeis_a064915_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hn hu
  let i := n - 513
  by_cases h20 : i < 20
  · have hlo : 0 ≤ i := by omega
    let v : Fin 20 := ⟨i-0, by omega⟩
    have he : 513 + v.val = n := by
      change 513 + (i - 0) = n
      dsimp only [i]
      omega
    have hp : P n := he ▸ block_0 v
    exact hp
  by_cases h40 : i < 40
  · have hlo : 20 ≤ i := by omega
    let v : Fin 20 := ⟨i-20, by omega⟩
    have he : 533 + v.val = n := by
      change 533 + (i - 20) = n
      dsimp only [i]
      omega
    have hp : P n := he ▸ block_20 v
    exact hp
  by_cases h60 : i < 60
  · have hlo : 40 ≤ i := by omega
    let v : Fin 20 := ⟨i-40, by omega⟩
    have he : 553 + v.val = n := by
      change 553 + (i - 40) = n
      dsimp only [i]
      omega
    have hp : P n := he ▸ block_40 v
    exact hp
  by_cases h80 : i < 80
  · have hlo : 60 ≤ i := by omega
    let v : Fin 20 := ⟨i-60, by omega⟩
    have he : 573 + v.val = n := by
      change 573 + (i - 60) = n
      dsimp only [i]
      omega
    have hp : P n := he ▸ block_60 v
    exact hp
  by_cases h100 : i < 100
  · have hlo : 80 ≤ i := by omega
    let v : Fin 20 := ⟨i-80, by omega⟩
    have he : 593 + v.val = n := by
      change 593 + (i - 80) = n
      dsimp only [i]
      omega
    have hp : P n := he ▸ block_80 v
    exact hp
  by_cases h120 : i < 120
  · have hlo : 100 ≤ i := by omega
    let v : Fin 20 := ⟨i-100, by omega⟩
    have he : 613 + v.val = n := by
      change 613 + (i - 100) = n
      dsimp only [i]
      omega
    have hp : P n := he ▸ block_100 v
    exact hp
  by_cases h140 : i < 140
  · have hlo : 120 ≤ i := by omega
    let v : Fin 20 := ⟨i-120, by omega⟩
    have he : 633 + v.val = n := by
      change 633 + (i - 120) = n
      dsimp only [i]
      omega
    have hp : P n := he ▸ block_120 v
    exact hp
  by_cases h160 : i < 160
  · have hlo : 140 ≤ i := by omega
    let v : Fin 20 := ⟨i-140, by omega⟩
    have he : 653 + v.val = n := by
      change 653 + (i - 140) = n
      dsimp only [i]
      omega
    have hp : P n := he ▸ block_140 v
    exact hp
  by_cases h180 : i < 180
  · have hlo : 160 ≤ i := by omega
    let v : Fin 20 := ⟨i-160, by omega⟩
    have he : 673 + v.val = n := by
      change 673 + (i - 160) = n
      dsimp only [i]
      omega
    have hp : P n := he ▸ block_160 v
    exact hp
  by_cases h200 : i < 200
  · have hlo : 180 ≤ i := by omega
    let v : Fin 20 := ⟨i-180, by omega⟩
    have he : 693 + v.val = n := by
      change 693 + (i - 180) = n
      dsimp only [i]
      omega
    have hp : P n := he ▸ block_180 v
    exact hp
  by_cases h220 : i < 220
  · have hlo : 200 ≤ i := by omega
    let v : Fin 20 := ⟨i-200, by omega⟩
    have he : 713 + v.val = n := by
      change 713 + (i - 200) = n
      dsimp only [i]
      omega
    have hp : P n := he ▸ block_200 v
    exact hp
  by_cases h240 : i < 240
  · have hlo : 220 ≤ i := by omega
    let v : Fin 20 := ⟨i-220, by omega⟩
    have he : 733 + v.val = n := by
      change 733 + (i - 220) = n
      dsimp only [i]
      omega
    have hp : P n := he ▸ block_220 v
    exact hp
  by_cases h260 : i < 260
  · have hlo : 240 ≤ i := by omega
    let v : Fin 20 := ⟨i-240, by omega⟩
    have he : 753 + v.val = n := by
      change 753 + (i - 240) = n
      dsimp only [i]
      omega
    have hp : P n := he ▸ block_240 v
    exact hp
  by_cases h280 : i < 280
  · have hlo : 260 ≤ i := by omega
    let v : Fin 20 := ⟨i-260, by omega⟩
    have he : 773 + v.val = n := by
      change 773 + (i - 260) = n
      dsimp only [i]
      omega
    have hp : P n := he ▸ block_260 v
    exact hp
  by_cases h300 : i < 300
  · have hlo : 280 ≤ i := by omega
    let v : Fin 20 := ⟨i-280, by omega⟩
    have he : 793 + v.val = n := by
      change 793 + (i - 280) = n
      dsimp only [i]
      omega
    have hp : P n := he ▸ block_280 v
    exact hp
  · exfalso; dsimp [i] at *; omega

end Cert064915

theorem OMA.solution : OMA.R_oeis_a064915_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := Cert064915.proof
