import OMAReductions.R_oeis_a057368_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

namespace Cert057368

private theorem pr_30481457 : Nat.Prime 30481457 := by norm_num
private theorem pr_31013861 : Nat.Prime 31013861 := by norm_num
private theorem pr_31820897 : Nat.Prime 31820897 := by norm_num
private theorem pr_32001653 : Nat.Prime 32001653 := by norm_num
private theorem pr_32364757 : Nat.Prime 32364757 := by norm_num
private theorem pr_32913269 : Nat.Prime 32913269 := by norm_num

private def P (n : ℕ) : Prop := n.Prime → n % 8 = 1 → ∃ b : ℕ, 1 ≤ b ∧ b ≤ n ∧ (n^2+b^2).Prime
private theorem at_5451 : P 5451 := by intro hp; exact False.elim ((by norm_num : ¬ (5451:ℕ).Prime) hp)
private theorem at_5452 : P 5452 := by intro hp; exact False.elim ((by norm_num : ¬ (5452:ℕ).Prime) hp)
private theorem at_5453 : P 5453 := by intro hp; exact False.elim ((by norm_num : ¬ (5453:ℕ).Prime) hp)
private theorem at_5454 : P 5454 := by intro hp; exact False.elim ((by norm_num : ¬ (5454:ℕ).Prime) hp)
private theorem at_5455 : P 5455 := by intro hp; exact False.elim ((by norm_num : ¬ (5455:ℕ).Prime) hp)
private theorem at_5456 : P 5456 := by intro hp; exact False.elim ((by norm_num : ¬ (5456:ℕ).Prime) hp)
private theorem at_5457 : P 5457 := by intro hp; exact False.elim ((by norm_num : ¬ (5457:ℕ).Prime) hp)
private theorem at_5458 : P 5458 := by intro hp; exact False.elim ((by norm_num : ¬ (5458:ℕ).Prime) hp)
private theorem at_5459 : P 5459 := by intro hp; exact False.elim ((by norm_num : ¬ (5459:ℕ).Prime) hp)
private theorem at_5460 : P 5460 := by intro hp; exact False.elim ((by norm_num : ¬ (5460:ℕ).Prime) hp)
private theorem at_5461 : P 5461 := by intro hp; exact False.elim ((by norm_num : ¬ (5461:ℕ).Prime) hp)
private theorem at_5462 : P 5462 := by intro hp; exact False.elim ((by norm_num : ¬ (5462:ℕ).Prime) hp)
private theorem at_5463 : P 5463 := by intro hp; exact False.elim ((by norm_num : ¬ (5463:ℕ).Prime) hp)
private theorem at_5464 : P 5464 := by intro hp; exact False.elim ((by norm_num : ¬ (5464:ℕ).Prime) hp)
private theorem at_5465 : P 5465 := by intro hp; exact False.elim ((by norm_num : ¬ (5465:ℕ).Prime) hp)
private theorem at_5466 : P 5466 := by intro hp; exact False.elim ((by norm_num : ¬ (5466:ℕ).Prime) hp)
private theorem at_5467 : P 5467 := by intro hp; exact False.elim ((by norm_num : ¬ (5467:ℕ).Prime) hp)
private theorem at_5468 : P 5468 := by intro hp; exact False.elim ((by norm_num : ¬ (5468:ℕ).Prime) hp)
private theorem at_5469 : P 5469 := by intro hp; exact False.elim ((by norm_num : ¬ (5469:ℕ).Prime) hp)
private theorem at_5470 : P 5470 := by intro hp; exact False.elim ((by norm_num : ¬ (5470:ℕ).Prime) hp)
private theorem at_5471 : P 5471 := by intro _ hm; exact False.elim ((by decide : ¬ (5471 : ℕ) % 8 = 1) hm)
private theorem at_5472 : P 5472 := by intro hp; exact False.elim ((by norm_num : ¬ (5472:ℕ).Prime) hp)
private theorem at_5473 : P 5473 := by intro hp; exact False.elim ((by norm_num : ¬ (5473:ℕ).Prime) hp)
private theorem at_5474 : P 5474 := by intro hp; exact False.elim ((by norm_num : ¬ (5474:ℕ).Prime) hp)
private theorem at_5475 : P 5475 := by intro hp; exact False.elim ((by norm_num : ¬ (5475:ℕ).Prime) hp)
private theorem at_5476 : P 5476 := by intro hp; exact False.elim ((by norm_num : ¬ (5476:ℕ).Prime) hp)
private theorem at_5477 : P 5477 := by intro _ hm; exact False.elim ((by decide : ¬ (5477 : ℕ) % 8 = 1) hm)
private theorem at_5478 : P 5478 := by intro hp; exact False.elim ((by norm_num : ¬ (5478:ℕ).Prime) hp)
private theorem at_5479 : P 5479 := by intro _ hm; exact False.elim ((by decide : ¬ (5479 : ℕ) % 8 = 1) hm)
private theorem at_5480 : P 5480 := by intro hp; exact False.elim ((by norm_num : ¬ (5480:ℕ).Prime) hp)
private theorem at_5481 : P 5481 := by intro hp; exact False.elim ((by norm_num : ¬ (5481:ℕ).Prime) hp)
private theorem at_5482 : P 5482 := by intro hp; exact False.elim ((by norm_num : ¬ (5482:ℕ).Prime) hp)
private theorem at_5483 : P 5483 := by intro _ hm; exact False.elim ((by decide : ¬ (5483 : ℕ) % 8 = 1) hm)
private theorem at_5484 : P 5484 := by intro hp; exact False.elim ((by norm_num : ¬ (5484:ℕ).Prime) hp)
private theorem at_5485 : P 5485 := by intro hp; exact False.elim ((by norm_num : ¬ (5485:ℕ).Prime) hp)
private theorem at_5486 : P 5486 := by intro hp; exact False.elim ((by norm_num : ¬ (5486:ℕ).Prime) hp)
private theorem at_5487 : P 5487 := by intro hp; exact False.elim ((by norm_num : ¬ (5487:ℕ).Prime) hp)
private theorem at_5488 : P 5488 := by intro hp; exact False.elim ((by norm_num : ¬ (5488:ℕ).Prime) hp)
private theorem at_5489 : P 5489 := by intro hp; exact False.elim ((by norm_num : ¬ (5489:ℕ).Prime) hp)
private theorem at_5490 : P 5490 := by intro hp; exact False.elim ((by norm_num : ¬ (5490:ℕ).Prime) hp)
private theorem at_5491 : P 5491 := by intro hp; exact False.elim ((by norm_num : ¬ (5491:ℕ).Prime) hp)
private theorem at_5492 : P 5492 := by intro hp; exact False.elim ((by norm_num : ¬ (5492:ℕ).Prime) hp)
private theorem at_5493 : P 5493 := by intro hp; exact False.elim ((by norm_num : ¬ (5493:ℕ).Prime) hp)
private theorem at_5494 : P 5494 := by intro hp; exact False.elim ((by norm_num : ¬ (5494:ℕ).Prime) hp)
private theorem at_5495 : P 5495 := by intro hp; exact False.elim ((by norm_num : ¬ (5495:ℕ).Prime) hp)
private theorem at_5496 : P 5496 := by intro hp; exact False.elim ((by norm_num : ¬ (5496:ℕ).Prime) hp)
private theorem at_5497 : P 5497 := by intro hp; exact False.elim ((by norm_num : ¬ (5497:ℕ).Prime) hp)
private theorem at_5498 : P 5498 := by intro hp; exact False.elim ((by norm_num : ¬ (5498:ℕ).Prime) hp)
private theorem at_5499 : P 5499 := by intro hp; exact False.elim ((by norm_num : ¬ (5499:ℕ).Prime) hp)
private theorem at_5500 : P 5500 := by intro hp; exact False.elim ((by norm_num : ¬ (5500:ℕ).Prime) hp)
private theorem at_5501 : P 5501 := by intro _ hm; exact False.elim ((by decide : ¬ (5501 : ℕ) % 8 = 1) hm)
private theorem at_5502 : P 5502 := by intro hp; exact False.elim ((by norm_num : ¬ (5502:ℕ).Prime) hp)
private theorem at_5503 : P 5503 := by intro _ hm; exact False.elim ((by decide : ¬ (5503 : ℕ) % 8 = 1) hm)
private theorem at_5504 : P 5504 := by intro hp; exact False.elim ((by norm_num : ¬ (5504:ℕ).Prime) hp)
private theorem at_5505 : P 5505 := by intro hp; exact False.elim ((by norm_num : ¬ (5505:ℕ).Prime) hp)
private theorem at_5506 : P 5506 := by intro hp; exact False.elim ((by norm_num : ¬ (5506:ℕ).Prime) hp)
private theorem at_5507 : P 5507 := by intro _ hm; exact False.elim ((by decide : ¬ (5507 : ℕ) % 8 = 1) hm)
private theorem at_5508 : P 5508 := by intro hp; exact False.elim ((by norm_num : ¬ (5508:ℕ).Prime) hp)
private theorem at_5509 : P 5509 := by intro hp; exact False.elim ((by norm_num : ¬ (5509:ℕ).Prime) hp)
private theorem at_5510 : P 5510 := by intro hp; exact False.elim ((by norm_num : ¬ (5510:ℕ).Prime) hp)
private theorem at_5511 : P 5511 := by intro hp; exact False.elim ((by norm_num : ¬ (5511:ℕ).Prime) hp)
private theorem at_5512 : P 5512 := by intro hp; exact False.elim ((by norm_num : ¬ (5512:ℕ).Prime) hp)
private theorem at_5513 : P 5513 := by intro hp; exact False.elim ((by norm_num : ¬ (5513:ℕ).Prime) hp)
private theorem at_5514 : P 5514 := by intro hp; exact False.elim ((by norm_num : ¬ (5514:ℕ).Prime) hp)
private theorem at_5515 : P 5515 := by intro hp; exact False.elim ((by norm_num : ¬ (5515:ℕ).Prime) hp)
private theorem at_5516 : P 5516 := by intro hp; exact False.elim ((by norm_num : ¬ (5516:ℕ).Prime) hp)
private theorem at_5517 : P 5517 := by intro hp; exact False.elim ((by norm_num : ¬ (5517:ℕ).Prime) hp)
private theorem at_5518 : P 5518 := by intro hp; exact False.elim ((by norm_num : ¬ (5518:ℕ).Prime) hp)
private theorem at_5519 : P 5519 := by intro _ hm; exact False.elim ((by decide : ¬ (5519 : ℕ) % 8 = 1) hm)
private theorem at_5520 : P 5520 := by intro hp; exact False.elim ((by norm_num : ¬ (5520:ℕ).Prime) hp)
private theorem at_5521 : P 5521 := by intro _ _; exact ⟨4, by decide, by decide, pr_30481457⟩
private theorem at_5522 : P 5522 := by intro hp; exact False.elim ((by norm_num : ¬ (5522:ℕ).Prime) hp)
private theorem at_5523 : P 5523 := by intro hp; exact False.elim ((by norm_num : ¬ (5523:ℕ).Prime) hp)
private theorem at_5524 : P 5524 := by intro hp; exact False.elim ((by norm_num : ¬ (5524:ℕ).Prime) hp)
private theorem at_5525 : P 5525 := by intro hp; exact False.elim ((by norm_num : ¬ (5525:ℕ).Prime) hp)
private theorem at_5526 : P 5526 := by intro hp; exact False.elim ((by norm_num : ¬ (5526:ℕ).Prime) hp)
private theorem at_5527 : P 5527 := by intro _ hm; exact False.elim ((by decide : ¬ (5527 : ℕ) % 8 = 1) hm)
private theorem at_5528 : P 5528 := by intro hp; exact False.elim ((by norm_num : ¬ (5528:ℕ).Prime) hp)
private theorem at_5529 : P 5529 := by intro hp; exact False.elim ((by norm_num : ¬ (5529:ℕ).Prime) hp)
private theorem at_5530 : P 5530 := by intro hp; exact False.elim ((by norm_num : ¬ (5530:ℕ).Prime) hp)
private theorem at_5531 : P 5531 := by intro _ hm; exact False.elim ((by decide : ¬ (5531 : ℕ) % 8 = 1) hm)
private theorem at_5532 : P 5532 := by intro hp; exact False.elim ((by norm_num : ¬ (5532:ℕ).Prime) hp)
private theorem at_5533 : P 5533 := by intro hp; exact False.elim ((by norm_num : ¬ (5533:ℕ).Prime) hp)
private theorem at_5534 : P 5534 := by intro hp; exact False.elim ((by norm_num : ¬ (5534:ℕ).Prime) hp)
private theorem at_5535 : P 5535 := by intro hp; exact False.elim ((by norm_num : ¬ (5535:ℕ).Prime) hp)
private theorem at_5536 : P 5536 := by intro hp; exact False.elim ((by norm_num : ¬ (5536:ℕ).Prime) hp)
private theorem at_5537 : P 5537 := by intro hp; exact False.elim ((by norm_num : ¬ (5537:ℕ).Prime) hp)
private theorem at_5538 : P 5538 := by intro hp; exact False.elim ((by norm_num : ¬ (5538:ℕ).Prime) hp)
private theorem at_5539 : P 5539 := by intro hp; exact False.elim ((by norm_num : ¬ (5539:ℕ).Prime) hp)
private theorem at_5540 : P 5540 := by intro hp; exact False.elim ((by norm_num : ¬ (5540:ℕ).Prime) hp)
private theorem at_5541 : P 5541 := by intro hp; exact False.elim ((by norm_num : ¬ (5541:ℕ).Prime) hp)
private theorem at_5542 : P 5542 := by intro hp; exact False.elim ((by norm_num : ¬ (5542:ℕ).Prime) hp)
private theorem at_5543 : P 5543 := by intro hp; exact False.elim ((by norm_num : ¬ (5543:ℕ).Prime) hp)
private theorem at_5544 : P 5544 := by intro hp; exact False.elim ((by norm_num : ¬ (5544:ℕ).Prime) hp)
private theorem at_5545 : P 5545 := by intro hp; exact False.elim ((by norm_num : ¬ (5545:ℕ).Prime) hp)
private theorem at_5546 : P 5546 := by intro hp; exact False.elim ((by norm_num : ¬ (5546:ℕ).Prime) hp)
private theorem at_5547 : P 5547 := by intro hp; exact False.elim ((by norm_num : ¬ (5547:ℕ).Prime) hp)
private theorem at_5548 : P 5548 := by intro hp; exact False.elim ((by norm_num : ¬ (5548:ℕ).Prime) hp)
private theorem at_5549 : P 5549 := by intro hp; exact False.elim ((by norm_num : ¬ (5549:ℕ).Prime) hp)
private theorem at_5550 : P 5550 := by intro hp; exact False.elim ((by norm_num : ¬ (5550:ℕ).Prime) hp)
private theorem at_5551 : P 5551 := by intro hp; exact False.elim ((by norm_num : ¬ (5551:ℕ).Prime) hp)
private theorem at_5552 : P 5552 := by intro hp; exact False.elim ((by norm_num : ¬ (5552:ℕ).Prime) hp)
private theorem at_5553 : P 5553 := by intro hp; exact False.elim ((by norm_num : ¬ (5553:ℕ).Prime) hp)
private theorem at_5554 : P 5554 := by intro hp; exact False.elim ((by norm_num : ¬ (5554:ℕ).Prime) hp)
private theorem at_5555 : P 5555 := by intro hp; exact False.elim ((by norm_num : ¬ (5555:ℕ).Prime) hp)
private theorem at_5556 : P 5556 := by intro hp; exact False.elim ((by norm_num : ¬ (5556:ℕ).Prime) hp)
private theorem at_5557 : P 5557 := by intro _ hm; exact False.elim ((by decide : ¬ (5557 : ℕ) % 8 = 1) hm)
private theorem at_5558 : P 5558 := by intro hp; exact False.elim ((by norm_num : ¬ (5558:ℕ).Prime) hp)
private theorem at_5559 : P 5559 := by intro hp; exact False.elim ((by norm_num : ¬ (5559:ℕ).Prime) hp)
private theorem at_5560 : P 5560 := by intro hp; exact False.elim ((by norm_num : ¬ (5560:ℕ).Prime) hp)
private theorem at_5561 : P 5561 := by intro hp; exact False.elim ((by norm_num : ¬ (5561:ℕ).Prime) hp)
private theorem at_5562 : P 5562 := by intro hp; exact False.elim ((by norm_num : ¬ (5562:ℕ).Prime) hp)
private theorem at_5563 : P 5563 := by intro _ hm; exact False.elim ((by decide : ¬ (5563 : ℕ) % 8 = 1) hm)
private theorem at_5564 : P 5564 := by intro hp; exact False.elim ((by norm_num : ¬ (5564:ℕ).Prime) hp)
private theorem at_5565 : P 5565 := by intro hp; exact False.elim ((by norm_num : ¬ (5565:ℕ).Prime) hp)
private theorem at_5566 : P 5566 := by intro hp; exact False.elim ((by norm_num : ¬ (5566:ℕ).Prime) hp)
private theorem at_5567 : P 5567 := by intro hp; exact False.elim ((by norm_num : ¬ (5567:ℕ).Prime) hp)
private theorem at_5568 : P 5568 := by intro hp; exact False.elim ((by norm_num : ¬ (5568:ℕ).Prime) hp)
private theorem at_5569 : P 5569 := by intro _ _; exact ⟨10, by decide, by decide, pr_31013861⟩
private theorem at_5570 : P 5570 := by intro hp; exact False.elim ((by norm_num : ¬ (5570:ℕ).Prime) hp)
private theorem at_5571 : P 5571 := by intro hp; exact False.elim ((by norm_num : ¬ (5571:ℕ).Prime) hp)
private theorem at_5572 : P 5572 := by intro hp; exact False.elim ((by norm_num : ¬ (5572:ℕ).Prime) hp)
private theorem at_5573 : P 5573 := by intro _ hm; exact False.elim ((by decide : ¬ (5573 : ℕ) % 8 = 1) hm)
private theorem at_5574 : P 5574 := by intro hp; exact False.elim ((by norm_num : ¬ (5574:ℕ).Prime) hp)
private theorem at_5575 : P 5575 := by intro hp; exact False.elim ((by norm_num : ¬ (5575:ℕ).Prime) hp)
private theorem at_5576 : P 5576 := by intro hp; exact False.elim ((by norm_num : ¬ (5576:ℕ).Prime) hp)
private theorem at_5577 : P 5577 := by intro hp; exact False.elim ((by norm_num : ¬ (5577:ℕ).Prime) hp)
private theorem at_5578 : P 5578 := by intro hp; exact False.elim ((by norm_num : ¬ (5578:ℕ).Prime) hp)
private theorem at_5579 : P 5579 := by intro hp; exact False.elim ((by norm_num : ¬ (5579:ℕ).Prime) hp)
private theorem at_5580 : P 5580 := by intro hp; exact False.elim ((by norm_num : ¬ (5580:ℕ).Prime) hp)
private theorem at_5581 : P 5581 := by intro _ hm; exact False.elim ((by decide : ¬ (5581 : ℕ) % 8 = 1) hm)
private theorem at_5582 : P 5582 := by intro hp; exact False.elim ((by norm_num : ¬ (5582:ℕ).Prime) hp)
private theorem at_5583 : P 5583 := by intro hp; exact False.elim ((by norm_num : ¬ (5583:ℕ).Prime) hp)
private theorem at_5584 : P 5584 := by intro hp; exact False.elim ((by norm_num : ¬ (5584:ℕ).Prime) hp)
private theorem at_5585 : P 5585 := by intro hp; exact False.elim ((by norm_num : ¬ (5585:ℕ).Prime) hp)
private theorem at_5586 : P 5586 := by intro hp; exact False.elim ((by norm_num : ¬ (5586:ℕ).Prime) hp)
private theorem at_5587 : P 5587 := by intro hp; exact False.elim ((by norm_num : ¬ (5587:ℕ).Prime) hp)
private theorem at_5588 : P 5588 := by intro hp; exact False.elim ((by norm_num : ¬ (5588:ℕ).Prime) hp)
private theorem at_5589 : P 5589 := by intro hp; exact False.elim ((by norm_num : ¬ (5589:ℕ).Prime) hp)
private theorem at_5590 : P 5590 := by intro hp; exact False.elim ((by norm_num : ¬ (5590:ℕ).Prime) hp)
private theorem at_5591 : P 5591 := by intro _ hm; exact False.elim ((by decide : ¬ (5591 : ℕ) % 8 = 1) hm)
private theorem at_5592 : P 5592 := by intro hp; exact False.elim ((by norm_num : ¬ (5592:ℕ).Prime) hp)
private theorem at_5593 : P 5593 := by intro hp; exact False.elim ((by norm_num : ¬ (5593:ℕ).Prime) hp)
private theorem at_5594 : P 5594 := by intro hp; exact False.elim ((by norm_num : ¬ (5594:ℕ).Prime) hp)
private theorem at_5595 : P 5595 := by intro hp; exact False.elim ((by norm_num : ¬ (5595:ℕ).Prime) hp)
private theorem at_5596 : P 5596 := by intro hp; exact False.elim ((by norm_num : ¬ (5596:ℕ).Prime) hp)
private theorem at_5597 : P 5597 := by intro hp; exact False.elim ((by norm_num : ¬ (5597:ℕ).Prime) hp)
private theorem at_5598 : P 5598 := by intro hp; exact False.elim ((by norm_num : ¬ (5598:ℕ).Prime) hp)
private theorem at_5599 : P 5599 := by intro hp; exact False.elim ((by norm_num : ¬ (5599:ℕ).Prime) hp)
private theorem at_5600 : P 5600 := by intro hp; exact False.elim ((by norm_num : ¬ (5600:ℕ).Prime) hp)
private theorem at_5601 : P 5601 := by intro hp; exact False.elim ((by norm_num : ¬ (5601:ℕ).Prime) hp)
private theorem at_5602 : P 5602 := by intro hp; exact False.elim ((by norm_num : ¬ (5602:ℕ).Prime) hp)
private theorem at_5603 : P 5603 := by intro hp; exact False.elim ((by norm_num : ¬ (5603:ℕ).Prime) hp)
private theorem at_5604 : P 5604 := by intro hp; exact False.elim ((by norm_num : ¬ (5604:ℕ).Prime) hp)
private theorem at_5605 : P 5605 := by intro hp; exact False.elim ((by norm_num : ¬ (5605:ℕ).Prime) hp)
private theorem at_5606 : P 5606 := by intro hp; exact False.elim ((by norm_num : ¬ (5606:ℕ).Prime) hp)
private theorem at_5607 : P 5607 := by intro hp; exact False.elim ((by norm_num : ¬ (5607:ℕ).Prime) hp)
private theorem at_5608 : P 5608 := by intro hp; exact False.elim ((by norm_num : ¬ (5608:ℕ).Prime) hp)
private theorem at_5609 : P 5609 := by intro hp; exact False.elim ((by norm_num : ¬ (5609:ℕ).Prime) hp)
private theorem at_5610 : P 5610 := by intro hp; exact False.elim ((by norm_num : ¬ (5610:ℕ).Prime) hp)
private theorem at_5611 : P 5611 := by intro hp; exact False.elim ((by norm_num : ¬ (5611:ℕ).Prime) hp)
private theorem at_5612 : P 5612 := by intro hp; exact False.elim ((by norm_num : ¬ (5612:ℕ).Prime) hp)
private theorem at_5613 : P 5613 := by intro hp; exact False.elim ((by norm_num : ¬ (5613:ℕ).Prime) hp)
private theorem at_5614 : P 5614 := by intro hp; exact False.elim ((by norm_num : ¬ (5614:ℕ).Prime) hp)
private theorem at_5615 : P 5615 := by intro hp; exact False.elim ((by norm_num : ¬ (5615:ℕ).Prime) hp)
private theorem at_5616 : P 5616 := by intro hp; exact False.elim ((by norm_num : ¬ (5616:ℕ).Prime) hp)
private theorem at_5617 : P 5617 := by intro hp; exact False.elim ((by norm_num : ¬ (5617:ℕ).Prime) hp)
private theorem at_5618 : P 5618 := by intro hp; exact False.elim ((by norm_num : ¬ (5618:ℕ).Prime) hp)
private theorem at_5619 : P 5619 := by intro hp; exact False.elim ((by norm_num : ¬ (5619:ℕ).Prime) hp)
private theorem at_5620 : P 5620 := by intro hp; exact False.elim ((by norm_num : ¬ (5620:ℕ).Prime) hp)
private theorem at_5621 : P 5621 := by intro hp; exact False.elim ((by norm_num : ¬ (5621:ℕ).Prime) hp)
private theorem at_5622 : P 5622 := by intro hp; exact False.elim ((by norm_num : ¬ (5622:ℕ).Prime) hp)
private theorem at_5623 : P 5623 := by intro _ hm; exact False.elim ((by decide : ¬ (5623 : ℕ) % 8 = 1) hm)
private theorem at_5624 : P 5624 := by intro hp; exact False.elim ((by norm_num : ¬ (5624:ℕ).Prime) hp)
private theorem at_5625 : P 5625 := by intro hp; exact False.elim ((by norm_num : ¬ (5625:ℕ).Prime) hp)
private theorem at_5626 : P 5626 := by intro hp; exact False.elim ((by norm_num : ¬ (5626:ℕ).Prime) hp)
private theorem at_5627 : P 5627 := by intro hp; exact False.elim ((by norm_num : ¬ (5627:ℕ).Prime) hp)
private theorem at_5628 : P 5628 := by intro hp; exact False.elim ((by norm_num : ¬ (5628:ℕ).Prime) hp)
private theorem at_5629 : P 5629 := by intro hp; exact False.elim ((by norm_num : ¬ (5629:ℕ).Prime) hp)
private theorem at_5630 : P 5630 := by intro hp; exact False.elim ((by norm_num : ¬ (5630:ℕ).Prime) hp)
private theorem at_5631 : P 5631 := by intro hp; exact False.elim ((by norm_num : ¬ (5631:ℕ).Prime) hp)
private theorem at_5632 : P 5632 := by intro hp; exact False.elim ((by norm_num : ¬ (5632:ℕ).Prime) hp)
private theorem at_5633 : P 5633 := by intro hp; exact False.elim ((by norm_num : ¬ (5633:ℕ).Prime) hp)
private theorem at_5634 : P 5634 := by intro hp; exact False.elim ((by norm_num : ¬ (5634:ℕ).Prime) hp)
private theorem at_5635 : P 5635 := by intro hp; exact False.elim ((by norm_num : ¬ (5635:ℕ).Prime) hp)
private theorem at_5636 : P 5636 := by intro hp; exact False.elim ((by norm_num : ¬ (5636:ℕ).Prime) hp)
private theorem at_5637 : P 5637 := by intro hp; exact False.elim ((by norm_num : ¬ (5637:ℕ).Prime) hp)
private theorem at_5638 : P 5638 := by intro hp; exact False.elim ((by norm_num : ¬ (5638:ℕ).Prime) hp)
private theorem at_5639 : P 5639 := by intro _ hm; exact False.elim ((by decide : ¬ (5639 : ℕ) % 8 = 1) hm)
private theorem at_5640 : P 5640 := by intro hp; exact False.elim ((by norm_num : ¬ (5640:ℕ).Prime) hp)
private theorem at_5641 : P 5641 := by intro _ _; exact ⟨4, by decide, by decide, pr_31820897⟩
private theorem at_5642 : P 5642 := by intro hp; exact False.elim ((by norm_num : ¬ (5642:ℕ).Prime) hp)
private theorem at_5643 : P 5643 := by intro hp; exact False.elim ((by norm_num : ¬ (5643:ℕ).Prime) hp)
private theorem at_5644 : P 5644 := by intro hp; exact False.elim ((by norm_num : ¬ (5644:ℕ).Prime) hp)
private theorem at_5645 : P 5645 := by intro hp; exact False.elim ((by norm_num : ¬ (5645:ℕ).Prime) hp)
private theorem at_5646 : P 5646 := by intro hp; exact False.elim ((by norm_num : ¬ (5646:ℕ).Prime) hp)
private theorem at_5647 : P 5647 := by intro _ hm; exact False.elim ((by decide : ¬ (5647 : ℕ) % 8 = 1) hm)
private theorem at_5648 : P 5648 := by intro hp; exact False.elim ((by norm_num : ¬ (5648:ℕ).Prime) hp)
private theorem at_5649 : P 5649 := by intro hp; exact False.elim ((by norm_num : ¬ (5649:ℕ).Prime) hp)
private theorem at_5650 : P 5650 := by intro hp; exact False.elim ((by norm_num : ¬ (5650:ℕ).Prime) hp)
private theorem at_5651 : P 5651 := by intro _ hm; exact False.elim ((by decide : ¬ (5651 : ℕ) % 8 = 1) hm)
private theorem at_5652 : P 5652 := by intro hp; exact False.elim ((by norm_num : ¬ (5652:ℕ).Prime) hp)
private theorem at_5653 : P 5653 := by intro _ hm; exact False.elim ((by decide : ¬ (5653 : ℕ) % 8 = 1) hm)
private theorem at_5654 : P 5654 := by intro hp; exact False.elim ((by norm_num : ¬ (5654:ℕ).Prime) hp)
private theorem at_5655 : P 5655 := by intro hp; exact False.elim ((by norm_num : ¬ (5655:ℕ).Prime) hp)
private theorem at_5656 : P 5656 := by intro hp; exact False.elim ((by norm_num : ¬ (5656:ℕ).Prime) hp)
private theorem at_5657 : P 5657 := by intro _ _; exact ⟨2, by decide, by decide, pr_32001653⟩
private theorem at_5658 : P 5658 := by intro hp; exact False.elim ((by norm_num : ¬ (5658:ℕ).Prime) hp)
private theorem at_5659 : P 5659 := by intro _ hm; exact False.elim ((by decide : ¬ (5659 : ℕ) % 8 = 1) hm)
private theorem at_5660 : P 5660 := by intro hp; exact False.elim ((by norm_num : ¬ (5660:ℕ).Prime) hp)
private theorem at_5661 : P 5661 := by intro hp; exact False.elim ((by norm_num : ¬ (5661:ℕ).Prime) hp)
private theorem at_5662 : P 5662 := by intro hp; exact False.elim ((by norm_num : ¬ (5662:ℕ).Prime) hp)
private theorem at_5663 : P 5663 := by intro hp; exact False.elim ((by norm_num : ¬ (5663:ℕ).Prime) hp)
private theorem at_5664 : P 5664 := by intro hp; exact False.elim ((by norm_num : ¬ (5664:ℕ).Prime) hp)
private theorem at_5665 : P 5665 := by intro hp; exact False.elim ((by norm_num : ¬ (5665:ℕ).Prime) hp)
private theorem at_5666 : P 5666 := by intro hp; exact False.elim ((by norm_num : ¬ (5666:ℕ).Prime) hp)
private theorem at_5667 : P 5667 := by intro hp; exact False.elim ((by norm_num : ¬ (5667:ℕ).Prime) hp)
private theorem at_5668 : P 5668 := by intro hp; exact False.elim ((by norm_num : ¬ (5668:ℕ).Prime) hp)
private theorem at_5669 : P 5669 := by intro _ hm; exact False.elim ((by decide : ¬ (5669 : ℕ) % 8 = 1) hm)
private theorem at_5670 : P 5670 := by intro hp; exact False.elim ((by norm_num : ¬ (5670:ℕ).Prime) hp)
private theorem at_5671 : P 5671 := by intro hp; exact False.elim ((by norm_num : ¬ (5671:ℕ).Prime) hp)
private theorem at_5672 : P 5672 := by intro hp; exact False.elim ((by norm_num : ¬ (5672:ℕ).Prime) hp)
private theorem at_5673 : P 5673 := by intro hp; exact False.elim ((by norm_num : ¬ (5673:ℕ).Prime) hp)
private theorem at_5674 : P 5674 := by intro hp; exact False.elim ((by norm_num : ¬ (5674:ℕ).Prime) hp)
private theorem at_5675 : P 5675 := by intro hp; exact False.elim ((by norm_num : ¬ (5675:ℕ).Prime) hp)
private theorem at_5676 : P 5676 := by intro hp; exact False.elim ((by norm_num : ¬ (5676:ℕ).Prime) hp)
private theorem at_5677 : P 5677 := by intro hp; exact False.elim ((by norm_num : ¬ (5677:ℕ).Prime) hp)
private theorem at_5678 : P 5678 := by intro hp; exact False.elim ((by norm_num : ¬ (5678:ℕ).Prime) hp)
private theorem at_5679 : P 5679 := by intro hp; exact False.elim ((by norm_num : ¬ (5679:ℕ).Prime) hp)
private theorem at_5680 : P 5680 := by intro hp; exact False.elim ((by norm_num : ¬ (5680:ℕ).Prime) hp)
private theorem at_5681 : P 5681 := by intro hp; exact False.elim ((by norm_num : ¬ (5681:ℕ).Prime) hp)
private theorem at_5682 : P 5682 := by intro hp; exact False.elim ((by norm_num : ¬ (5682:ℕ).Prime) hp)
private theorem at_5683 : P 5683 := by intro _ hm; exact False.elim ((by decide : ¬ (5683 : ℕ) % 8 = 1) hm)
private theorem at_5684 : P 5684 := by intro hp; exact False.elim ((by norm_num : ¬ (5684:ℕ).Prime) hp)
private theorem at_5685 : P 5685 := by intro hp; exact False.elim ((by norm_num : ¬ (5685:ℕ).Prime) hp)
private theorem at_5686 : P 5686 := by intro hp; exact False.elim ((by norm_num : ¬ (5686:ℕ).Prime) hp)
private theorem at_5687 : P 5687 := by intro hp; exact False.elim ((by norm_num : ¬ (5687:ℕ).Prime) hp)
private theorem at_5688 : P 5688 := by intro hp; exact False.elim ((by norm_num : ¬ (5688:ℕ).Prime) hp)
private theorem at_5689 : P 5689 := by intro _ _; exact ⟨6, by decide, by decide, pr_32364757⟩
private theorem at_5690 : P 5690 := by intro hp; exact False.elim ((by norm_num : ¬ (5690:ℕ).Prime) hp)
private theorem at_5691 : P 5691 := by intro hp; exact False.elim ((by norm_num : ¬ (5691:ℕ).Prime) hp)
private theorem at_5692 : P 5692 := by intro hp; exact False.elim ((by norm_num : ¬ (5692:ℕ).Prime) hp)
private theorem at_5693 : P 5693 := by intro _ hm; exact False.elim ((by decide : ¬ (5693 : ℕ) % 8 = 1) hm)
private theorem at_5694 : P 5694 := by intro hp; exact False.elim ((by norm_num : ¬ (5694:ℕ).Prime) hp)
private theorem at_5695 : P 5695 := by intro hp; exact False.elim ((by norm_num : ¬ (5695:ℕ).Prime) hp)
private theorem at_5696 : P 5696 := by intro hp; exact False.elim ((by norm_num : ¬ (5696:ℕ).Prime) hp)
private theorem at_5697 : P 5697 := by intro hp; exact False.elim ((by norm_num : ¬ (5697:ℕ).Prime) hp)
private theorem at_5698 : P 5698 := by intro hp; exact False.elim ((by norm_num : ¬ (5698:ℕ).Prime) hp)
private theorem at_5699 : P 5699 := by intro hp; exact False.elim ((by norm_num : ¬ (5699:ℕ).Prime) hp)
private theorem at_5700 : P 5700 := by intro hp; exact False.elim ((by norm_num : ¬ (5700:ℕ).Prime) hp)
private theorem at_5701 : P 5701 := by intro _ hm; exact False.elim ((by decide : ¬ (5701 : ℕ) % 8 = 1) hm)
private theorem at_5702 : P 5702 := by intro hp; exact False.elim ((by norm_num : ¬ (5702:ℕ).Prime) hp)
private theorem at_5703 : P 5703 := by intro hp; exact False.elim ((by norm_num : ¬ (5703:ℕ).Prime) hp)
private theorem at_5704 : P 5704 := by intro hp; exact False.elim ((by norm_num : ¬ (5704:ℕ).Prime) hp)
private theorem at_5705 : P 5705 := by intro hp; exact False.elim ((by norm_num : ¬ (5705:ℕ).Prime) hp)
private theorem at_5706 : P 5706 := by intro hp; exact False.elim ((by norm_num : ¬ (5706:ℕ).Prime) hp)
private theorem at_5707 : P 5707 := by intro hp; exact False.elim ((by norm_num : ¬ (5707:ℕ).Prime) hp)
private theorem at_5708 : P 5708 := by intro hp; exact False.elim ((by norm_num : ¬ (5708:ℕ).Prime) hp)
private theorem at_5709 : P 5709 := by intro hp; exact False.elim ((by norm_num : ¬ (5709:ℕ).Prime) hp)
private theorem at_5710 : P 5710 := by intro hp; exact False.elim ((by norm_num : ¬ (5710:ℕ).Prime) hp)
private theorem at_5711 : P 5711 := by intro _ hm; exact False.elim ((by decide : ¬ (5711 : ℕ) % 8 = 1) hm)
private theorem at_5712 : P 5712 := by intro hp; exact False.elim ((by norm_num : ¬ (5712:ℕ).Prime) hp)
private theorem at_5713 : P 5713 := by intro hp; exact False.elim ((by norm_num : ¬ (5713:ℕ).Prime) hp)
private theorem at_5714 : P 5714 := by intro hp; exact False.elim ((by norm_num : ¬ (5714:ℕ).Prime) hp)
private theorem at_5715 : P 5715 := by intro hp; exact False.elim ((by norm_num : ¬ (5715:ℕ).Prime) hp)
private theorem at_5716 : P 5716 := by intro hp; exact False.elim ((by norm_num : ¬ (5716:ℕ).Prime) hp)
private theorem at_5717 : P 5717 := by intro _ hm; exact False.elim ((by decide : ¬ (5717 : ℕ) % 8 = 1) hm)
private theorem at_5718 : P 5718 := by intro hp; exact False.elim ((by norm_num : ¬ (5718:ℕ).Prime) hp)
private theorem at_5719 : P 5719 := by intro hp; exact False.elim ((by norm_num : ¬ (5719:ℕ).Prime) hp)
private theorem at_5720 : P 5720 := by intro hp; exact False.elim ((by norm_num : ¬ (5720:ℕ).Prime) hp)
private theorem at_5721 : P 5721 := by intro hp; exact False.elim ((by norm_num : ¬ (5721:ℕ).Prime) hp)
private theorem at_5722 : P 5722 := by intro hp; exact False.elim ((by norm_num : ¬ (5722:ℕ).Prime) hp)
private theorem at_5723 : P 5723 := by intro hp; exact False.elim ((by norm_num : ¬ (5723:ℕ).Prime) hp)
private theorem at_5724 : P 5724 := by intro hp; exact False.elim ((by norm_num : ¬ (5724:ℕ).Prime) hp)
private theorem at_5725 : P 5725 := by intro hp; exact False.elim ((by norm_num : ¬ (5725:ℕ).Prime) hp)
private theorem at_5726 : P 5726 := by intro hp; exact False.elim ((by norm_num : ¬ (5726:ℕ).Prime) hp)
private theorem at_5727 : P 5727 := by intro hp; exact False.elim ((by norm_num : ¬ (5727:ℕ).Prime) hp)
private theorem at_5728 : P 5728 := by intro hp; exact False.elim ((by norm_num : ¬ (5728:ℕ).Prime) hp)
private theorem at_5729 : P 5729 := by intro hp; exact False.elim ((by norm_num : ¬ (5729:ℕ).Prime) hp)
private theorem at_5730 : P 5730 := by intro hp; exact False.elim ((by norm_num : ¬ (5730:ℕ).Prime) hp)
private theorem at_5731 : P 5731 := by intro hp; exact False.elim ((by norm_num : ¬ (5731:ℕ).Prime) hp)
private theorem at_5732 : P 5732 := by intro hp; exact False.elim ((by norm_num : ¬ (5732:ℕ).Prime) hp)
private theorem at_5733 : P 5733 := by intro hp; exact False.elim ((by norm_num : ¬ (5733:ℕ).Prime) hp)
private theorem at_5734 : P 5734 := by intro hp; exact False.elim ((by norm_num : ¬ (5734:ℕ).Prime) hp)
private theorem at_5735 : P 5735 := by intro hp; exact False.elim ((by norm_num : ¬ (5735:ℕ).Prime) hp)
private theorem at_5736 : P 5736 := by intro hp; exact False.elim ((by norm_num : ¬ (5736:ℕ).Prime) hp)
private theorem at_5737 : P 5737 := by intro _ _; exact ⟨10, by decide, by decide, pr_32913269⟩
private theorem at_5738 : P 5738 := by intro hp; exact False.elim ((by norm_num : ¬ (5738:ℕ).Prime) hp)
private theorem at_5739 : P 5739 := by intro hp; exact False.elim ((by norm_num : ¬ (5739:ℕ).Prime) hp)
private theorem at_5740 : P 5740 := by intro hp; exact False.elim ((by norm_num : ¬ (5740:ℕ).Prime) hp)
private theorem at_5741 : P 5741 := by intro _ hm; exact False.elim ((by decide : ¬ (5741 : ℕ) % 8 = 1) hm)
private theorem at_5742 : P 5742 := by intro hp; exact False.elim ((by norm_num : ¬ (5742:ℕ).Prime) hp)
private theorem at_5743 : P 5743 := by intro _ hm; exact False.elim ((by decide : ¬ (5743 : ℕ) % 8 = 1) hm)
private theorem at_5744 : P 5744 := by intro hp; exact False.elim ((by norm_num : ¬ (5744:ℕ).Prime) hp)
private theorem at_5745 : P 5745 := by intro hp; exact False.elim ((by norm_num : ¬ (5745:ℕ).Prime) hp)
private theorem at_5746 : P 5746 := by intro hp; exact False.elim ((by norm_num : ¬ (5746:ℕ).Prime) hp)
private theorem at_5747 : P 5747 := by intro hp; exact False.elim ((by norm_num : ¬ (5747:ℕ).Prime) hp)
private theorem at_5748 : P 5748 := by intro hp; exact False.elim ((by norm_num : ¬ (5748:ℕ).Prime) hp)
private theorem at_5749 : P 5749 := by intro _ hm; exact False.elim ((by decide : ¬ (5749 : ℕ) % 8 = 1) hm)
private theorem at_5750 : P 5750 := by intro hp; exact False.elim ((by norm_num : ¬ (5750:ℕ).Prime) hp)

set_option maxRecDepth 1000000 in
private theorem block_0 (v : Fin 15) : P (5451 + 1*v.val) := by
  fin_cases v
  · exact at_5451
  · exact at_5452
  · exact at_5453
  · exact at_5454
  · exact at_5455
  · exact at_5456
  · exact at_5457
  · exact at_5458
  · exact at_5459
  · exact at_5460
  · exact at_5461
  · exact at_5462
  · exact at_5463
  · exact at_5464
  · exact at_5465

set_option maxRecDepth 1000000 in
private theorem block_15 (v : Fin 15) : P (5466 + 1*v.val) := by
  fin_cases v
  · exact at_5466
  · exact at_5467
  · exact at_5468
  · exact at_5469
  · exact at_5470
  · exact at_5471
  · exact at_5472
  · exact at_5473
  · exact at_5474
  · exact at_5475
  · exact at_5476
  · exact at_5477
  · exact at_5478
  · exact at_5479
  · exact at_5480

set_option maxRecDepth 1000000 in
private theorem block_30 (v : Fin 15) : P (5481 + 1*v.val) := by
  fin_cases v
  · exact at_5481
  · exact at_5482
  · exact at_5483
  · exact at_5484
  · exact at_5485
  · exact at_5486
  · exact at_5487
  · exact at_5488
  · exact at_5489
  · exact at_5490
  · exact at_5491
  · exact at_5492
  · exact at_5493
  · exact at_5494
  · exact at_5495

set_option maxRecDepth 1000000 in
private theorem block_45 (v : Fin 15) : P (5496 + 1*v.val) := by
  fin_cases v
  · exact at_5496
  · exact at_5497
  · exact at_5498
  · exact at_5499
  · exact at_5500
  · exact at_5501
  · exact at_5502
  · exact at_5503
  · exact at_5504
  · exact at_5505
  · exact at_5506
  · exact at_5507
  · exact at_5508
  · exact at_5509
  · exact at_5510

set_option maxRecDepth 1000000 in
private theorem block_60 (v : Fin 15) : P (5511 + 1*v.val) := by
  fin_cases v
  · exact at_5511
  · exact at_5512
  · exact at_5513
  · exact at_5514
  · exact at_5515
  · exact at_5516
  · exact at_5517
  · exact at_5518
  · exact at_5519
  · exact at_5520
  · exact at_5521
  · exact at_5522
  · exact at_5523
  · exact at_5524
  · exact at_5525

set_option maxRecDepth 1000000 in
private theorem block_75 (v : Fin 15) : P (5526 + 1*v.val) := by
  fin_cases v
  · exact at_5526
  · exact at_5527
  · exact at_5528
  · exact at_5529
  · exact at_5530
  · exact at_5531
  · exact at_5532
  · exact at_5533
  · exact at_5534
  · exact at_5535
  · exact at_5536
  · exact at_5537
  · exact at_5538
  · exact at_5539
  · exact at_5540

set_option maxRecDepth 1000000 in
private theorem block_90 (v : Fin 15) : P (5541 + 1*v.val) := by
  fin_cases v
  · exact at_5541
  · exact at_5542
  · exact at_5543
  · exact at_5544
  · exact at_5545
  · exact at_5546
  · exact at_5547
  · exact at_5548
  · exact at_5549
  · exact at_5550
  · exact at_5551
  · exact at_5552
  · exact at_5553
  · exact at_5554
  · exact at_5555

set_option maxRecDepth 1000000 in
private theorem block_105 (v : Fin 15) : P (5556 + 1*v.val) := by
  fin_cases v
  · exact at_5556
  · exact at_5557
  · exact at_5558
  · exact at_5559
  · exact at_5560
  · exact at_5561
  · exact at_5562
  · exact at_5563
  · exact at_5564
  · exact at_5565
  · exact at_5566
  · exact at_5567
  · exact at_5568
  · exact at_5569
  · exact at_5570

set_option maxRecDepth 1000000 in
private theorem block_120 (v : Fin 15) : P (5571 + 1*v.val) := by
  fin_cases v
  · exact at_5571
  · exact at_5572
  · exact at_5573
  · exact at_5574
  · exact at_5575
  · exact at_5576
  · exact at_5577
  · exact at_5578
  · exact at_5579
  · exact at_5580
  · exact at_5581
  · exact at_5582
  · exact at_5583
  · exact at_5584
  · exact at_5585

set_option maxRecDepth 1000000 in
private theorem block_135 (v : Fin 15) : P (5586 + 1*v.val) := by
  fin_cases v
  · exact at_5586
  · exact at_5587
  · exact at_5588
  · exact at_5589
  · exact at_5590
  · exact at_5591
  · exact at_5592
  · exact at_5593
  · exact at_5594
  · exact at_5595
  · exact at_5596
  · exact at_5597
  · exact at_5598
  · exact at_5599
  · exact at_5600

set_option maxRecDepth 1000000 in
private theorem block_150 (v : Fin 15) : P (5601 + 1*v.val) := by
  fin_cases v
  · exact at_5601
  · exact at_5602
  · exact at_5603
  · exact at_5604
  · exact at_5605
  · exact at_5606
  · exact at_5607
  · exact at_5608
  · exact at_5609
  · exact at_5610
  · exact at_5611
  · exact at_5612
  · exact at_5613
  · exact at_5614
  · exact at_5615

set_option maxRecDepth 1000000 in
private theorem block_165 (v : Fin 15) : P (5616 + 1*v.val) := by
  fin_cases v
  · exact at_5616
  · exact at_5617
  · exact at_5618
  · exact at_5619
  · exact at_5620
  · exact at_5621
  · exact at_5622
  · exact at_5623
  · exact at_5624
  · exact at_5625
  · exact at_5626
  · exact at_5627
  · exact at_5628
  · exact at_5629
  · exact at_5630

set_option maxRecDepth 1000000 in
private theorem block_180 (v : Fin 15) : P (5631 + 1*v.val) := by
  fin_cases v
  · exact at_5631
  · exact at_5632
  · exact at_5633
  · exact at_5634
  · exact at_5635
  · exact at_5636
  · exact at_5637
  · exact at_5638
  · exact at_5639
  · exact at_5640
  · exact at_5641
  · exact at_5642
  · exact at_5643
  · exact at_5644
  · exact at_5645

set_option maxRecDepth 1000000 in
private theorem block_195 (v : Fin 15) : P (5646 + 1*v.val) := by
  fin_cases v
  · exact at_5646
  · exact at_5647
  · exact at_5648
  · exact at_5649
  · exact at_5650
  · exact at_5651
  · exact at_5652
  · exact at_5653
  · exact at_5654
  · exact at_5655
  · exact at_5656
  · exact at_5657
  · exact at_5658
  · exact at_5659
  · exact at_5660

set_option maxRecDepth 1000000 in
private theorem block_210 (v : Fin 15) : P (5661 + 1*v.val) := by
  fin_cases v
  · exact at_5661
  · exact at_5662
  · exact at_5663
  · exact at_5664
  · exact at_5665
  · exact at_5666
  · exact at_5667
  · exact at_5668
  · exact at_5669
  · exact at_5670
  · exact at_5671
  · exact at_5672
  · exact at_5673
  · exact at_5674
  · exact at_5675

set_option maxRecDepth 1000000 in
private theorem block_225 (v : Fin 15) : P (5676 + 1*v.val) := by
  fin_cases v
  · exact at_5676
  · exact at_5677
  · exact at_5678
  · exact at_5679
  · exact at_5680
  · exact at_5681
  · exact at_5682
  · exact at_5683
  · exact at_5684
  · exact at_5685
  · exact at_5686
  · exact at_5687
  · exact at_5688
  · exact at_5689
  · exact at_5690

set_option maxRecDepth 1000000 in
private theorem block_240 (v : Fin 15) : P (5691 + 1*v.val) := by
  fin_cases v
  · exact at_5691
  · exact at_5692
  · exact at_5693
  · exact at_5694
  · exact at_5695
  · exact at_5696
  · exact at_5697
  · exact at_5698
  · exact at_5699
  · exact at_5700
  · exact at_5701
  · exact at_5702
  · exact at_5703
  · exact at_5704
  · exact at_5705

set_option maxRecDepth 1000000 in
private theorem block_255 (v : Fin 15) : P (5706 + 1*v.val) := by
  fin_cases v
  · exact at_5706
  · exact at_5707
  · exact at_5708
  · exact at_5709
  · exact at_5710
  · exact at_5711
  · exact at_5712
  · exact at_5713
  · exact at_5714
  · exact at_5715
  · exact at_5716
  · exact at_5717
  · exact at_5718
  · exact at_5719
  · exact at_5720

set_option maxRecDepth 1000000 in
private theorem block_270 (v : Fin 15) : P (5721 + 1*v.val) := by
  fin_cases v
  · exact at_5721
  · exact at_5722
  · exact at_5723
  · exact at_5724
  · exact at_5725
  · exact at_5726
  · exact at_5727
  · exact at_5728
  · exact at_5729
  · exact at_5730
  · exact at_5731
  · exact at_5732
  · exact at_5733
  · exact at_5734
  · exact at_5735

set_option maxRecDepth 1000000 in
private theorem block_285 (v : Fin 15) : P (5736 + 1*v.val) := by
  fin_cases v
  · exact at_5736
  · exact at_5737
  · exact at_5738
  · exact at_5739
  · exact at_5740
  · exact at_5741
  · exact at_5742
  · exact at_5743
  · exact at_5744
  · exact at_5745
  · exact at_5746
  · exact at_5747
  · exact at_5748
  · exact at_5749
  · exact at_5750

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem proof : OMA.R_oeis_a057368_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n hn hu
  let i := n - 5451
  by_cases h15 : i < 15
  · have hlo : 0 ≤ i := by omega
    let v : Fin 15 := ⟨i-0, by omega⟩
    have he : 5451 + 1*v.val = n := by
      change 5451 + 1*(i-0) = n
      dsimp only [i]
      omega
    have hp : P n := he ▸ block_0 v
    exact hp
  by_cases h30 : i < 30
  · have hlo : 15 ≤ i := by omega
    let v : Fin 15 := ⟨i-15, by omega⟩
    have he : 5466 + 1*v.val = n := by
      change 5466 + 1*(i-15) = n
      dsimp only [i]
      omega
    have hp : P n := he ▸ block_15 v
    exact hp
  by_cases h45 : i < 45
  · have hlo : 30 ≤ i := by omega
    let v : Fin 15 := ⟨i-30, by omega⟩
    have he : 5481 + 1*v.val = n := by
      change 5481 + 1*(i-30) = n
      dsimp only [i]
      omega
    have hp : P n := he ▸ block_30 v
    exact hp
  by_cases h60 : i < 60
  · have hlo : 45 ≤ i := by omega
    let v : Fin 15 := ⟨i-45, by omega⟩
    have he : 5496 + 1*v.val = n := by
      change 5496 + 1*(i-45) = n
      dsimp only [i]
      omega
    have hp : P n := he ▸ block_45 v
    exact hp
  by_cases h75 : i < 75
  · have hlo : 60 ≤ i := by omega
    let v : Fin 15 := ⟨i-60, by omega⟩
    have he : 5511 + 1*v.val = n := by
      change 5511 + 1*(i-60) = n
      dsimp only [i]
      omega
    have hp : P n := he ▸ block_60 v
    exact hp
  by_cases h90 : i < 90
  · have hlo : 75 ≤ i := by omega
    let v : Fin 15 := ⟨i-75, by omega⟩
    have he : 5526 + 1*v.val = n := by
      change 5526 + 1*(i-75) = n
      dsimp only [i]
      omega
    have hp : P n := he ▸ block_75 v
    exact hp
  by_cases h105 : i < 105
  · have hlo : 90 ≤ i := by omega
    let v : Fin 15 := ⟨i-90, by omega⟩
    have he : 5541 + 1*v.val = n := by
      change 5541 + 1*(i-90) = n
      dsimp only [i]
      omega
    have hp : P n := he ▸ block_90 v
    exact hp
  by_cases h120 : i < 120
  · have hlo : 105 ≤ i := by omega
    let v : Fin 15 := ⟨i-105, by omega⟩
    have he : 5556 + 1*v.val = n := by
      change 5556 + 1*(i-105) = n
      dsimp only [i]
      omega
    have hp : P n := he ▸ block_105 v
    exact hp
  by_cases h135 : i < 135
  · have hlo : 120 ≤ i := by omega
    let v : Fin 15 := ⟨i-120, by omega⟩
    have he : 5571 + 1*v.val = n := by
      change 5571 + 1*(i-120) = n
      dsimp only [i]
      omega
    have hp : P n := he ▸ block_120 v
    exact hp
  by_cases h150 : i < 150
  · have hlo : 135 ≤ i := by omega
    let v : Fin 15 := ⟨i-135, by omega⟩
    have he : 5586 + 1*v.val = n := by
      change 5586 + 1*(i-135) = n
      dsimp only [i]
      omega
    have hp : P n := he ▸ block_135 v
    exact hp
  by_cases h165 : i < 165
  · have hlo : 150 ≤ i := by omega
    let v : Fin 15 := ⟨i-150, by omega⟩
    have he : 5601 + 1*v.val = n := by
      change 5601 + 1*(i-150) = n
      dsimp only [i]
      omega
    have hp : P n := he ▸ block_150 v
    exact hp
  by_cases h180 : i < 180
  · have hlo : 165 ≤ i := by omega
    let v : Fin 15 := ⟨i-165, by omega⟩
    have he : 5616 + 1*v.val = n := by
      change 5616 + 1*(i-165) = n
      dsimp only [i]
      omega
    have hp : P n := he ▸ block_165 v
    exact hp
  by_cases h195 : i < 195
  · have hlo : 180 ≤ i := by omega
    let v : Fin 15 := ⟨i-180, by omega⟩
    have he : 5631 + 1*v.val = n := by
      change 5631 + 1*(i-180) = n
      dsimp only [i]
      omega
    have hp : P n := he ▸ block_180 v
    exact hp
  by_cases h210 : i < 210
  · have hlo : 195 ≤ i := by omega
    let v : Fin 15 := ⟨i-195, by omega⟩
    have he : 5646 + 1*v.val = n := by
      change 5646 + 1*(i-195) = n
      dsimp only [i]
      omega
    have hp : P n := he ▸ block_195 v
    exact hp
  by_cases h225 : i < 225
  · have hlo : 210 ≤ i := by omega
    let v : Fin 15 := ⟨i-210, by omega⟩
    have he : 5661 + 1*v.val = n := by
      change 5661 + 1*(i-210) = n
      dsimp only [i]
      omega
    have hp : P n := he ▸ block_210 v
    exact hp
  by_cases h240 : i < 240
  · have hlo : 225 ≤ i := by omega
    let v : Fin 15 := ⟨i-225, by omega⟩
    have he : 5676 + 1*v.val = n := by
      change 5676 + 1*(i-225) = n
      dsimp only [i]
      omega
    have hp : P n := he ▸ block_225 v
    exact hp
  by_cases h255 : i < 255
  · have hlo : 240 ≤ i := by omega
    let v : Fin 15 := ⟨i-240, by omega⟩
    have he : 5691 + 1*v.val = n := by
      change 5691 + 1*(i-240) = n
      dsimp only [i]
      omega
    have hp : P n := he ▸ block_240 v
    exact hp
  by_cases h270 : i < 270
  · have hlo : 255 ≤ i := by omega
    let v : Fin 15 := ⟨i-255, by omega⟩
    have he : 5706 + 1*v.val = n := by
      change 5706 + 1*(i-255) = n
      dsimp only [i]
      omega
    have hp : P n := he ▸ block_255 v
    exact hp
  by_cases h285 : i < 285
  · have hlo : 270 ≤ i := by omega
    let v : Fin 15 := ⟨i-270, by omega⟩
    have he : 5721 + 1*v.val = n := by
      change 5721 + 1*(i-270) = n
      dsimp only [i]
      omega
    have hp : P n := he ▸ block_270 v
    exact hp
  by_cases h300 : i < 300
  · have hlo : 285 ≤ i := by omega
    let v : Fin 15 := ⟨i-285, by omega⟩
    have he : 5736 + 1*v.val = n := by
      change 5736 + 1*(i-285) = n
      dsimp only [i]
      omega
    have hp : P n := he ▸ block_285 v
    exact hp
  · exfalso; dsimp only [i] at *; omega

end Cert057368

theorem OMA.solution : OMA.R_oeis_a057368_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := Cert057368.proof
