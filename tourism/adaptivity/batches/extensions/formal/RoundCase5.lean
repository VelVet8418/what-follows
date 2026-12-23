import RoundLower
import RoundUpper5

/-!
# All 3 rounds are needed on 5 columns

Synthetic certificate. The first number on each line after the node
constructor (and Boolean for a leaf) encodes fixed replies. Leaf pairs
encode one passing and one failing input. Other entries refer to earlier
nodes; see RoundEvidence for the digit convention. Each line is checked
separately by Lean. No search output is assumed correct.
-/
namespace Transfers.Rounds.Case5
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

private def h1 := game.leaf false 2145 1049664 33856 (by decide +kernel)
private def h2 := game.leaf false 32865 1049664 2112 (by decide +kernel)
private def h3 := game.leaf false 1048673 65600 33856 (by decide +kernel)
private def h4 := game.strong 97 [h1, h2, h3] (by decide +kernel)
private def h5 := game.leaf false 3137 1050656 34848 (by decide +kernel)
private def h6 := game.leaf false 35841 1050656 2112 (by decide +kernel)
private def h7 := game.leaf false 1051649 67584 34848 (by decide +kernel)
private def h8 := game.strong 3073 [h5, h6, h7] (by decide +kernel)
private def h9 := game.leaf false 1081345 3104 2112 (by decide +kernel)
private def h10 := game.strong 32769 [h2, h6, h9] (by decide +kernel)
private def h11 := game.strong 1048577 [h3, h7, h9] (by decide +kernel)
private def h12 := game.strong 1 [h4, h8, h10, h11] (by decide +kernel)
private def h13 := game.leaf true 34 1114113 1082369 (by decide +kernel)
private def h14 := game.leaf false 1060 1048579 32771 (by decide +kernel)
private def h15 := game.leaf false 66592 1081346 32771 (by decide +kernel)
private def h16 := game.leaf false 1049632 65538 32771 (by decide +kernel)
private def h17 := game.strong 1056 [h14, h15, h16] (by decide +kernel)
private def h18 := game.leaf false 32804 1048579 1027 (by decide +kernel)
private def h19 := game.leaf false 35872 1050625 2050 (by decide +kernel)
private def h20 := game.leaf false 1081376 3073 2050 (by decide +kernel)
private def h21 := game.strong 32800 [h18, h19, h20] (by decide +kernel)
private def h22 := game.leaf false 1048610 66561 34817 (by decide +kernel)
private def h23 := game.strong 1048608 [h22, h16, h20] (by decide +kernel)
private def h24 := game.weak 32 [h13, h17, h21, h23] [] (by decide +kernel)
private def h25 := game.leaf true 1026 1114113 1081377 (by decide +kernel)
private def h26 := game.leaf false 33796 1048579 35 (by decide +kernel)
private def h27 := game.leaf false 33888 1048641 66 (by decide +kernel)
private def h28 := game.leaf false 1082368 97 66 (by decide +kernel)
private def h29 := game.strong 33792 [h26, h27, h28] (by decide +kernel)
private def h30 := game.leaf false 1049602 65569 32833 (by decide +kernel)
private def h31 := game.strong 1049600 [h30, h16, h28] (by decide +kernel)
private def h32 := game.weak 1024 [h25, h17, h29, h31] [] (by decide +kernel)
private def h33 := game.strong 1081344 [h9, h20, h28] (by decide +kernel)
private def h34 := game.strong 32768 [h10, h21, h29, h33] (by decide +kernel)
private def h35 := game.strong 1048576 [h11, h23, h31, h33] (by decide +kernel)
private def h36 := game.weak 0 [h12, h24, h32, h34, h35] [h17] (by decide +kernel)

theorem lower : Need (Feasible game.c game.R) game.f 3 :=
  Game.from_node h36

theorem staircase : Stair game.c game.R game.f 3 :=
  sharp rfl lower upper

#print axioms lower
#print axioms staircase
end Transfers.Rounds.Case5
