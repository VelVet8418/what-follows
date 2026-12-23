import RoundUpper

/-!
# A depth-4 strategy on 6 columns

Synthetic test, generated from a choice of query at mixed nodes.
The proof recomputes the labels and checks full coverage.
-/
namespace Transfers.Rounds.Case6
set_option maxRecDepth 4096
set_option maxHeartbeats 20000000

def game : Game 6 := ⟨(fun i => [5, 4, 3, 3, 2, 1][i.val]?.getD 0), 9, 8, 9⟩

private def p1 : Plan 6 := .ask 1 [.stop true]
private def p2 : Plan 6 := .ask 0 [.stop false, .stop true, .stop false, .stop false, .stop false, p1]
private def p3 : Plan 6 := .ask 0 [.stop true]
private def p4 : Plan 6 := .ask 3 [.stop true]
private def p5 : Plan 6 := .ask 1 [.stop true]
private def p6 : Plan 6 := .ask 5 [.stop false, .stop true]
private def p7 : Plan 6 := .ask 0 [.stop true, .stop false, p4, p5, .stop false, p6]
private def p8 : Plan 6 := .ask 4 [p2, p3, p7]
private def p9 : Plan 6 := .ask 4 [.stop true]
private def p10 : Plan 6 := .ask 4 [.stop false, .stop false, .stop true]
private def p11 : Plan 6 := .ask 0 [p9, .stop false, .stop false, .stop false, .stop false, p10]
private def p12 : Plan 6 := .ask 5 [.stop false, p11]
private def p13 : Plan 6 := .ask 3 [.stop true]
private def p14 : Plan 6 := .ask 0 [p13]
private def p15 : Plan 6 := .ask 5 [.stop true]
private def p16 : Plan 6 := .ask 4 [.stop true]
private def p17 : Plan 6 := .ask 3 [.stop true]
private def p18 : Plan 6 := .ask 5 [.stop false, .stop true]
private def p19 : Plan 6 := .ask 0 [.stop true, p15, p16, p17, .stop false, p18]
private def p20 : Plan 6 := .ask 5 [.stop true]
private def p21 : Plan 6 := .ask 0 [p20]
private def p22 : Plan 6 := .ask 5 [.stop false, .stop true]
private def p23 : Plan 6 := .ask 3 [.stop false, .stop false, .stop false, p22]
private def p24 : Plan 6 := .ask 5 [.stop false, .stop true]
private def p25 : Plan 6 := .ask 4 [.stop false, .stop false, p24]
private def p26 : Plan 6 := .ask 4 [.stop false, .stop false, .stop true]
private def p27 : Plan 6 := .ask 5 [p26, .stop true]
private def p28 : Plan 6 := .ask 1 [p19, p21, p23, p25, p27]
private def p29 : Plan 6 := .ask 2 [p8, p12, p14, p28]

theorem upper : Seq (Feasible game.c game.R) game.f 4 :=
  game.verify_ok (by decide) p29 (by decide +kernel)

#print axioms upper
end Transfers.Rounds.Case6
