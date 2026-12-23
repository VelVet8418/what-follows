import RoundUpper

/-!
# A depth-3 strategy on 5 columns

Synthetic test, generated from a choice of query at mixed nodes.
The proof recomputes the labels and checks full coverage.
-/
namespace Transfers.Rounds.Case5
set_option maxRecDepth 4096
set_option maxHeartbeats 20000000

def game : Game 5 := ⟨(fun i => [4, 3, 3, 2, 1][i.val]?.getD 0), 4, 4, 8⟩

private def p1 : Plan 5 := .ask 3 [.stop true, .stop false, .stop true]
private def p2 : Plan 5 := .ask 2 [.stop true]
private def p3 : Plan 5 := .ask 4 [.stop false, .stop true]
private def p4 : Plan 5 := .ask 0 [.stop true, p1, p2, p3, .stop true]
private def p5 : Plan 5 := .ask 0 [.stop true]
private def p6 : Plan 5 := .ask 3 [p5, .stop false, .stop true]
private def p7 : Plan 5 := .ask 3 [.stop false, .stop false, .stop true]
private def p8 : Plan 5 := .ask 4 [p7, .stop true]
private def p9 : Plan 5 := .ask 1 [p4, p6, p8, .stop true]

theorem upper : Seq (Feasible game.c game.R) game.f 3 :=
  game.verify_ok (by decide) p9 (by decide +kernel)

#print axioms upper
end Transfers.Rounds.Case5
