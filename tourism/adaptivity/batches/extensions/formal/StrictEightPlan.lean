import RoundUpper

/-!
# A five-question strategy with both thresholds below the row totals

Generated with strict_material.py. Lean recomputes terminal labels and checks
all feasible replies, including unlisted branches with a default negative leaf.
-/
namespace Transfers.Rounds.StrictEight
set_option maxRecDepth 4096
set_option maxHeartbeats 20000000

def game : Game 8 := ⟨(fun i => [12, 9, 9, 7, 4, 2, 2, 1][i.val]?.getD 0), 17, 16, 24⟩

private def p1 : Plan 8 := .ask 6 [.stop false, .stop false, .stop true]
private def p2 : Plan 8 := .ask 5 [.stop false, .stop false, p1]
private def p3 : Plan 8 := .ask 0 [.stop false, .stop false, .stop false, .stop false, .stop false, .stop false, .stop false, .stop false, .stop false, .stop false, .stop false, .stop false, p2]
private def p4 : Plan 8 := .ask 5 [p1, p1, .stop true]
private def p5 : Plan 8 := .ask 0 [.stop false, .stop false, .stop false, .stop false, .stop false, .stop false, .stop false, .stop false, .stop false, .stop false, .stop false, .stop false, p4]
private def p6 : Plan 8 := .ask 2 [.stop false, .stop false, .stop false, .stop false, .stop false, .stop false, .stop false, .stop false, .stop false, .stop true]
private def p7 : Plan 8 := .ask 2 [.stop false, .stop false, .stop false, .stop false, .stop true]
private def p8 : Plan 8 := .ask 1 [.stop false, .stop false, .stop false, .stop false, p6, .stop false, .stop false, .stop false, .stop false, p7]
private def p9 : Plan 8 := .ask 2 [.stop true]
private def p10 : Plan 8 := .ask 1 [p6, .stop false, .stop false, .stop false, .stop false, .stop false, .stop false, .stop false, .stop false, p9]
private def p11 : Plan 8 := .ask 2 [.stop true, .stop true]
private def p12 : Plan 8 := .ask 1 [p11, p9]
private def p13 : Plan 8 := .ask 0 [p8, .stop false, .stop false, .stop false, p10, .stop false, .stop false, .stop false, .stop false, .stop false, .stop false, p4, p12]
private def p14 : Plan 8 := .ask 2 [.stop false, .stop false, .stop false, .stop false, .stop false, .stop false, .stop false, .stop false, .stop true, .stop true]
private def p15 : Plan 8 := .ask 2 [.stop false, .stop false, .stop false, .stop true, .stop true]
private def p16 : Plan 8 := .ask 1 [.stop false, .stop false, .stop false, p6, p14, .stop false, .stop false, .stop false, p7, p15]
private def p17 : Plan 8 := .ask 2 [.stop false, .stop false, .stop false, .stop true]
private def p18 : Plan 8 := .ask 1 [.stop false, .stop false, .stop false, p6, .stop false, .stop false, .stop false, .stop false, .stop false, p17]
private def p19 : Plan 8 := .ask 1 [p6, p6, .stop false, .stop false, .stop false, .stop false, .stop false, .stop false, .stop false, .stop true]
private def p20 : Plan 8 := .ask 1 [p14, .stop false, .stop false, .stop false, .stop false, .stop false, .stop false, .stop false, p9, .stop true]
private def p21 : Plan 8 := .ask 0 [p16, p18, .stop false, p19, p20, .stop false, .stop false, .stop false, .stop false, .stop false, p4, p12, .stop true]
private def p22 : Plan 8 := .ask 4 [p3, p3, p5, p13, p21]
private def p23 : Plan 8 := .ask 5 [p1, .stop false, .stop true]
private def p24 : Plan 8 := .ask 0 [.stop false, .stop false, .stop false, .stop false, .stop false, .stop false, .stop false, .stop false, .stop false, .stop false, .stop false, .stop false, p23]
private def p25 : Plan 8 := .ask 1 [p9]
private def p26 : Plan 8 := .ask 0 [.stop false, .stop false, .stop false, .stop false, .stop false, .stop false, .stop false, .stop false, .stop false, .stop false, .stop false, p23, p25]
private def p27 : Plan 8 := .ask 1 [p6, .stop false, .stop false, .stop false, .stop false, .stop false, .stop false, .stop false, .stop false, .stop true]
private def p28 : Plan 8 := .ask 0 [p18, .stop false, .stop false, p27, .stop false, .stop false, .stop false, .stop false, .stop false, .stop false, p23, p25, .stop true]
private def p29 : Plan 8 := .ask 4 [p3, .stop false, p24, p26, p28]
private def p30 : Plan 8 := .ask 4 [.stop false, .stop false, .stop false, .stop false, p19]
private def p31 : Plan 8 := .ask 4 [.stop false, .stop false, .stop false, p10, p20]
private def p32 : Plan 8 := .ask 0 [p31]
private def p33 : Plan 8 := .ask 2 [.stop false, .stop false, .stop false, .stop false, .stop false, .stop false, .stop false, .stop false, .stop false, p4]
private def p34 : Plan 8 := .ask 2 [.stop false, .stop false, .stop false, .stop false, .stop false, .stop false, .stop false, .stop false, .stop false, p23]
private def p35 : Plan 8 := .ask 1 [p33, p34, .stop false, .stop false, .stop false, .stop false, .stop false, .stop false, .stop false, p4]
private def p36 : Plan 8 := .ask 4 [.stop false, .stop false, .stop false, .stop false, .stop true]
private def p37 : Plan 8 := .ask 0 [.stop false, .stop false, .stop false, .stop false, .stop false, .stop false, p36]
private def p38 : Plan 8 := .ask 0 [p36]
private def p39 : Plan 8 := .ask 4 [.stop true, .stop true]
private def p40 : Plan 8 := .ask 4 [.stop true]
private def p41 : Plan 8 := .ask 0 [p39, p40]
private def p42 : Plan 8 := .ask 2 [p37, .stop false, .stop false, .stop false, .stop false, .stop false, p38, .stop false, p4, p41]
private def p43 : Plan 8 := .ask 0 [p40]
private def p44 : Plan 8 := .ask 2 [.stop false, .stop false, .stop false, .stop false, .stop false, .stop false, .stop false, .stop false, p23, p43]
private def p45 : Plan 8 := .ask 2 [p36]
private def p46 : Plan 8 := .ask 0 [p45]
private def p47 : Plan 8 := .ask 7 [.stop false, .stop true]
private def p48 : Plan 8 := .ask 6 [p47, .stop true, .stop true]
private def p49 : Plan 8 := .ask 5 [p48, .stop true, .stop true]
private def p50 : Plan 8 := .ask 1 [p42, p44, .stop false, .stop false, .stop false, .stop false, p46, .stop false, p4, p49]
private def p51 : Plan 8 := .ask 4 [.stop false, .stop false, .stop false, .stop true, .stop true]
private def p52 : Plan 8 := .ask 0 [.stop false, .stop false, .stop false, .stop false, .stop false, p36, p51]
private def p53 : Plan 8 := .ask 0 [.stop false, .stop false, .stop false, .stop false, .stop false, p36]
private def p54 : Plan 8 := .ask 0 [.stop true]
private def p55 : Plan 8 := .ask 4 [.stop false, .stop false, .stop false, p54, .stop true]
private def p56 : Plan 8 := .ask 2 [p52, p53, .stop false, .stop false, .stop false, p36, p55, p4, p41, .stop true]
private def p57 : Plan 8 := .ask 2 [p53, .stop false, .stop false, .stop false, .stop false, p36, .stop false, p23, p43, .stop true]
private def p58 : Plan 8 := .ask 0 [p9]
private def p59 : Plan 8 := .ask 4 [.stop false, .stop false, .stop false, p58, .stop true]
private def p60 : Plan 8 := .ask 1 [p56, p57, .stop false, .stop false, .stop false, p36, p59, p4, p49, .stop true]
private def p61 : Plan 8 := .ask 3 [p22, p29, .stop false, p30, p32, p35, p50, p60]

theorem upper : Seq (Feasible game.c game.R) game.f 5 :=
  game.verify_ok (by decide) p61 (by decide +kernel)

def replies : List Nat :=
  [36929728,
   36831520,
   36704544,
   2147688449,
   67313665,
   2147656705,
   67281921,
   34359944193,
   2147680513,
   67305729,
   4292897,
   2147647777,
   67272993,
   34359935265,
   1076896772,
   36709380,
   36700452,
   1078132742,
   1077116934,
   36929542,
   2150630411,
   70255627,
   2150629419,
   70254635,
   2214592556,
   69206060,
   34362884140]

def challenge : Nat := 34364135424
def truth : Bool := true
def counters : List Nat :=
  [36511617024,
   34431178752,
   34363086880,
   4397057]

#print axioms upper
end Transfers.Rounds.StrictEight
