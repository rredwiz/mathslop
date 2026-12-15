import SweepCore
import SweepRow0
import SweepRow1
import SweepRow2
import SweepRow3
import SweepRow4
import SweepRow5
import SweepRow6
import SweepRow7
import SweepRow8
import SweepRow9
import SweepRow10
import SweepRow11
import SweepRow12
import SweepRow13
import SweepRow14
import SweepRow15
import SweepRow16
import SweepRow17
import SweepRow18
import SweepRow19
import SweepRow20
import SweepRow21
import SweepRow22
import SweepRow23
import SweepRow24
import SweepRow25
import SweepRow26
import SweepRow27
import SweepRow28
import SweepRow29
import SweepRow30
import SweepRow31
import SweepRow32
import SweepRow33
import SweepRow34
import SweepRow35
import SweepRow36
import SweepRow37
import SweepRow38
import SweepRow39
import SweepRow40
import SweepRow41
import SweepRow42
import SweepRow43
import SweepRow44
import SweepRow45
import SweepRow46
import SweepRow47
import SweepRow48
import SweepRow49
import SweepRow50
import SweepRow51
import SweepRow52
import SweepRow53
import SweepRow54
import SweepRow55

namespace TenProjection
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem allChecked : below 56 testA = true :=
  addRow 55 row55 (
  addRow 54 row54 (
  addRow 53 row53 (
  addRow 52 row52 (
  addRow 51 row51 (
  addRow 50 row50 (
  addRow 49 row49 (
  addRow 48 row48 (
  addRow 47 row47 (
  addRow 46 row46 (
  addRow 45 row45 (
  addRow 44 row44 (
  addRow 43 row43 (
  addRow 42 row42 (
  addRow 41 row41 (
  addRow 40 row40 (
  addRow 39 row39 (
  addRow 38 row38 (
  addRow 37 row37 (
  addRow 36 row36 (
  addRow 35 row35 (
  addRow 34 row34 (
  addRow 33 row33 (
  addRow 32 row32 (
  addRow 31 row31 (
  addRow 30 row30 (
  addRow 29 row29 (
  addRow 28 row28 (
  addRow 27 row27 (
  addRow 26 row26 (
  addRow 25 row25 (
  addRow 24 row24 (
  addRow 23 row23 (
  addRow 22 row22 (
  addRow 21 row21 (
  addRow 20 row20 (
  addRow 19 row19 (
  addRow 18 row18 (
  addRow 17 row17 (
  addRow 16 row16 (
  addRow 15 row15 (
  addRow 14 row14 (
  addRow 13 row13 (
  addRow 12 row12 (
  addRow 11 row11 (
  addRow 10 row10 (
  addRow 9 row9 (
  addRow 8 row8 (
  addRow 7 row7 (
  addRow 6 row6 (
  addRow 5 row5 (
  addRow 4 row4 (
  addRow 3 row3 (
  addRow 2 row2 (
  addRow 1 row1 (
  addRow 0 row0 (rfl))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem noSweep (a b w : Nat) (hab : a ≤ b) (hb : b ≤ 55)
    (hw1 : 10 ≤ w) (hw2 : b ≤ w)
    (hw3 : w*w ≤ 385 + a*a + b*b)
    (hw4 : (385 + a*a + b*b) % w = 0) :
    sweep (sizes a b) w ((385+a*a+b*b)/w) = false :=
  reduce allChecked a b w hab hb hw1 hw2 hw3 hw4
#print axioms allChecked
#print axioms noSweep

end TenProjection
