import DeletionCapacity.Upper.Quarter.Rows0
import DeletionCapacity.Upper.Quarter.Rows1
import DeletionCapacity.Upper.Quarter.Rows2
import DeletionCapacity.Upper.Quarter.Rows3
import DeletionCapacity.Upper.Quarter.Rows4
import DeletionCapacity.Upper.Quarter.Rows5
import DeletionCapacity.Upper.Quarter.Rows6
import DeletionCapacity.Upper.Quarter.Rows7

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace DeletionCapacity.Upper.Quarter
open BdcUpper.TraceQuarter

theorem covered : ∀ j : Fin 256, cell (0 + j.val) :=
  (join (p := cell) (o := 0) (a := 128) (b := 128)
    (join (p := cell) (o := 0) (a := 64) (b := 64)
    (join (p := cell) (o := 0) (a := 32) (b := 32)
    block0 block32) (join (p := cell) (o := 64) (a := 32) (b := 32)
    block64 block96)) (join (p := cell) (o := 128) (a := 64) (b := 64)
    (join (p := cell) (o := 128) (a := 32) (b := 32)
    block128 block160) (join (p := cell) (o := 192) (a := 32) (b := 32)
    block192 block224)))

end DeletionCapacity.Upper.Quarter
