import DeletionCapacity.Upper.High.Rows0
import DeletionCapacity.Upper.High.Rows1
import DeletionCapacity.Upper.High.Rows2
import DeletionCapacity.Upper.High.Rows3
import DeletionCapacity.Upper.High.Rows4
import DeletionCapacity.Upper.High.Rows5
import DeletionCapacity.Upper.High.Rows6
import DeletionCapacity.Upper.High.Rows7
import DeletionCapacity.Upper.High.Rows8
import DeletionCapacity.Upper.High.Rows9
import DeletionCapacity.Upper.High.Rows10
import DeletionCapacity.Upper.High.Rows11
import DeletionCapacity.Upper.High.Rows12
import DeletionCapacity.Upper.High.Rows13
import DeletionCapacity.Upper.High.Rows14
import DeletionCapacity.Upper.High.Rows15
import DeletionCapacity.Upper.High.Rows16
import DeletionCapacity.Upper.High.Rows17
import DeletionCapacity.Upper.High.Rows18
import DeletionCapacity.Upper.High.Rows19
import DeletionCapacity.Upper.High.Rows20
import DeletionCapacity.Upper.High.Rows21
import DeletionCapacity.Upper.High.Rows22
import DeletionCapacity.Upper.High.Rows23
import DeletionCapacity.Upper.High.Rows24
import DeletionCapacity.Upper.High.Rows25
import DeletionCapacity.Upper.High.Rows26
import DeletionCapacity.Upper.High.Rows27
import DeletionCapacity.Upper.High.Rows28
import DeletionCapacity.Upper.High.Rows29
import DeletionCapacity.Upper.High.Rows30
import DeletionCapacity.Upper.High.Rows31
import DeletionCapacity.Upper.High.Rows32
import DeletionCapacity.Upper.High.Rows33
import DeletionCapacity.Upper.High.Rows34
import DeletionCapacity.Upper.High.Rows35
import DeletionCapacity.Upper.High.Rows36
import DeletionCapacity.Upper.High.Rows37
import DeletionCapacity.Upper.High.Rows38
import DeletionCapacity.Upper.High.Rows39
import DeletionCapacity.Upper.High.Rows40
import DeletionCapacity.Upper.High.Rows41
import DeletionCapacity.Upper.High.Rows42
import DeletionCapacity.Upper.High.Rows43
import DeletionCapacity.Upper.High.Rows44
import DeletionCapacity.Upper.High.Rows45
import DeletionCapacity.Upper.High.Rows46
import DeletionCapacity.Upper.High.Rows47
import DeletionCapacity.Upper.High.Rows48
import DeletionCapacity.Upper.High.Rows49
import DeletionCapacity.Upper.High.Rows50
import DeletionCapacity.Upper.High.Rows51
import DeletionCapacity.Upper.High.Rows52
import DeletionCapacity.Upper.High.Rows53
import DeletionCapacity.Upper.High.Rows54

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace DeletionCapacity.Upper.High
open BdcUpper.FoldedBelow22

theorem covered : ∀ j : Fin 3467, cell (0 + j.val) :=
  (join (p := cell) (o := 0) (a := 1728) (b := 1739)
    (join (p := cell) (o := 0) (a := 832) (b := 896)
    (join (p := cell) (o := 0) (a := 384) (b := 448)
    (join (p := cell) (o := 0) (a := 192) (b := 192)
    (join (p := cell) (o := 0) (a := 64) (b := 128)
    block0 (join (p := cell) (o := 64) (a := 64) (b := 64)
    block64 block128)) (join (p := cell) (o := 192) (a := 64) (b := 128)
    block192 (join (p := cell) (o := 256) (a := 64) (b := 64)
    block256 block320))) (join (p := cell) (o := 384) (a := 192) (b := 256)
    (join (p := cell) (o := 384) (a := 64) (b := 128)
    block384 (join (p := cell) (o := 448) (a := 64) (b := 64)
    block448 block512)) (join (p := cell) (o := 576) (a := 128) (b := 128)
    (join (p := cell) (o := 576) (a := 64) (b := 64)
    block576 block640) (join (p := cell) (o := 704) (a := 64) (b := 64)
    block704 block768)))) (join (p := cell) (o := 832) (a := 448) (b := 448)
    (join (p := cell) (o := 832) (a := 192) (b := 256)
    (join (p := cell) (o := 832) (a := 64) (b := 128)
    block832 (join (p := cell) (o := 896) (a := 64) (b := 64)
    block896 block960)) (join (p := cell) (o := 1024) (a := 128) (b := 128)
    (join (p := cell) (o := 1024) (a := 64) (b := 64)
    block1024 block1088) (join (p := cell) (o := 1152) (a := 64) (b := 64)
    block1152 block1216))) (join (p := cell) (o := 1280) (a := 192) (b := 256)
    (join (p := cell) (o := 1280) (a := 64) (b := 128)
    block1280 (join (p := cell) (o := 1344) (a := 64) (b := 64)
    block1344 block1408)) (join (p := cell) (o := 1472) (a := 128) (b := 128)
    (join (p := cell) (o := 1472) (a := 64) (b := 64)
    block1472 block1536) (join (p := cell) (o := 1600) (a := 64) (b := 64)
    block1600 block1664))))) (join (p := cell) (o := 1728) (a := 896) (b := 843)
    (join (p := cell) (o := 1728) (a := 448) (b := 448)
    (join (p := cell) (o := 1728) (a := 192) (b := 256)
    (join (p := cell) (o := 1728) (a := 64) (b := 128)
    block1728 (join (p := cell) (o := 1792) (a := 64) (b := 64)
    block1792 block1856)) (join (p := cell) (o := 1920) (a := 128) (b := 128)
    (join (p := cell) (o := 1920) (a := 64) (b := 64)
    block1920 block1984) (join (p := cell) (o := 2048) (a := 64) (b := 64)
    block2048 block2112))) (join (p := cell) (o := 2176) (a := 192) (b := 256)
    (join (p := cell) (o := 2176) (a := 64) (b := 128)
    block2176 (join (p := cell) (o := 2240) (a := 64) (b := 64)
    block2240 block2304)) (join (p := cell) (o := 2368) (a := 128) (b := 128)
    (join (p := cell) (o := 2368) (a := 64) (b := 64)
    block2368 block2432) (join (p := cell) (o := 2496) (a := 64) (b := 64)
    block2496 block2560)))) (join (p := cell) (o := 2624) (a := 448) (b := 395)
    (join (p := cell) (o := 2624) (a := 192) (b := 256)
    (join (p := cell) (o := 2624) (a := 64) (b := 128)
    block2624 (join (p := cell) (o := 2688) (a := 64) (b := 64)
    block2688 block2752)) (join (p := cell) (o := 2816) (a := 128) (b := 128)
    (join (p := cell) (o := 2816) (a := 64) (b := 64)
    block2816 block2880) (join (p := cell) (o := 2944) (a := 64) (b := 64)
    block2944 block3008))) (join (p := cell) (o := 3072) (a := 192) (b := 203)
    (join (p := cell) (o := 3072) (a := 64) (b := 128)
    block3072 (join (p := cell) (o := 3136) (a := 64) (b := 64)
    block3136 block3200)) (join (p := cell) (o := 3264) (a := 128) (b := 75)
    (join (p := cell) (o := 3264) (a := 64) (b := 64)
    block3264 block3328) (join (p := cell) (o := 3392) (a := 64) (b := 11)
    block3392 block3456))))))

end DeletionCapacity.Upper.High
