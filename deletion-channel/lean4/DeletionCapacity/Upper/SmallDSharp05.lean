import DeletionCapacity.Upper.SmallDSharp05Rows0
import DeletionCapacity.Upper.SmallDSharp05Rows1
import DeletionCapacity.Upper.SmallDSharp05Rows2
import DeletionCapacity.Upper.SmallDSharp05Rows3
import DeletionCapacity.Upper.SmallDSharp05Rows4
import DeletionCapacity.Upper.SmallDSharp05Rows5
import DeletionCapacity.Upper.SmallDSharp05Rows6
import DeletionCapacity.Upper.SmallDSharp05Rows7
import DeletionCapacity.Upper.SmallDSharp05Rows8
import DeletionCapacity.Upper.SmallDSharp05Rows9
import DeletionCapacity.Upper.SmallDSharp05Rows10
import DeletionCapacity.Upper.SmallDSharp05Rows11
import DeletionCapacity.Upper.SmallDSharp05Rows12
import DeletionCapacity.Upper.SmallDSharp05Rows13
import DeletionCapacity.Upper.SmallDSharp05Rows14
import DeletionCapacity.Upper.SmallDSharp05Rows15
import DeletionCapacity.Upper.SmallDSharp05Rows16
import DeletionCapacity.Upper.SmallDSharp05Rows17
import DeletionCapacity.Upper.SmallDSharp05Rows18
import DeletionCapacity.Upper.SmallDSharp05Rows19
import DeletionCapacity.Upper.SmallDSharp05Rows20
import DeletionCapacity.Upper.SmallDSharp05Rows21
import DeletionCapacity.Upper.SmallDSharp05Rows22
import DeletionCapacity.Upper.SmallDSharp05Rows23
import DeletionCapacity.Upper.SmallDSharp05Rows24
import DeletionCapacity.Upper.SmallDSharp05Rows25
import DeletionCapacity.Upper.SmallDSharp05Rows26
import DeletionCapacity.Upper.SmallDSharp05Rows27
import DeletionCapacity.Upper.SmallDSharp05Rows28
import DeletionCapacity.Upper.SmallDSharp05Rows29
import DeletionCapacity.Upper.SmallDSharp05Rows30
import DeletionCapacity.Upper.SmallDSharp05Rows31
import DeletionCapacity.Upper.SmallDSharp05Rows32
import DeletionCapacity.Upper.SmallDSharp05Rows33
import DeletionCapacity.Upper.SmallDSharp05Rows34
import DeletionCapacity.Upper.SmallDSharp05Rows35
import DeletionCapacity.Upper.SmallDSharp05Rows36
import DeletionCapacity.Upper.SmallDSharp05Rows37
import DeletionCapacity.Upper.SmallDSharp05Rows38
import DeletionCapacity.Upper.SmallDSharp05Rows39
import DeletionCapacity.Upper.SmallDSharp05Rows40
import DeletionCapacity.Upper.SmallDSharp05Rows41
import DeletionCapacity.Upper.SmallDSharp05Rows42
import DeletionCapacity.Upper.SmallDSharp05Rows43
import DeletionCapacity.Upper.SmallDSharp05Rows44
import DeletionCapacity.Upper.SmallDSharp05Rows45
import DeletionCapacity.Upper.SmallDSharp05Rows46
import DeletionCapacity.Upper.SmallDSharp05Rows47
import DeletionCapacity.Upper.SmallDSharp05Rows48
import DeletionCapacity.Upper.SmallDSharp05Rows49
import DeletionCapacity.Upper.SmallDSharp05Rows50
import DeletionCapacity.Upper.SmallDSharp05Rows51
import DeletionCapacity.Upper.SmallDSharp05Rows52
import DeletionCapacity.Upper.SmallDSharp05Rows53
import DeletionCapacity.Upper.SmallDSharp05Rows54
import DeletionCapacity.Upper.SmallDSharp05Rows55
import DeletionCapacity.Upper.SmallDSharp05Rows56
import DeletionCapacity.Upper.SmallDSharp05Rows57
import DeletionCapacity.Upper.SmallDSharp05Rows58
import DeletionCapacity.Upper.SmallDSharp05Rows59
import DeletionCapacity.Upper.SmallDSharp05Rows60
import DeletionCapacity.Upper.SmallDSharp05Rows61
import DeletionCapacity.Upper.SmallDSharp05Rows62
import DeletionCapacity.Upper.SmallDSharp05Rows63
import DeletionCapacity.Upper.SmallDSharp05Rows64
import DeletionCapacity.Upper.SmallDSharp05Rows65
import DeletionCapacity.Upper.SmallDSharp05Rows66
import DeletionCapacity.Upper.SmallDSharp05Rows67
import DeletionCapacity.Upper.SmallDSharp05Rows68
import DeletionCapacity.Upper.SmallDSharp05Rows69
import DeletionCapacity.Upper.SmallDSharp05Pressure

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000000
noncomputable section
namespace DeletionCapacity.Upper.SmallDSharp05
open BdcUpper BDCFormal

theorem coverage : ∀ j : Fin 4453, cell (0+j.val) :=
  (join (p := cell) (o := 0) (a := 2240) (b := 2213)
    (join (p := cell) (o := 0) (a := 1088) (b := 1152)
    (join (p := cell) (o := 0) (a := 512) (b := 576)
    (join (p := cell) (o := 0) (a := 256) (b := 256)
    (join (p := cell) (o := 0) (a := 128) (b := 128)
    (join (p := cell) (o := 0) (a := 64) (b := 64)
    rows0 rows64) (join (p := cell) (o := 128) (a := 64) (b := 64)
    rows128 rows192)) (join (p := cell) (o := 256) (a := 128) (b := 128)
    (join (p := cell) (o := 256) (a := 64) (b := 64)
    rows256 rows320) (join (p := cell) (o := 384) (a := 64) (b := 64)
    rows384 rows448))) (join (p := cell) (o := 512) (a := 256) (b := 320)
    (join (p := cell) (o := 512) (a := 128) (b := 128)
    (join (p := cell) (o := 512) (a := 64) (b := 64)
    rows512 rows576) (join (p := cell) (o := 640) (a := 64) (b := 64)
    rows640 rows704)) (join (p := cell) (o := 768) (a := 128) (b := 192)
    (join (p := cell) (o := 768) (a := 64) (b := 64)
    rows768 rows832) (join (p := cell) (o := 896) (a := 64) (b := 128)
    rows896 (join (p := cell) (o := 960) (a := 64) (b := 64)
    rows960 rows1024))))) (join (p := cell) (o := 1088) (a := 576) (b := 576)
    (join (p := cell) (o := 1088) (a := 256) (b := 320)
    (join (p := cell) (o := 1088) (a := 128) (b := 128)
    (join (p := cell) (o := 1088) (a := 64) (b := 64)
    rows1088 rows1152) (join (p := cell) (o := 1216) (a := 64) (b := 64)
    rows1216 rows1280)) (join (p := cell) (o := 1344) (a := 128) (b := 192)
    (join (p := cell) (o := 1344) (a := 64) (b := 64)
    rows1344 rows1408) (join (p := cell) (o := 1472) (a := 64) (b := 128)
    rows1472 (join (p := cell) (o := 1536) (a := 64) (b := 64)
    rows1536 rows1600)))) (join (p := cell) (o := 1664) (a := 256) (b := 320)
    (join (p := cell) (o := 1664) (a := 128) (b := 128)
    (join (p := cell) (o := 1664) (a := 64) (b := 64)
    rows1664 rows1728) (join (p := cell) (o := 1792) (a := 64) (b := 64)
    rows1792 rows1856)) (join (p := cell) (o := 1920) (a := 128) (b := 192)
    (join (p := cell) (o := 1920) (a := 64) (b := 64)
    rows1920 rows1984) (join (p := cell) (o := 2048) (a := 64) (b := 128)
    rows2048 (join (p := cell) (o := 2112) (a := 64) (b := 64)
    rows2112 rows2176)))))) (join (p := cell) (o := 2240) (a := 1088) (b := 1125)
    (join (p := cell) (o := 2240) (a := 512) (b := 576)
    (join (p := cell) (o := 2240) (a := 256) (b := 256)
    (join (p := cell) (o := 2240) (a := 128) (b := 128)
    (join (p := cell) (o := 2240) (a := 64) (b := 64)
    rows2240 rows2304) (join (p := cell) (o := 2368) (a := 64) (b := 64)
    rows2368 rows2432)) (join (p := cell) (o := 2496) (a := 128) (b := 128)
    (join (p := cell) (o := 2496) (a := 64) (b := 64)
    rows2496 rows2560) (join (p := cell) (o := 2624) (a := 64) (b := 64)
    rows2624 rows2688))) (join (p := cell) (o := 2752) (a := 256) (b := 320)
    (join (p := cell) (o := 2752) (a := 128) (b := 128)
    (join (p := cell) (o := 2752) (a := 64) (b := 64)
    rows2752 rows2816) (join (p := cell) (o := 2880) (a := 64) (b := 64)
    rows2880 rows2944)) (join (p := cell) (o := 3008) (a := 128) (b := 192)
    (join (p := cell) (o := 3008) (a := 64) (b := 64)
    rows3008 rows3072) (join (p := cell) (o := 3136) (a := 64) (b := 128)
    rows3136 (join (p := cell) (o := 3200) (a := 64) (b := 64)
    rows3200 rows3264))))) (join (p := cell) (o := 3328) (a := 576) (b := 549)
    (join (p := cell) (o := 3328) (a := 256) (b := 320)
    (join (p := cell) (o := 3328) (a := 128) (b := 128)
    (join (p := cell) (o := 3328) (a := 64) (b := 64)
    rows3328 rows3392) (join (p := cell) (o := 3456) (a := 64) (b := 64)
    rows3456 rows3520)) (join (p := cell) (o := 3584) (a := 128) (b := 192)
    (join (p := cell) (o := 3584) (a := 64) (b := 64)
    rows3584 rows3648) (join (p := cell) (o := 3712) (a := 64) (b := 128)
    rows3712 (join (p := cell) (o := 3776) (a := 64) (b := 64)
    rows3776 rows3840)))) (join (p := cell) (o := 3904) (a := 256) (b := 293)
    (join (p := cell) (o := 3904) (a := 128) (b := 128)
    (join (p := cell) (o := 3904) (a := 64) (b := 64)
    rows3904 rows3968) (join (p := cell) (o := 4032) (a := 64) (b := 64)
    rows4032 rows4096)) (join (p := cell) (o := 4160) (a := 128) (b := 165)
    (join (p := cell) (o := 4160) (a := 64) (b := 64)
    rows4160 rows4224) (join (p := cell) (o := 4288) (a := 64) (b := 101)
    rows4288 (join (p := cell) (o := 4352) (a := 64) (b := 37)
    rows4352 rows4416)))))))
theorem passed (i : Fin 4453) : cert.test i.val = true := by
  simpa only [cell, zero_add] using coverage i

theorem all_d (d : ℝ) (hd : 0 < d) (hd1 : d ≤ 1) :
    operationalCapacity d hd.le hd1 ≤ upper (1/20) (15395707/20000000) d := by
  have h := Spectral.improved ready passed spectrum eigen (15395707/20000000)
    (by decide +kernel) (by decide +kernel) d hd hd1
  simpa [cert, SmallDSharp.Data.trie, grid, log0, LogTick.ofEntry] using h

theorem sharpened (d : ℝ) (hd : (1/20) ≤ d) (hd1 : d ≤ 1) :
    operationalCapacity d (by linarith) hd1 ≤ (1-d)*(15395707/20000000) := by
  simpa only [upper,ite_eq_right (not_lt.mpr hd)] using all_d d (by linarith) hd1

end DeletionCapacity.Upper.SmallDSharp05
