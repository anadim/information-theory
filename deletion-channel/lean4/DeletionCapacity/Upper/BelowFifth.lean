import DeletionCapacity.Upper.BelowFifth.Rows0
import DeletionCapacity.Upper.BelowFifth.Rows1
import DeletionCapacity.Upper.BelowFifth.Rows2
import DeletionCapacity.Upper.BelowFifth.Rows3
import DeletionCapacity.Upper.BelowFifth.Rows4
import DeletionCapacity.Upper.BelowFifth.Rows5
import DeletionCapacity.Upper.BelowFifth.Rows6
import DeletionCapacity.Upper.BelowFifth.Rows7
import DeletionCapacity.Upper.BelowFifth.Rows8
import DeletionCapacity.Upper.BelowFifth.Rows9
import DeletionCapacity.Upper.BelowFifth.Rows10
import DeletionCapacity.Upper.BelowFifth.Rows11
import DeletionCapacity.Upper.BelowFifth.Rows12
import DeletionCapacity.Upper.BelowFifth.Rows13
import DeletionCapacity.Upper.BelowFifth.Rows14
import DeletionCapacity.Upper.BelowFifth.Rows15
import DeletionCapacity.Upper.BelowFifth.Rows16
import DeletionCapacity.Upper.BelowFifth.Rows17
import DeletionCapacity.Upper.BelowFifth.Rows18
import DeletionCapacity.Upper.BelowFifth.Rows19
import DeletionCapacity.Upper.BelowFifth.Rows20
import DeletionCapacity.Upper.BelowFifth.Rows21
import DeletionCapacity.Upper.BelowFifth.Rows22
import DeletionCapacity.Upper.BelowFifth.Rows23
import DeletionCapacity.Upper.BelowFifth.Rows24
import DeletionCapacity.Upper.BelowFifth.Rows25
import DeletionCapacity.Upper.BelowFifth.Rows26
import DeletionCapacity.Upper.BelowFifth.Rows27
import DeletionCapacity.Upper.BelowFifth.Rows28
import DeletionCapacity.Upper.BelowFifth.Rows29
import DeletionCapacity.Upper.BelowFifth.Rows30
import DeletionCapacity.Upper.BelowFifth.Rows31
import DeletionCapacity.Upper.BelowFifth.Rows32
import DeletionCapacity.Upper.BelowFifth.Rows33
import DeletionCapacity.Upper.BelowFifth.Rows34
import DeletionCapacity.Upper.BelowFifth.Rows35
import DeletionCapacity.Upper.BelowFifth.Rows36
import DeletionCapacity.Upper.BelowFifth.Rows37
import DeletionCapacity.Upper.BelowFifth.Rows38
import DeletionCapacity.Upper.BelowFifth.Rows39
import DeletionCapacity.Upper.BelowFifth.Rows40
import DeletionCapacity.Upper.BelowFifth.Rows41
import DeletionCapacity.Upper.BelowFifth.Rows42
import DeletionCapacity.Upper.BelowFifth.Rows43
import DeletionCapacity.Upper.BelowFifth.Rows44
import DeletionCapacity.Upper.BelowFifth.Rows45
import DeletionCapacity.Upper.BelowFifth.Rows46
import DeletionCapacity.Upper.BelowFifth.Rows47
import DeletionCapacity.Upper.BelowFifth.Rows48
import DeletionCapacity.Upper.BelowFifth.Rows49
import DeletionCapacity.Upper.BelowFifth.Rows50
import DeletionCapacity.Upper.BelowFifth.Pressure
import BdcUpper.Endpoint
import BdcUpper.W3LimitBase

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
noncomputable section
namespace DeletionCapacity.Upper.BelowFifth
open BdcUpper BDCFormal

theorem coverage : ∀ j : Fin 6500, cell (0+j.val) :=
  (join (p := cell) (o := 0) (a := 3200) (b := 3300)
    (join (p := cell) (o := 0) (a := 1536) (b := 1664)
    (join (p := cell) (o := 0) (a := 768) (b := 768)
    (join (p := cell) (o := 0) (a := 384) (b := 384)
    (join (p := cell) (o := 0) (a := 128) (b := 256)
    rows0 (join (p := cell) (o := 128) (a := 128) (b := 128)
    rows128 rows256)) (join (p := cell) (o := 384) (a := 128) (b := 256)
    rows384 (join (p := cell) (o := 512) (a := 128) (b := 128)
    rows512 rows640))) (join (p := cell) (o := 768) (a := 384) (b := 384)
    (join (p := cell) (o := 768) (a := 128) (b := 256)
    rows768 (join (p := cell) (o := 896) (a := 128) (b := 128)
    rows896 rows1024)) (join (p := cell) (o := 1152) (a := 128) (b := 256)
    rows1152 (join (p := cell) (o := 1280) (a := 128) (b := 128)
    rows1280 rows1408)))) (join (p := cell) (o := 1536) (a := 768) (b := 896)
    (join (p := cell) (o := 1536) (a := 384) (b := 384)
    (join (p := cell) (o := 1536) (a := 128) (b := 256)
    rows1536 (join (p := cell) (o := 1664) (a := 128) (b := 128)
    rows1664 rows1792)) (join (p := cell) (o := 1920) (a := 128) (b := 256)
    rows1920 (join (p := cell) (o := 2048) (a := 128) (b := 128)
    rows2048 rows2176))) (join (p := cell) (o := 2304) (a := 384) (b := 512)
    (join (p := cell) (o := 2304) (a := 128) (b := 256)
    rows2304 (join (p := cell) (o := 2432) (a := 128) (b := 128)
    rows2432 rows2560)) (join (p := cell) (o := 2688) (a := 256) (b := 256)
    (join (p := cell) (o := 2688) (a := 128) (b := 128)
    rows2688 rows2816) (join (p := cell) (o := 2944) (a := 128) (b := 128)
    rows2944 rows3072))))) (join (p := cell) (o := 3200) (a := 1664) (b := 1636)
    (join (p := cell) (o := 3200) (a := 768) (b := 896)
    (join (p := cell) (o := 3200) (a := 384) (b := 384)
    (join (p := cell) (o := 3200) (a := 128) (b := 256)
    rows3200 (join (p := cell) (o := 3328) (a := 128) (b := 128)
    rows3328 rows3456)) (join (p := cell) (o := 3584) (a := 128) (b := 256)
    rows3584 (join (p := cell) (o := 3712) (a := 128) (b := 128)
    rows3712 rows3840))) (join (p := cell) (o := 3968) (a := 384) (b := 512)
    (join (p := cell) (o := 3968) (a := 128) (b := 256)
    rows3968 (join (p := cell) (o := 4096) (a := 128) (b := 128)
    rows4096 rows4224)) (join (p := cell) (o := 4352) (a := 256) (b := 256)
    (join (p := cell) (o := 4352) (a := 128) (b := 128)
    rows4352 rows4480) (join (p := cell) (o := 4608) (a := 128) (b := 128)
    rows4608 rows4736)))) (join (p := cell) (o := 4864) (a := 768) (b := 868)
    (join (p := cell) (o := 4864) (a := 384) (b := 384)
    (join (p := cell) (o := 4864) (a := 128) (b := 256)
    rows4864 (join (p := cell) (o := 4992) (a := 128) (b := 128)
    rows4992 rows5120)) (join (p := cell) (o := 5248) (a := 128) (b := 256)
    rows5248 (join (p := cell) (o := 5376) (a := 128) (b := 128)
    rows5376 rows5504))) (join (p := cell) (o := 5632) (a := 384) (b := 484)
    (join (p := cell) (o := 5632) (a := 128) (b := 256)
    rows5632 (join (p := cell) (o := 5760) (a := 128) (b := 128)
    rows5760 rows5888)) (join (p := cell) (o := 6016) (a := 256) (b := 228)
    (join (p := cell) (o := 6016) (a := 128) (b := 128)
    rows6016 rows6144) (join (p := cell) (o := 6272) (a := 128) (b := 100)
    rows6272 rows6400))))))
theorem passed (i : Fin 6500) : cert.test i.val = true := by
  simpa only [cell, zero_add] using coverage i

theorem capacity (d : ℝ) (hd : (4/5) ≤ d) (hd1 : d ≤ 1) :
    operationalCapacity d (by linarith) hd1 ≤ (1-d)*(99749/500000) := by
  apply including_one (by norm_num : (0 : ℝ) ≤ (4/5)) _ d hd hd1
  intro t ht ht1
  have ha : (cert.grid.d.prob : ℝ) ≤ t := by
    simpa [cert, log0, LogTick.ofEntry] using ht
  have e := Trie.capacity ready passed (99749/500000) (by decide +kernel)
    (by decide +kernel) ha ht1
  simpa using e

theorem limsup_le : W3.cStarLimsup ≤ (99749/500000) :=
  W3.cStarLimsup_of_anchor (a := (4/5)) (by norm_num) (by norm_num)
    (fun d hd hd1 => capacity d hd hd1.le)

theorem limsup_lt : W3.cStarLimsup < 1/5 := limsup_le.trans_lt (by norm_num)

theorem all_d (d : ℝ) (hd : 0 < d) (hd1 : d ≤ 1) :
    operationalCapacity d hd.le hd1 ≤ upper (4/5) (19898959/100000000) d :=
  signed_bound passed d hd hd1

theorem sharpened (d : ℝ) (hd : (4/5) ≤ d) (hd1 : d ≤ 1) :
    operationalCapacity d (by linarith) hd1 ≤ (1-d)*(19898959/100000000) := by
  simpa only [upper, ite_eq_right (not_lt.mpr hd)] using all_d d (by linarith) hd1

theorem signed_limsup : W3.cStarLimsup ≤ (19898959/100000000) :=
  W3.cStarLimsup_of_anchor (a := (4/5)) (by norm_num) (by norm_num)
    (fun d hd hd1 => sharpened d hd hd1.le)

end DeletionCapacity.Upper.BelowFifth
