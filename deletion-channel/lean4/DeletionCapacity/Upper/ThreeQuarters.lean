import DeletionCapacity.Upper.ThreeQuarters.Rows0
import DeletionCapacity.Upper.ThreeQuarters.Rows1
import DeletionCapacity.Upper.ThreeQuarters.Rows2
import DeletionCapacity.Upper.ThreeQuarters.Rows3
import DeletionCapacity.Upper.ThreeQuarters.Rows4
import DeletionCapacity.Upper.ThreeQuarters.Rows5
import DeletionCapacity.Upper.ThreeQuarters.Rows6
import DeletionCapacity.Upper.ThreeQuarters.Rows7
import DeletionCapacity.Upper.ThreeQuarters.Rows8
import DeletionCapacity.Upper.ThreeQuarters.Rows9
import DeletionCapacity.Upper.ThreeQuarters.Rows10
import DeletionCapacity.Upper.ThreeQuarters.Rows11
import DeletionCapacity.Upper.ThreeQuarters.Rows12
import DeletionCapacity.Upper.ThreeQuarters.Rows13
import DeletionCapacity.Upper.ThreeQuarters.Rows14
import DeletionCapacity.Upper.ThreeQuarters.Rows15
import DeletionCapacity.Upper.ThreeQuarters.Rows16
import DeletionCapacity.Upper.ThreeQuarters.Rows17
import DeletionCapacity.Upper.ThreeQuarters.Rows18
import DeletionCapacity.Upper.ThreeQuarters.Rows19
import DeletionCapacity.Upper.ThreeQuarters.Rows20
import DeletionCapacity.Upper.ThreeQuarters.Rows21
import DeletionCapacity.Upper.ThreeQuarters.Rows22
import DeletionCapacity.Upper.ThreeQuarters.Rows23
import DeletionCapacity.Upper.ThreeQuarters.Pressure
import BdcUpper.Endpoint
import BdcUpper.W3LimitBase

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
noncomputable section
namespace DeletionCapacity.Upper.ThreeQuarters
open BdcUpper BDCFormal

theorem coverage : ∀ j : Fin 3001, cell (0+j.val) :=
  (join (p := cell) (o := 0) (a := 1536) (b := 1465)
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
    rows1280 rows1408)))) (join (p := cell) (o := 1536) (a := 768) (b := 697)
    (join (p := cell) (o := 1536) (a := 384) (b := 384)
    (join (p := cell) (o := 1536) (a := 128) (b := 256)
    rows1536 (join (p := cell) (o := 1664) (a := 128) (b := 128)
    rows1664 rows1792)) (join (p := cell) (o := 1920) (a := 128) (b := 256)
    rows1920 (join (p := cell) (o := 2048) (a := 128) (b := 128)
    rows2048 rows2176))) (join (p := cell) (o := 2304) (a := 384) (b := 313)
    (join (p := cell) (o := 2304) (a := 128) (b := 256)
    rows2304 (join (p := cell) (o := 2432) (a := 128) (b := 128)
    rows2432 rows2560)) (join (p := cell) (o := 2688) (a := 128) (b := 185)
    rows2688 (join (p := cell) (o := 2816) (a := 128) (b := 57)
    rows2816 rows2944)))))
theorem passed (i : Fin 3001) : cert.test i.val = true := by
  simpa only [cell, zero_add] using coverage i

theorem capacity (d : ℝ) (hd : (3/4) ≤ d) (hd1 : d ≤ 1) :
    operationalCapacity d (by linarith) hd1 ≤ (1-d)*(20873/100000) := by
  apply including_one (by norm_num : (0 : ℝ) ≤ (3/4)) _ d hd hd1
  intro t ht ht1
  have ha : (cert.grid.d.prob : ℝ) ≤ t := by
    simpa [cert, log0, LogTick.ofEntry] using ht
  have e := Trie.capacity ready passed (20873/100000) (by decide +kernel)
    (by decide +kernel) ha ht1
  simpa using e

theorem limsup_le : W3.cStarLimsup ≤ (20873/100000) :=
  W3.cStarLimsup_of_anchor (a := (3/4)) (by norm_num) (by norm_num)
    (fun d hd hd1 => capacity d hd hd1.le)

theorem all_d (d : ℝ) (hd : 0 < d) (hd1 : d ≤ 1) :
    operationalCapacity d hd.le hd1 ≤ upper (3/4) (208220991/1000000000) d :=
  signed_bound passed d hd hd1

theorem sharpened (d : ℝ) (hd : (3/4) ≤ d) (hd1 : d ≤ 1) :
    operationalCapacity d (by linarith) hd1 ≤ (1-d)*(208220991/1000000000) := by
  simpa only [upper, ite_eq_right (not_lt.mpr hd)] using all_d d (by linarith) hd1

theorem signed_limsup : W3.cStarLimsup ≤ (208220991/1000000000) :=
  W3.cStarLimsup_of_anchor (a := (3/4)) (by norm_num) (by norm_num)
    (fun d hd hd1 => sharpened d hd hd1.le)

end DeletionCapacity.Upper.ThreeQuarters
