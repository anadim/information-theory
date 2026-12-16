import DeletionCapacity.Upper.SmallD10Rows0
import DeletionCapacity.Upper.SmallD10Rows1
import DeletionCapacity.Upper.SmallD10Rows2
import DeletionCapacity.Upper.SmallD10Rows3
import DeletionCapacity.Upper.SmallD10Rows4
import DeletionCapacity.Upper.SmallD10Rows5
import DeletionCapacity.Upper.SmallD10Rows6
import DeletionCapacity.Upper.SmallD10Rows7
import DeletionCapacity.Upper.SmallD10Rows8
import DeletionCapacity.Upper.SmallD10Rows9
import DeletionCapacity.Upper.SmallD10Rows10
import DeletionCapacity.Upper.SmallD10Rows11
import DeletionCapacity.Upper.SmallD10Rows12
import DeletionCapacity.Upper.SmallD10Rows13
import DeletionCapacity.Upper.SmallD10Rows14
import DeletionCapacity.Upper.SmallD10Rows15
import DeletionCapacity.Upper.SmallD10Rows16
import DeletionCapacity.Upper.SmallD10Rows17
import DeletionCapacity.Upper.SmallD10Pressure

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000000
noncomputable section
namespace DeletionCapacity.Upper.SmallD10
open BdcUpper BDCFormal

theorem coverage : ∀ j : Fin 2282, cell (0+j.val) :=
  (join (p := cell) (o := 0) (a := 1152) (b := 1130)
    (join (p := cell) (o := 0) (a := 512) (b := 640)
    (join (p := cell) (o := 0) (a := 256) (b := 256)
    (join (p := cell) (o := 0) (a := 128) (b := 128)
    rows0 rows128) (join (p := cell) (o := 256) (a := 128) (b := 128)
    rows256 rows384)) (join (p := cell) (o := 512) (a := 256) (b := 384)
    (join (p := cell) (o := 512) (a := 128) (b := 128)
    rows512 rows640) (join (p := cell) (o := 768) (a := 128) (b := 256)
    rows768 (join (p := cell) (o := 896) (a := 128) (b := 128)
    rows896 rows1024)))) (join (p := cell) (o := 1152) (a := 512) (b := 618)
    (join (p := cell) (o := 1152) (a := 256) (b := 256)
    (join (p := cell) (o := 1152) (a := 128) (b := 128)
    rows1152 rows1280) (join (p := cell) (o := 1408) (a := 128) (b := 128)
    rows1408 rows1536)) (join (p := cell) (o := 1664) (a := 256) (b := 362)
    (join (p := cell) (o := 1664) (a := 128) (b := 128)
    rows1664 rows1792) (join (p := cell) (o := 1920) (a := 128) (b := 234)
    rows1920 (join (p := cell) (o := 2048) (a := 128) (b := 106)
    rows2048 rows2176)))))
theorem passed (i : Fin 2282) : cert.test i.val = true := by
  simpa only [cell, zero_add] using coverage i

theorem all_d (d : ℝ) (hd : 0 < d) (hd1 : d ≤ 1) :
    operationalCapacity d hd.le hd1 ≤ upper (1/10) (638252761/1000000000) d := by
  have h := Spectral.improved ready passed spectrum eigen (638252761/1000000000)
    (by decide +kernel) (by decide +kernel) d hd hd1
  simpa [cert, SmallD.Data.trie, grid, log0, LogTick.ofEntry] using h

theorem sharpened (d : ℝ) (hd : (1/10) ≤ d) (hd1 : d ≤ 1) :
    operationalCapacity d (by linarith) hd1 ≤ (1-d)*(638252761/1000000000) := by
  simpa only [upper,ite_eq_right (not_lt.mpr hd)] using all_d d (by linarith) hd1

end DeletionCapacity.Upper.SmallD10
