import BdcUpper.TailBulk

namespace BdcUpper

/-- Local complement reduction for a *terminal-vector* potential, including
the residual exit word. The zero-padded operational induction is unchanged. -/
theorem TailIntData.row_of_mirror {N S : Nat} {W : Type*} (D : TailIntData N S W)
    (w t : W) (b : Bool) (flip : Fin N → Fin N)
    (put : ∀ a i, D.base.obs.put (!a) (flip i) = flip (D.base.obs.put a i))
    (raw : D.raw t = (D.raw w).map Bool.not)
    (exit_eq : D.exitWord t (!b) = (D.exitWord w b).map Bool.not)
    (cf : ∀ i, D.base.coeff (D.raw t) (!b) (flip i) = D.base.coeff (D.raw w) b i)
    (pot : ∀ i, (D.h (D.next t (!b))).get (flip i) = (D.h (D.next w b)).get i)
    (cur : ∀ i, (D.h t).get (flip i) = (D.h w).get i)
    (half : D.row t (!b)) : D.row w b := by
  intro i
  have mk (f : Fin N → ℤ) (j : Fin N) : (Vector.ofFn f).get j = f j := by
    change (Vector.ofFn f)[j.val] = f j
    exact Vector.getElem_ofFn j.isLt
  have c : (D.costs t (!b)).get (flip i) = (D.costs w b).get i := by
    have h := D.base.run_mirror flip put (D.raw w) (Vector.ofFn (D.base.coeff (D.raw w) b))
      (Vector.ofFn (D.base.coeff (D.raw t) (!b))) (fun j => by simpa only [mk] using cf j) i
    simpa only [TailIntData.costs, ← raw] using h
  have p : (D.potentials t (!b)).get (flip i) = (D.potentials w b).get i := by
    have h := D.base.run_mirror flip put (D.exitWord w b) _ _ pot i
    simpa only [TailIntData.potentials, ← exit_eq] using h
  have h := half (flip i)
  simpa only [c, p, cur, raw, exit_eq, List.length_map] using h

end BdcUpper
