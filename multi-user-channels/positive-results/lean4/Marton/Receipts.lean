import Marton.Center
import Marton.Dual

/-! Rational dual witnesses for the price triangles. Each ticket specifies
the omitted receiver, the index s of v = (s+1)/16, the pair-only flag,
and a nonnegative multiplier. Only kernel computation checks the data. -/

namespace Marton.Cert

private theorem leaf00 : Reject ⟨48,0,0⟩ ⟨42,6,0⟩ ⟨40,4,4⟩ := by
  apply check
    [⟨.first,7,true,61455765⟩, ⟨.first,7,false,191091404⟩, ⟨.first,8,true,120912533⟩,
     ⟨.second,13,false,40053943⟩, ⟨.second,14,false,53812961⟩, ⟨.third,13,false,2809685⟩,
     ⟨.third,14,true,1085685⟩]
    [⟨.first,7,true,110543505⟩, ⟨.first,7,false,191091404⟩, ⟨.first,8,true,33965570⟩,
     ⟨.second,13,false,43183641⟩, ⟨.second,14,false,53812961⟩, ⟨.third,13,false,2809685⟩]
    [⟨.first,7,true,74330133⟩, ⟨.first,7,false,191091404⟩, ⟨.first,8,true,51325370⟩,
     ⟨.second,13,false,33794548⟩, ⟨.second,14,false,53812961⟩, ⟨.third,12,false,2809685⟩]
  decide +kernel

private theorem leaf01 : Reject ⟨42,6,0⟩ ⟨36,12,0⟩ ⟨34,10,4⟩ := by
  apply check
    [⟨.first,7,true,32886⟩, ⟨.first,8,false,43195⟩, ⟨.second,12,false,24319⟩,
     ⟨.second,13,false,1597⟩]
    [⟨.first,7,true,19022⟩, ⟨.first,8,false,35030⟩, ⟨.second,11,false,21757⟩,
     ⟨.second,12,false,3331⟩]
    [⟨.first,7,true,17638⟩, ⟨.first,8,false,37668⟩, ⟨.first,9,false,1782⟩,
     ⟨.second,11,false,19690⟩, ⟨.second,12,false,4640⟩]
  decide +kernel

private theorem leaf02 : Reject ⟨40,4,4⟩ ⟨34,10,4⟩ ⟨32,8,8⟩ := by
  apply check
    [⟨.first,7,false,316814⟩, ⟨.first,8,true,221378⟩, ⟨.second,12,false,152269⟩,
     ⟨.third,11,false,25808⟩, ⟨.third,12,false,8757⟩]
    [⟨.first,7,true,67890⟩, ⟨.first,7,false,316814⟩, ⟨.first,8,true,89715⟩,
     ⟨.second,12,false,152269⟩, ⟨.third,12,false,34348⟩]
    [⟨.first,7,false,285067⟩, ⟨.first,8,true,102546⟩, ⟨.second,12,false,125779⟩,
     ⟨.third,10,false,27913⟩]
  decide +kernel

private theorem leaf03 : Reject ⟨42,6,0⟩ ⟨34,10,4⟩ ⟨40,4,4⟩ := by
  apply check
    [⟨.first,7,true,8968⟩, ⟨.first,7,false,612558⟩, ⟨.first,8,true,540171⟩,
     ⟨.first,8,false,80523⟩, ⟨.second,12,false,282912⟩, ⟨.second,13,false,140577⟩,
     ⟨.third,12,false,1812⟩]
    [⟨.first,7,true,16001⟩, ⟨.first,7,false,653648⟩, ⟨.first,8,true,297690⟩,
     ⟨.second,12,false,264778⟩, ⟨.second,13,false,109632⟩, ⟨.third,12,false,1812⟩]
    [⟨.first,7,false,617313⟩, ⟨.first,8,true,480853⟩, ⟨.first,8,false,88913⟩,
     ⟨.second,12,false,146715⟩, ⟨.second,13,false,227694⟩, ⟨.third,10,false,1812⟩]
  decide +kernel

private theorem leaf0 : Reject ⟨48,0,0⟩ ⟨36,12,0⟩ ⟨32,8,8⟩ :=
  subdivide ⟨42,6,0⟩ ⟨34,10,4⟩ ⟨40,4,4⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
    leaf00 leaf01 leaf02 leaf03

private theorem leaf1 : Reject ⟨36,12,0⟩ ⟨24,24,0⟩ ⟨20,20,8⟩ := by
  apply check
    [⟨.first,7,true,10662⟩, ⟨.first,8,true,103⟩, ⟨.first,9,false,19072⟩,
     ⟨.second,9,false,4577⟩, ⟨.second,10,false,11308⟩]
    [⟨.first,5,true,271⟩, ⟨.first,8,false,215⟩, ⟨.first,9,false,13647⟩,
     ⟨.second,6,true,2350⟩, ⟨.second,9,false,13445⟩]
    [⟨.first,8,false,17821⟩, ⟨.first,9,false,279⟩, ⟨.second,9,false,6575⟩,
     ⟨.second,10,false,9309⟩]
  decide +kernel

private theorem leaf20 : Reject ⟨32,8,8⟩ ⟨26,14,8⟩ ⟨24,12,12⟩ := by
  apply check
    [⟨.first,7,true,3604⟩, ⟨.first,7,false,96988⟩, ⟨.first,8,true,38080⟩,
     ⟨.second,10,false,47122⟩, ⟨.third,9,false,27639⟩]
    [⟨.first,7,true,22599⟩, ⟨.first,7,false,96988⟩, ⟨.second,10,false,47122⟩,
     ⟨.third,9,false,15067⟩, ⟨.third,10,false,12297⟩]
    [⟨.first,7,false,83352⟩, ⟨.first,8,true,5514⟩, ⟨.second,10,false,37190⟩,
     ⟨.third,8,false,23153⟩]
  decide +kernel

private theorem leaf21 : Reject ⟨26,14,8⟩ ⟨20,20,8⟩ ⟨18,18,12⟩ := by
  apply check
    [⟨.first,8,true,3986⟩, ⟨.first,8,false,49826⟩, ⟨.second,8,false,40421⟩,
     ⟨.third,6,false,14105⟩]
    [⟨.first,8,false,25781⟩, ⟨.second,9,false,22505⟩, ⟨.second,10,false,1107⟩]
    [⟨.first,8,false,40421⟩, ⟨.second,8,false,40421⟩, ⟨.third,7,false,14842⟩]
  decide +kernel

private theorem leaf220 : Reject ⟨24,12,12⟩ ⟨21,15,12⟩ ⟨20,14,14⟩ := by
  apply check
    [⟨.first,7,true,2920⟩, ⟨.first,7,false,38928⟩, ⟨.second,7,false,23795⟩,
     ⟨.third,7,false,23795⟩]
    [⟨.first,7,false,38137⟩, ⟨.second,8,false,23422⟩, ⟨.third,7,false,14368⟩,
     ⟨.third,8,false,2783⟩]
    [⟨.first,7,false,46952⟩, ⟨.second,8,false,24381⟩, ⟨.third,8,false,24381⟩]
  decide +kernel

private theorem leaf221 : Reject ⟨21,15,12⟩ ⟨18,18,12⟩ ⟨17,17,14⟩ := by
  apply check
    [⟨.first,8,false,146355⟩, ⟨.second,7,false,31979⟩, ⟨.second,8,false,73217⟩,
     ⟨.third,7,false,50458⟩]
    [⟨.first,8,false,145526⟩, ⟨.second,9,false,125455⟩, ⟨.third,8,false,19071⟩]
    [⟨.first,8,false,201143⟩, ⟨.second,8,false,201143⟩, ⟨.third,7,false,89714⟩]
  decide +kernel

private theorem leaf223 : Reject ⟨21,15,12⟩ ⟨17,17,14⟩ ⟨20,14,14⟩ := by
  apply check
    [⟨.first,8,false,150758⟩, ⟨.second,8,false,110866⟩, ⟨.third,6,false,22920⟩,
     ⟨.third,7,false,22448⟩]
    [⟨.first,7,false,21331⟩, ⟨.first,8,false,183726⟩, ⟨.second,8,false,202307⟩,
     ⟨.third,7,false,95301⟩]
    [⟨.first,8,false,205057⟩, ⟨.second,8,false,149030⟩, ⟨.third,7,false,78778⟩]
  decide +kernel

private theorem leaf22 : Reject ⟨24,12,12⟩ ⟨18,18,12⟩ ⟨16,16,16⟩ :=
  subdivide ⟨21,15,12⟩ ⟨17,17,14⟩ ⟨20,14,14⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
    leaf220 leaf221 center leaf223

private theorem leaf23 : Reject ⟨26,14,8⟩ ⟨18,18,12⟩ ⟨24,12,12⟩ := by
  apply check
    [⟨.first,7,false,43217⟩, ⟨.first,8,true,13272⟩, ⟨.first,8,false,21072⟩,
     ⟨.second,8,false,49691⟩, ⟨.third,6,false,2609⟩, ⟨.third,7,false,22128⟩]
    [⟨.first,7,false,44661⟩, ⟨.first,8,false,19629⟩, ⟨.second,8,false,49691⟩,
     ⟨.third,8,false,29706⟩]
    [⟨.first,7,false,45202⟩, ⟨.first,8,true,5293⟩, ⟨.first,8,false,24381⟩,
     ⟨.second,8,false,49691⟩, ⟨.third,6,false,31931⟩]
  decide +kernel

private theorem leaf2 : Reject ⟨32,8,8⟩ ⟨20,20,8⟩ ⟨16,16,16⟩ :=
  subdivide ⟨26,14,8⟩ ⟨18,18,12⟩ ⟨24,12,12⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
    leaf20 leaf21 leaf22 leaf23

private theorem leaf3 : Reject ⟨36,12,0⟩ ⟨20,20,8⟩ ⟨32,8,8⟩ := by
  apply check
    [⟨.first,7,true,18368⟩, ⟨.first,7,false,711785⟩, ⟨.first,8,true,679642⟩,
     ⟨.first,8,false,355022⟩, ⟨.second,10,false,718476⟩, ⟨.second,11,false,88481⟩,
     ⟨.third,9,false,164224⟩]
    [⟨.first,7,false,917671⟩, ⟨.second,10,false,611139⟩, ⟨.second,11,false,33194⟩,
     ⟨.third,9,false,140503⟩, ⟨.third,10,false,16993⟩]
    [⟨.first,7,false,698737⟩, ⟨.first,8,true,483157⟩, ⟨.first,8,false,417783⟩,
     ⟨.second,10,false,256028⟩, ⟨.second,11,false,388304⟩, ⟨.third,8,false,164224⟩]
  decide +kernel

theorem prices : Entire :=
  subdivide ⟨36,12,0⟩ ⟨20,20,8⟩ ⟨32,8,8⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
    leaf0 leaf1 leaf2 leaf3

end Marton.Cert
