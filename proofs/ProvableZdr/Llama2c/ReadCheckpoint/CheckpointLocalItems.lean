import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointTimerItem

namespace ProvableZdr.Llama2c.ReadCheckpoint.TimerItem
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Img Llama2c.Calls Mallocng

private theorem localEntry {c above initial inode pages body pos o rs w args}
    (it : TimerItem c above initial inode pages body pos)
    (post : Fread.Timer.regularSpec.post c o rs) (one : word o.values 0=1)
    (regs : HeaderRegs o.values w) (off width : Nat) (pc : Ptr)
    (move : FreadArgs (word w 4+BitVec.ofNat 64 off) (BitVec.ofNat 64 width) w args)
    (low : pc.toNat<Memory.userLimit) (positive : 0<width) (small : width≤28)
    (inside : 8+off+width≤96) (fits : pos+(Fread.size c).toNat+width≤Spec.Llama2c.header.length) :
    (laterCall pc w args o.store).ret=pc ∧
    TimerItem (laterCall pc w args o.store) above initial inode pages body (pos+(Fread.size c).toNat) := by
  have widthEq : (BitVec.ofNat 64 width).toNat=width := Nat.mod_eq_of_lt (by omega)
  have abi := (returnedABI post).1
  have sp := regs.rsp.trans abi.2.1
  have dst : word w 4+BitVec.ofNat 64 off=c.rsp+BitVec.ofNat 64 (8+off) := by
    rw [sp,BitVec.add_assoc,BitVec.ofNat_add]; rfl
  have room : pos+(Fread.size c).toNat+width≤(Spec.Llama2c.ckptBytes body).length := by
    simp only [Spec.Llama2c.ckptBytes,List.length_append]; omega
  apply it.next post one regs move low (by intro e; have z := congrArg BitVec.toNat e; change (BitVec.ofNat 64 width).toNat=0 at z; omega)
    (by rwa [widthEq]) (by rwa [widthEq])
  · rw [dst,toNat_add_ofNat it.locals.1 (i:=8+off) (by omega)]; omega
  · rw [dst,toNat_add_ofNat it.locals.1 (i:=8+off) (by omega),widthEq]; have := it.localsFit; omega
  · apply it.locals.sub <;> rw [dst,toNat_add_ofNat it.locals.1 (i:=8+off) (by omega)] <;> omega

theorem versionEntry {c above initial inode pages body o rs w args}
    (it : TimerItem c above initial inode pages body 0) (size : Fread.size c=4)
    (post : Fread.Timer.regularSpec.post c o rs) (one : word o.values 0=1)
    (regs : HeaderRegs o.values w) (move : FreadArgs (word w 4+24) 4 w args) :
    (laterCall 0x401fde w args o.store).ret=0x401fde ∧
    TimerItem (laterCall 0x401fde w args o.store) above initial inode pages body 4 := by
  have h := localEntry it post one regs 24 4 0x401fde move (by decide) (by decide)
    (by decide) (by decide) (by rw [size]; decide +kernel)
  rwa [size] at h

theorem configEntry {c above initial inode pages body o rs w args}
    (it : TimerItem c above initial inode pages body 4) (size : Fread.size c=4)
    (post : Fread.Timer.regularSpec.post c o rs) (one : word o.values 0=1)
    (regs : HeaderRegs o.values w) (r12 : word w 12=word c.args 12)
    (lo : c.rsp.toNat+8≤(word c.args 12).toNat)
    (hi : (word c.args 12).toNat+28≤c.rsp.toNat+above)
    (wr : Writable code c.mem (word c.args 12) 28)
    (move : FreadArgs (word w 12) 28 w args) :
    (laterCall 0x40200a w args o.store).ret=0x40200a ∧
    TimerItem (laterCall 0x40200a w args o.store) above initial inode pages body 8 := by
  have fit : 4+(Fread.size c).toNat+28≤(Spec.Llama2c.ckptBytes body).length := by
    rw [size]; simp only [Spec.Llama2c.ckptBytes,List.length_append]
    exact Nat.le_trans (by decide +kernel : 36≤Spec.Llama2c.header.length) (Nat.le_add_right ..)
  have h := it.next post one regs move (pc:=0x40200a) (by decide) (by decide) (by decide)
    fit (r12 ▸ lo) (r12 ▸ hi) (r12 ▸ wr)
  rwa [size] at h

theorem classifierEntry {c above initial inode pages body o rs w args}
    (it : TimerItem c above initial inode pages body 8) (size : Fread.size c=28)
    (post : Fread.Timer.regularSpec.post c o rs) (one : word o.values 0=1)
    (regs : HeaderRegs o.values w) (move : FreadArgs (word w 4+19) 1 w args) :
    (laterCall 0x40202b w args o.store).ret=0x40202b ∧
    TimerItem (laterCall 0x40202b w args o.store) above initial inode pages body 36 := by
  have h := localEntry it post one regs 19 1 0x40202b move (by decide) (by decide)
    (by decide) (by decide) (by rw [size]; decide +kernel)
  rwa [size] at h

theorem groupEntry {c above initial inode pages body o rs w args}
    (it : TimerItem c above initial inode pages body 36) (size : Fread.size c=1)
    (post : Fread.Timer.regularSpec.post c o rs) (one : word o.values 0=1)
    (regs : HeaderRegs o.values w) (move : FreadArgs (word w 4+28) 4 w args) :
    (laterCall 0x40204c w args o.store).ret=0x40204c ∧
    TimerItem (laterCall 0x40204c w args o.store) above initial inode pages body 37 := by
  have h := localEntry it post one regs 28 4 0x40204c move (by decide) (by decide)
    (by decide) (by decide) (by rw [size]; decide +kernel)
  rwa [size] at h

end ProvableZdr.Llama2c.ReadCheckpoint.TimerItem
