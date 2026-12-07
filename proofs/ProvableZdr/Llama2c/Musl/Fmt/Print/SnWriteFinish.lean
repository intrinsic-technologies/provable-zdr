import ProvableZdr.Llama2c.Musl.Fmt.Print.SnWriteReset

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio

attribute [local irreducible] X86Proofs.memStore X86Proofs.memLoad

/-- The last block writes the NUL, resets both buffer cursors, pops the
five saved registers, and returns the original fresh length. -/
theorem snWriteFinish {c S cookie m v dst buf} (r : SnRegisters c S cookie v) (sp : c.rsp=S+48#64)
    (ret : c.Returnable) (slots : SnSlots c S m) (stack : Region m S 56)
    (file : Region m (word c.args 7) 232) (out : Region m dst 1) (pos : word v 7=dst)
    (buffer : field m (word c.args 7) 88 64=buf)
    (fileAway : Apart m S 56 (word c.args 7) 232) (dstAway : Apart m S 56 dst 1)
    (apart : Apart m dst 1 (word c.args 7) 232) :
    Runs 12 (snAt 3 Fn.sn_write.b3 v m) (fun o =>
      c.Returns o ∧ word o.values 0=word c.args 2 ∧ o.values[22]=c.args[22] ∧ o.store=snReset m (word c.args 7) dst buf) := by
  let f := word c.args 7
  have reset := snResetFrame m f dst buf
  have saved := snResetSlots (buf:=buf) slots stack file fileAway dstAway
  change SnSlots c S (snReset m f dst buf) at saved
  have fr := stack.ofSpace reset.space
  have data := KeptBytes.store m dst 0#8
  have load : memLoad (memStore m dst 0#8) (f+88#64) 64=buf := by
    apply Eq.trans (data.load (file.rdL (a:=88) rfl (by decide : (88#64).toNat+8≤232 ∧ 0<8)).1 ?_) buffer
    intro w hw; obtain rfl := List.mem_singleton.mp hw; exact (file.apartOut apart 88 8 (by decide) (by decide)).symm
  have rsp : v[4].get 64=S+8#64 := r.sp
  have fp : v[5].get 64=f := r.file
  have dest : v[7].get 64=dst := pos
  have address := ret.2
  have write := out.write
  unfold snReset at saved fr
  obtain ⟨link,a,b,d,e,g⟩ := saved
  apply Runs.doneK lookupSnWrite 12
  · rw [Thread.blockStep_enter lookupSnWrite,Fn.sn_write.b3_eval]
    have wr := file.ofSpace (k':=memStore m dst 0#8) (space_memStore ..)
    change Region (memStore m dst 0#8) f 232 at wr
    scan_simp [rsp,fp,dest,write,wr.rdL,wr.wrL,load,fr.rdL,link,a,b,d,e,g,address]
    rfl
  · refine ⟨⟨rfl,?_,?_,?_,?_,?_,?_,r.high,r.ctrl⟩,r.count,r.df,rfl⟩
    all_goals first | rfl |
      (change S+56#64=c.rsp+8; rw [sp]; bv_omega)
  · decide

end ProvableZdr.Llama2c.Musl.Fmt.Print
