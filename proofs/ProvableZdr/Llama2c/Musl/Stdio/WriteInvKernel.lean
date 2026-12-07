import ProvableZdr.Llama2c.Musl.Stdio.WriteCall
import ProvableZdr.Llama2c.Musl.Stdio.Close

namespace ProvableZdr.Llama2c.Musl.Stdio.WriteRequest
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

/-- The file table and open descriptions survive the write. For every valid
tty lookup, the only possible changes are appending the two input vectors or
keeping the output unchanged. In particular canonical input is untouched. -/
theorem Post.kernel {a o rs} (post : Post a o rs) :
    o.store.currentFileTable?=a.caller.mem.currentFileTable? ∧ o.store.openFiles=a.caller.mem.openFiles ∧
    ∀ tty, a.caller.mem.tty? a.tty=some tty →
      o.store.tty? a.tty=some tty ∨ o.store.tty? a.tty=some {tty with output:=tty.output++outputBytes a.caller} := by
  obtain ⟨before,_,id,raw,k,resumed,v,_,cur,phase,_,effect,restore,_,_,back⟩ := post
  let c := a.caller
  have front := frame c
  obtain ⟨b,headMem⟩ := front.eq
  obtain ⟨z,tailMem⟩ := back.frame.eq
  have pre := phase.current.symm.trans cur
  have after_ := effect.frame.1.trans cur
  have tab1 := Close.phase_table phase pre
  have tab2 := Close.phase_table restore after_
  have table : k.currentFileTable?=before.external.currentFileTable? := by cases effect <;> rfl
  have desc : k.openFiles=before.external.openFiles := by cases effect <;> rfl
  have desc1 := congrArg KernelData.openFiles phase.eq_tasks
  have desc2 := congrArg KernelData.openFiles restore.eq_tasks
  have tty1 := congrArg KernelData.ttys phase.eq_tasks
  have tty2 := congrArg KernelData.ttys restore.eq_tasks
  change before.external.openFiles=(prepared c).openFiles at desc1
  change resumed.openFiles=k.openFiles at desc2
  change before.external.ttys=(prepared c).ttys at tty1
  change resumed.ttys=k.ttys at tty2
  rw [headMem] at desc1 tty1 tab1
  rw [tailMem]
  refine ⟨tab2.trans (table.trans tab1),desc2.trans (desc.trans desc1),?_⟩
  intro tty found
  have seen : before.external.tty? a.tty=some tty := by change before.external.ttys.get? _=_; rw [tty1]; exact found
  change resumed.ttys.get? _=_ ∨ resumed.ttys.get? _=_
  rw [tty2]
  cases effect with
  | output => exact .inr (emitted_output seen).1
  | _ => exact .inl seen

theorem outputLength (c : Call) : (outputBytes c).length=byteCount c := by
  unfold outputBytes entries byteCount
  by_cases empty : pos c=base c
  · simp [empty,chunk,callerVec,buffered]
  · simp [empty,chunk,callerVec,bufferVec]

theorem bufferedCount {c k} (fileRep : FileRep c.mem (file c) k) : (buffered c).toNat=pending c.mem (file c) := by
  have order : (base c).toNat≤(pos c).toNat := by
    obtain ⟨x,y,_⟩|⟨_,h,_,_⟩ := fileRep.writeBounds
    · unfold pos base; rw [x,y]; exact Nat.le_refl _
    · exact h
  unfold buffered pending; change ((pos c)-(base c)).toNat=(pos c).toNat-(base c).toNat
  bv_omega

theorem Post.budget {a o rs s tty} (post : Post a o rs) (target : a.tty=s.pty)
    (entry : a.caller.mem.tty? s.pty=some tty) : written s o.store≤written s a.caller.mem+byteCount a.caller := by
  have out := post.kernel.2.2 tty (target ▸ entry)
  rw [target] at out
  rcases out with same|appended
  · unfold written; rw [same,entry]; omega
  · unfold written; rw [appended,entry]; simp only [Option.map_some,Option.getD_some,List.length_append,outputLength]; omega

end ProvableZdr.Llama2c.Musl.Stdio.WriteRequest
