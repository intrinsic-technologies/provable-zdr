import ProvableZdr.Llama2c.Musl.Stdio.WriterFrame
import ProvableZdr.Llama2c.Musl.Stdio.Close

namespace ProvableZdr.Llama2c.Musl.Stdio.StdoutWrite
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

theorem childFrame (c : Call) (raw : Ptr) (m : KernelData) :
    KeptBytes m (childStore c raw m) [(word c.args 7+144,4),(c.rsp-32,8)] := by
  have flag : KeptBytes m (lineMode c raw m) [(word c.args 7+144,4)] := by
    unfold lineMode; split
    · exact KeptBytes.refl _ _
    · exact KeptBytes.store ..
  exact flag.trans (KeptBytes.store (lineMode c raw m) (c.rsp-32) (0x40f15a : Ptr))

theorem Child.kernel {a : Activation} {tid before raw k m inner}
    (io : AfterIoctl a.caller a.space tid before raw k m) (sub : Child a.caller raw m inner) (win : Window a.caller a.space) :
    inner.mem.currentFileTable?=a.caller.mem.currentFileTable? ∧
      inner.mem.openFiles=a.caller.mem.openFiles ∧ inner.mem.ttys=a.caller.mem.ttys := by
  obtain ⟨_,head⟩ := (installedFrame a.caller).eq
  obtain ⟨_,copied⟩ := (io.effect.frame (win.pending io.pending io.current)).eq
  obtain ⟨_,linked⟩ := (childFrame a.caller raw m).eq
  have tab1 := Close.phase_table io.pending (io.pending.current.symm.trans io.current)
  have tab2 := Close.phase_table io.resumed ((io.effect.memory (win.pending io.pending io.current)).1.trans io.current)
  have f1 := congrArg KernelData.openFiles io.pending.eq_tasks
  have f2 := congrArg KernelData.openFiles io.resumed.eq_tasks
  have t1 := congrArg KernelData.ttys io.pending.eq_tasks
  have t2 := congrArg KernelData.ttys io.resumed.eq_tasks
  change before.external.openFiles=(installed a.caller).openFiles at f1
  change m.openFiles=k.openFiles at f2
  change before.external.ttys=(installed a.caller).ttys at t1
  change m.ttys=k.ttys at t2
  rw [copied] at tab2 f2 t2
  rw [head] at tab1 f1 t1
  rw [sub.memory,linked]
  exact ⟨tab2.trans tab1,f2.trans f1,t2.trans t1⟩

structure StackClear (c : Call) : Prop where
  ioctl : Apart c.mem (c.rsp-16) 8 (word c.args 7) fileBytes
  link : Apart c.mem (c.rsp-32) 8 (word c.args 7) fileBytes

/-- The winsize copy, optional line-mode store and nested call leave the
installed ordinary write pointer in the live stdout FILE. -/
theorem Child.callback {a : Activation} {tid before raw k m inner} (io : AfterIoctl a.caller a.space tid before raw k m)
    (sub : Child a.caller raw m inner) (r : Ready a) (g : StackClear a.caller) :
    field inner.mem (word a.caller.args 7) 72 64=0x40efff := by
  let c := a.caller
  let p := word c.args 7+72
  have low : p.toNat+8≤Memory.userLimit := (r.access.readAt 72 8 (by decide) (by decide)).1
  have apart := (r.access.apartFrame g.ioctl 72 8 (by decide) (by decide)).symm
  have buf := r.window.pending io.pending io.current
  have start := io.pending.memory (io.pending.current.symm.trans io.current)
  have last := io.resumed.memory ((io.effect.memory buf).1.trans io.current)
  have view := (congrArg (·.getD {}) start.1).trans (installedFrame c).space
  have value : memLoad m p 64=0x40efff := by
    rw [Musl.memLoad_of_memory last.1 last.2,(io.effect.frame buf).load low (by simpa [p,c] using Apart.of_space' view apart),
      Musl.memLoad_of_memory start.1 start.2]
    exact memLoad_memStore_kernel code c.mem p (by decide) (by decide) (0x40efff : Ptr) (r.access.writeAt 72 8 (by decide) (by decide))
  change memLoad inner.mem p 64=_
  rw [sub.memory]
  apply Eq.trans _ value
  apply (childFrame c raw m).load low
  intro w hw
  apply Apart.of_space' (io.memory r.window).1
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl
  · exact r.access.apartAt 72 8 144 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact (r.access.apartFrame g.link 72 8 (by decide) (by decide)).symm

theorem Child.field {a : Activation} {tid before raw k m inner} (io : AfterIoctl a.caller a.space tid before raw k m)
    (sub : Child a.caller raw m inner) (r : Ready a) (g : StackClear a.caller) (off bits : Nat)
    (nz : 0<bits/8) (hi : off+bits/8≤fileBytes) (cb : off+bits/8≤72 ∨ 80≤off) (mode : off+bits/8≤144 ∨ 148≤off) :
    Stdio.field inner.mem (word a.caller.args 7) off bits=Stdio.field a.caller.mem (word a.caller.args 7) off bits := by
  apply sub.prefixLoad io r.window _ _ (r.access.readAt off _ hi nz).1
  intro w hw
  simp only [writes,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl
  · exact r.access.apartAt off _ 72 8 hi (by decide) nz (by decide) cb
  · exact (r.access.apartFrame g.ioctl off _ hi nz).symm
  · exact r.access.apartAt off _ 144 4 hi (by decide) nz (by decide) mode
  · exact (r.access.apartFrame g.link off _ hi nz).symm

end ProvableZdr.Llama2c.Musl.Stdio.StdoutWrite
