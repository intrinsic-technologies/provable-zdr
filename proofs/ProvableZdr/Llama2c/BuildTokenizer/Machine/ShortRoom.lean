import ProvableZdr.Llama2c.BuildTokenizer.Machine.ShortMessage
import ProvableZdr.Llama2c.Musl.Stdio.PipeWrite.DirectGeometry

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Img PipeWrite WriteRequest Llama2c.Calls Composition

set_option maxRecDepth 8192 in
/-- Callback admission from the stack, TLS, and fd 2 at the original
    short-read block. The nested fwrite frame introduces no kernel choices. -/
theorem ShortWriteRoom.ofEntry {l : Launch} {s : KernelState} {v : Regs} {above}
    (win : Window s.external (word v 4) 2216 above) (bottom : 0x419000≤(word v 4).toNat-2216)
    (user : (word v 4).toNat≤AddressSpace.userAddressLimit)
    (literal : Readable s.external 0x41306a 12) (fs : word v 53=0x418078)
    (fsRead : Readable s.external 0x418078 8) (self : memLoad s.external 0x418078 64=0x418078)
    (errnoWrite : Writable code s.external 0x4180ac 4)
    (store : Concrete.KernelStore s) (pipes : PipeFrame l s) (current : s.external.current=some l.tid)
    (charge : (Spec.Llama2c.pipeBytes s l.ports.sink).length+12≤Spec.Llama2c.outMax)
    (quiet : PipeQuiet s) (timers : ReachableTimersQuiet s l.tid)
    {c core writer : Call} (mem : c.mem=Build.pushed v s.external 0x404505) (rsp : c.rsp=Build.slot v)
    (pc : c.ret=0x404505) (kept : RegistersKeptBut [1,2,4,6,7] v c.args) (fp : Fwrite.fp c=stderr)
    (site : DirectWriterAt 0x41306a 12 c core writer) : ShortWriteRoom c core writer l.tid l.ports.sink := by
  have push : KeptBytes s.external c.mem [(Build.slot v,8)] := mem ▸ KeptBytes.store ..
  have edit := push.trans site.kept
  have outer : Window c.mem c.rsp 2208 8 := rsp ▸
    ((win.lower (d:=8) (by decide)).shrink (Nat.le_refl _) (by omega)).of_space push.space
  have outerSp : c.rsp.toNat=(word v 4).toNat-8 := rsp ▸ win.at_ (by decide : 8≤2216)
  have floor : 0x419000≤c.rsp.toNat-2208 := by rw [outerSp]; omega
  have childSp : writer.rsp=c.rsp-64 := site.inner.stack.trans site.outer.sp
  have addr : writer.rsp.toNat=c.rsp.toNat-64 := childSp ▸ outer.at_ (by decide : 64≤2208)
  have w : Window writer.mem writer.rsp 992 8 := childSp ▸
    ((outer.lower (d:=64) (by decide)).shrink (by decide) (by decide)).of_space site.kept.space
  have low : 0x419000≤writer.rsp.toNat-992 := by rw [addr]; omega
  have fsReg : word writer.args 53=0x418078 := (congrArg Prod.fst site.inner.saved.2.2.2.2.2.2).trans
    ((congrArg Prod.fst site.outer.ctrl).trans ((congrArg (Value.get 64) (kept.get 53 (by decide) (by decide))).trans fs))
  have original : memLoad c.mem 0x418078 64=0x418078 := by
    refine Eq.trans (win.loadOut push ?_ ⟨by decide,.inl (Nat.le_trans (by decide) bottom)⟩) self
    intro r hr
    obtain rfl := List.mem_singleton.mp hr
    exact ⟨8,by decide,by change 8≤8+above; omega,rfl⟩
  have tlsWord := (site.loadOffFile outer (by decide) fp (a:=0x418078) (n:=64) (.inr (by decide))
    (Nat.le_trans (by decide) floor)).trans original
  have errno : Musl.errnoSlot writer.mem (word writer.args 53)=0x4180ac := by
    rw [Musl.errnoSlot,fsReg,tlsWord]; decide
  have tls : Tls writer.mem (word writer.args 53) writer.rsp 992 8 :=
    ⟨fsReg ▸ edit.readable fsRead,fsReg ▸ ⟨by decide,.inl (Nat.le_trans (by decide) low)⟩,
      errno ▸ edit.writable errnoWrite,errno ▸ ⟨by decide,.inl (Nat.le_trans (by decide) low)⟩⟩
  have preparedErrno : Musl.errnoSlot (prepared writer) (word writer.args 53)=0x4180ac := by
    unfold Musl.errnoSlot at errno ⊢
    rw [w.loadOut (frame writer) (slotsIn writer rfl (by decide) (by decide) _) tls.fsOut]; exact errno
  have ret : c.Returnable := ⟨by simpa using outer.readAt (k:=0) (n:=8) (by decide) (by decide),pc ▸ (by decide)⟩
  have saved := site.savedFrame outer (by decide) ret (preparedErrno ▸ ⟨by decide,.inl (Nat.le_trans (by decide) floor)⟩)
  obtain ⟨b,eqn⟩ := edit.eq
  obtain ⟨sp,selected,_⟩ := store.space
  have sel : writer.mem.currentSpace?=some sp := eqn ▸ selected
  have src := site.source w (by decide) (by rw [addr,outerSp]; omega)
    ⟨by decide,.inl (Nat.le_trans (by decide) low)⟩ (edit.readable literal) (by decide) (by decide) sel
    (fun a p off found => by rw [edit.nextPage]; exact store.allocatedMappings a p off (by rwa [edit.space] at found))
  have count : byteCount writer=12 := by rw [←entries_sum,site.vector]; rfl
  refine ⟨saved,⟨sp,src⟩,directScratch w (by decide) tls,?_,?_⟩
  · refine ⟨?_,count ▸ (by decide),?_,?_,?_⟩
    · rw [count,eqn]
      let atWriter : KernelState := {s with external := {s.external with backing:=b}}
      have fd : PipeFrame l atWriter := ⟨pipes.stdin,pipes.stdout,pipes.stderr,pipes.identities,pipes.source,
        pipes.closed,pipes.sink,pipes.reader⟩
      exact Sink.ofFrame fd current (.inr rfl) charge
    · rw [eqn]; exact quiet.1.current
    · rw [eqn]; exact fun t _ => store.noHandler t _
    · rw [eqn]; exact ⟨store.noKvm.files,store.noKvm.vms⟩
  · intro k; rw [eqn]; exact timers

end ProvableZdr.Llama2c.BuildTokenizer.Machine
