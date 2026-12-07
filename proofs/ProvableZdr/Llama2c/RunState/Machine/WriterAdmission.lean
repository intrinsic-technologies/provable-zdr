import ProvableZdr.Llama2c.RunState.Machine.WriterRoom

namespace ProvableZdr.Llama2c.RunState.Machine
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Spec Composition Composition.Concrete Musl.Stdio Llama2c.Calls Mallocng Llama2c.Main
open Llama2c.ReadCheckpoint.StateConstructor (Callback errnoRange)

set_option maxRecDepth 16000

private theorem beforeChild {c d : Call} (window : Window d.mem c.rsp 2208 1144)
    (sp : d.rsp=c.rsp-64) {i : Fgets.Slot} (saved : i.val≤6) {k : Nat} (offset : k≤144) :
    Apart d.mem (StackWords.slot c i) 8 (d.rsp-BitVec.ofNat 64 k) 8 := by
  have addr : d.rsp-BitVec.ofNat 64 k=c.rsp-BitVec.ofNat 64 (64+k) := by
    rw [sp,BitVec.sub_sub,BitVec.ofNat_add];rfl
  rw [addr]; apply window.apartAt (k:=8*i.val) (k':=64+k) <;> omega

private theorem aboveGlobal {c d : Call} (window : Window d.mem c.rsp 2208 1144)
    (floor : 0x419000≤c.rsp.toNat-2208) {i : Fgets.Slot} (saved : i.val≤6) {r : Range}
    (bound : r.1.toNat+r.2≤0x419000) : Apart d.mem (StackWords.slot c i) 8 r.1 r.2 := by
  apply window.apartOut (k:=8*i.val) (by omega) (by omega) (Nat.le_trans bound (by decide))
  right;omega

private theorem messageRestore {l s J c core writer} (input : MessageInput l s J c)
    (observed : MessageWriterAt c core writer) (fp : Fwrite.fp c=stderr)
    (room : Callback writer 1208 (Free.ReturnTimers writer.mem l.tid)) :
    PipeWrite.FwriteFrame c core writer := by
  have returnable : c.Returnable := ⟨by simpa [StackWords.slot] using observed.entry.room.read 0,
    by rw [input.ret];decide⟩
  have restored : Musl.errnoSlot (WriteRequest.prepared writer) (word writer.args 53)=0x4180ac := by
    unfold Musl.errnoSlot
    rw [room.stack.loadOut (WriteRequest.frame writer) (slotsIn writer rfl (by decide) room.top _) room.tls.fsOut]
    exact room.errno
  have middle := input.stack.of_space observed.outer.frame.space
  have win : Window writer.mem c.rsp 2208 1144 :=
    observed.inner.memory ▸ middle.of_space (Fwritex.setupFrame core).space
  have sp := observed.inner.stack.trans observed.outer.sp
  refine ⟨observed.outer,observed.inner,observed.entry,returnable,observed.restore,?_,?_⟩
  · intro i hi r hr
    rcases messageSetupLocation (observed.outer.file.trans fp) hr with ⟨k,hk,rfl⟩|stat
    · exact beforeChild middle observed.outer.sp hi (by omega)
    · exact aboveGlobal middle input.floor hi (Nat.le_trans stat.2 (by decide))
  · intro i hi r member
    rcases List.mem_append.mp member with inside|file
    · rcases List.mem_append.mp inside with saved|normal
      · obtain ⟨⟨j,_⟩,_,rfl⟩ := List.mem_map.mp saved
        exact beforeChild win sp hi (k:=8*j.val) (by have := j.isLt;omega)
      · rcases errnoRange normal with ⟨k,hk,rfl⟩|rfl
        · exact beforeChild win sp hi (k:=k) (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hk;omega)
        · exact aboveGlobal win input.floor hi (r:=(Musl.errnoSlot (WriteRequest.prepared writer) (word writer.args 53),4))
            (by dsimp only;rw [restored];decide)
    · obtain rfl := List.mem_singleton.mp file
      exact aboveGlobal win input.floor hi (r:=(WriteRequest.file writer,232)) (by dsimp only;rw [room.file];decide)

/-- Admission for the writev callback at the end of messagePrefix. The pipe
    descriptor, fifteen-byte capacity, actual iovec and seven saved fwrite words
    all refer to this same writer. -/
theorem messageWriterAdmission {l s J c core writer} (input : MessageInput l s J c)
    (reached : MessageWriterAt c core writer) (fp : Fwrite.fp c=stderr)
    (src : Fwrite.src c=0x413000) (len : Fwrite.total c=15) :
    PipeWrite.FwriteFrame c core writer ∧ (∃ sp, WriteRequest.Source writer sp) ∧
    WriteRequest.Scratch writer ∧ PipeWrite.Environment writer 2 l.ports.sink ∧
    Free.ReturnTimers writer.mem l.tid := by
  have room := messageCallback input reached fp src len
  obtain ⟨sp,selected,_⟩ := room.sys.space
  have size : WriteRequest.byteCount writer=15 := by
    rw [WriteRequest.byteCount,WriteRequest.buffered,room.cursors,BitVec.sub_self,room.count]; rfl
  have charge : (Llama2c.pipeBytes {s with external:=c.mem} l.ports.sink).length+15≤Llama2c.outMax := by
    have empty := input.pristine.output
    have bound : 15≤Llama2c.outMax := by decide
    omega
  have atEntry := PipeWrite.Sink.ofFrame input.files.endpoints input.current (.inr rfl) charge
  have stores : KeptBytes c.mem writer.mem _ :=
    reached.inner.memory ▸ reached.outer.frame.trans (Fwritex.setupFrame core)
  have sink : PipeWrite.Sink writer.mem 2 l.ports.sink 15 := by
    obtain ⟨b,eqn⟩ := stores.eq
    rw [eqn]
    obtain ⟨⟨table,selected,d,number,open_⟩,queue,reader⟩ := atEntry
    exact ⟨⟨table,selected,{d with openFilePresent:=d.openFilePresent},number,open_⟩,queue,reader⟩
  exact ⟨messageRestore input reached fp room,⟨sp,room.source selected⟩,room.scratch,
    ⟨size ▸ sink,size ▸ (by decide),room.sys.ready.quiet,fun tid _ => room.sys.ready.noHandler tid _,
      room.sys.ready.kvm⟩,room.timer⟩

end ProvableZdr.Llama2c.RunState.Machine
