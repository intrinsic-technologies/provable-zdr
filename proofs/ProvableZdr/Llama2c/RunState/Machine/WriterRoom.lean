import ProvableZdr.Llama2c.RunState.Machine.GuardInputs
import ProvableZdr.Llama2c.RunState.Machine.MessagePrefix
import ProvableZdr.Llama2c.ReadCheckpoint.StateConstructor.CallbackRoom
import ProvableZdr.Llama2c.Musl.Stdio.PipeWrite.Fwrite

namespace ProvableZdr.Llama2c.RunState.Machine
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Spec Composition Composition.Concrete Musl.Stdio Llama2c.Calls Mallocng Llama2c.Main
open Llama2c.ReadCheckpoint.StateConstructor (Callback)

set_option maxRecDepth 16000

/-- Every setup store is at a bounded offset below the caller's RSP or inside
    the static stderr object. -/
theorem messageSetupLocation {core : Call} (fp : Fwritex.fp core=stderr) {r}
    (member : r∈Fwritex.setupWrites core) :
    (∃ k, k≤48 ∧ r=(core.rsp-BitVec.ofNat 64 k,8)) ∨ Within r (stderr,Musl.Stdio.fileBytes) := by
  rcases List.mem_append.mp member with saved|mode
  · obtain ⟨⟨i,_⟩,_,rfl⟩ := List.mem_map.mp saved
    exact .inl ⟨8*i.val,by have := i.isLt;omega,rfl⟩
  · split at mode
    · simp only [Fwritex.modeWrites,List.mem_cons,List.not_mem_nil,or_false] at mode
      rcases mode with rfl|rfl|rfl|rfl|rfl|rfl
      · exact .inl ⟨48,by decide,rfl⟩
      all_goals exact .inr (by simp only [fp]; unfold Within; decide +kernel)
    · contradiction

/-- Assemble the native callback's stack, return address, literal, errno and
    timer history from the two actual fwrite frames. -/
theorem messageCallback {l s J c core writer} (input : MessageInput l s J c)
    (atWriter : MessageWriterAt c core writer)
    (fp : Fwrite.fp c=stderr) (src : Fwrite.src c=0x413000) (len : Fwrite.total c=15) :
    Callback writer 1208 (Free.ReturnTimers writer.mem l.tid) := by
  let outer := atWriter.outer
  let inner := atWriter.inner
  have write := Fwritex.setupFrame core
  have edit : KeptBytes c.mem writer.mem _ := inner.memory ▸ outer.frame.trans write
  have middle : Window core.mem core.rsp 2144 1208 :=
    outer.sp ▸ (input.stack.of_space outer.frame.space).lower (d:=64) (by decide)
  have win : Window writer.mem writer.rsp 992 1208 :=
    inner.stack ▸ inner.memory ▸ (middle.of_space write.space).shrink (by decide) (Nat.le_refl _)
  have shift : core.rsp.toNat=c.rsp.toNat-64 := outer.sp ▸ input.stack.at_ (k:=64) (by decide)
  have coreFloor : 0x419000≤core.rsp.toNat-2144 := by rw [shift,Nat.sub_sub];exact input.floor
  have floor : 0x419000≤writer.rsp.toNat-992 := by rw [inner.stack];omega
  have coreFp := outer.file.trans fp
  have fs : word writer.args 53=0x418078 :=
    (congrArg Prod.fst inner.saved.2.2.2.2.2.2).trans ((congrArg Prod.fst outer.ctrl).trans input.tls)
  have coreSelf : memLoad core.mem 0x418078 64=0x418078 := by
    apply Eq.trans _ input.errno.2.1
    apply outer.frame.load (by decide)
    intro r hr
    apply input.stack.outApart (b:=0x418078) (len:=8) ⟨by decide,.inl (Nat.le_trans (by decide) input.floor)⟩
    rcases List.mem_append.mp hr with saved|link
    · exact slotsIn c rfl (by decide) (by decide) _ r saved
    · obtain rfl := List.mem_singleton.mp link;exact ⟨64,by decide,by exact (by decide : 8≤64+1144),rfl⟩
  have self : memLoad writer.mem 0x418078 64=0x418078 := by
    rw [inner.memory]
    apply Eq.trans _ coreSelf
    apply write.load (by decide)
    intro r hr
    rcases messageSetupLocation coreFp hr with ⟨k,bound,rfl⟩|stat
    · exact middle.outApart (x:=(core.rsp-BitVec.ofNat 64 k,8)) ⟨by decide,.inl (Nat.le_trans (by decide) coreFloor)⟩
        ⟨k,by omega,by change 8≤k+1208;omega,rfl⟩
    · exact middle.injective.apart (by decide) (Nat.le_trans stat.2 (by decide)) (.inr (Nat.le_trans stat.2 (by decide)))
  have errno : Musl.errnoSlot writer.mem (word writer.args 53)=0x4180ac := by
    rw [Musl.errnoSlot,fs,self]; decide
  have tls : Tls writer.mem (word writer.args 53) writer.rsp 992 1208 :=
    ⟨fs ▸ edit.readable input.errno.1,fs ▸ ⟨by decide,.inl (Nat.le_trans (by decide) floor)⟩,
      errno ▸ edit.writable input.errno.2.2.2,errno ▸ ⟨by decide,.inl (Nat.le_trans (by decide) floor)⟩⟩
  have timers := timersOnPath ((KernelPath.refl c.mem).stores edit) input.current input.timers
  exact ⟨win,by decide,by rw [inner.stack,shift];exact Nat.le_trans (Nat.sub_le _ _) input.top,
    floor,inner.file.trans coreFp,inner.source.trans (outer.source.trans src),
    inner.count.trans (outer.count.trans len),(ReadCheckpoint.stderrBounds atWriter.file).1,edit.readable input.literal,
    atWriter.input,tls,errno,atWriter.lowRet,input.heap.of_kept edit,timers⟩

end ProvableZdr.Llama2c.RunState.Machine
