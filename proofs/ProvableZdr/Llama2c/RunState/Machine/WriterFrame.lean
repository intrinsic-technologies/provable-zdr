import ProvableZdr.Llama2c.RunState.Machine.WriterAdmission
import ProvableZdr.Llama2c.RunState.Machine.MessageReturn
import ProvableZdr.Llama2c.Musl.Stdio.PipeWrite.Stream

namespace ProvableZdr.Llama2c.RunState.Machine
open X86 X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Spec Composition Composition.Concrete Musl.Stdio Llama2c.Calls Mallocng Llama2c.Main WriteRequest
open Llama2c.ReadCheckpoint.StateConstructor (Callback errnoRange)
set_option maxRecDepth 16000

private theorem errnoAtRequest {c above timers} (h : Callback c above timers) :
    Musl.errnoSlot (prepared c) (word c.args 53)=0x4180ac := by
  unfold Musl.errnoSlot
  rw [h.stack.loadOut (frame c) (slotsIn c rfl (by decide) h.top _) h.tls.fsOut]
  exact h.errno

private theorem errnoApart {c above timers} (h : Callback c above timers) {a : Ptr} {n : Nat}
    (low : a.toNat+n≤0x419000) (away : NumDisjoint (a,n) (0x4180ac,4)) :
    ∀ r∈errnoRanges c, Apart c.mem a n r.1 r.2 := by
  intro r hr
  rcases errnoRange hr with ⟨k,member,rfl⟩|rfl
  · have bound : k≤144 := by simp only [List.mem_cons,List.not_mem_nil,or_false] at member;omega
    have top := h.top
    exact h.stack.outApart ⟨Nat.le_trans low (by decide),.inl (Nat.le_trans low h.floor)⟩
      ⟨k,by omega,by change 8≤k+above;omega,rfl⟩
  · change Apart _ a n (Musl.errnoSlot (prepared c) (word c.args 53)) 4
    rw [errnoAtRequest h]
    exact h.stack.injective.apart (Nat.le_trans low (by decide)) (by decide) away

/-- The caller can read every static word outside the stderr FILE and errno
    after either writev reply, including any expiries before fwrite returns. -/
structure MessageStore (c : Call) (m : KernelData) : Prop where
  space : Memory.space m=Memory.space c.mem
  load : ∀ (a : Ptr) (bits : Nat), a.toNat+bits/8≤0x419000 →
    NumDisjoint (a,bits/8) (stderr,Musl.Stdio.fileBytes) → NumDisjoint (a,bits/8) (0x4180ac,4) →
    memLoad m a bits=memLoad c.mem a bits
  file : FileRep m stderr .stderr
  drained : pending m stderr=0

/-- Fwrite's two entry frames preserve static words outside stderr. -/
theorem MessageWriterAt.staticLoad {l s J c core writer} (reached : MessageWriterAt c core writer)
    (input : MessageInput l s J c) (fp : Fwrite.fp c=stderr)
    (a : Ptr) (bits : Nat) (small : a.toNat+bits/8≤0x419000) (fileOff : NumDisjoint (a,bits/8) (stderr,Musl.Stdio.fileBytes)) :
    memLoad writer.mem a bits=memLoad c.mem a bits := by
  have setup := Fwritex.setupFrame core
  have mid := input.stack.of_space reached.outer.frame.space
  have win : Window core.mem core.rsp 2144 1208 := reached.outer.sp ▸ mid.lower (d:=64) (by decide)
  have shift : core.rsp.toNat=c.rsp.toNat-64 := reached.outer.sp ▸ input.stack.at_ (by decide : 64≤2208)
  have lowCore : 0x419000≤core.rsp.toNat-2144 := by rw [shift,Nat.sub_sub];exact input.floor
  have coreFp := reached.outer.file.trans fp
  have bound := Nat.le_trans small (by decide : 0x419000≤Memory.userLimit)
  have outer : memLoad core.mem a bits=memLoad c.mem a bits := by
    apply reached.outer.frame.load bound
    intro r hr
    apply input.stack.outApart ⟨bound,.inl (Nat.le_trans small input.floor)⟩
    rcases List.mem_append.mp hr with spills|link
    · exact slotsIn c rfl (by decide) (by decide) _ r spills
    · obtain rfl := List.mem_singleton.mp link
      exact ⟨64,by decide,by exact (by decide : 8≤64+1144),rfl⟩
  have inner : memLoad writer.mem a bits=memLoad core.mem a bits := by
    rw [reached.inner.memory]
    apply setup.load bound
    intro r hr
    rcases messageSetupLocation coreFp hr with ⟨k,hk,rfl⟩|sub
    · exact win.outApart ⟨bound,.inl (Nat.le_trans small lowCore)⟩
        ⟨k,by omega,by change 8≤k+1208;omega,rfl⟩
    · exact win.injective.apart bound (Nat.le_trans sub.2 (by decide))
        (Mallocng.NumDisjoint.within (x:=(a,bits/8)) ⟨Nat.le_refl _,Nat.le_refl _⟩ sub fileOff)
  exact inner.trans outer

theorem messageReturnMemory {K : Knows} {L : Lifting image K} {l s J c core writer stack before answers o}
    (input : MessageInput l s J c) (reached : MessageWriterAt c core writer)
    (fp : Fwrite.fp c=stderr) (src : Fwrite.src c=0x413000) (len : Fwrite.total c=15)
    (observed : MessageReturned L c writer l.tid l.ports.sink stack before answers o) :
    MessageStore c o.store := by
  have room := messageCallback input reached fp src len
  have setup := Fwritex.setupFrame core
  obtain ⟨_,_,_,_,_,after,_,_,post,_,elapsed⟩ := observed.reply
  have kept := post.keeps room.scratch
  have afterSpace : Memory.space o.store=Memory.space after.store := congrArg (·.getD {}) elapsed.memory.1
  have writeSpace : Memory.space writer.mem=Memory.space c.mem :=
    reached.inner.memory ▸ setup.space.trans reached.outer.frame.space
  have static (a : Ptr) (bits : Nat) (small : a.toNat+bits/8≤0x419000)
      (fileOff : NumDisjoint (a,bits/8) (stderr,Musl.Stdio.fileBytes))
      (errnoOff : NumDisjoint (a,bits/8) (0x4180ac,4)) :
      memLoad o.store a bits=memLoad c.mem a bits := by
    have bound := Nat.le_trans small (by decide : 0x419000≤Memory.userLimit)
    apply (Musl.memLoad_of_memory elapsed.memory.1 elapsed.memory.2.1 a bits).trans
    apply Eq.trans _ (reached.staticLoad input fp a bits small fileOff)
    apply kept.2 _ _ bound
    intro r member
    rcases List.mem_append.mp member with saved|f
    · rcases List.mem_append.mp saved with spills|errno
      · exact room.stack.outApart ⟨bound,.inl (Nat.le_trans small room.floor)⟩
          (slotsIn writer rfl (by decide) room.top _ r spills)
      · exact errnoApart room small errnoOff r errno
    · obtain rfl := List.mem_singleton.mp f
      change Apart _ a (bits/8) (file writer) 232
      rw [room.file];exact room.stack.injective.apart bound (by decide) fileOff
  have stream := post.stream reached.input room.scratch reached.file (.inr rfl) (by
    rw [room.file]
    apply errnoApart room (by decide) (.inl (by decide)))
  rw [room.file] at stream
  have eqField (off bits : Nat) : field o.store stderr off bits=field after.store stderr off bits :=
    Musl.memLoad_of_memory elapsed.memory.1 elapsed.memory.2.1 _ _
  have final_ := stream.1.ofFieldsWithFlags afterSpace
    ((congrArg (fun b : BitVec 32 => b &&& ~~~48) (eqField 0 32)).trans stream.1.flags)
    (fun off bits _ => eqField off bits)
  exact ⟨afterSpace.trans (kept.1.trans writeSpace),static,final_,
    by simpa only [pending,eqField] using stream.2⟩

end ProvableZdr.Llama2c.RunState.Machine
