import ProvableZdr.Llama2c.BuildTokenizer.Machine.DiagnosticWriterFrame
import ProvableZdr.Llama2c.BuildTokenizer.Machine.DiagnosticReplyKernel
import ProvableZdr.Llama2c.BuildTokenizer.Machine.ShortRoom

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Musl.Stdio PipeWrite WriteRequest Llama2c.Calls Composition

/-- From the real fwrite entry and its accepted reply, recover the builder's
RSP, FS, stderr FILE and all user words outside the diagnostic stores. -/
theorem shortReplyMemory {l : Launch} {s : KernelState} {K : Knows} {L : Lifting image K}
    {v : Regs} {c core writer : Call} {outer before answers out above}
    (win : Window s.external (word v 4) 2216 above) (floor : 0x419000≤(word v 4).toNat-2216)
    (fs : word v 53=0x418078) (self : memLoad s.external 0x418078 64=0x418078)
    (mem : c.mem=Build.pushed v s.external 0x404505) (rsp : c.rsp=Build.slot v)
    (fp : Fwrite.fp c=stderr) (kept : RegistersKeptBut [1,2,4,6,7] v c.args)
    (site : DirectWriterAt 0x41306a 12 c core writer) (scratch : Scratch writer)
    (reply : DirectReturned L 0x41306a 12 c writer l.tid l.ports.sink (Build.frames 23 0x404505 outer) before answers out) :
    word out.values 4=word v 4 ∧ word out.values 53=word v 53 ∧
    Memory.space out.store=Memory.space s.external ∧ FileRep out.store stderr .stderr ∧
    ∀ a bits, a.toNat+bits/8≤Memory.userLimit → (∀ r∈diagnosticWrites (word v 4), NumDisjoint (a,bits/8) r) →
      memLoad out.store a bits=memLoad s.external a bits := by
  have push : KeptBytes s.external c.mem [(Build.slot v,8)] := mem ▸ KeptBytes.store ..
  have orig : (Build.slot v).toNat=(word v 4).toNat-8 := win.at_ (by decide : 8≤2216)
  have caller : Window c.mem c.rsp 2208 8 := rsp ▸
    ((win.lower (d:=8) (by decide)).shrink (Nat.le_refl _) (by omega)).of_space push.space
  have cs := (congrArg BitVec.toNat rsp).trans orig
  have ws : writer.rsp=c.rsp-64 := site.inner.stack.trans site.outer.sp
  have loc : writer.rsp.toNat=c.rsp.toNat-64 := ws ▸ caller.at_ (by decide : 64≤2208)
  have window : Window writer.mem writer.rsp 992 8 := ws ▸
    ((caller.lower (d:=64) (by decide)).shrink (by decide) (by decide)).of_space site.kept.space
  have wfile : WriteRequest.file writer=stderr := site.inner.file.trans (site.outer.file.trans fp)
  have fsv : word c.args 53=word v 53 := congrArg (Value.get 64) (kept.get 53 (by decide) (by decide))
  have wfs : word writer.args 53=0x418078 := (congrArg Prod.fst site.inner.saved.2.2.2.2.2.2).trans
    ((congrArg Prod.fst site.outer.ctrl).trans (fsv.trans fs))
  have limit := win.high
  have base : (word v 4-2216).toNat=(word v 4).toNat-2216 := win.base
  have low := win.low
  have first {a : Ptr} {bits : Nat} (bound : a.toNat+bits/8≤Memory.userLimit)
      (off : ∀ r∈diagnosticWrites (word v 4), NumDisjoint (a,bits/8) r) : memLoad writer.mem a bits=memLoad s.external a bits := by
    have stack := off (word v 4-2216,2216) (by simp [diagnosticWrites])
    change a.toNat+bits/8≤(word v 4-2216).toNat ∨ (word v 4-2216).toNat+2216≤a.toNat at stack
    have out_ : Outside c.rsp 2208 8 a (bits/8) := ⟨bound,by omega⟩
    have origOutside : Outside (word v 4) 2216 0 a (bits/8) := ⟨bound,by omega⟩
    have original : memLoad c.mem a bits=memLoad s.external a bits := by
      apply (win.shrink (Nat.le_refl _) (Nat.zero_le _)).loadOut push _ origOutside
      intro r hr; obtain rfl := List.mem_singleton.mp hr; exact ⟨8,by decide,by change 8≤8+0; decide,rfl⟩
    apply Eq.trans (site.kept.load bound ?_) original
    · intro r hr
      rcases List.mem_append.mp hr with outer|inner
      · apply caller.outApart out_
        rcases List.mem_append.mp outer with slots|link
        · exact slotsIn c rfl (by decide) (by decide) _ r slots
        · obtain rfl := List.mem_singleton.mp link; exact ⟨64,by decide,by change 8≤64+8; decide,rfl⟩
      · rcases Llama2c.ReadCheckpoint.StateConstructor.setupRange (site.outer.file.trans fp) inner with ⟨j,jb,rfl⟩|part
        · have addr : core.rsp-BitVec.ofNat 64 j=c.rsp-BitVec.ofNat 64 (64+j) := by
            have sp : core.rsp=c.rsp-64 := site.outer.sp
            rw [sp,BitVec.sub_sub,BitVec.ofNat_add]; rfl
          exact caller.outApart out_ ⟨64+j,by omega,by change 8≤64+j+8; omega,addr⟩
        · have h := off (stderr,Musl.Stdio.fileBytes) (by simp [diagnosticWrites])
          exact caller.injective.apart bound (Nat.le_trans part.2 (by decide))
            (Mallocng.NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ part h)
  have tlsWord : memLoad writer.mem 0x418078 64=0x418078 := by
    refine (first (by decide) ?_).trans self
    intro r hr; simp only [diagnosticWrites,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl
    · exact Or.inl (show 0x418078+8≤(word v 4-2216).toNat by omega)
    · exact .inr (by decide)
    · exact .inl (by decide)
  have err : Musl.errnoSlot (prepared writer) (word writer.args 53)=0x4180ac := by
    unfold Musl.errnoSlot
    rw [wfs,window.loadOut (frame writer) (slotsIn writer rfl (by decide) (by decide) _)
      (show Outside writer.rsp 992 8 0x418078 (64/8) from ⟨by decide,.inl (by change 0x418078+8≤_; omega)⟩),tlsWord]
    decide
  obtain ⟨_,_,_,_,_,mid,_,_,post,_,elapsed⟩ := reply.reply
  have timeSpace := congrArg (·.getD {}) elapsed.memory.1
  have rep := (post.stream site.input scratch site.file (.inr rfl)
    (writerErrnoAway window.injective (by omega) (by omega) wfile err)).1
  rw [wfile] at rep
  refine ⟨?_,(congrArg Prod.fst reply.abi.2.2.2.2.2.2.2.2).trans fsv,
    timeSpace.trans ((post.keeps scratch).1.trans (site.kept.space.trans push.space)),?_,?_⟩
  · rw [reply.abi.2.1,rsp]; unfold Build.slot; bv_omega
  · exact rep.ofFields timeSpace (fun _ _ _ => Musl.memLoad_of_memory elapsed.memory.1 elapsed.memory.2.1 _ _)
  · intro a bits bound off
    exact (Musl.memLoad_of_memory elapsed.memory.1 elapsed.memory.2.1 a bits).trans
      ((writerLoadsOutside post scratch window.injective low (by omega) (by omega) (by omega) wfile err a bits bound off).trans
        (first bound off))

end ProvableZdr.Llama2c.BuildTokenizer.Machine
