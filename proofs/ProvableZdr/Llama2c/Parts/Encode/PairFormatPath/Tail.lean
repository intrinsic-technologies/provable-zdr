import ProvableZdr.Llama2c.Parts.Encode.PairFormatPath.Walk
import ProvableZdr.Llama2c.Musl.Fmt.Print.StringSprintf

/-! Covered paths through the vfprintf tail of the in-memory sprintf: the flush
dispatch to sn_write and the return after the final write. -/

namespace ProvableZdr.Llama2c.Parts.Encode.PairFormatPath

open LinuxUser Llama2c.ChatLoop
open Parts.Chat (ChatStack ChatFrames)
open Parts.Chat.NativeEncode
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUserProofs LinuxUserProofs.VM Img Llama2c.Main.BuildTokenizerSampler
open Musl.Fmt Musl.Fmt.Print Musl.Fmt.Scan Musl.Stdio Musl.Stdio.Formats

theorem vfprintf_mem : "vfprintf" ∈ names := by decide

/-- Block-entry path of a single vfprintf block evaluated without frames. -/
theorem vfBlock (cert : Code names) {b : Nat} {body : Placement → Body KernelData Reg.count} {v : Regs} {m : KernelData}
    {S : List (Frame KernelData)} {u : Thread KernelData} (stack : ChatStack S)
    (step : (Vfprintf.block b body v m).blockStep image = .next u)
    (hit : (Fn.vfprintf.ir place_vfprintf).blocks b = some (body place_vfprintf) := by rfl) :
    Parts.Chat.NativeEncode.Path (Vfprintf.block b body v m S) (u.withStack (u.stack ++ S)) :=
  blockPath cert vfprintf_mem Vfprintf.lookup stack (blockStep_append (t := Vfprintf.block b body v m) Vfprintf.lookup step S) hit

set_option maxHeartbeats 1600000 in
/-- The flush after the emitting core: blocks 8 and 9 test the saved buffer and
block 10 dispatches the FILE writer to sn_write. -/
theorem flushPath (cert : Code names) {c core : Call} {mid : Output}
    (child : Vfprintf.CoreChild c core (Vfprintf.stream c)) (bp : word core.args 5=0) (abi : core.Returns mid)
    (h : SnFlushEntry c mid.store) {s : List (Frame KernelData)} (stack : ChatStack s) :
    ∃ inner, Vfprintf.FlushAt c mid inner ∧ inner.args[22]=mid.values[22] ∧
      Parts.Chat.NativeEncode.Path (Vfprintf.block 8 Fn.vfprintf.b8 mid.values mid.store s)
        ((snAt 0 Fn.sn_write.b0 inner.args inner.mem).withStack (Vfprintf.writeFrames s)) := by
  have r := child.live abi
  have first : ∃ v, (Vfprintf.block 8 Fn.vfprintf.b8 mid.values mid.store s).blockStep image=
      .next (Vfprintf.block 9 Fn.vfprintf.b9 v mid.store s) ∧
      Vfprintf.Live c v ∧ word v 5=0 ∧ (word v 15).setWidth 32=(word mid.values 0).setWidth 32 ∧ v[22]=mid.values[22] := by
    rw [Thread.blockStep_enter Vfprintf.lookup,Fn.vfprintf.b8_eval]
    exact ⟨_,rfl,⟨r.sp,r.stream,r.r12,r.r13,r.r14,r.ctrl⟩,abi.2.2.2.1.trans bp,by simp [word],rfl⟩
  obtain ⟨v,start,l,b,ax,df⟩ := first
  have sp : Value.get 64 v[4]=Vfprintf.base c := l.sp
  have rd : Readable mid.store (Vfprintf.base c+24) 8 := h.old
  have ne : memLoad mid.store (Vfprintf.base c+24) 64≠0 := h.nonnull
  have step : ∃ w, (Vfprintf.block 9 Fn.vfprintf.b9 v mid.store s).blockStep image=
      .next (Vfprintf.block 10 Fn.vfprintf.b10 w mid.store s) ∧
      Vfprintf.Live c w ∧ word w 5=0 ∧ (word w 15).setWidth 32=(word mid.values 0).setWidth 32 ∧ w[22]=mid.values[22] := by
    rw [Thread.blockStep_enter Vfprintf.lookup,Fn.vfprintf.b9_eval,sp,ite_eq_left rd]
    simp only [cmpSpec_ZF,beq_iff_eq,ite_eq_right ne]
    exact ⟨_,rfl,⟨l.sp,l.stream,l.r12,l.r13,l.r14,l.ctrl⟩,b,ax,df⟩
  obtain ⟨w,next,live,lock,val,wdf⟩ := step
  obtain ⟨inner,k,call⟩ := snFlushDispatch live h.file h.target h.push s
  have keep := k.saved
  refine ⟨inner,⟨k.stack,k.file,k.source,k.count,keep.1.trans live.stream,keep.2.1.trans lock,keep.2.2.1.trans live.r12,
      keep.2.2.2.1.trans live.r13,keep.2.2.2.2.1.trans live.r14,?_,keep.2.2.2.2.2.2.trans live.ctrl,k.memory⟩,k.df.trans wdf,?_⟩
  · rw [keep.2.2.2.2.2.1]; exact val
  · have entered : Thread.enterFn image "sn_write" inner.args inner.mem (Vfprintf.writeFrames s)=
        some ((snAt 0 Fn.sn_write.b0 inner.args inner.mem).withStack (Vfprintf.writeFrames s)) := by
      rw [Thread.enterFn_of_func lookupSnWrite,Thread.enter_of_func lookupSnWrite]; rfl
    rw [entered] at call
    exact join (blockPath cert vfprintf_mem Vfprintf.lookup stack start)
      (join (blockPath cert vfprintf_mem Vfprintf.lookup stack next)
        (blockPath cert vfprintf_mem Vfprintf.lookup stack call))

theorem retOnly_b14 : retOnly (Fn.vfprintf.b14 place_vfprintf) = true := by decide +kernel

/-- vfprintf after the final write: the flush-value test, restoring the caller's
buffer, the sticky error bit and the return. -/
theorem tempReturnPath (cert : Code names) {c m v} (r : Vfprintf.Live c v) (bp : word v 5=0)
    (file : FileAccess m (Vfprintf.stream c)) (rd : Readable m (Vfprintf.oldBuffer c) 8)
    (foot : Vfprintf.OutputFooter c (Vfprintf.unbuffer c m)) :
    ∃ o, c.Returns o ∧ o.store=Vfprintf.restored c (Vfprintf.unbuffer c m) ∧
      word o.values 0=(Vfprintf.status c (Vfprintf.unbuffer c m)
        (Vfprintf.flushValue c m ((word v 15).setWidth 32))).setWidth 64 ∧
      ∀ S u, ChatStack S → Thread.ret image S o = .next u →
        Parts.Chat.NativeEncode.Path (Vfprintf.block 11 Fn.vfprintf.b11 v m S) u := by
  -- Block 11 tests the FILE position, with the failure value set in block 23.
  have first : ∃ w, (∀ S, ChatStack S → Parts.Chat.NativeEncode.Path (Vfprintf.block 11 Fn.vfprintf.b11 v m S)
        (Vfprintf.block 12 Fn.vfprintf.b12 w m S)) ∧ Vfprintf.Live c w ∧ word w 5=0 ∧
      (word w 15).setWidth 32=Vfprintf.flushValue c m ((word v 15).setWidth 32) := by
    have ptr : Value.get 64 v[3]=Vfprintf.stream c := r.stream
    have rd : Readable m (Vfprintf.stream c+40) 8 := file.readAt 40 8 (by decide) (by decide)
    have step : ∃ x, (Vfprintf.block 11 Fn.vfprintf.b11 v m).blockStep image=.next
        (if field m (Vfprintf.stream c) 40 64=0 then Vfprintf.block 23 Fn.vfprintf.b23 x m else Vfprintf.block 12 Fn.vfprintf.b12 x m) ∧
        Vfprintf.Live c x ∧ word x 5=0 ∧ word x 15=word v 15 := by
      rw [Thread.blockStep_enter Vfprintf.lookup,Fn.vfprintf.b11_eval,ptr,ite_eq_left rd]
      simp only [cmpSpec_ZF,beq_iff_eq]
      change ∃ x, Thread.transfer _ _ _ _ (if memLoad m (Vfprintf.stream c+40) 64=0 then _ else _)=
        .next (if memLoad m (Vfprintf.stream c+40) 64=0 then Vfprintf.block 23 Fn.vfprintf.b23 x m else Vfprintf.block 12 Fn.vfprintf.b12 x m) ∧ _
      by_cases z : memLoad m (Vfprintf.stream c+40) 64=0
      all_goals
        simp only [z,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func Vfprintf.lookup,Fn.vfprintf.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
        exact ⟨_,rfl,⟨r.sp,r.stream,r.r12,r.r13,r.r14,r.ctrl⟩,bp,rfl⟩
    obtain ⟨x,test,l,b,keep⟩ := step
    by_cases zero : field m (Vfprintf.stream c) 40 64=0
    · rw [ite_eq_left zero] at test
      have fail : ∃ w, (Vfprintf.block 23 Fn.vfprintf.b23 x m).blockStep image=.next (Vfprintf.block 12 Fn.vfprintf.b12 w m) ∧
          Vfprintf.Live c w ∧ word w 5=0 ∧ (word w 15).setWidth 32=0xffffffff := by
        rw [Thread.blockStep_enter Vfprintf.lookup,Fn.vfprintf.b23_eval]
        exact ⟨_,rfl,⟨l.sp,l.stream,l.r12,l.r13,l.r14,l.ctrl⟩,b,rfl⟩
      obtain ⟨w,go,live,lock,value⟩ := fail
      exact ⟨w,fun S st => join (vfBlock cert st test) (vfBlock cert st go),live,lock,
        by simpa [Vfprintf.flushValue,zero] using value⟩
    · rw [ite_eq_right zero] at test
      exact ⟨x,fun S st => vfBlock cert st test,l,b,by rw [Vfprintf.flushValue,ite_eq_right zero,keep]⟩
  obtain ⟨w,start,l,b,val⟩ := first
  obtain ⟨w2,go,live,lock,keep⟩ := Vfprintf.undoTemporary l b file rd
  obtain ⟨w3,step,live3,val3⟩ := Vfprintf.sticky live lock foot.file foot.error []
  obtain ⟨o,last,abi,ret,store⟩ := Vfprintf.finish foot.footer live3.sp live3.ctrl
  have sticky : word o.values 0=(Vfprintf.status c (Vfprintf.unbuffer c m) ((word w2 15).setWidth 32)).setWidth 64 := by
    rw [ret,val3]; simp
  refine ⟨o,abi,store,by rw [sticky,keep,val],?_⟩
  intro S u st back
  exact join (start S st) (join (vfBlock cert st go) (join (vfBlock cert st step)
    (retPath cert vfprintf_mem Vfprintf.lookup last st back (isRet := retOnly_b14))))

section
attribute [local irreducible] X86Proofs.memLoad X86Proofs.memStore

/-- `snVfReturn` with the covered path of its run. -/
theorem snVfReturnPath (cert : Code names) {c : PrintCall} {vf core : Call} {mid after_ : Output}
    (h : SprintfEntry c) (a : SnCore c core) (links : SnReturnFrame c vf core)
    (sp : vf.rsp=stringBase c+808#64) (stream : Vfprintf.stream vf=stringFile (stringBase c))
    (fin : SnFinal (stringBase c) (output c).1 (payload c).length core mid.store)
    (flushed : SnFlushed (stringBase c) (output c).1 (payload c) mid.store after_.store)
    (live : Vfprintf.Live vf after_.values) (lock : word after_.values 5=0)
    (val : (word after_.values 15).setWidth 32=(word mid.values 0).setWidth 32)
    (count : word mid.values 0=u64 (payload c).length) :
    ∃ o, vf.Returns o ∧ ProvableZdr.Llama2c.CString o.store (output c).1 (payload c) ∧
      word o.values 0=u64 (payload c).length ∧ KeptBytes core.mem o.store (stringChildWrites c) ∧
      ∀ S u, ChatStack S → Thread.ret image S o = .next u →
        Parts.Chat.NativeEncode.Path (Vfprintf.block 11 Fn.vfprintf.b11 after_.values after_.store S) u := by
  let B := stringBase c
  let D := (output c).1
  let L := (payload c).length
  have fr : Region core.mem B 1328 := a.file.frame
  have low := fr.low
  have before := fin.kept.trans flushed.kept
  have rf := fr.ofSpace before.space
  have stack : Vfprintf.base vf=B+400#64 := by unfold Vfprintf.base; rw [sp]; change _=stringBase c+400#64; bv_omega
  have old : Vfprintf.oldBuffer vf=B+424#64 := by unfold Vfprintf.oldBuffer; rw [stack]; bv_omega
  have err : Vfprintf.errSlot vf=B+412#64 := by unfold Vfprintf.errSlot; rw [stack]; bv_omega
  have file : FileAccess after_.store (Vfprintf.stream vf) := by
    rw [stream]; have sub := rf.sub 848 232 (by decide) (by decide); exact ⟨sub.read,sub.write,sub.injective⟩
  have undo := Vfprintf.undoFrame vf file
  have last := KeptBytes.store (Vfprintf.unbuffer vf after_.store) (Vfprintf.stream vf)
    (memLoad (Vfprintf.unbuffer vf after_.store) (Vfprintf.stream vf) 32 ||| memLoad (Vfprintf.unbuffer vf after_.store) (Vfprintf.errSlot vf) 32)
  have ext := undo.extend last (a:=Vfprintf.stream vf) (n:=fileBytes) (by simp)
    (Nat.le_refl _) (by change _+4≤_+232; omega) file.read.1
  have eff := (bodyEffects (D:=D) (L:=L) low).append (flushEffects low)
  have ex : SnEffects B D L [(Vfprintf.stream vf,fileBytes)] := by
    intro w hw; obtain rfl := List.mem_singleton.mp hw; rw [stream]
    change _ ∨ _ ∨ (B.toNat+832≤(stringFile B).toNat ∧ (stringFile B).toNat+232≤B.toNat+1080) ∨ _
    exact .inr (.inr (.inl ⟨by sn_arith low,by sn_arith low⟩))
  have kept := before.trans ext
  have total := eff.append ex
  have foot : Vfprintf.OutputFooter vf (Vfprintf.unbuffer vf after_.store) :=
    ⟨WriteRequest.fileAccessOfSpace file undo.space,undo.readable (err ▸ rf.readAt 412 4 (by decide) (by decide)),
     total.footer fr a.file.out a.file.apart sp links.footer kept⟩
  obtain ⟨o,abi,mem,ax,path⟩ := tempReturnPath cert live lock file (old ▸ rf.readAt 424 8 (by decide) (by decide)) foot
  have nz : field after_.store (Vfprintf.stream vf) 40 64≠0 := by
    rw [stream,flushed.pos]; intro z
    have eq := congrArg BitVec.toNat z
    change (snBuffer B).toNat=0 at eq; revert eq; sn_arith low
  have flags := flushed.flags.trans fin.flags
  change memLoad after_.store (B+848#64) 32=0 at flags
  have streamB : Vfprintf.stream vf=stringFile B := stream
  have quiet : memLoad (Vfprintf.unbuffer vf after_.store) (Vfprintf.stream vf) 32=0 := by
    unfold Vfprintf.unbuffer
    scan_simp [streamB,stringFile,rf.skipL,flags]
  have result : word o.values 0=u64 L := by
    rw [ax,Vfprintf.status,quiet,Vfprintf.flushValue,ite_eq_right nz,val,count,narrowCount]
    exact widenCount (by have bound := a.file.bound; unfold intMax; omega)
  have data := flushedString (before.readable a.file.out.read) (payloadNonzero h) flushed.data flushed.nul
  refine ⟨o,abi,?_,result,mem ▸ total.childWrites low a.file.out.low kept,path⟩
  rw [mem]; apply stringAfterWrites data ext
  intro w hw; obtain rfl := List.mem_singleton.mp hw
  rw [stream]; exact (rf.apartOut (Apart.of_space' before.space a.file.apart) 848 232 (by decide) (by decide))

end

end ProvableZdr.Llama2c.Parts.Encode.PairFormatPath
