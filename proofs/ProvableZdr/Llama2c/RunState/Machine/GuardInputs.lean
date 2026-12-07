import ProvableZdr.Llama2c.RunState.Machine.MessageStack
import ProvableZdr.Llama2c.RunState.Machine.ReturnStdio
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Pipes
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.HeapTimers

namespace ProvableZdr.Llama2c.RunState.Machine
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Spec Composition Composition.Concrete Composition.CallLegs Mallocng Musl.Stdio Constructor Llama2c.Calls Llama2c.Main

set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

private theorem pipesOnPath {l a b} {s : KernelState} (path : KernelPath a b)
    (current : a.current=some l.tid) (before : PipeFrame l {s with external:=a}) :
    PipeFrame l {s with external:=b} := by
  induction path with
  | refl => exact before
  | stores _ edit ih =>
    apply BuildTokenizerSampler.pipeFrameBacking ih
    obtain ⟨_,rfl⟩ := edit.eq
    rfl
  | returned path_ post ih =>
    exact BuildTokenizerSampler.heapPipeAtPhase ((currentOnPath path_).trans current) ih post.frame.kernel

private theorem messageFs {u v w args : Regs} {m : KernelData}
    (fs : word u 53=0x418078) (fromEntry : savedControls v=savedControls u)
    (fromGuard : savedControls w=savedControls v) (msg : Diagnostic.Message w m args) :
    word args 53=0x418078 :=
  (congrArg (Value.get 64) (msg.kept.get 53 (by decide) (by decide))).trans
    ((congrArg Prod.fst (fromGuard.trans fromEntry)).trans fs)

/-- Physical state for the public fwrite, before the first musl instruction. -/
structure MessageInput (l : Launch) (s : KernelState) (J : HeapState) (c : Call) : Prop where
  stack : Window c.mem c.rsp 2208 1144
  floor : 0x419000 ≤ c.rsp.toNat-2208
  top : c.rsp.toNat≤AddressSpace.userAddressLimit
  files : Concrete.StdioInv l {s with external:=c.mem} J
  pristine : BuildTokenizerSampler.Pristine l {s with external:=c.mem}
  heap : HeapSys c.mem
  tls : word c.args 53=0x418078
  errno : ErrnoOk (heapEnv l) c.mem 0x418078
  reads : ExitReads c.mem
  tid : memLoad c.mem 0x4180a8 32=BitVec.ofNat 32 l.tid.val
  ret : c.ret=0x4017af
  direction : c.args[22].get 1=0
  literal : Readable c.mem 0x413000 15
  timers : Free.ReturnTimers c.mem l.tid
  current : c.mem.current=some l.tid

theorem messageInput {l row H session v m J g w args} (cut : CutState l .state row H)
    (entry : Entry (callerAt l (atPrefix l row) H session))
    (site : Constructor.At (callerAt l (atPrefix l row) H session) 17 v m J g)
    (seen : Reached (callerAt l (atPrefix l row) H session) 17 v m J g)
    (stack : word w 4=word v 4) (df : w[22]=v[22]) (controls : savedControls w=savedControls v)
    (msg : Diagnostic.Message w (Guard.finalStore v m) args) :
    MessageInput l (atPrefix l row) J ⟨args,Diagnostic.pushed w (Guard.finalStore v m) 0x4017af⟩ := by
  let s := atPrefix l row
  let p := callerAt l s H session
  let base := reg s .rsp+8
  let last := Guard.finalStore v m
  let c : Call := ⟨args,Diagnostic.pushed w last 0x4017af⟩
  let dst := {s with external:=c.mem}
  have slot : StateSlot l row H s := cut.extra
  have mem := site.finalMemory entry
  have full := returnWindow cut mem (fieldBytes entry mem)
  have link := (messageAccess cut entry site stack).2.2
  let push := KeptBytes.store last (word w 4-8) (0x4017af : BitVec 64)
  obtain ⟨win,floor,top,pos⟩ := messageStack cut entry site stack msg
  have static := staticAtReturn cut entry site seen (.refl last)
  have before := (KernelPath.stores (.refl p.call.mem) (StackWords.save_kept p.call (savedWords p.call) p.call.mem))
  have path : KernelPath s.external last := appendKernelPath before mem.kernel
  have toCall : KernelPath s.external c.mem := path.stores push
  have cur : s.external.current=some l.tid := entry.task
  have pipes : PipeFrame l dst := pipesOnPath (s:=s) toCall cur cut.files.endpoints
  have same (ranges : List Range) (small : ∀ r∈ranges,r.1.toNat+r.2≤0x419000) : BytesKept last c.mem ranges := by
    apply ByteFrame.keptApart push full.window.injective
    · intro r h; exact Nat.le_trans (small r h) (by decide)
    · intro r h; obtain rfl := List.mem_singleton.mp h;exact link.1
    · intro r h q hq; obtain rfl := List.mem_singleton.mp hq;exact .inl (Nat.le_trans (small r h) pos)
  have bytes := ByteFrame.keptTrans static.bytes (same FileHeap.staticRanges (by decide +kernel))
  have image := (static.image cut.files).trans ⟨same Cleanup.releaseImageRanges (by decide +kernel),
    full.window.injective.of_space push.space⟩
  have equalPipes (id) : Llama2c.pipeBytes dst id=Llama2c.pipeBytes s id := by
    unfold Llama2c.pipeBytes KernelData.pipe?
    change ((c.mem.pipes.get? id).map _).getD []=_
    rw [fieldPipes toCall]
  have files : Concrete.StdioInv l dst J := Cleanup.stdioAfterRelease cut.files
    (static.perms.trans (MapWeights.Permissions.kept push)) bytes image pipes (fun id _ => equalPipes id)
  have fields (f n) (member : (f,Musl.Stdio.fileBytes)∈FileHeap.staticRanges) (bound : n+8≤Musl.Stdio.fileBytes) :
      field c.mem f n 64=field s.external f n 64 := FileHeap.fieldKept bytes member bound
  have clean : BuildTokenizerSampler.Pristine l dst := by
    apply slot.pristine.ofFields (equalPipes _) (equalPipes _)
    · exact (fields stdin 8 (by decide) (by decide)).trans
        (slot.pristine.empty.trans (fields stdin 16 (by decide) (by decide)).symm)
    · intro f hf off ho
      apply fields
      · rcases List.mem_cons.mp hf with rfl|tail
        · decide
        · obtain rfl := List.mem_singleton.mp tail;decide
      · rcases List.mem_cons.mp ho with rfl|tail
        · decide
        · obtain rfl := List.mem_singleton.mp tail;decide
  have load (a : BitVec 64) (n : Nat) (low : a.toNat+n/8≤0x419000) :
      memLoad c.mem a n=memLoad last a n := by
    apply push.load_disj full.window.injective (Nat.le_trans low (by decide))
    intro r h
    obtain rfl := List.mem_singleton.mp h
    exact ⟨link.1,.inl (Nat.le_trans low pos)⟩
  obtain ⟨reads,tid⟩ := globalsAtField cut entry mem
  have e : ErrnoOk (heapEnv l) last 0x418078 := full.errno
  have ret : c.ret=0x4017af := by
    change memLoad (memStore last _ (0x4017af : BitVec 64)) (word args 4) 64=_
    rw [msg.sp]
    exact memLoad_memStore_kernel Img.code _ _ (by decide) (by decide) _ link
  have fs : word args 53=0x418078 :=
    messageFs (u:=p.call.args) (v:=v) (w:=w) (args:=args) (m:=last)
      entry.fs site.controls controls msg
  have task : (saved p.call).current=some l.tid :=
    (currentOnPath (a:=p.call.mem) (b:=saved p.call) before).trans cur
  change MessageInput l s J c
  refine ⟨win,floor,top,files,clean,mem.here.sys.of_kept push,fs,?_,?_,?_,ret,?_,?_,?_,?_⟩
  · refine ⟨push.readable e.1,?_,push.readable e.2.2.1,push.writable e.2.2.2⟩
    exact (load 0x418078 64 (by decide)).trans e.2.1
  · exact ⟨⟨push.readable reads.fini.1,(load 0x416fa8 64 (by decide)).trans reads.fini.2⟩,
      ⟨push.readable reads.weak.1,(load 0x416fe0 64 (by decide)).trans reads.weak.2⟩,
      ⟨push.readable reads.lock.1,(load 0x417328 32 (by decide)).trans reads.lock.2⟩,
      push.readable reads.tid,push.readable reads.flag⟩
  · exact (load 0x4180a8 32 (by decide)).trans tid
  · exact (congrArg (Value.get 1) ((msg.kept.get 22 (by decide) (by decide)).trans df)).trans site.df
  · exact files.rodata.access 0x413000 15 (by decide) (by decide)
  · exact timersOnPath (mem.kernel.stores push) task entry.quiet
  · exact (currentOnPath toCall).trans cur

end ProvableZdr.Llama2c.RunState.Machine
