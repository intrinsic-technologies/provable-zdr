import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Expiry
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.HeapWrites
import ProvableZdr.Llama2c.Game.Carry
import ProvableZdr.Llama2c.Musl.Stdio.InvMemory

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler
open X86Proofs LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.VM Spec Composition Concrete Mallocng Musl.Stdio

structure Expiration where
  file : OpenFileId
  state : Timerfd.State
  deadline : Deadline
  time : TimeState

namespace Expiration
def apply (e : Expiration) (k : KernelData) : KernelData := expiredKernel k e.file e.state e.deadline e.time
def atState (e : Expiration) (s : KernelState) : KernelState := {s with external := e.apply s.external}
def armed (e : Expiration) (k : KernelData) : Prop :=
  ∃ f, k.openFiles.openFiles.get? e.file=some f ∧ f.target=.timerfd e.state ∧ e.state.timer=.armed e.deadline

theorem safe (e : Expiration) {l : Launch} {s} (ok : Spec.Llama2c.Safe l.initial s l.tid l.ports) (h : e.armed s.external) :
    Spec.Llama2c.Safe l.initial (e.atState s) l.tid l.ports := by
  obtain ⟨_,found,target,_⟩ := h
  exact safeAfterExpiry _ _ ok found target

theorem kernel (e : Expiration) {l s} (old : KernelFacts l s) (ok : Spec.Llama2c.Safe l.initial s l.tid l.ports)
    (h : e.armed s.external) : KernelFacts l (e.atState s) := by
  obtain ⟨f,found,target,armed⟩ := h
  obtain ⟨task,proc,one,exit,signal⟩ := old.staged
  refine {
    toKernelStore := ⟨noKvm_expiredKernel old.noKvm _ _ _ _,old.noHandler,old.space,old.process,
      old.allocatedFiles,old.allocatedMappings,old.filesApart⟩
    armedBound := ?_
    timers := ?_
    taskProcess := old.taskProcess
    dataLimit := old.dataLimit.of_currentProcess rfl
    nofileLimit := old.nofileLimit
    fsContext := old.fsContext
    fileSystem := old.fileSystem
    idsMapped := old.idsMapped
    socketAbsent := old.socketAbsent
    staged := ⟨task,proc,⟨one.found,one.group,one.alone,one.robust,one.outsideInit,one.children,one.modeled,
      one.external,one.notifying,one.zombies.of_processes rfl⟩,exit,signal⟩
    low := old.low
    quiet := old.quiet }
  · have count := armedCount_expired _ _ _ _ _ e.time found target armed
    have initial := old.armedBound
    change armedCount (expiredKernel s.external e.file e.state e.deadline e.time) ≤ _
    omega
  · intro fd opened state deadline seen kind
    have safe' := e.safe ok ⟨_,found,target,armed⟩
    rcases safe'.opened fd opened seen with ⟨_,hp⟩|⟨_,hp⟩|⟨hp,_⟩
    all_goals first | rw [hp] at kind; contradiction | rcases hp with hp|hp <;> rw [hp] at kind <;> contradiction

theorem descriptor (e : Expiration) {k fd inode} (h : e.armed k) (desc : DescriptorIs k fd (.file inode)) :
    DescriptorIs (e.apply k) fd (.file inode) := by
  obtain ⟨timer,found,target,arm⟩ := h
  obtain ⟨table,ent,d,sel,atFd,atId,kind⟩ := desc
  have expired : TimersExpired k (e.apply k) := .expire _ found target arm (.refl _)
  exact ⟨table,ent,d,sel,atFd,timers_static_lookup expired atId (.inl ⟨_,kind⟩),kind⟩

theorem streams (e : Expiration) {l s H} (old : Concrete.StdioInv l s H) (h : e.armed s.external)
    (closed : memLoad s.external 0x4177c0 64=0) : Concrete.StdioInv l (e.atState s) H := by
  obtain ⟨f,found,target,_⟩ := h
  refine ⟨old.staticIn.ofFields rfl (fun _ _ _ => rfl),old.staticOut.ofFields rfl (fun _ _ _ => rfl),
    old.staticErr.ofFields rfl (fun _ _ _ => rfl),old.references,old.threads,old.locks,old.listLock,old.listHead,
    ?_,old.input,old.eof,pipeFrameAfterExpiry _ _ old.endpoints found target,old.budget,old.noFiles,
    ⟨old.rodata.access,old.rodata.byte,old.rodata.inj⟩,old.gotFdopen⟩
  exact ⟨[],closed,by simp⟩

theorem locals (e : Expiration) {l H s base} (old : MainLocalsMem l H s base) (h : e.armed s.external) :
    MainLocalsMem l H (e.atState s) base := by
  obtain ⟨f,found,target,arm⟩ := h
  have frame := old.heap
  have md := old.mode
  refine ⟨⟨md.injective,md.low,md.stack,md.retRead,md.retWrite,md.pointer,md.argument,md.literal,md.argApart,md.litApart⟩,old.argvHigh,old.user,old.system,old.fs,old.df,old.abi,old.top,?_,old.layout,old.noFiles,
    old.sentinels,⟨old.beforeChat.empty,old.beforeChat.lineBuffer⟩,
    ⟨old.pristine.source,old.pristine.empty,old.pristine.output⟩⟩
  exact ⟨frame.window.of_space rfl,frame.inv.expired,frame.sys.expiredKernel _ found target arm,frame.errno.expired,
    frame.tpOut,frame.stackOff,frame.tpOff,frame.errnoOff,frame.auxv,frame.keepOff,frame.keepMapped⟩

theorem tokenized (e : Expiration) {l H s base} (old : Tokenized l H s base) (h : e.armed s.external) :
    Tokenized l H (e.atState s) base := by
  have common : MainLocals l H (e.atState s) base :=
    ⟨e.locals old.toMainLocalsMem h,old.steps,old.seed,old.options,old.transformer⟩
  have t := old.built
  obtain ⟨tables,obj,words⟩ := old.words
  have c := old.compute
  exact ⟨common,old.tokenizer,⟨t.object,t.owns,t.distinct,t.classifier,t.fd,e.descriptor h t.descriptor,
      t.length,t.mapping⟩,⟨tables,⟨obj.object,obj.vocab,obj.scores,obj.index,obj.count,
      ⟨obj.records.bound,obj.records.vocab,obj.records.scores,fun i hi =>
        ⟨(obj.records.entries i hi).owned,(obj.records.entries i hi).string,(obj.records.entries i hi).score⟩,
        obj.records.distinct⟩,obj.indexOwned,obj.separate⟩,
      ⟨words.read,words.vocab,words.maximum,words.pair,words.table,words.owned,words.string⟩⟩,
    old.zero,old.control,c.of_space_backing rfl rfl⟩

end Expiration
end ProvableZdr.Llama2c.Main.BuildTokenizerSampler
