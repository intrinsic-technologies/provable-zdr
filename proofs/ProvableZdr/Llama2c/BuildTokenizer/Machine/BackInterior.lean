import ProvableZdr.Llama2c.Main.Cleanup.TransformerPermissions
import ProvableZdr.Llama2c.Musl.Stdio.FcloseDescriptor
import ProvableZdr.Llama2c.Musl.Stdio.FopenTrace
import ProvableZdr.Llama2c.BuildTokenizer.Machine.GenericScope
import ProvableZdr.Llama2c.BuildTokenizer.Machine.FcloseSteps
import ProvableZdr.Llama2c.BuildTokenizer.Machine.TableScope
import ProvableZdr.Llama2c.BuildTokenizer.Machine.TableExpiry
import ProvableZdr.Llama2c.BuildTokenizer.Machine.BackClose
import ProvableZdr.Llama2c.BuildTokenizer.RecordApart
import ProvableZdr.Llama2c.BuildTokenizer.BuildReadReplies
import ProvableZdr.Llama2c.Calls.HeapApart
import ProvableZdr.Llama2c.Musl.Stdio.FopenFcloseHandoff
import ProvableZdr.Llama2c.Musl.Stdio.ClosePacket
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.FreeWrites
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Account
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.HeapWrites
import ProvableZdr.Llama2c.Main.Cleanup.CloseKernel
import ProvableZdr.Llama2c.Main.Cleanup.CloseSafety
import ProvableZdr.Llama2c.Main.Cleanup.ClosePhysical
import ProvableZdr.Llama2c.Main.Cleanup.TransformerClose
import ProvableZdr.Llama2c.Main.Cleanup.HeapKernel
import ProvableZdr.Llama2c.Main.Cleanup.FreePhysics
import ProvableZdr.Llama2c.Calls.AllocatorReplies.Interior
import ProvableZdr.Llama2c.Calls.AllocatorReplies.Instruction
import ProvableZdr.Llama2c.BuildTokenizer.Machine.BackFileSpec
import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.Free
import ProvableZdr.Mallocng.ScratchDepth.Interior.FreeInteriorPC
import ProvableZdr.Mallocng.ScratchDepth.Interior.FreeWrapperIdentity

/-! Complete, unconditional 6-stage `fclose` interior runner (`tokFcloseCallToCutOfBudget`)
    plus re-exports of `FopenFcloseHandoff` scoped `fclose` handoff.

    Stages composed inside `tokFcloseCallToCutOfBudget`:
    1. `fcloseStartWalk`: `fclose` b0 → `__stdio_close` b0 (`0x40ef09`);
    2. `stdioCloseToCut`: `__stdio_close` via `GenericScope` on `stdioCloseClosure`
       and `stdioCloseSpec` → `fclose` b3 (`0x408451`);
    3. `fcloseUnlinkWalk`: `fclose` b3 → `free(NULL)` b0 (`0x406127`);
    4. `freeNullWalk` + `dispatchFileWalk`: 4-instruction `free(NULL)` (`FreeLog`)
       → `fclose` b21 (`0x4084cd`) → `free(fp)` b0 (`0x406127`);
    5. `tokFileFreeToCutOfBudget`: `free(fp)` via `TableScope` on `Free.fileFreePagesSpec`
       (`free_file_pages_rankedReturn`, 1,488-byte `FileFreeBytes` + `RetiredPages`,
       no `MappedOwner` requirement!) → `fclose` b22 (`0x4084d5`);
    6. `fcloseFinishWalk`: `fclose` b22 → b5 → `build_tokenizer` b21 (`0x4044db`). -/

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserPrelude
open LinuxUserProofs LinuxUserProofs.VM
open Spec Spec.Llama2c Composition Composition.Concrete Composition.CallLegs
open Llama2c.Main.BuildTokenizerSampler Llama2c.Main.Cleanup Mallocng ScratchDepth.Interior Musl.Stdio Musl.Stdio.Interior StackWords Img

set_option maxRecDepth 16000
set_option maxHeartbeats 2400000

/-! ### 0. Re-exports of `FopenFcloseHandoff` scoped `fclose` handoffs -/

abbrev tokFcloseWalked := @Musl.Stdio.FopenFcloseHandoff.fcloseWalked
abbrev tokFcloseRankedReturn := @Musl.Stdio.FopenFcloseHandoff.fcloseRankedReturn
abbrev tokFcloseScopedHandoff := @Musl.Stdio.FopenFcloseHandoff.tokenizerScopedFcloseHandoff
abbrev tokFcloseScopedCallToCut := @Musl.Stdio.FopenFcloseHandoff.tokenizerScopedFcloseCallToCut

/-! ### 1. Timer-commutation and byte-preservation helpers -/

private theorem lookupFree : image.func "free" = some (Fn.free.ir place_free) :=
  FileHeap.publicLookup true

private theorem timers_trans {a b c : KernelData}
    (h1 : TimersExpired a b) (h2 : TimersExpired b c) : TimersExpired a c := by
  induction h1 with
  | refl => exact h2
  | expire tm hf ht ha _ ih => exact .expire tm hf ht ha (ih h2)

private theorem timers_memStore {a b : KernelData} (times : TimersExpired a b)
    (p : Ptr) {w : Nat} (v : BitVec w) :
    TimersExpired (memStore a p v) (memStore b p v) := by
  induction times with
  | refl => exact .refl _
  | @expire k k' fl opened st dl tm found kind armed _ ih =>
    have sameOpen : (memStore k p v).openFiles = k.openFiles := by
      obtain ⟨_, eq⟩ := (KeptBytes.store k p v).eq
      rw [eq]
    have hmem : (memStore k p v).openFiles.openFiles.get? fl = some opened := by
      rw [sameOpen]; exact found
    have hstep := TimersExpired.expire tm hmem kind armed (.refl _)
    rw [← memStore_expiredKernel] at hstep
    exact timers_trans hstep ih

private theorem timers_space {a b : KernelData} (times : TimersExpired a b) :
    Memory.space b = Memory.space a :=
  (Llama2c.Main.Cleanup.Close.expirySame times).mspace

private theorem timers_fileSystem {a b : KernelData} (times : TimersExpired a b) :
    b.fileSystem = a.fileSystem :=
  (Llama2c.Main.Cleanup.Close.expirySame times).files

private theorem timers_readable {a b : KernelData} {p : Ptr} {n : Nat}
    (h : Readable a p n) (times : TimersExpired a b) : Readable b p n :=
  (Llama2c.Main.Cleanup.Close.expirySame times).readable h

private theorem timers_writable {a b : KernelData} {p : Ptr} {n : Nat}
    (h : Writable code a p n) (times : TimersExpired a b) : Writable code b p n :=
  ⟨h.1, Accessible.of_space' (timers_space times) h.2.1,
    fun x hx => Apart.of_space' (timers_space times) (h.2.2 x hx)⟩

private theorem timers_memLoad {a b : KernelData} (times : TimersExpired a b) (p : Ptr) (bits : Nat) :
    memLoad b p bits = memLoad a p bits :=
  (Llama2c.Main.Cleanup.Close.expirySame times).load p bits

private theorem timers_memByte {a b : KernelData} (times : TimersExpired a b) (p : Ptr) :
    memByte b p = memByte a p := by
  unfold memByte
  simp only [PhysicalMemory.read, Machine.Platform.readByte, times.memory.1, times.memory.2.1]

private theorem timers_currentFileTable {a b : KernelData} (times : TimersExpired a b) :
    b.currentFileTable? = a.currentFileTable? :=
  (Musl.Stdio.expiredSelection times).1

private theorem timers_apart {a b : KernelData} {p q : Ptr} {n m : Nat}
    (h : Apart a p n q m) (times : TimersExpired a b) : Apart b p n q m :=
  Apart.of_space' (timers_space times) h

private theorem timers_descriptorIs {a b : KernelData} {fd : Nat} {inode : FileId}
    (h : DescriptorIs a fd (.file inode)) (times : TimersExpired a b) :
    DescriptorIs b fd (.file inode) := by
  obtain ⟨table, entry, f, sel, slot, seen, target⟩ := h
  exact ⟨table, entry, f, (Musl.Stdio.expiredSelection times).1.trans sel, slot,
    Musl.Stdio.expiredRegular times seen target, target⟩

private theorem heapInv_timers_ {E : HeapEnv} {H : HeapState} {a b : KernelData}
    (inv : HeapInv E a H) (times : TimersExpired a b) : HeapInv E b H := by
  induction times with
  | refl => exact inv
  | expire _ _ _ _ _ ih => exact ih inv.expired

private theorem heapInv_of_memStore_back {E : HeapEnv} {H : HeapState} {m : KernelData}
    {p : Ptr} {val : BitVec 64}
    (inv : HeapInv E (memStore m p val) H) (inj : AllInjective (memStore m p val))
    (off : Llama2c.Calls.OffHeapRange H (p, 8)) :
    HeapInv E m H := by
  have kb : KeptBytes m (memStore m p val) [(p, 8)] := KeptBytes.store m p val
  have sp : Memory.space (memStore m p val) = Memory.space m := kb.space
  have injM : AllInjective m := inj.of_space sp.symm
  obtain ⟨b, eqB⟩ := kb.eq
  have hmem : HeapMem E m H := by
    refine ⟨?_, ?_, ?_⟩
    · intro f hf
      obtain ⟨rd, valEq⟩ := inv.2.1.fields f hf
      have rdM : Readable m f.addr f.width := ⟨rd.1, Accessible.of_space' sp.symm rd.2⟩
      have eqLoad : memLoad (memStore m p val) f.addr (8 * f.width) = memLoad m f.addr (8 * f.width) := by
        apply kb.load_disj injM (by have := rdM.1; omega)
        intro w hw
        obtain rfl := List.mem_singleton.mp hw
        exact ⟨off.low, by
          have d : NumDisjoint (f.addr, f.width) (p, 8) := Llama2c.Calls.fieldApart inv.1.layout off hf
          have hmul : 8 * f.width / 8 = f.width := Nat.mul_div_right f.width (by decide)
          simpa only [hmul] using d⟩
      exact ⟨rdM, eqLoad.symm.trans valEq⟩
    · intro r hr hrw
      obtain ⟨rd, wr⟩ := inv.2.1.rw r hr hrw
      exact ⟨⟨rd.1, Accessible.of_space' sp.symm rd.2⟩,
        ⟨wr.1, Accessible.of_space' sp.symm wr.2.1, fun x hx => Apart.of_space' sp.symm (wr.2.2 x hx)⟩⟩
    · obtain ⟨rd, wr⟩ := inv.2.1.ctxRW
      exact ⟨⟨rd.1, Accessible.of_space' sp.symm rd.2⟩,
        ⟨wr.1, Accessible.of_space' sp.symm wr.2.1, fun x hx => Apart.of_space' sp.symm (wr.2.2 x hx)⟩⟩
  have hdata : HeapData E m H := by
    have hd := inv.2.2
    rw [eqB] at hd
    exact ⟨hd.budget, hd.noFile, hd.regionsAnon, hd.foreignMapped, hd.brk⟩
  exact ⟨inv.1, hmem, hdata⟩

private theorem closeTimerReady_timers {a : Close.Activation} {m' : KernelData}
    (h : Close.TimerReady a) (times : TimersExpired a.caller.mem m') :
    Close.TimerReady { a with caller := ⟨a.caller.args, m'⟩ } := by
  have ret' : (⟨a.caller.args, m'⟩ : Call).Returnable := by
    refine ⟨timers_readable h.ret.1 times, ?_⟩
    unfold Call.ret; rw [timers_memLoad times]; exact h.ret.2
  refine ⟨timers_readable h.read times, ?_, h.allowed, timers_descriptorIs h.live times,
    ret', timers_readable h.rd times, timers_writable h.wr times, timers_apart h.apart times,
    expiredCurrentQuiet times h.quiet, ?_, expiredNoKvm times h.kvm⟩
  · unfold field; rw [timers_memLoad times]; exact h.descriptor
  · intro tid cur found
    exact h.handler tid (times.memory.2.2.1.symm.trans cur) ((expiredHandler times).mp found)

private theorem closeTimerPost_of_timers {a : Close.Activation} {m' : KernelData} {o rs}
    (times : TimersExpired a.caller.mem m')
    (post : Close.timerSpec.post { a with caller := ⟨a.caller.args, m'⟩ } o rs) :
    Close.timerSpec.post a o rs := by
  obtain ⟨start, nominal, el1, core, el2, eq⟩ := post
  have el0 : TimersExpired (Close.saved a.caller) (Close.saved ⟨a.caller.args, m'⟩) :=
    timers_memStore times _ _
  have core' : Close.TimerPostFrom a start nominal rs := by
    obtain ⟨ret, ax, before, ans, tid, args, k, m, hrs, hcur, hph, hmade, harg, hok, hout,
      hph2, htab, htty, hfs, hsp, hbk, hst, hrec, hdf⟩ := core
    have ret' : a.caller.Returns nominal := by
      refine ⟨?_, ret.2.1, ret.2.2⟩
      have eqRet : (⟨a.caller.args, m'⟩ : Call).ret = a.caller.ret :=
        timers_memLoad times a.caller.rsp 64
      exact ret.1.trans (congrArg (fun p => some (⟨64, p⟩ : Value)) eqRet)
    exact ⟨ret', ax, before, ans, tid, args, k, m, hrs, hcur, hph, hmade, harg, hok, hout,
      hph2, htab, htty, hfs, hsp, hbk, hst, hrec, hdf⟩
  exact ⟨start, nominal, timers_trans el0 el1, core', el2, eq⟩

private theorem heapPreAfterTimers {c : HeapCall} {v m m' scratch req}
    (pre : HeapPre c v m scratch req) (times : TimersExpired m m') :
    HeapPre (tableCallAt c m') v m' scratch req := by
  have go {a b : KernelData} (history : TimersExpired a b)
      (start : HeapPre (tableCallAt c a) v a scratch req) :
      HeapPre (tableCallAt c b) v b scratch req := by
    induction history with
    | refl => exact start
    | @expire k k' fl opened st dl tm found target armed _ ih =>
      apply ih
      exact ⟨⟨start.holds.1, rfl⟩, start.ret, start.inj, start.inv.expired, start.errno,
        start.fs, start.df, start.stack, start.keepApartAtLeastOne, start.keepMappedAtLeastOne,
        start.scratchApart, start.sys.expiredKernel tm found target armed, start.auxv,
        start.rspAlign, start.tlsApart, start.code, start.room⟩
  apply go times
  rw [pre.holds.2]
  simpa only [tableCallAt, pre.holds.2] using pre

private theorem freeRoom_timers {c : Call} {hc : HeapCall} {m' : KernelData}
    (h : Fclose.FreeRoom c hc) (times : TimersExpired hc.call.mem m') :
    Fclose.FreeRoom c (tableCallAt hc m') := by
  refine ⟨⟨fun i hi => timers_readable (h.footer.read i hi) times,
    fun i hi => (timers_memLoad times _ 64).trans (h.footer.saved i hi), h.footer.low⟩,
    h.foreign, h.kept⟩

private theorem freePre_timers {c : HeapCall} {v m m' rule}
    (pre : (Free.fileFreePagesSpec rule).pre c v m) (times : TimersExpired m m') :
    (Free.fileFreePagesSpec rule).pre (tableCallAt c m') v m' := by
  refine ⟨heapPreAfterTimers pre.1 times, pre.2.1, ?_⟩
  have hcur : m'.current = c.call.mem.current :=
    times.memory.2.2.1.trans (congrArg KernelData.current pre.1.holds.2)
  show HeapRuleAt m'.current rule
  rw [hcur]
  exact pre.2.2

private theorem kernelAfterPhase_close {l : Launch} {s z : KernelState}
    (was : KernelFacts l s) (cur : s.external.current = some l.tid)
    (change_ : PhaseChanged s.external z.external l.tid) :
    KernelFacts l z := by
  have hk := KernelKept.of_phase change_ cur
  have mem := (Llama2c.Calls.phaseSame change_ cur).1
  have prior := heapSysAtCut was
  have sys := mem.heapSys prior (Musl.CallsReady.of_kernelKept prior.ready hk) hk.currentProcess
  apply kernelAfterKept was cur hk sys
  change LaunchState.LowPages (Memory.space z.external)
  rw [mem.mspace]; exact was.low

private theorem rawKernel_close {l : Launch} {s : KernelState} {dst : KernelData}
    {args : Syscalls.RawArguments} {inode : FileId}
    (was : KernelFacts l s) (cur : s.external.current = some l.tid)
    (out : CloseOutcome s.external args 0 dst) (nk : NoKvm s.external)
    (file : DescriptorIs s.external (args.arg1.setWidth 32).toNat (.file inode)) :
    KernelFacts l { s with external := dst } := by
  obtain ⟨current, tasks, spaces, backing⟩ := out.kept nk
  obtain ⟨procs, files, _⟩ := close_outcome_resources nk out
  have fields : dst.sockets = s.external.sockets ∧ dst.notifyingChild = s.external.notifyingChild ∧
      dst.fsContexts = s.external.fsContexts ∧ dst.hostFacts = s.external.hostFacts := by
    obtain ⟨table, slot, f, selected, descriptor, opened, target⟩ := file
    cases out with
    | @closed task tab e taskAt tabAt atFd _ _ =>
      obtain rfl := Option.some.inj (tabAt.symm.trans selected)
      obtain rfl := Option.some.inj (atFd.symm.trans descriptor)
      let mid := s.external.modifyFileTable task.fileTable (·.erase (args.arg1.setWidth 32).toNat)
      have safe : NoKvm mid := ⟨nk.files, nk.vms⟩
      have seen : mid.openFiles.openFiles.get? e.openFileId = some f := opened
      by_cases held : mid.openFileHeld e.openFileId = true
      · simp only [closeKernel, show s.external.modifyFileTable task.fileTable
          (·.erase (args.arg1.setWidth 32).toNat) = mid from rfl, held, ite_true]
        exact ⟨rfl, rfl, rfl, rfl⟩
      · simp only [closeKernel, show s.external.modifyFileTable task.fileTable
          (·.erase (args.arg1.setWidth 32).toNat) = mid from rfl, held]
        change (releasedFileResources mid e.openFileId).sockets = _ ∧ _
        simp only [releasedFileResources, releaseDriver_noKvm safe e.openFileId, seen, target, OpenTarget.testPipe]
        exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨sockets, notify, contexts, host⟩ := fields
  have selected : dst.currentTask? = s.external.currentTask? := by
    unfold KernelData.currentTask? KernelData.task?; rw [current, tasks]
  have mem : Llama2c.Calls.SameMem s.external dst := ⟨by
    unfold KernelData.currentSpace? KernelData.space?; rw [selected, spaces], backing, files⟩
  obtain ⟨ready, proc, _⟩ := Llama2c.Main.Cleanup.Close.afterClose out (heapSysAtCut was).ready
  have sys := mem.heapSys (heapSysAtCut was) ready proc
  have quiet : Quiet dst := was.quiet.of_tasks tasks
  have fs : dst.currentFsContext? = s.external.currentFsContext? := by
    unfold KernelData.currentFsContext? KernelData.fsContext?; rw [selected, contexts]
  refine ⟨⟨sys.ready.kvm, sys.ready.noHandler, sys.space, sys.process, sys.allocated.1, sys.allocated.2, sys.files⟩,
    Nat.le_trans (CloseOutcome.armedCount nk out) was.armedBound,
    Llama2c.Main.Cleanup.Close.rawQuiet cur out nk file was.timers,
    ?_, was.dataLimit.of_currentProcess proc, ?_, ?_, files.trans was.fileSystem, ?_, ?_, ?_, ?_, quiet⟩
  · intro task hit; apply was.taskProcess task; unfold KernelData.task? at hit ⊢; rwa [tasks] at hit
  · change ∃ group limit, dst.currentProcess? = some group ∧ _; rw [proc]; exact was.nofileLimit
  · change ∃ ctx, dst.currentFsContext? = some ctx; rw [fs]; exact was.fsContext
  · change dst.hostFacts.fileIdentitiesMapped = _; rw [host]; exact was.idsMapped
  · intro id; change dst.socket? id = none; unfold KernelData.socket?; rw [sockets]; exact was.socketAbsent id
  · obtain ⟨task, group, one, status, signal⟩ := was.staged
    refine ⟨task, group, ⟨?_, ?_, ?_, one.robust, one.outsideInit, ?_, one.modeled, one.external,
      notify.trans one.notifying, one.zombies.of_processes procs⟩, status, signal⟩
    · change dst.tasks.get? l.tid = _; rw [tasks]; exact one.found
    · change dst.processes.get? task.process = _; rw [procs]; exact one.group
    · change dst.tasks.toList = _; rw [tasks]; exact one.alone
    · unfold KernelData.childrenOf; rw [procs]; exact one.children
  · change LaunchState.LowPages (Memory.space dst); rw [mem.mspace]; exact was.low

/-! ### 2. Stage 2: `__stdio_close` via `GenericScope` on `stdioCloseClosure` -/

/-- `CallsSpec false` wrapper for `Musl.Stdio.Close.timerSpec` (which never faults). -/
def stdioCloseSpec : CallsSpec false where
  Ctx := Close.Activation
  pre := Close.timerSpec.pre
  post := Close.timerSpec.post
  exit _ _ _ _ := False

theorem stdioCloseBudget (limit : Nat) :
    CallsBudgetAt image "__stdio_close" stdioCloseSpec limit 29 := by
  intro a v m hle pre s
  obtain ⟨t, ent, seg⟩ := Close.timerBudget limit a v m hle pre s
  refine ⟨t, ent, fun K L tid cur alone α obs acc => ?_⟩
  apply ProvableZdr.Llama2c.Calls.mapEnd (seg K L tid cur alone α obs acc)
  intro ev st end_
  rcases end_ with (⟨F, o, rs, hf, last, stack, out, post, eq⟩ | ⟨_, _, stop, _⟩) | ⟨_, _, fault, _⟩
  · exact .inl ⟨F, o, rs, hf, last, stack, out, post, eq⟩
  · exact False.elim stop
  · exact False.elim fault

theorem stdioCloseContract : SatisfiesCalls image "__stdio_close" stdioCloseSpec :=
  fun limit => ⟨29, stdioCloseBudget limit⟩

/-- Exact syscall-reply witness carried by `stdioCloseSpec` for tokenizer fd 4. -/
def CloseReplyPred (l : Launch) (r : KernelState × Decision) : Prop :=
  ∃ (before : KernelState) (answers : List Answer) (tid : Tid)
    (args : Syscalls.RawArguments) (k m : KernelData),
    r = (before, .reply answers) ∧
    before.external.current = some tid ∧
    MadeCall before 3 (· = args) ∧
    args.arg1 = (BitVec.ofNat 32 4).signExtend 64 ∧
    Spec.Llama2c.ttyArgsOk 3 args = true ∧
    CloseOutcome before.external args 0 k ∧
    PhaseChanged k m tid ∧
    NoKvm before.external ∧
    DescriptorIs before.external 4 (.file l.ports.tokenizer)

private theorem closePost_replies {l : Launch} {a : Close.Activation} {o rs}
    (ready : Close.TimerReady a) (hfd : a.fd = 4) (hfile : a.file = l.ports.tokenizer)
    (post : stdioCloseSpec.post a o rs) :
    ∀ r ∈ rs, CloseReplyPred l r := by
  obtain ⟨start, nominal, el1, core, _, _⟩ := post
  obtain ⟨_, _, before, ans, tid, args, k, m, rfl, hcur, hph, hmade, harg, hok, hout, hph2, _⟩ := core
  intro r hr
  obtain rfl := List.mem_singleton.mp hr
  have fr := Close.spillFrame a.caller
  obtain ⟨b, eqFr⟩ := fr.eq
  have first := hph.current.symm.trans hcur
  have ttl : before.external.currentFileTable? = a.caller.mem.currentFileTable? :=
    (Close.phase_table hph first).trans ((Musl.Stdio.expiredSelection el1).1.trans (by rw [eqFr]; rfl))
  have live : DescriptorIs before.external 4 (.file l.ports.tokenizer) := by
    obtain ⟨table, entry, f, sel, slot, seen, target⟩ := hfd ▸ hfile ▸ ready.live
    refine ⟨table, entry, f, ttl.trans sel, slot, ?_, target⟩
    obtain ⟨_, _, _, _, _, heq⟩ := hph
    have opened : before.external.openFiles = start.openFiles := by rw [heq]; rfl
    rw [opened]
    exact Musl.Stdio.expiredRegular el1 (by rw [eqFr]; exact seen) target
  have nk : NoKvm before.external :=
    hph.noKvm (expiredNoKvm el1 (by rw [eqFr]; exact ⟨ready.kvm.files, ready.kvm.vms⟩))
  exact ⟨before, ans, tid, args, k, m, rfl, hcur, hmade, by rw [harg, hfd]; rfl, hok, hout, hph2, nk, live⟩

private theorem closePost_expiryKeeps (a : Close.Activation) (o : CFG.Output Value KernelData Reg.count)
    (rs : List (KernelState × Decision)) :
    ExpiryKeeps (fun k => stdioCloseSpec.post a { o with store := k } rs) := by
  intro k fl opened st dl tm found target armed post
  obtain ⟨start, nominal, el1, core, el2, heq⟩ := post
  refine ⟨start, nominal, el1, core, el2.appendExpiry tm found target armed, ?_⟩
  have hvals : o.values = nominal.values := congrArg (·.values) heq
  have htag : o.tag = nominal.tag := congrArg (·.tag) heq
  cases o; simp only at hvals htag ⊢; subst hvals; subst htag; rfl

private theorem close_execute_of_go {x z : State image} {tid f site cont stack regs answers args k}
    (pend : PendingCall x tid f site cont stack regs)
    (quiet : CurrentQuiet x.machine.external)
    (go : (linuxUserVM image instrs.knows).step x (.reply answers) = .next z [])
    (made : MadeCall x.machine 3 (· = args))
    (nk : NoKvm x.machine.external) (out : CloseOutcome x.machine.external args 0 k)
    {task e} (found : x.machine.external.task? tid = some task) (phase : task.phase = .syscall e) :
    Syscalls.execute x.machine.external (e.context.get .rax &&& 0xffffffff)
      (Engine.syscallArguments e.context) answers profileCpu = .ok ⟨.returns 0, k, []⟩ := by
  obtain ⟨tid', ref, _, num, valid⟩ := made
  obtain rfl := Option.some.inj (ref.selected.symm.trans pend.current)
  have rtask : x.machine.external.task? tid' = some ref.task := TaskAt.lookup ref.toTaskAt
  obtain rfl := Option.some.inj (rtask.symm.trans found)
  have phaseFn {tp : Task.Phase} (h : tp.syscallEntry?.isSome = true) :
      tp = .syscall (tp.syscallEntry?.get h) := by cases tp <;> first | rfl | contradiction
  have rphase : ref.task.phase = .syscall ref.entry := phaseFn ref.pending
  obtain rfl := Task.Phase.syscall.inj (rphase.symm.trans phase)
  have nrEq : (ref.entry.context.get .rax &&& 0xffffffff) = Files.Close.number := by
    have h3 : (ref.entry.context.get .rax &&& 0xffffffff) = 3 := (syscallNumber_eq _).symm.trans num
    exact h3
  obtain ⟨task0, e0, found0, phase0, hnum0, hargs0, _⟩ := pend.entry
  obtain rfl := Option.some.inj (found.symm.trans found0)
  cases phase.symm.trans phase0
  have hpkt := Close.packet out nk answers profileCpu
  rw [nrEq, valid]
  cases answers with
  | nil =>
    have hrej := pend.reply_input (K := instrs.knows) quiet
      (by rw [← hnum0, nrEq, ← hargs0, valid]; exact hpkt)
    rw [go] at hrej; contradiction
  | cons item rest =>
    cases item with
    | value n =>
      cases n with
      | zero =>
        cases rest with
        | nil => simpa only [↓reduceIte] using hpkt
        | cons _ _ =>
          have hrej := pend.reply_input (K := instrs.knows) quiet
            (by rw [← hnum0, nrEq, ← hargs0, valid]; simpa only [List.cons_ne_nil, ↓reduceIte] using hpkt)
          rw [go] at hrej; contradiction
      | succ _ =>
        have hrej := pend.reply_input (K := instrs.knows) quiet
          (by rw [← hnum0, nrEq, ← hargs0, valid]; exact hpkt)
        rw [go] at hrej; contradiction
    | _ =>
      have hrej := pend.reply_input (K := instrs.knows) quiet
        (by rw [← hnum0, nrEq, ← hargs0, valid]; exact hpkt)
      rw [go] at hrej; contradiction

private theorem closeReply_machine {x z : State image} {tid f site cont stack regs answers args k}
    (pend : PendingCall x tid f site cont stack regs)
    (quiet : CurrentQuiet x.machine.external)
    (go : (linuxUserVM image instrs.knows).step x (.reply answers) = .next z [])
    (made : MadeCall x.machine 3 (· = args))
    (nk : NoKvm x.machine.external) (out : CloseOutcome x.machine.external args 0 k) :
    ∃ task e, x.machine.external.task? tid = some task ∧ task.phase = .syscall e ∧
      z.machine.external = k.setTask tid { task with phase := .user } := by
  obtain ⟨task, e, found, phase, _, _, _⟩ := pend.entry
  have hexec := close_execute_of_go pend quiet go made nk out found phase
  obtain ⟨hc, ht, _, _⟩ := out.kept nk
  have q := quiet.task pend.current found
  have rawFound : k.task? tid = some task := by simpa only [KernelData.task?, ht] using found
  have physical := (step_next go).1
  have noRestart := engine_reply_restart pend.current found phase q.filters hexec rfl physical
  have actual := engine_reply_returns x.machine tid task task e e answers _ 0
    pend.current found phase q.filters hexec rfl noRestart (hc.trans pend.current) rawFound phase
    q.signals q.notify (q.noRseq.of_tasks ht).areasKept
  rw [physical] at actual
  have hmach := (Step.Result.next.inj actual).1
  exact ⟨task, e, found, phase, by rw [hmach]; rfl⟩

private theorem closeReply_preserves {l : Launch} {x z : State image} {f site cont stack regs answers u}
    (_ag : Agrees instrs.lifting x) (pend : PendingCall x l.tid f site cont stack regs)
    (facts : CallFacts x.machine.external)
    (go : (linuxUserVM image instrs.knows).step x (.reply answers) = .next z [])
    (_runZ : Running z l.tid u) (hr : CloseReplyPred l (x.machine, .reply answers)) :
    rsp z.machine = rsp x.machine ∧ CallFacts z.machine.external := by
  obtain ⟨before, ans, tid, args, k, m, heq, hcur, hmade, harg, _, hout, _, nk, live⟩ := hr
  cases Prod.mk.inj heq |>.1
  cases Decision.reply.inj (Prod.mk.inj heq |>.2)
  have hfd4 : (args.arg1.setWidth 32).toNat = 4 := by rw [harg]; decide
  have live' : DescriptorIs x.machine.external (args.arg1.setWidth 32).toNat (.file l.ports.tokenizer) :=
    hfd4 ▸ live
  apply reply_rsp_and_facts_of_keptTasks pend facts go
  intro task e found phase
  obtain ⟨hc, ht, _, _⟩ := hout.kept nk
  obtain ⟨hp, _, _⟩ := close_outcome_resources nk hout
  have nk' : NoKvm k := by
    cases hout with
    | closed => exact (closeKernel_releaseKept nk _ _ _).noKvm
  have socks : ∀ id, k.socket? id = x.machine.external.socket? id := by
    intro id
    cases hout with
    | @closed task' tab e' taskAt tabAt atFd _ _ =>
      obtain ⟨table, slot, fi, sel, desc, opened, target⟩ := live'
      obtain rfl := Option.some.inj (tabAt.symm.trans sel)
      obtain rfl := Option.some.inj (atFd.symm.trans desc)
      let mid := x.machine.external.modifyFileTable task'.fileTable (·.erase (args.arg1.setWidth 32).toNat)
      have safe : NoKvm mid := ⟨nk.files, nk.vms⟩
      have seen : mid.openFiles.openFiles.get? e'.openFileId = some fi := opened
      by_cases held : mid.openFileHeld e'.openFileId = true
      · simp only [closeKernel, show x.machine.external.modifyFileTable task'.fileTable
          (·.erase (args.arg1.setWidth 32).toNat) = mid from rfl, held, ite_true]; rfl
      · have hsocks : (releasedFileResources mid e'.openFileId).sockets = mid.sockets := by
          simp only [releasedFileResources, releaseDriver_noKvm safe e'.openFileId, seen, target, OpenTarget.testPipe,
            KernelData.dropUnopenedPipes]
        have hmidS : mid.sockets = x.machine.external.sockets := by
          unfold mid KernelData.modifyFileTable
          cases x.machine.external.fileTables.get? task'.fileTable <;> rfl
        simp only [closeKernel, show x.machine.external.modifyFileTable task'.fileTable
          (·.erase (args.arg1.setWidth 32).toNat) = mid from rfl, held]
        change (releasedFileResources mid e'.openFileId).socket? id = x.machine.external.socket? id
        unfold KernelData.socket?
        rw [hsocks, hmidS]
  exact ⟨0, k, close_execute_of_go pend facts.quiet go hmade nk hout found phase, hc, ht, hp, nk',
    fun id => (socks id).trans (facts.socketAbsent id)⟩

private theorem rawSafePipe_fd4 {l : Launch} {s : KernelState} {dst args}
    (cur : s.external.current = some l.tid)
    (src : Safe l.initial s l.tid l.ports) (frame : PipeFrame l s)
    (fd4 : (args.arg1.setWidth 32).toNat = 4) (nk : NoKvm s.external)
    (regular : DescriptorIs s.external (args.arg1.setWidth 32).toNat (.file l.ports.tokenizer))
    (out : CloseOutcome s.external args 0 dst) :
    Safe l.initial { s with external := dst } l.tid l.ports ∧ PipeFrame l { s with external := dst } := by
  let z := { s with external := dst }
  have view := Llama2c.Main.Cleanup.Close.descriptions nk regular out
  have selectedAt {u : KernelState} {tid : Tid} (hc : u.external.current = some tid) (fd : Nat) :
      descriptionId? u tid fd =
        u.external.currentFileTable?.bind (fun tab => (tab.descriptors.get? fd).map (·.openFileId)) := by
    cases h1 : u.external.task? tid with
    | none => simp [descriptionId?, KernelData.currentFileTable?, KernelData.currentTask?, hc, h1]
    | some t =>
      cases h2 : u.external.fileTable? t.fileTable with
      | none => simp [descriptionId?, KernelData.currentFileTable?, KernelData.currentTask?, hc, h1, h2]
      | some tab =>
        simp only [descriptionId?, KernelData.currentFileTable?, KernelData.currentTask?, hc, h1, h2,
          Option.bind_some, Option.bind_eq_bind, Option.pure_def]
        cases tab.descriptors.get? fd <;> rfl
  have descriptorEq (u : KernelState) (tid : Tid) (fd : Nat) :
      descriptorFile? u tid fd = (descriptionId? u tid fd).bind u.external.openFiles.openFiles.get? := by
    cases h1 : u.external.task? tid with
    | none => simp [descriptorFile?, descriptionId?, h1]
    | some t =>
      cases h2 : u.external.fileTable? t.fileTable with
      | none => simp [descriptorFile?, descriptionId?, h1, h2]
      | some tab =>
        simp only [descriptorFile?, descriptionId?, h1, h2, Option.bind_some, Option.bind_eq_bind, Option.pure_def]
        cases tab.descriptors.get? fd <;> rfl
  have idAt (fd : Nat) : descriptionId? z l.tid fd = if 4 = fd then none else descriptionId? s l.tid fd := by
    rw [selectedAt ((out.kept nk).1.trans cur), selectedAt cur,
      Close.erased (Close.readyOfFile regular nk) out, fd4]
    cases s.external.currentFileTable? with
    | none => split <;> rfl
    | some table =>
      simp only [Option.map_some, Option.bind_some]
      change ((table.descriptors.erase 4).get? fd).map (·.openFileId) = _
      simp only [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_erase, Std.compare_eq_iff_eq]
      split <;> rfl
  have stdio {fd p mode} (other : (4 : Nat) ≠ fd) (old : descriptorFile? s l.tid fd = some (pipeFile p mode)) :
      descriptorFile? z l.tid fd = some (pipeFile p mode) ∧ dst.pipe? p = s.external.pipe? p := by
    rw [descriptorEq] at old ⊢
    obtain ⟨id, chosen, found⟩ := Option.bind_eq_some_iff.mp old
    rw [idAt, ite_eq_right other, chosen, Option.bind_some]
    exact ⟨view.pipe id _ _ found rfl, view.queue id _ _ found rfl⟩
  obtain ⟨stdin_, source⟩ := stdio (by decide) frame.stdin
  obtain ⟨stdout_, sink⟩ := stdio (by decide) frame.stdout
  have stderr_ := (stdio (by decide) frame.stderr).1
  have streams : PipeFrame l z :=
    ⟨stdin_, stdout_, stderr_, fun fd h => by
       have separate : (4 : Nat) ≠ fd := by
         rcases (show fd = 0 ∨ fd = 1 ∨ fd = 2 from by simpa using h) with rfl | rfl | rfl <;> decide
       rw [idAt, ite_eq_right separate]; exact frame.identities fd h,
     source ▸ frame.source, (view.writer _).trans frame.closed, sink ▸ frame.sink, (view.reader _).trans frame.reader⟩
  obtain ⟨_, tasks, spaces, backing⟩ := out.kept nk
  obtain ⟨_, files, ttys⟩ := close_outcome_resources nk out
  have task (t : Tid) : dst.task? t = s.external.task? t := by unfold KernelData.task?; rw [tasks]
  have space (p : AddressSpaceId) : dst.space? p = s.external.space? p := by unfold KernelData.space?; rw [spaces]
  refine ⟨⟨fun t u present => src.completions t u (task t ▸ present), ⟨files.trans src.files.1,
    fun p hp off hi => by change dst.backing.read p off = _; rw [backing]; exact src.files.2 p hp off hi⟩,
    ?_, ?_, ?_, ?_⟩, streams⟩
  · intro fd opened hit
    change descriptorFile? z l.tid fd = some opened at hit
    rw [descriptorEq, idAt] at hit
    split at hit
    · contradiction
    · obtain ⟨id, chosen, found⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨old, orig, stable⟩ := view.before id opened found
      have before : descriptorFile? s l.tid fd = some old := by rw [descriptorEq, chosen]; exact orig
      have allowed := src.opened fd old before
      have same : opened = old := stable (by
        rcases allowed with ⟨_, t⟩ | ⟨_, t⟩ | ⟨t | t, _⟩
        · exact .inl ⟨_, t⟩
        · exact .inl ⟨_, t⟩
        · exact .inr ⟨_, t⟩
        · exact .inr ⟨_, t⟩)
      exact same ▸ allowed
  · intro u q hu hq
    exact src.mapped u q (task _ ▸ hu) (space _ ▸ hq)
  · intro t
    simpa only [ttyWritten, KernelData.tty?, ttys] using src.ttys t
  · simpa only [pipeBytes, sink] using src.bounded

private theorem closeReply_armed {l : Launch} {x z : State image} {f site cont stack regs answers}
    (pend : PendingCall x l.tid f site cont stack regs)
    (quiet : CurrentQuiet x.machine.external)
    (go : (linuxUserVM image instrs.knows).step x (.reply answers) = .next z [])
    (hr : CloseReplyPred l (x.machine, .reply answers)) :
    armedCount z.machine.external ≤ armedCount x.machine.external := by
  obtain ⟨before, ans, tid, args, k, m, heq, hcur, hmade, _, _, hout, _, nk, _⟩ := hr
  cases Prod.mk.inj heq |>.1
  cases Decision.reply.inj (Prod.mk.inj heq |>.2)
  obtain ⟨task, e, _, _, hzExt⟩ := closeReply_machine pend quiet go hmade nk hout
  rw [hzExt]
  have hkopen : (k.setTask l.tid { task with phase := .user }).openFiles = k.openFiles := rfl
  simp only [armedCount, armedTimers, hkopen]
  exact CloseOutcome.armedCount nk hout

private theorem argsOk_v5_of_close {a : Syscalls.RawArguments}
    (h : Spec.Llama2c.ttyArgsOk 3 a = true) : Spec.Llama2c.argsOk 3 a = true := by
  simpa [Spec.Llama2c.ttyArgsOk, Spec.Llama2c.argsOk, Spec.Llama2c.SYS_read, Spec.Llama2c.SYS_read,
    Spec.Llama2c.SYS_write, Spec.Llama2c.SYS_write, Spec.Llama2c.SYS_open, Spec.Llama2c.SYS_open,
    Spec.Llama2c.SYS_close, Spec.Llama2c.SYS_close, Spec.Llama2c.fdIn, Spec.Llama2c.fdIn] using h

private theorem closeReply_observed {l : Launch} {s : KernelState} {answers}
    (cur : s.external.current = some l.tid) (hr : CloseReplyPred l (s, .reply answers)) :
    Observed l s (.reply answers) := by
  obtain ⟨before, ans, tid, args, k, m, heq, hcur, hmade, _, hok, _, _, _, _⟩ := hr
  cases Prod.mk.inj heq |>.1
  cases Decision.reply.inj (Prod.mk.inj heq |>.2)
  refine ⟨?_, by simp [Composition.decodeAt]⟩
  intro q hq
  change q ∈ ((Ladder.completedSyscall Spec.P s answers).map (s, ·)).toList at hq
  obtain ⟨call, record, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp hq)
  have hrule : Llama2c.replyRule (s, .reply answers) :=
    Llama2c.BuildTokenizer.Build.syscallReply hmade (fun _ heqA => by subst heqA; exact hok) (by decide)
  obtain ⟨sel, _, hargs, hne⟩ := hrule (s, call) (by
    change (s, call) ∈ ((Ladder.completedSyscall Spec.P s answers).map (s, ·)).toList
    rw [record]; simp)
  have htidEq : call.tid = l.tid := Option.some.inj (sel.symm.trans cur)
  refine ⟨htidEq, ?_, fun hopen => by
    simpa [Spec.Llama2c.OpenPathOk, Spec.Llama2c.OpenPathOk, Spec.Llama2c.cPath, Spec.Llama2c.cPath] using hne hopen⟩
  obtain ⟨tid', ref, _, num, _⟩ := hmade
  obtain rfl := Option.some.inj (ref.selected.symm.trans cur)
  have rtask : s.external.task? l.tid = some ref.task := TaskAt.lookup ref.toTaskAt
  have phaseFn {tp : Task.Phase} (h : tp.syscallEntry?.isSome = true) :
      tp = .syscall (tp.syscallEntry?.get h) := by cases tp <;> first | rfl | contradiction
  have rphase : ref.task.phase = .syscall ref.entry := phaseFn ref.pending
  unfold Ladder.completedSyscall at record
  simp only [Option.bind_eq_bind, ref.selected, rtask, rphase, Option.bind_some, Option.pure_def] at record
  split at record <;> try contradiction
  split at record <;> try contradiction
  split at record <;> try contradiction
  split at record <;> try contradiction
  all_goals
    cases record
    have nrEq : (ref.entry.context.get .rax &&& 0xffffffff).toNat = (3 : BitVec 64).toNat :=
      congrArg BitVec.toNat ((syscallNumber_eq _).symm.trans num)
    change Spec.Llama2c.argsOk (ref.entry.context.get .rax &&& 0xffffffff).toNat _ = true
    change Spec.Llama2c.ttyArgsOk (ref.entry.context.get .rax &&& 0xffffffff).toNat _ = true at hargs
    rw [nrEq] at hargs ⊢
    exact argsOk_v5_of_close hargs

private theorem physicalAndKernel_of_closeReply {l : Launch} {x z : State image}
    {f site cont stack regs answers u}
    (pend : PendingCall x l.tid f site cont stack regs)
    (quiet : CurrentQuiet x.machine.external)
    (go : (linuxUserVM image instrs.knows).step x (.reply answers) = .next z [])
    (runZ : Running z l.tid u)
    (hr : CloseReplyPred l (x.machine, .reply answers))
    (physX : Calls.AllocatorReplies.PhysicalFacts l x.machine)
    (kernX : KernelFacts l x.machine) :
    Calls.AllocatorReplies.PhysicalFacts l z.machine ∧ KernelFacts l z.machine := by
  obtain ⟨before, ans, tid, args, k, m, heq, hcur, hmade, harg, _, hout, _, nk, live⟩ := hr
  cases Prod.mk.inj heq |>.1
  cases Decision.reply.inj (Prod.mk.inj heq |>.2)
  obtain rfl := Option.some.inj (pend.current.symm.trans hcur)
  have hfd4 : (args.arg1.setWidth 32).toNat = 4 := by rw [harg]; decide
  have live' : DescriptorIs x.machine.external (args.arg1.setWidth 32).toNat (.file l.ports.tokenizer) :=
    hfd4 ▸ live
  obtain ⟨task, e, htask, hphase, hzExt⟩ := closeReply_machine pend quiet go hmade nk hout
  obtain ⟨safeK, pipeK⟩ := rawSafePipe_fd4 hcur physX.safe physX.pipe hfd4 nk live' hout
  have kernK : KernelFacts l { x.machine with external := k } :=
    rawKernel_close kernX hcur hout nk live'
  obtain ⟨kc, kt, ksp, kbk⟩ := hout.kept nk
  obtain ⟨_, kfs, _⟩ := close_outcome_resources nk hout
  have spK : Memory.space k = Memory.space x.machine.external := by
    have sel : k.currentSpace? = x.machine.external.currentSpace? := by
      unfold KernelData.currentSpace? KernelData.currentTask? KernelData.task? KernelData.space?
      rw [kc, kt, ksp]
    exact congrArg (fun o : Option AddressSpace => o.getD {}) sel
  have physK : Calls.AllocatorReplies.PhysicalFacts l { x.machine with external := k } :=
    ⟨safeK, pipeK,
     ⟨spK.symm ▸ physX.space.regions, spK.symm ▸ physX.space.ordered,
      ⟨fun p hp => by change p < k.backing.nextPage; rw [kbk]; exact physX.space.allocated.files p (kfs ▸ hp),
       fun a p o hl => by change p < k.backing.nextPage; rw [kbk]; exact physX.space.allocated.mapped a p o (spK ▸ hl)⟩⟩,
     by unfold Basic.Space.FilesApart; rw [spK, kfs]; exact physX.apart⟩
  have htaskK : k.task? l.tid = some task := by unfold KernelData.task?; rw [kt]; exact htask
  have curK : k.current = some l.tid := kc.trans hcur
  have phBack : PhaseChanged k z.machine.external l.tid :=
    ⟨task, .user, htaskK, by simp [Task.heldWait, hphase], rfl, hzExt⟩
  have physZ : Calls.AllocatorReplies.PhysicalFacts l z.machine := by
    obtain ⟨t', ft', ut'⟩ := runZ.user
    exact physK.phase curK phBack ⟨t', ft', .inl ut'⟩
  have kernZ : KernelFacts l z.machine :=
    kernelAfterPhase_close (s := { x.machine with external := k }) kernK curK phBack
  exact ⟨physZ, kernZ⟩

private noncomputable def stdioCloseInvocation (l : Launch) (a : Close.Activation)
    (ready : Close.TimerReady a) (hfd : a.fd = 4) (hfile : a.file = l.ports.tokenizer)
    (stack : List (Frame KernelData)) (sp : BitVec 64) :
    GenericInvocation (layout stdioCloseClosure) false where
  classifies := layoutClassifies stdioCloseClosure
  spec := stdioCloseSpec
  ctx := a
  tid := l.tid
  outer := stack
  sp := sp
  noExit _ _ h := h.elim
  fpAt _ _ _ _ := EpilogueFpAt.vacuous stdioCloseClosure_noEp
  replyOk := replyOk_of_trace (fun _ _ p => closePost_replies ready hfd hfile p)
    (fun _ _ h => h.elim) (fun h => by cases h) closeReply_preserves

private theorem stdioCloseWalkStates {l entry start stack a args t}
    (ready : Close.TimerReady a) (hfd : a.fd = 4) (hfile : a.file = l.ports.tokenizer)
    (pre : stdioCloseSpec.pre a args start.machine.external)
    (enter : Thread.enterFn image "__stdio_close" args start.machine.external stack = some t)
    (ag : Agrees instrs.lifting start) (run : Running start l.tid t) (only : OnlyTask start.machine l.tid)
    (floor : 0x401000 + stdioCloseClosure.names.maxDepth + 8 ≤ (reg start.machine .rsp).toNat)
    (sockets : ∀ id, start.machine.external.socket? id = none)
    (zombies : NoExternalZombie start.machine.external)
    (quiet : CurrentQuiet start.machine.external) (kvm : NoKvm start.machine.external) :
    ∀ {now x}, AllocatorInterior l instrs entry start stack now x →
      GenericWalkState (stdioCloseInvocation l a ready hfd hfile stack (rsp start.machine)) x := by
  let inv := stdioCloseInvocation l a ready hfd hfile stack (rsp start.machine)
  have startState : GenericWalkState inv start := by
    obtain ⟨u, entered, segment⟩ := stdioCloseContract.budget 0 a args start.machine.external (Nat.zero_le _) pre stack
    cases Option.some.inj (entered.symm.trans enter)
    obtain ⟨_, progress, _, initial⟩ := segment instrs.knows instrs.lifting l.tid run.current only _ genericRecordReply []
    have suffix : inv.Suffix _ [] t := progress.callSteps _ [] _ initial
    have rel := (running_relation ag run).boundary
    have hmem : (layout stdioCloseClosure).member "__stdio_close" :=
      (stdioCloseClosure.names.names_mem "__stdio_close").mp stdioClose_mem_stdioCloseClosure
    have live := (inv.usable (Shifted.start t) rel suffix).fn enter hmem
    have active0 : Active (layout stdioCloseClosure) (rsp start.machine) stack t start.machine :=
      Active.enterFn (layout := layout stdioCloseClosure) enter live hmem floor .root (AtDepth.start start.machine)
    have callers0 : Callers (layout stdioCloseClosure).member stack t.stack := by
      obtain ⟨_, _, _, _, rfl⟩ := Thread.enterFn_eq_some enter
      exact .root
    exact .user ag run only ⟨quiet, kvm, sockets, zombies⟩ (Shifted.start t) suffix active0 callers0
  intro now x inside
  induction inside with
  | entryState => exact startState
  | step prev before go ih =>
    exact ih.step (fun input u o hd hrun hret => before ⟨input, u, o, hd, hrun, hret⟩) go

private theorem stdioCloseStateReplyPred {l a ready hfd hfile stack sp x y answers}
    (state : GenericWalkState (stdioCloseInvocation l a ready hfd hfile stack sp) x)
    (go : (linuxUserVM image instrs.knows).step x (.reply answers) = .next y []) :
    CloseReplyPred l (x.machine, .reply answers) ∧ x.machine.external.current = some l.tid := by
  cases state with
  | user _ run _ _ _ _ _ _ =>
    obtain ⟨task, found, user⟩ := run.user
    rw [vm_reject (engine_reply_user answers run.current found user)] at go; contradiction
  | @pending _ acc _ _ _ _ _ _ _ _ _ _ _ call reply tail _ _ _ =>
    rcases (reply _ _ _ call).every answers with rej | ⟨z, u, step, run, solo, _⟩
    · rw [rej] at go; contradiction
    rw [go] at step; cases step
    have suffix := tail _ _ _ answers y u call go run
    obtain ⟨rest, final, endpoint⟩ := complete_prefix suffix (call.agrees.reply go) run solo
    have obsEq (xs : List (KernelState × Decision)) : callsObserved genericRecordReply xs = xs := by
      induction xs with
      | nil => rfl
      | cons r rs ih => exact congrArg (r :: ·) ih
    have mem : (x.machine, .reply answers) ∈ (acc ++ genericRecordReply x.machine (.reply answers)) ++ rest :=
      List.mem_append_left rest (List.mem_append_right acc (List.mem_cons_self ..))
    rcases endpoint with ⟨_, o, rs, _, _, _, _, hs, history⟩ | ⟨_, _, exit, _⟩
    · rw [history, List.nil_append, obsEq] at mem
      exact ⟨closePost_replies ready hfd hfile hs _ mem, call.pending.current⟩
    · exact exit.elim

private theorem stdioCloseInteriorPhysicalAndKernel {l entry start stack a args t}
    (ready : Close.TimerReady a) (hfd : a.fd = 4) (hfile : a.file = l.ports.tokenizer)
    (pre : stdioCloseSpec.pre a args start.machine.external)
    (enter : Thread.enterFn image "__stdio_close" args start.machine.external stack = some t)
    (ag : Agrees instrs.lifting start) (run : Running start l.tid t) (only : OnlyTask start.machine l.tid)
    (floor : 0x401000 + stdioCloseClosure.names.maxDepth + 8 ≤ (reg start.machine .rsp).toNat)
    (phys0 : Calls.AllocatorReplies.PhysicalFacts l start.machine) (kern0 : KernelFacts l start.machine)
    (eqn : atPrefix l entry = start.machine) :
    ∀ {now x}, AllocatorInterior l instrs entry start stack now x →
      Calls.AllocatorReplies.PhysicalFacts l x.machine ∧ KernelFacts l x.machine := by
  have q0 : CurrentQuiet start.machine.external := kern0.quiet.current
  have z0 : NoExternalZombie start.machine.external := by
    obtain ⟨_, _, one, _, _⟩ := kern0.staged; exact one.zombies
  let inv := stdioCloseInvocation l a ready hfd hfile stack (rsp start.machine)
  have states : ∀ {now x}, AllocatorInterior l instrs entry start stack now x → GenericWalkState inv x :=
    fun inside => stdioCloseWalkStates (l := l) (entry := entry) ready hfd hfile pre enter ag run only floor
      kern0.socketAbsent z0 q0 kern0.noKvm inside
  have walked : Walked stdioCloseClosure l entry start stack :=
    ⟨false, inv, rfl, rfl, rfl, fun inside =>
      ⟨⟨states inside, WalkedState.userPC stdioCloseClosure (states inside) inside.physical.2 rfl⟩, eqn⟩⟩
  intro now x inside
  induction inside with
  | entryState => exact ⟨phys0, kern0⟩
  | @step q x y d prev before go ih =>
    obtain ⟨physX, kernX⟩ := ih
    have stX := states prev
    cases d with
    | reply answers =>
      obtain ⟨hr, _⟩ := stdioCloseStateReplyPred stX go
      cases stX with
      | user _ runX _ _ _ _ _ _ =>
        obtain ⟨task, found, user⟩ := runX.user
        rw [vm_reject (engine_reply_user answers runX.current found user)] at go; contradiction
      | pending factsX _ call reply _ _ _ _ =>
        rcases (reply _ _ _ call).every answers with rej | ⟨z', u', step, run', _, _⟩
        · rw [rej] at go; contradiction
        rw [go] at step; cases step
        exact physicalAndKernel_of_closeReply call.pending factsX.quiet go run' hr physX kernX
    | run input =>
      cases stX with
      | @user source actual _ _ agX runX soloX factsX shiftX tailX activeX callersX =>
        have rel := running_relation agX runX
        have locActual : ExpiryLocal code actual.cursor.body := walked.runningLocal prev runX
        have locSource : ExpiryLocal code source.cursor.body := by rcases shiftX with ⟨_, _, rfl⟩; exact locActual
        cases tailX with
        | stop endAt =>
          obtain ⟨o, ret⟩ := inv.returned endAt
          obtain ⟨o', ret'⟩ := shiftX.returned locSource ret
          exact (before ⟨input, _, o', rfl, runX, ret'⟩).elim
        | step native tail' =>
          obtain ⟨u', next, _⟩ := shiftX.next locSource native
          obtain ⟨z', fired, run', ag'⟩ := instrs.run_step next agX runX input
          rw [go] at fired; cases fired
          have forms := stdioCloseWrites.cursor rel.boundary ((walked.location prev).running runX).fn
          have physY := physX.instruction forms agX runX ag' run' next
          have storeEq := thread_step_store next
          have pagesEq := threadNextPage next
          rw [rel.store, (running_relation ag' run').store] at storeEq pagesEq
          exact ⟨physY, Llama2c.Main.BuildTokenizerSampler.kernelOnMain kernX storeEq pagesEq⟩
        | call P keep inst siteOk ready every tail' =>
          have physical := shiftX.syscall (shiftX.boundary rel.boundary) inst siteOk
          obtain ⟨z', fired, _, phase, _, pend', _, _⟩ := agX.run_call instrs runX physical siteOk input
          rw [go] at fired; cases fired
          obtain ⟨t', e', ft', pe', _⟩ := pend'.entry
          exact ⟨physX.phase runX.current phase ⟨t', ft', .inr ⟨e', pe'⟩⟩,
            kernelAfterPhase_close kernX runX.current phase⟩
      | pending _ _ call _ _ _ _ _ =>
        rcases call.pending.any call.agrees (.run input) with rej | ⟨bad, _⟩ | ⟨_, bad⟩ |
          ⟨_, _, bad, _⟩ | ⟨_, bad, _⟩ | ⟨_, _, bad, _⟩ | ⟨_, bad, _⟩ <;>
          first | contradiction | (rw [go] at rej; contradiction)
    | trigger file answers =>
      have agX := walked.agrees prev
      rcases agX.trigger_every file answers with rej | ⟨opened, st, dl, tm, found, target, armed, fired, _⟩
      · rw [rej] at go; contradiction
      rw [fired] at go; cases go
      let e : Expiration := ⟨file, st, dl, tm⟩
      have arm : e.armed x.machine.external := ⟨opened, found, target, armed⟩
      exact ⟨⟨e.safe physX.safe arm, pipeFrameAfterExpiry dl tm physX.pipe found target,
        ⟨physX.space.regions, physX.space.ordered,
          ⟨physX.space.allocated.files, physX.space.allocated.mapped⟩⟩, physX.apart⟩,
        e.kernel kernX physX.safe arm⟩
    | schedule tid =>
      cases stX with
      | user agX runX soloX _ _ _ _ _ =>
        obtain ⟨task, found, user⟩ := runX.user
        by_cases htid : tid = l.tid
        · subst htid
          have hsch : (linuxUserVM image instrs.knows).step x (.schedule l.tid) = .next x [] :=
            agX.schedule_current runX.current found (.inl user)
          rw [hsch] at go; cases go; exact ⟨physX, kernX⟩
        · have absent : x.machine.external.task? tid = none := by
            cases hl : x.machine.external.task? tid with
            | none => rfl
            | some other => exact (htid (soloX _ _ hl)).elim
          rw [vm_reject (engine_schedule_absent absent)] at go; contradiction
      | pending _ _ call _ _ _ _ _ =>
        rcases call.pending.any call.agrees (.schedule tid) with rej | ⟨_, same⟩ | ⟨_, bad⟩ |
          ⟨_, _, bad, _⟩ | ⟨_, bad, _⟩ | ⟨_, _, bad, _⟩ | ⟨_, bad, _⟩ <;>
          first | contradiction | (rw [rej] at go; contradiction) | (rw [same] at go; cases go; exact ⟨physX, kernX⟩)
    | network id ev =>
      rw [vm_reject (engine_network_absent id ev ((walked.callFacts prev).socketAbsent id))] at go; contradiction
    | externalPipeEnd _ => exact (externalPipeEnd_ne_next go).elim
    | reapExternal pid =>
      rw [vm_reject (engine_reap_noExternalZombie pid (walked.callFacts prev).zombies)] at go; contradiction
    | resume tid ans =>
      cases stX with
      | user _ runX soloX _ _ _ _ _ =>
        obtain ⟨task, found, user⟩ := runX.user
        have rej := engine_resume_notBlocked (s := x.machine) (p := Machine.Profile.platform) tid ans (by
          intro other got e wait blocked
          obtain rfl := soloX tid other got
          rw [found] at got; cases got; rw [user] at blocked; contradiction)
        rw [vm_reject rej] at go; contradiction
      | pending _ _ call _ _ _ _ _ =>
        rcases call.pending.any call.agrees (.resume tid ans) with rej | ⟨bad, _⟩ | ⟨_, bad⟩ |
          ⟨_, _, bad, _⟩ | ⟨_, bad, _⟩ | ⟨_, _, bad, _⟩ | ⟨_, bad, _⟩ <;>
          first | contradiction | (rw [rej] at go; contradiction)

private theorem walkedNoAlloc {C : Musl.Stdio.Interior.Closure} {l ds x outer now z}
    (w : Walked C l ds x outer) (excl : ExcludesHeapEntries C)
    (inside : AllocatorInterior l instrs ds x outer now z) :
    NoAlloc l ds now := by
  have one : ∀ {q y}, AllocatorInterior l instrs ds x outer q y →
      (atPrefix l q).RIP ≠ 0x40639d ∧ (atPrefix l q).RIP ≠ 0x406040 := by
    intro q y ins
    cases w.location ins with
    | user run _ =>
      have hpc := (w.interiorPC ins).2 run
      have h := excl _ (atPrefix l q).RIP hpc
      exact ⟨h.1, h.2.1⟩
    | pending _ _ _ kpc =>
      have hk : (atPrefix l q).RIP = Machine.syscallEntry :=
        (congrArg (fun s : KernelState => s.RIP) ins.physical.2).trans kpc
      rw [hk]; exact ⟨by decide, by decide⟩
  induction inside with
  | entryState ex eqn =>
    intro q h1 h2
    have eq : q = ds := h2.eq_of_length_le h1.length_le
    rw [eq]; exact one (.entryState ex eqn)
  | @step prev x' y d prior before go ih =>
    intro q h1 h2
    by_cases le : q.length ≤ prev.length
    · exact ih q h1 (List.prefix_of_prefix_length_le h2 ⟨[d], rfl⟩ le)
    · have eq : q = prev ++ [d] := h2.eq_of_length_le (by simp; omega)
      rw [eq]; exact one (prior.step before go)

/-- Play Stage 2 (`__stdio_close` on fd 4) via `GenericScope` on `stdioCloseClosure`. -/
theorem stdioCloseToCut {l ds x outer a args t stop b}
    (ready : Close.TimerReady a) (hfd : a.fd = 4) (hfile : a.file = l.ports.tokenizer)
    (pre : stdioCloseSpec.pre a args x.machine.external)
    (enter : Thread.enterFn image "__stdio_close" args x.machine.external outer = some t)
    (ex : (Ladder.trace P l.initial ds).ending = .exhausted)
    (eqn : atPrefix l ds = x.machine)
    (ag : Agrees instrs.lifting x) (run : Running x l.tid t) (only : OnlyTask x.machine l.tid)
    (floor : 0x401000 + stdioCloseClosure.names.maxDepth + 8 ≤ (reg x.machine .rsp).toNat)
    (phys : Calls.AllocatorReplies.PhysicalFacts l x.machine) (kern : KernelFacts l x.machine)
    (resume : ∀ {p z acc u out},
      let q := ds ++ p
      AllocatorInterior l instrs ds x outer q z →
      NativeReplies l ds q acc →
      Agrees instrs.lifting z → Running z l.tid u →
      ReturnThread image outer out u → stdioCloseSpec.post a out acc →
      ∃ v, Thread.ret image outer out = .next v ∧
        ∀ i y,
          (linuxUserVM image instrs.knows).step z (.run i) = .next y [] →
          Agrees instrs.lifting y → Running y l.tid v → OnlyTask y.machine l.tid →
          (Ladder.trace P l.initial (q ++ [.run i])).ending = .exhausted →
          atPrefix l (q ++ [.run i]) = y.machine →
          out.store = y.machine.external →
          Calls.AllocatorReplies.PhysicalFacts l y.machine → KernelFacts l y.machine →
          WalkReceipts l (q ++ [.run i]) ds (q ++ [.run i]) →
          OrdinaryTravel.NoEntry l ds (q ++ [.run i]) →
          NoAlloc l ds q →
          IndexedToCut l .tokenizerBack stop (q ++ [.run i]) y.machine b) :
    IndexedToCut l .tokenizerBack stop ds x.machine
      (b + (29 + 1 + armedCount x.machine.external)) := by
  have q0 : CurrentQuiet x.machine.external := kern.quiet.current
  have z0 : NoExternalZombie x.machine.external := by obtain ⟨_, _, one, _, _⟩ := kern.staged; exact one.zombies
  let inv := stdioCloseInvocation l a ready hfd hfile outer (rsp x.machine)
  have states : ∀ {now y}, AllocatorInterior l instrs ds x outer now y → GenericWalkState inv y :=
    fun inside => stdioCloseWalkStates (l := l) (entry := ds) ready hfd hfile pre enter ag run only floor
      kern.socketAbsent z0 q0 kern.noKvm inside
  have walked : Walked stdioCloseClosure l ds x outer :=
    ⟨false, inv, rfl, rfl, rfl, fun inside =>
      ⟨⟨states inside, WalkedState.userPC stdioCloseClosure (states inside) inside.physical.2 rfl⟩, eqn⟩⟩
  have ranked : GenericRankedReturnLogged l ds x outer stdioCloseSpec a :=
    walked.rankedReturnLogged stdioCloseContract pre enter run only
      (fun _ _ h => h.elim) (closePost_expiryKeeps a)
  have physKern : ∀ {now y}, AllocatorInterior l instrs ds x outer now y →
      Calls.AllocatorReplies.PhysicalFacts l y.machine ∧ KernelFacts l y.machine := fun inside =>
    stdioCloseInteriorPhysicalAndKernel (entry := ds) ready hfd hfile pre enter ag run only floor phys kern eqn inside
  let scope : GenericScope stdioCloseClosure l .tokenizerBack stdioCloseSpec a ds x outer stop b := {
    walked := walked
    ranked := ranked
    returns := fun _ _ h => h.elim
    replyArmed := fun inside go => by
      have stX := states inside
      have hr := (stdioCloseStateReplyPred stX go).1
      cases stX with
      | user _ runX _ _ _ _ _ _ =>
        obtain ⟨task, found, user⟩ := runX.user
        rw [vm_reject (engine_reply_user _ runX.current found user)] at go; contradiction
      | pending factsX _ call _ _ _ _ _ =>
        exact closeReply_armed call.pending factsX.quiet go hr
    observed := fun {q x d y} inside go => by
      cases d with
      | run input => exact stdioCloseObserved walked inside go
      | reply answers =>
        obtain ⟨hr, hcur⟩ := stdioCloseStateReplyPred (states inside) go
        exact closeReply_observed hcur hr
      | _ => exact ⟨by simp [Composition.callAt], by simp [Composition.decodeAt]⟩
    safe := fun inside => (physKern inside).1.safe
    reads := fun inside => by
      have stX := states inside
      cases stX with
      | user _ runX _ _ _ _ _ _ =>
        obtain ⟨_, found, user⟩ := runX.user
        exact PendingReadOpen.of_user found user
      | pending _ _ call reply _ _ _ _ =>
        obtain ⟨answers, y, go⟩ := (reply _ _ _ call).some
        obtain ⟨⟨_, _, _, _, _, _, req, _, made, _⟩, _⟩ := stdioCloseStateReplyPred (states inside) go
        obtain rfl := (Prod.mk.inj req).1
        exact PendingReadOpen.of_madeCall_other made (by decide)
    calls := fun inside => by
      have stX := states inside
      cases stX with
      | user _ runX _ _ _ _ _ _ =>
        obtain ⟨_, found, user⟩ := runX.user
        exact PendingCallAllowed.of_user found user
      | pending _ _ call reply _ _ _ _ =>
        obtain ⟨answers, y, go⟩ := (reply _ _ _ call).some
        obtain ⟨⟨_, _, _, _, _, _, req, _, made, _, tty, _⟩, _⟩ := stdioCloseStateReplyPred (states inside) go
        obtain rfl := (Prod.mk.inj req).1
        refine PendingCallAllowed.of_madeCall made fun _ same => ?_
        subst same
        exact CallArgsOk.of_ttyArgsOk tty (by decide)
    sites := fun inside => stdioCloseClosure_sites walked inside
    resume := by
      intro q z acc u o inside hist agZ runZ ret post
      obtain ⟨p, rfl⟩ := Walked.prefix_of_interior inside
      obtain ⟨v, pop, cont⟩ := resume inside hist agZ runZ ret post
      refine ⟨v, pop, fun i y go ag' run' only' => ?_⟩
      obtain ⟨physZ, kernZ⟩ := physKern inside
      have inst := ret.step.trans pop
      have relZ := running_relation agZ runZ
      have forms := stdioCloseWrites.cursor relZ.boundary ((walked.location inside).running runZ).fn
      have physY := physZ.instruction forms agZ runZ ag' run' inst
      have storeEq := thread_step_store inst
      have pagesEq := threadNextPage inst
      rw [relZ.store, (running_relation ag' run').store] at storeEq pagesEq
      have kernY := Llama2c.Main.BuildTokenizerSampler.kernelOnMain kernZ storeEq pagesEq
      have next := rowPrefixNext inside.physical.1 (inside.physical.2.symm ▸ (step_next go).1)
      have outStore : o.store = y.machine.external := by
        obtain ⟨task, found, user⟩ := run'.user
        exact (LinuxUserProofs.VM.ret_store pop).symm.trans
          ((ag'.tasks l.tid _ run'.position).user found user).2.2.2.2.2
      exact cont i y go ag' run' only' next.1 next.2 outStore physY kernY
        (walked.walkReceipts_next_of_noEntry stdioCloseClosure_excludesHeap inside (.run i))
        (walked.noEntry_next stdioCloseClosure_excludesHeap inside (.run i))
        (walkedNoAlloc walked stdioCloseClosure_excludesHeap inside)
  }
  obtain ⟨u, entered, segment⟩ := stdioCloseBudget 0 a args x.machine.external (Nat.zero_le _) pre outer
  cases Option.some.inj (entered.symm.trans enter)
  obtain ⟨_, progress, _, initial⟩ := segment instrs.knows instrs.lifting l.tid run.current only _ ReplyHistory []
  exact scope.toCut (.entryState ex eqn) .start (.running ag run only (progress.callSteps _ [] _ initial))

/-! ### 3. Stage 5: `free(fp)` via `TableScope` + `Free.fileFreePagesSpec` -/

private theorem freeInteriorNoAlloc {l ds x stack now z}
    (pcs : FreeInteriorPC l ds x stack)
    (inside : AllocatorInterior l instrs ds x stack now z) :
    NoAlloc l ds now := by
  have excl : FreePCExclusion l ds x stack := FreePCExclusion.ofInterior pcs
  have one : ∀ {q y}, AllocatorInterior l instrs ds x stack q y →
      (atPrefix l q).RIP ≠ 0x40639d ∧ (atPrefix l q).RIP ≠ 0x406040 := by
    intro q y ins
    cases loc : (pcs ins).1 with
    | user run _ =>
      exact ⟨fun eq => excl ins _ (by decide) ⟨⟨q, ins.physical.1, rfl⟩,
                ins.physical.2 ▸ run.current, ins.physical.2 ▸ run.user, eq⟩,
             fun eq => excl ins _ (by decide) ⟨⟨q, ins.physical.1, rfl⟩,
                ins.physical.2 ▸ run.current, ins.physical.2 ▸ run.user, eq⟩⟩
    | pending _ _ _ kpc =>
      have hk : (atPrefix l q).RIP = Machine.syscallEntry :=
        (congrArg (fun s : KernelState => s.RIP) ins.physical.2).trans kpc
      rw [hk]; exact ⟨by decide, by decide⟩
  induction inside with
  | entryState ex eqn =>
    intro q h1 h2
    have eq : q = ds := h2.eq_of_length_le h1.length_le
    rw [eq]; exact one (.entryState ex eqn)
  | @step prev x' y d prior before go ih =>
    intro q h1 h2
    by_cases le : q.length ≤ prev.length
    · exact ih q h1 (List.prefix_of_prefix_length_le h2 ⟨[d], rfl⟩ le)
    · have eq : q = prev ++ [d] := h2.eq_of_length_le (by simp; omega)
      rw [eq]; exact one (prior.step before go)

/-- Run Stage 5 (`free(fp)` → `fclose` b22 `0x4084d5`) via `TableScope` on
    `Free.fileFreePagesSpec (FileHeap.rule l.tid)`, delivering `FileFreeBytes`,
    `RetiredPages`, `HeapPost`, `Released`, `HeapAt`, `WalkReceipts`, `NoAlloc`,
    `PhysicalFacts`, and `KernelFacts` with zero `MappedOwner` requirement. -/
theorem tokFileFreeToCutOfBudget {l : Launch} {ds x s hc t stop b}
    (budget : FilePageBudget (FileHeap.rule l.tid))
    (pre : (Free.fileFreePagesSpec (FileHeap.rule l.tid)).pre hc hc.call.args x.machine.external)
    (envEq : hc.E = heapEnv l)
    (retPC : hc.call.ret = Fclose.Hook.file.pc)
    (enter : Thread.enterFn image "free" hc.call.args x.machine.external
      (Fclose.frame 22 Fclose.Hook.file.pc :: s) = some t)
    (ex : (Ladder.trace P l.initial ds).ending = .exhausted)
    (eqn : atPrefix l ds = x.machine)
    (ag : Agrees instrs.lifting x) (run : Running x l.tid t) (only : OnlyTask x.machine l.tid)
    (floor : 0x401100 ≤ (reg x.machine .rsp).toNat)
    (roomSp : (reg x.machine .rsp).toNat + 8 < 2 ^ 64)
    (top : hc.call.rsp.toNat + 8 ≤ AddressSpace.userAddressLimit)
    (heap0 : HeapAt l ds hc.H)
    (phys0 : Calls.AllocatorReplies.PhysicalFacts l x.machine) (kern0 : KernelFacts l x.machine)
    (resume : ∀ {now y o rs K},
      ds <+: now → (Ladder.trace P l.initial now).ending = .exhausted →
      atPrefix l now = y.machine →
      Agrees instrs.lifting y →
      Running y l.tid (Fclose.block 22 Fn.fclose.b22 o.values o.store s) →
      OnlyTask y.machine l.tid →
      o.store = y.machine.external →
      Calls.AllocatorReplies.PhysicalFacts l y.machine → KernelFacts l y.machine →
      WalkReceipts l now ds now → Released l ds now hc.H K → HeapAt l now K →
      NoAlloc l ds now →
      (Free.fileFreePagesSpec (FileHeap.rule l.tid)).post hc o rs →
      HeapPost hc o K freeScratch none →
      K.allocs = hc.H.allocs.filter (·.1 != Llama2c.word hc.call.args 7) →
      K.dataPages = hc.H.dataPages →
      BytesKept hc.call.mem o.store K.allocs →
      (∀ p n, FileHeap.owns K o.store p n ↔
        FileHeap.owns hc.H hc.call.mem p n ∧ p ≠ Llama2c.word hc.call.args 7) →
      IndexedToCut l .tokenizerBack stop now y.machine b) :
    IndexedToCut l .tokenizerBack stop ds x.machine
      (b + ((1 + (65275 + Free.mappedBudget)) + 1 + armedCount x.machine.external)) := by
  let stack := Fclose.frame 22 Fclose.Hook.file.pc :: s
  let rule := FileHeap.rule l.tid
  have sockets : ∀ id, x.machine.external.socket? id = none := kern0.socketAbsent
  have zombies : NoExternalZombie x.machine.external := by
    obtain ⟨_, _, one, _, _⟩ := kern0.staged; exact one.zombies
  have preFree : (freeSpec rule).pre hc hc.call.args x.machine.external :=
    ⟨pre.1, pre.2.1.imp id (fun h => ⟨1264, h⟩), pre.2.2⟩
  have walked := Llama2c.Main.Cleanup.freeWalked rule l ds x stack hc _ t preFree enter ag run only floor sockets zombies
  have bounds := free_observedInteriorFacts rule l ds x stack hc _ t preFree enter ag run only floor sockets zombies
  have pcs : FreeInteriorPC l ds x stack := free_interiorPC rule l ds x stack hc _ t preFree enter ag run only floor sockets zombies
  have wrapper : WrapperIdentity 0x406127 l ds x stack :=
    free_wrapperIdentity rule l ds x stack hc _ t preFree enter ag run only floor sockets zombies
  have ranked := free_file_pages_rankedReturn_of_libc rule budget l ds x stack hc _ t pre enter ag run only floor sockets zombies
  have excl : FreePCExclusion l ds x stack := FreePCExclusion.ofInterior pcs
  have pcStart : Thread.pc image t = some 0x406127 := by
    have e : Thread.enterFn image "free" hc.call.args x.machine.external stack =
        some ⟨"free", 0, 0, ⟨hc.call.args, Fn.free.b0 place_free, x.machine.external⟩, stack⟩ := by
      rw [Thread.enterFn_of_func lookupFree]; rfl
    cases Option.some.inj (enter.symm.trans e); rfl
  have ripStart : x.machine.RIP = 0x406127 := ripOfPc ag run pcStart
  have spStart : reg x.machine .rsp = hc.call.rsp := by
    have e : Thread.enterFn image "free" hc.call.args x.machine.external stack =
        some ⟨"free", 0, 0, ⟨hc.call.args, Fn.free.b0 place_free, x.machine.external⟩, stack⟩ := by
      rw [Thread.enterFn_of_func lookupFree]; rfl
    cases Option.some.inj (enter.symm.trans e)
    have liveSp4 : (4, 4) ∈ entryMap (Fn.free.live 0) := by decide +kernel
    have val := ((Composition.CallLegs.runningAt ag run).2.at_knows 4 4 liveSp4).2
    exact (congrArg (Value.get 64) val).symm
  have wordStart : Composition.Word (atPrefix l ds) (reg (atPrefix l ds) .rsp) 8 Fclose.Hook.file.pc.toNat := by
    rw [eqn, spStart]
    have rd : Readable x.machine.external hc.call.rsp 8 := pre.1.holds.2 ▸ pre.1.ret.1
    have val : memLoad x.machine.external hc.call.rsp 64 = Fclose.Hook.file.pc := by
      rw [pre.1.holds.2]; exact retPC
    exact Llama2c.Main.BuildTokenizerSampler.wordOfLoad rd (by decide) top val
  have orig : FreeEntryAt l Fclose.Hook.file.pc ds ds :=
    ⟨⟨⟨ds, ex, rfl⟩, eqn ▸ run.current, eqn ▸ run.user, eqn ▸ ripStart⟩, rfl, wordStart⟩
  let scope : TableScope l (Free.fileFreePagesSpec rule) hc ds x stack stop b := {
    walked := walked
    forms := bounds.observed
    ranked := ranked
    returns := fun _ _ bad => bad.elim
    safe := fun inside => (Calls.AllocatorReplies.interiorFacts Llama2c.Main.BuildTokenizerSampler.WriteForms.freeWrites walked (fun h => (pcs h).1) phys0 inside).safe
    sites := fun inside => FreePCExclusion.sites excl inside
    resume := by
      intro q z acc u o inside hist agZ runZ ret post
      obtain ⟨_, K, hp, filt, keptB⟩ := post.1
      have pop : Thread.ret image stack o = .next (Fclose.block 22 Fn.fclose.b22 o.values o.store s) := by
        have tag : o.tag = some ⟨64, Fclose.Hook.file.pc⟩ :=
          hp.returns.1.trans (congrArg (fun p => some (⟨64, p⟩ : Value)) retPC)
        rw [Thread.ret_call_of_accepts (guard := some ⟨64, Fclose.Hook.file.pc⟩) (by rw [tag]; decide),
          Thread.enter_of_func Fclose.lookup]
        rfl
      refine ⟨_, pop, fun i y go agY runY onlyY => ?_⟩
      have srcPhys := Calls.AllocatorReplies.interiorFacts Llama2c.Main.BuildTokenizerSampler.WriteForms.freeWrites walked (fun h => (pcs h).1) phys0 inside
      have inst := ret.step.trans pop
      have forms := Llama2c.Main.BuildTokenizerSampler.WriteForms.freeWrites.cursor (running_relation agZ runZ).boundary ((pcs inside).1.running runZ).fn
      have physY := srcPhys.instruction forms agZ runZ agY runY inst
      have next := rowPrefixNext inside.physical.1 (inside.physical.2.symm ▸ (step_next go).1)
      have stateY : atPrefix l (q ++ [.run i]) = y.machine := next.2
      have outStore : o.store = y.machine.external := by
        obtain ⟨task, found, user⟩ := runY.user
        exact (LinuxUserProofs.VM.ret_store pop).symm.trans
          ((agY.tasks l.tid _ runY.position).user found user).2.2.2.2.2
      have kernY : KernelFacts l y.machine :=
        kernelAfterHeap kern0 run.current pre.1.inv.1 envEq pre.1.holds.2.symm outStore.symm hp
      have flogZ := FreeLog.ofInterior orig bounds.stackBound (eqn ▸ roomSp)
        (fun ins pub => FreeEntryAt.ofWrapper orig excl wrapper ins pub) inside
      have flogY := flogZ.step (.run i) orig (freeBeforePop bounds.stackBound (eqn ▸ roomSp) inside)
        (FreeEntryAt.ofWrapper orig excl wrapper inside)
      have ripY : y.machine.RIP = Fclose.Hook.file.pc := ripOfPc agY runY rfl
      have atPcY : AtPC l (atPrefix l (q ++ [.run i])) Fclose.Hook.file.pc :=
        ⟨⟨q ++ [.run i], next.1, rfl⟩, stateY ▸ runY.current, stateY ▸ runY.user, stateY ▸ ripY⟩
      have liveB22 : (4, 4) ∈ entryMap (Fn.fclose.live 22) := by decide +kernel
      have spY : reg y.machine .rsp = Llama2c.word o.values 4 := by
        have val := ((Composition.CallLegs.runningAt agY runY).2.at_knows 4 4 liveB22).2
        exact (congrArg (Value.get 64) val).symm
      have popSp : reg (atPrefix l (q ++ [.run i])) .rsp = reg (atPrefix l ds) .rsp + 8 := by
        rw [stateY, spY, hp.returns.2.1, eqn, spStart]
      have savedEq : memLoad (atPrefix l ds).external (reg (atPrefix l ds) .rsp) 64 = Fclose.Hook.file.pc :=
        Llama2c.Main.Cleanup.Epilogue.loadSaved orig.word_
      have popY : Llama2c.Main.BuildTokenizerSampler.poppedAt l ds (q ++ [.run i]) :=
        ⟨popSp, (stateY ▸ ripY).trans savedEq.symm⟩
      have wrY : WalkReceipts l (q ++ [.run i]) ds (q ++ [.run i]) := flogY.seal orig atPcY popY next.1
      have hpreQ : ds <+: q := Walked.prefix_of_interior inside
      have hpreY : ds <+: q ++ [Decision.run i] := hpreQ.trans ⟨[Decision.run i], rfl⟩
      have ltLen : ds.length < (q ++ [Decision.run i]).length := by
        have := hpreQ.length_le; simp; omega
      have retCall : ReturnedCall l ds (q ++ [.run i]) none := flogY.first_.close ltLen next.1 atPcY popY
      have invY : HeapInv (heapEnv l) (atPrefix l (q ++ [.run i])).external K := by
        rw [stateY, ← outStore, ← envEq]; exact hp.inv
      have relY : Released l ds (q ++ [.run i]) hc.H K :=
        ⟨retCall, popY.2, invY, hp.dataBase, hp.charge⟩
      have heapY : HeapAt l (q ++ [.run i]) K := relY.heap heap0
      have noAQ : NoAlloc l ds q := freeInteriorNoAlloc pcs inside
      have noAY : NoAlloc l ds (q ++ [.run i]) := by
        intro r h1 h2
        by_cases le : r.length ≤ q.length
        · exact noAQ r h1 (List.prefix_of_prefix_length_le h2 ⟨[.run i], rfl⟩ le)
        · have eq : r = q ++ [.run i] := h2.eq_of_length_le (by simp; omega)
          rw [eq, stateY, ripY]; exact ⟨by decide, by decide⟩
      have owns : ∀ p n, FileHeap.owns K o.store p n ↔
          FileHeap.owns hc.H hc.call.mem p n ∧ p ≠ Llama2c.word hc.call.args 7 := by
        intro p n
        change (p, n) ∈ K.allocs ↔ (p, n) ∈ hc.H.allocs ∧ p ≠ Llama2c.word hc.call.args 7
        rw [filt, List.mem_filter, bne_iff_ne]
      exact resume hpreY next.1 next.2 agY runY onlyY outStore physY kernY wrY relY heapY noAY
        post hp filt hp.charge keptB owns
  }
  obtain ⟨u, entered, segment⟩ := Mallocng.free_file_pages_budget_of_libc rule budget 0 hc hc.call.args x.machine.external (Nat.zero_le _) pre stack
  cases Option.some.inj (entered.symm.trans enter)
  obtain ⟨_, progress, _, initial⟩ := segment instrs.knows instrs.lifting l.tid run.current only _ ReplyHistory []
  exact scope.toCut (.entryState ex eqn) .start (.running ag run only (progress.callSteps _ [] _ initial))

/-! ### 4. Pre-free byte preservation (Stages 1–4b) and composed `tokFcloseCallToCutOfBudget` -/

private theorem keptBytes_offHeap {m k : KernelData} {W : List Range}
    (fr : KeptBytes m k W) {x : BitVec 64} (low : x.toNat < Memory.userLimit)
    (inj : AllInjective m)
    (out : ∀ r ∈ W, r.1.toNat + r.2 ≤ Memory.userLimit ∧ (x.toNat < r.1.toNat ∨ r.1.toNat + r.2 ≤ x.toNat)) :
    memByte k x = memByte m x := by
  apply fr.bytes x low
  intro r hr
  obtain ⟨rlow, disj⟩ := out r hr
  exact inj.apart (Nat.succ_le_of_lt low) rlow (by
    rcases disj with h | h
    · exact .inl (by dsimp only; omega)
    · exact .inr h)

/-- Complete postcondition delivered by `tokFcloseCallToCutOfBudget` upon returning from
    `fclose(fp)` to `build_tokenizer` block 21 (`0x4044db`). -/
structure TokFclosePost (l : Launch) (ds0 : List Decision) (J : HeapState)
    (a : Fclose.Context) (ds1 : List Decision) (y1 : State image)
    (K : HeapState) (out : Fclose.Out) : Type where
  prefix_ : ds0 <+: ds1
  exhausted : (Ladder.trace P l.initial ds1).ending = .exhausted
  state : atPrefix l ds1 = y1.machine
  agrees : Agrees instrs.lifting y1
  running : Running y1 l.tid (Build.block 21 Fn.build_tokenizer.b21 out.values y1.machine.external entryStack)
  only : OnlyTask y1.machine l.tid
  store : out.store = y1.machine.external
  physical : Calls.AllocatorReplies.PhysicalFacts l y1.machine
  kernel : KernelFacts l y1.machine
  walk : WalkReceipts l ds1 ds0 ds1
  noAlloc : NoAlloc l ds0 ds1
  heap : HeapAt l ds1 K
  dataPages : K.dataPages = J.dataPages
  returns : a.caller.Returns out
  df : out.values[22].get 1 = 0
  result : Llama2c.word out.values 0 = 0
  width3 : out.values[3].width = 64
  allocs : K.allocs = J.allocs.filter (·.1 != Fclose.fp a.caller)
  owns : ∀ p n, FileHeap.owns K y1.machine.external p n ↔
    FileHeap.owns J a.caller.mem p n ∧ p ≠ Fclose.fp a.caller
  headZero : memLoad y1.machine.external ListAdd.head 64 = 0
  closedFd : y1.machine.external.currentFileTable? = a.caller.mem.currentFileTable?.map (·.erase 4)
  keptAllocs : BytesKept a.caller.mem y1.machine.external K.allocs
  freeCall : Mallocng.HeapCall
  freeOut : Fclose.Out
  freeEnv : freeCall.E = heapEnv l
  freeHeap : freeCall.H = J
  freeTp : freeCall.tp = 0x418078
  freeSp : freeCall.call.rsp = a.caller.rsp - 32
  freeKeep : freeCall.keep = Llama2c.ReadCheckpoint.closeKeep a.caller.rsp 1112
  freePost : HeapPost freeCall freeOut K freeScratch none
  freeBytes : Free.FileFreeBytes freeCall freeOut.store
  retired : Free.RetiredPages freeCall.call.mem freeOut.store
  timesAfterFree : TimersExpired freeOut.store y1.machine.external
  preFreeQueues : ∀ id ∈ [l.ports.source, l.ports.sink],
    freeCall.call.mem.pipe? id = a.caller.mem.pipe? id
  queues : ∀ id ∈ [l.ports.source, l.ports.sink],
    y1.machine.external.pipe? id = a.caller.mem.pipe? id
  modelDescriptor : DescriptorIs a.caller.mem 3 (.file l.ports.model) →
    DescriptorIs y1.machine.external 3 (.file l.ports.model)
  /-- Main's base is 88 bytes above the caller RSP at fclose entry. -/
  modelMapping : MappedModel l K y1.machine.external (modelBase a.caller.mem (a.caller.rsp + 88))
  /-- The five argv bytes retained by main's sampler keep list. -/
  argvAfter : let q := memLoad a.caller.mem ((a.caller.rsp + 88) + 8) 64
    (∀ r ∈ K.regions, NumDisjoint (q, 5) r.range) ∧ Readable y1.machine.external q 5
  preFreeSpace : Memory.space freeCall.call.mem = Memory.space a.caller.mem
  preFreeFiles : freeCall.call.mem.fileSystem = a.caller.mem.fileSystem
  preFreeBytes : ∀ x : BitVec 64, x.toNat < Memory.userLimit →
    OffHeap J J x.toNat →
    OutsideAll [(a.caller.rsp - 56, 56), (ListAdd.head, 8)] x.toNat →
    memByte freeCall.call.mem x = memByte a.caller.mem x

/-- Launch-uniform budget for the 6-stage `fclose(fp)` interior (sums with
    `CloseSpan.closeWalk` and `CloseSpan.epilogueWalk` to `Parts.TokenizerBack.backCost`). -/
noncomputable def tokFcloseCost (l : Launch) : Nat :=
  65406 + Free.mappedBudget + 7 * armedCount l.initial.external

private theorem timerPipeTable {a b : KernelData} (h : TimersExpired a b) : b.pipes = a.pipes := by
  induction h with | refl => rfl | expire _ _ _ _ _ ih => exact ih

private theorem storedDescriptor {a b W fd target} (h : KeptBytes a b W)
    (d : DescriptorIs a fd target) : DescriptorIs b fd target := by
  obtain ⟨_, eq⟩ := h.eq
  obtain ⟨tab, e, f, ht, he, hf, hd⟩ := d
  rw [eq]
  exact ⟨tab, e, f, ht, he, hf, hd⟩

private theorem preFreePhysical {l : Launch} {c : Call} {J : HeapState}
    {innerF cb : Call} {mid : Fflush.Out} {rs : List (KernelState × Decision)}
    {w21 : Regs} {innerFile : Call} {mFree : KernelData}
    (a : Fclose.Context) (ha : a = tokFcloseContext l c J)
    (ready : Fclose.Timer.Ready a)
    (inv0 : HeapInv (heapEnv l) c.mem J)
    (inj0 : AllInjective c.mem)
    (roomSp : 56 ≤ c.rsp.toNat ∧ c.rsp.toNat < Memory.userLimit)
    (childF : Fclose.Child c innerF (Fclose.pushed c) Fclose.flushPC)
    (childC : Fclose.Child c cb (Fflush.emptyStore innerF) Fclose.closePC)
    (closePost : Close.timerSpec.post (a.cb cb) mid rs)
    (argsFile : Fclose.HookArgs .file c (a.beforeFree mid) w21 innerFile)
    (timesEnd : TimersExpired innerFile.mem mFree) :
    Memory.space mFree = Memory.space c.mem ∧
    (∀ id q, mFree.pipe? id = some q → c.mem.pipe? id = some q) ∧
    (DescriptorIs c.mem 3 (.file l.ports.model) → DescriptorIs mFree 3 (.file l.ports.model)) ∧
    mFree.fileSystem = c.mem.fileSystem ∧
    mFree.currentFileTable? = c.mem.currentFileTable?.map (·.erase 4) ∧
    (∀ x : BitVec 64, x.toNat < Memory.userLimit → OffHeap J J x.toNat →
      OutsideAll [(c.rsp - 56, 56), (ListAdd.head, 8)] x.toNat →
      memByte mFree x = memByte c.mem x) ∧
    (∀ p n, (p, n) ∈ J.allocs → p ≠ Fclose.fp c →
      FileHeap.Foreign (heapEnv l) (c.rsp - 56) 56 →
      FileHeap.Foreign (heapEnv l) ListAdd.head 8 →
      ∀ i < n, memByte mFree (p + BitVec.ofNat 64 i) = memByte c.mem (p + BitVec.ofNat 64 i)) := by
  subst ha
  -- Step 1: c.mem → Fclose.pushed c → innerF.mem → Fflush.emptyStore innerF → cb.mem
  have frPush := Fflush.pushFrame c
  have frCallF : KeptBytes (Fclose.pushed c) innerF.mem [(Fclose.childSlot c, 8)] := by
    rw [childF.mem]; exact KeptBytes.store ..
  have frFlush : KeptBytes innerF.mem (Fflush.emptyStore innerF) (Fflush.emptyWrites innerF) :=
    (Fflush.pushFrame innerF).trans (Fflush.clearFrame _ _)
  have frCallC : KeptBytes (Fflush.emptyStore innerF) cb.mem [(Fclose.childSlot c, 8)] := by
    rw [childC.mem]; exact KeptBytes.store ..
  have frPreClose := ((frPush.trans frCallF).trans frFlush).trans frCallC
  -- Step 2: cb.mem → mid.store (via Close.timerSpec.post)
  obtain ⟨start, nominal, el1, core, el2, eqMid⟩ := closePost
  obtain ⟨_, _, before, ans, tid, args, kClose, mClose, _, hcur, hph1, _, harg, _, hout, hph2,
    htab, _, hfs, hsp, hbk, hst, _, _⟩ := core
  have frSpill := Close.spillFrame cb
  obtain ⟨_, eqSpill⟩ := frSpill.eq
  have spClose0 : Memory.space cb.mem = Memory.space c.mem := frPreClose.space
  have spSpill : Memory.space (Close.saved cb) = Memory.space cb.mem := frSpill.space
  have fsSpill : (Close.saved cb).fileSystem = cb.mem.fileSystem := by rw [eqSpill]
  have ftSpill : (Close.saved cb).currentFileTable? = cb.mem.currentFileTable? := by rw [eqSpill]; rfl
  have first := hph1.current.symm.trans hcur
  have memPh1 := hph1.memory first
  have memEl1 := el1.memory
  have memEl2 := el2.memory
  have frReply : KeptBytes mClose nominal.store [(cb.rsp - 16, 8)] := by
    rw [hst]; exact KeptBytes.store ..
  have spMid : Memory.space mid.store = Memory.space cb.mem := by
    have h1 : Memory.space mid.store = Memory.space nominal.store := timers_space el2
    have h2 : Memory.space nominal.store = Memory.space mClose := frReply.space
    have h3 : Memory.space mClose = Memory.space before.external := congrArg (·.getD {}) hsp
    have h4 : Memory.space before.external = Memory.space (Close.saved cb) :=
      congrArg (·.getD {}) (memPh1.1.trans memEl1.1)
    exact h1.trans (h2.trans (h3.trans (h4.trans spSpill)))
  have fsMid : mid.store.fileSystem = cb.mem.fileSystem := by
    have h1 := timers_fileSystem el2
    obtain ⟨_, eqR⟩ := frReply.eq
    have h2 : nominal.store.fileSystem = mClose.fileSystem := by rw [eqR]
    have h4 : before.external.fileSystem = start.fileSystem := by obtain ⟨_, _, _, _, _, he⟩ := hph1; rw [he]; rfl
    have h5 := timers_fileSystem el1
    exact h1.trans (h2.trans (hfs.trans (h4.trans (h5.trans fsSpill))))
  have ftMid : mid.store.currentFileTable? = cb.mem.currentFileTable?.map (·.erase 4) := by
    have h1 := timers_currentFileTable el2
    obtain ⟨_, eqR⟩ := frReply.eq
    have h2 : nominal.store.currentFileTable? = mClose.currentFileTable? := by rw [eqR]; rfl
    have h4 : before.external.currentFileTable? = (Close.saved cb).currentFileTable? :=
      (Close.phase_table hph1 first).trans (timers_currentFileTable el1)
    have hfd4 : ((tokFcloseContext l c J).cb cb).fd.toNat = 4 := rfl
    rw [hfd4] at htab
    exact h1.trans (h2.trans (htab.trans (congrArg (Option.map (·.erase 4)) (h4.trans ftSpill))))
  -- Step 3: mid.store → a.beforeFree mid → innerFile.mem → mFree
  have frUnlist : KeptBytes mid.store (Fclose.unlistStore c mid.store) [(Fclose.childSlot c, 8)] :=
    KeptBytes.store ..
  have frLock : KeptBytes (Fclose.unlistStore c mid.store) (Fclose.locked c mid.store)
      [(Fclose.childSlot c, 8), (Fclose.childSlot c - 16, 8)] :=
    (KeptBytes.store ..).trans (KeptBytes.store ..)
  have frUnlink : KeptBytes (Fclose.locked c mid.store)
      (Fclose.removed c mid.store 0 0 (Fclose.fp c)) [(ListAdd.head, 8)] := by
    unfold Fclose.removed Fclose.unlinked Fclose.neighbor
    simp only [ite_true]
    exact KeptBytes.store ..
  have frUnlock : KeptBytes (Fclose.removed c mid.store 0 0 (Fclose.fp c))
      (Fclose.unlocked c mid.store 0 0 (Fclose.fp c)) [(Fclose.childSlot c, 8)] :=
    KeptBytes.store ..
  have frDrop : KeptBytes (Fclose.unlocked c mid.store 0 0 (Fclose.fp c))
      (Fclose.dropped c mid.store 0 0 (Fclose.fp c)) [(Fclose.childSlot c, 8)] :=
    KeptBytes.store ..
  have frFile : KeptBytes (Fclose.dropped c mid.store 0 0 (Fclose.fp c)) innerFile.mem [(Fclose.childSlot c, 8)] := by
    rw [argsFile.store]; exact KeptBytes.store ..
  have frPostClose := ((((frUnlist.trans frLock).trans frUnlink).trans frUnlock).trans frDrop).trans frFile
  have spAll : Memory.space mFree = Memory.space c.mem :=
    (timers_space timesEnd).trans (frPostClose.space.trans (spMid.trans spClose0))
  have fsAll : mFree.fileSystem = c.mem.fileSystem := by
    obtain ⟨_, eqP⟩ := frPostClose.eq
    obtain ⟨_, eq0⟩ := frPreClose.eq
    have hP : innerFile.mem.fileSystem = mid.store.fileSystem := by rw [eqP]
    have h0 : cb.mem.fileSystem = c.mem.fileSystem := by rw [eq0]
    exact (timers_fileSystem timesEnd).trans (hP.trans (fsMid.trans h0))
  have ftAll : mFree.currentFileTable? = c.mem.currentFileTable?.map (·.erase 4) := by
    obtain ⟨_, eqP⟩ := frPostClose.eq
    obtain ⟨_, eq0⟩ := frPreClose.eq
    have hP : innerFile.mem.currentFileTable? = mid.store.currentFileTable? := by rw [eqP]; rfl
    have h0 : cb.mem.currentFileTable? = c.mem.currentFileTable? := by rw [eq0]; rfl
    exact (timers_currentFileTable timesEnd).trans
      (hP.trans (ftMid.trans (congrArg (Option.map (·.erase 4)) h0)))
  -- Stack write containment helper: every pre-free stack write lies inside `(c.rsp - 56, 56)`.
  have rsp56 : (c.rsp - 56).toNat = c.rsp.toNat - 56 := ProvableZdr.Llama2c.rsp_sub_toNat roomSp.1
  have subStack : ∀ k n, k ≤ 56 → n ≤ k →
      (c.rsp - BitVec.ofNat 64 k).toNat + n ≤ Memory.userLimit ∧
      (c.rsp - 56).toNat ≤ (c.rsp - BitVec.ofNat 64 k).toNat ∧
      (c.rsp - BitVec.ofNat 64 k).toNat + n ≤ (c.rsp - 56).toNat + 56 := by
    intro k n hk hn
    have eqk : (c.rsp - BitVec.ofNat 64 k).toNat = c.rsp.toNat - k := ProvableZdr.Llama2c.rsp_sub_toNat (by omega)
    rw [eqk, rsp56]; omega
  -- Helper: byte preservation across `[c.mem → cb.mem → mid.store → innerFile.mem → mFree]` for any
  -- byte `x` (`x.toNat < userLimit`) disjoint from `(c.rsp - 56, 56)`, `(ListAdd.head, 8)`, and `(fp, 1264)`.
  have bytePres : ∀ (x : BitVec 64), x.toNat < Memory.userLimit →
      (x.toNat < (c.rsp - 56).toNat ∨ (c.rsp - 56).toNat + 56 ≤ x.toNat) →
      (x.toNat < ListAdd.head.toNat ∨ ListAdd.head.toNat + 8 ≤ x.toNat) →
      (x.toNat < (Fclose.fp c).toNat ∨ (Fclose.fp c).toNat + allocationBytes ≤ x.toNat) →
      memByte mFree x = memByte c.mem x := by
    intro x xLow outSp outHd outFp
    have hSlot : ∀ i : Fflush.Slot, i.val ∈ [1, 2, 3, 4] →
        (slot c i).toNat + 8 ≤ Memory.userLimit ∧ (x.toNat < (slot c i).toNat ∨ (slot c i).toNat + 8 ≤ x.toNat) := by
      intro i hi
      have hsub : slot c i = c.rsp - BitVec.ofNat 64 (8 * i.val) := by
        unfold slot; rcases i with ⟨v, hv⟩; dsimp only
      have hk : 8 * i.val ≤ 56 := by simp at hi; omega
      have hn : 8 ≤ 8 * i.val := by simp at hi; omega
      have h := subStack (8 * i.val) 8 hk hn
      rw [hsub]; refine ⟨h.1, ?_⟩
      rcases outSp with h1 | h1
      · exact .inl (by omega)
      · exact .inr (by omega)
    have hChildSlot : (Fclose.childSlot c).toNat + 8 ≤ Memory.userLimit ∧
        (x.toNat < (Fclose.childSlot c).toNat ∨ (Fclose.childSlot c).toNat + 8 ≤ x.toNat) :=
      hSlot 4 (by decide)
    have hChildSub16 : (Fclose.childSlot c - 16).toNat + 8 ≤ Memory.userLimit ∧
        (x.toNat < (Fclose.childSlot c - 16).toNat ∨ (Fclose.childSlot c - 16).toNat + 8 ≤ x.toNat) := by
      have eq : Fclose.childSlot c - 16 = c.rsp - BitVec.ofNat 64 48 := by
        unfold Fclose.childSlot Fflush.childSlot slot; dsimp; bv_omega
      rw [eq]; have h := subStack 48 8 (by decide) (by decide)
      refine ⟨h.1, ?_⟩
      rcases outSp with h1 | h1
      · exact .inl (by omega)
      · exact .inr (by omega)
    have hCbSub16 : (cb.rsp - 16).toNat + 8 ≤ Memory.userLimit ∧
        (x.toNat < (cb.rsp - 16).toNat ∨ (cb.rsp - 16).toNat + 8 ≤ x.toNat) := by
      rw [childC.sp]; exact hChildSub16
    have hInnerSpill : ∀ i : Fflush.Slot, i.val ∈ [1, 2, 3] →
        (slot innerF i).toNat + 8 ≤ Memory.userLimit ∧
        (x.toNat < (slot innerF i).toNat ∨ (slot innerF i).toNat + 8 ≤ x.toNat) := by
      intro i hi
      have eq : slot innerF i = c.rsp - BitVec.ofNat 64 (32 + 8 * i.val) := by
        unfold slot; rw [childF.sp]; unfold Fclose.childSlot Fflush.childSlot slot; rcases i with ⟨v, hv⟩; dsimp at *
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl <;> bv_omega
      have hk : 32 + 8 * i.val ≤ 56 := by simp at hi; omega
      have hn : 8 ≤ 32 + 8 * i.val := by omega
      have h := subStack (32 + 8 * i.val) 8 hk hn
      rw [eq]; refine ⟨h.1, ?_⟩
      rcases outSp with h1 | h1
      · exact .inl (by omega)
      · exact .inr (by omega)
    have ownedFp : FileHeap.owns J c.mem (Fclose.fp c) allocationBytes := ready.owned
    have fpBound : (Fclose.fp c).toNat + allocationBytes ≤ Memory.userLimit :=
      (FileHeap.allocationAccess inv0 ownedFp).1.1
    have hAB : allocationBytes = 1264 := rfl
    have hClear : ∀ r ∈ Fflush.clearWrites (Fclose.fp c),
        r.1.toNat + r.2 ≤ Memory.userLimit ∧ (x.toNat < r.1.toNat ∨ r.1.toNat + r.2 ≤ x.toNat) := by
      intro r hr
      simp only [Fflush.clearWrites, List.mem_cons, List.not_mem_nil, or_false] at hr
      have addNat (off : Nat) (ho : off < allocationBytes) :
          (Fclose.fp c + BitVec.ofNat 64 off).toNat = (Fclose.fp c).toNat + off :=
        toNat_add_ofNat fpBound ho
      rw [hAB] at fpBound outFp
      rcases hr with rfl | rfl | rfl
      · dsimp only
        rw [show (Fclose.fp c + 56).toNat = (Fclose.fp c).toNat + 56 from addNat 56 (by decide)]
        refine ⟨by omega, ?_⟩
        rcases outFp with h | h
        · exact .inl (by omega)
        · exact .inr (by omega)
      · dsimp only
        rw [show (Fclose.fp c + 32).toNat = (Fclose.fp c).toNat + 32 from addNat 32 (by decide)]
        refine ⟨by omega, ?_⟩
        rcases outFp with h | h
        · exact .inl (by omega)
        · exact .inr (by omega)
      · dsimp only
        rw [show (Fclose.fp c + 8).toNat = (Fclose.fp c).toNat + 8 from addNat 8 (by decide)]
        refine ⟨by omega, ?_⟩
        rcases outFp with h | h
        · exact .inl (by omega)
        · exact .inr (by omega)
    have b1 : memByte cb.mem x = memByte c.mem x := by
      apply keptBytes_offHeap frPreClose xLow inj0
      intro r hr
      simp only [List.mem_append] at hr
      rcases hr with ((h1 | h2) | (h3a | h3b)) | h4
      · simp only [ranges, List.mem_map] at h1
        obtain ⟨pair, hp, rfl⟩ := h1
        simp only [Fflush.spills, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl
        · exact hSlot 1 (by decide)
        · exact hSlot 2 (by decide)
        · exact hSlot 3 (by decide)
      · obtain rfl := List.mem_singleton.mp h2; exact hChildSlot
      · simp only [ranges, List.mem_map] at h3a
        obtain ⟨pair, hp, rfl⟩ := h3a
        simp only [Fflush.spills, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl
        · exact hInnerSpill 1 (by decide)
        · exact hInnerSpill 2 (by decide)
        · exact hInnerSpill 3 (by decide)
      · have fpEq : Fflush.fp innerF = Fclose.fp c := childF.file
        rw [fpEq] at h3b; exact hClear r h3b
      · obtain rfl := List.mem_singleton.mp h4; exact hChildSlot
    have injCb : AllInjective cb.mem := inj0.of_space spClose0
    have injMClose : AllInjective mClose := by
      have spM : Memory.space mClose = Memory.space cb.mem :=
        (congrArg (·.getD {}) hsp).trans ((congrArg (·.getD {}) (memPh1.1.trans memEl1.1)).trans spSpill)
      exact injCb.of_space spM
    have b2 : memByte mid.store x = memByte cb.mem x := by
      have e1 : memByte mid.store x = memByte nominal.store x := timers_memByte el2 x
      have e2 : memByte nominal.store x = memByte mClose x :=
        keptBytes_offHeap frReply xLow injMClose (fun r hr => by obtain rfl := List.mem_singleton.mp hr; exact hCbSub16)
      have e3 : memByte mClose x = memByte (Close.saved cb) x := by
        unfold memByte
        simp only [PhysicalMemory.read, Machine.Platform.readByte, hsp, hbk, memPh1.1, memPh1.2, memEl1.1, memEl1.2]
      have e4 : memByte (Close.saved cb) x = memByte cb.mem x :=
        keptBytes_offHeap frSpill xLow injCb (fun r hr => by obtain rfl := List.mem_singleton.mp hr; exact hCbSub16)
      exact e1.trans (e2.trans (e3.trans e4))
    have injMid : AllInjective mid.store := injCb.of_space spMid
    have b3 : memByte innerFile.mem x = memByte mid.store x := by
      apply keptBytes_offHeap frPostClose xLow injMid
      intro r hr
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with ((((rfl | (rfl | rfl)) | rfl) | rfl) | rfl) | rfl
      · exact hChildSlot
      · exact hChildSlot
      · exact hChildSub16
      · exact ⟨by decide, outHd⟩
      · exact hChildSlot
      · exact hChildSlot
      · exact hChildSlot
    exact (timers_memByte timesEnd x).trans (b3.trans (b2.trans b1))
  have closeReady := ready.close innerF cb childF childC
  have fd : (args.arg1.setWidth 32).toNat = 4 := by rw [harg]; rfl
  have regular := Fopen.phaseDescriptor hph1 first
    (timers_descriptorIs (storedDescriptor frSpill closeReady.live) el1)
  have rawFile : DescriptorIs before.external (args.arg1.setWidth 32).toNat (.file l.ports.tokenizer) :=
    fd ▸ regular
  have nk := hph1.noKvm (expiredNoKvm el1 (by
    rw [eqSpill]; exact ⟨closeReady.kvm.files, closeReady.kvm.vms⟩))
  refine ⟨spAll, ?_, ?_, fsAll, ftAll, ?_, ?_⟩
  · have edit {a b W} (h : KeptBytes a b W) : b.pipes = a.pipes := by
      obtain ⟨_, eq⟩ := h.eq; rw [eq]
    have phase {a b tid} (h : PhaseChanged a b tid) : b.pipes = a.pipes := by
      obtain ⟨_, _, _, _, _, rfl⟩ := h; rfl
    intro id q seen
    have post := (timerPipeTable timesEnd).trans ((edit frPostClose).trans
      ((timerPipeTable el2).trans ((edit frReply).trans (phase hph2))))
    have pre := (phase hph1).trans ((timerPipeTable el1).trans ((edit frSpill).trans (edit frPreClose)))
    unfold KernelData.pipe? at seen
    rw [post] at seen
    have old := Llama2c.Main.Cleanup.Close.rawPipeBefore hout nk rawFile id q seen
    unfold KernelData.pipe? at old ⊢
    rwa [pre] at old
  · intro d
    have startFd := storedDescriptor (frPreClose.trans frSpill) d
    have seen := Fopen.phaseDescriptor hph1 first (timers_descriptorIs startFd el1)
    have kept := Fclose.descriptorAfterClose hout nk (Close.readyOfFile rawFile nk) rawFile seen
      (by rw [fd]; decide) (.inl ⟨_, rfl⟩)
    have resumed := Fopen.phaseDescriptor hph2 ((hout.kept nk).1.trans hcur) kept
    exact timers_descriptorIs (storedDescriptor frPostClose
      (timers_descriptorIs (storedDescriptor frReply resumed) el2)) timesEnd
  · intro x xLow offH outAll
    have outSp : x.toNat < (c.rsp - 56).toNat ∨ (c.rsp - 56).toNat + 56 ≤ x.toNat := by
      have h := outAll _ (List.mem_cons_self ..)
      dsimp only at h; omega
    have outHd : x.toNat < ListAdd.head.toNat ∨ ListAdd.head.toNat + 8 ≤ x.toNat := by
      have h := outAll _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      dsimp only at h; omega
    have ownedFp : FileHeap.owns J c.mem (Fclose.fp c) allocationBytes := ready.owned
    have outFp : x.toNat < (Fclose.fp c).toNat ∨ (Fclose.fp c).toNat + allocationBytes ≤ x.toNat := by
      obtain ⟨r, hr, _, hlo, hhi⟩ := FileHeap.allocationRegion inv0 ownedFp
      have notIn := offH r (List.mem_append_left _ hr)
      omega
    exact bytePres x xLow outSp outHd outFp
  · intro p n hown hne forSp forHd i hi
    have ownedFp : (Fclose.fp c, allocationBytes) ∈ J.allocs := ready.owned
    have rd := (FileHeap.allocationAccess inv0 hown).1
    have rdBound : p.toNat + n ≤ Memory.userLimit := rd.1
    have addr := toNat_add_ofNat rdBound hi
    have xLow : (p + BitVec.ofNat 64 i).toNat < Memory.userLimit := by rw [addr]; omega
    have djSp := Llama2c.Calls.alloc_foreign inv0 hown forSp
    have djHd := Llama2c.Calls.alloc_foreign inv0 hown forHd
    have djFp := Llama2c.BuildTokenizer.Build.apartMembers (Calloc.allocs_disjoint inv0) hown ownedFp (fun eq => hne (congrArg Prod.fst eq))
    apply bytePres _ xLow
    · rcases djSp with h | h
      · exact .inl (by dsimp only at h; rw [addr]; omega)
      · exact .inr (by dsimp only at h; rw [addr]; omega)
    · rcases djHd with h | h
      · exact .inl (by dsimp only at h; rw [addr]; omega)
      · exact .inr (by dsimp only at h; rw [addr]; omega)
    · rcases djFp with h | h
      · exact .inl (by dsimp only at h; rw [addr]; omega)
      · exact .inr (by dsimp only at h; rw [addr]; omega)

private theorem noEntry_of_outside {l start p} (out : OutsidePrefix l start p) :
    OrdinaryTravel.NoEntry l start (start ++ p) := by
  intro ds h1 h2 hlt hHeap
  obtain ⟨front, rfl⟩ := h1
  obtain ⟨rest, eq⟩ := h2
  have parts : p = front ++ rest :=
    List.append_cancel_left (by simpa only [List.append_assoc] using eq.symm)
  cases rest with
  | nil => simp [parts] at hlt
  | cons d back =>
    have away := out.away front d back parts
    dsimp only at away
    obtain ⟨pc, n, atPc, req⟩ := hHeap
    have hrip : (Machine.ThreadContext.capture (atPrefix l (start ++ front))).RIP = pc := atPc.rip
    rw [hrip, req] at away
    cases away

private theorem noEntry_trans {l a b c} (_hab : a <+: b) (hbc : b <+: c)
    (h1 : OrdinaryTravel.NoEntry l a b) (h2 : OrdinaryTravel.NoEntry l b c) :
    OrdinaryTravel.NoEntry l a c := by
  intro ds h1' h2' hlt
  by_cases le : ds.length < b.length
  · exact h1 ds h1' (List.prefix_of_prefix_length_le h2' hbc (Nat.le_of_lt le)) le
  · exact h2 ds (List.prefix_of_prefix_length_le hbc h2' (Nat.le_of_not_lt le)) h2' hlt

private theorem noReturn_of_noEntry {l base turns}
    (closed : heapCallsClosed l base)
    (noEnt : OrdinaryTravel.NoEntry l base (base ++ turns)) :
    NoReturn l base turns := by
  apply Llama2c.Main.BuildTokenizerSampler.noReturnOfMain closed
  intro entry stop hbe hes hsEnd hlt pub
  have hltEnd : entry.length < (base ++ turns).length := Nat.lt_of_lt_of_le hlt hsEnd.length_le
  exact (noEnt entry hbe (hes.trans hsEnd) hltEnd pub).elim

private theorem walkReceipts_chain {l a b c}
    (h1 : WalkReceipts l b a b) (h2 : WalkReceipts l c b c) :
    WalkReceipts l c a c :=
  (h1.extendFinish h2.prefix).append h2

/-- **Complete 6-stage `fclose(fp)` runner (`tokFcloseCallToCutOfBudget`).**
    Llama2c.Runs from `fclose` b0 (`0x408433`, call prefix `ds0`) all the way back to
    `build_tokenizer` b21 (`0x4044db`, prefix `ds1`), delivering `TokFclosePost`
    (including `FileFreeBytes`, `RetiredPages`, `HeapAt`, `WalkReceipts`,
    `NoAlloc`, `PhysicalFacts`, `KernelFacts`, `headZero`, `closedFd`, and
    `preFreeBytes`) within the launch-uniform cost `tokFcloseCost l`. -/
theorem tokFcloseCallToCutOfBudget {l : Launch} {entry ds0 x b J c}
    (budget : FilePageBudget (FileHeap.rule l.tid))
    (ready : Fclose.Timer.Ready (tokFcloseContext l c J))
    (memEq : c.mem = x.machine.external)
    (retPC : c.ret = 0x4044db)
    (ex0 : (Ladder.trace P l.initial ds0).ending = .exhausted)
    (state0 : atPrefix l ds0 = x.machine)
    (ag0 : Agrees instrs.lifting x)
    (run0 : Running x l.tid (Fclose.block 0 Fn.fclose.b0 c.args c.mem (Build.frames 21 0x4044db entryStack)))
    (only0 : OnlyTask x.machine l.tid)
    (floor : 0x401100 + 32 ≤ (reg x.machine .rsp).toNat)
    (roomSp : 56 ≤ c.rsp.toNat ∧ c.rsp.toNat + 8 ≤ AddressSpace.userAddressLimit)
    (forSp : FileHeap.Foreign (heapEnv l) (c.rsp - 56) 56)
    (forHd : FileHeap.Foreign (heapEnv l) ListAdd.head 8)
    (offChild : Llama2c.Calls.OffHeapRange J (Fclose.childSlot c, 8))
    (inj0 : AllInjective c.mem)
    (closed0 : heapCallsClosed l ds0)
    (heap0 : HeapAt l ds0 J)
    (phys0 : Calls.AllocatorReplies.PhysicalFacts l x.machine) (kern0 : KernelFacts l x.machine)
    (model : MappedModel l J c.mem (modelBase c.mem (c.rsp + 88)))
    (argv : let q := memLoad c.mem ((c.rsp + 88) + 8) 64
      (∀ r ∈ J.regions, NumDisjoint (q, 5) r.range) ∧ NumDisjoint (q, 5) (ctxAddr, ctxSize) ∧
      NumDisjoint (q, 5) (errnoAddr 0x418078, 4) ∧
      NumDisjoint (q, 5) (c.rsp - 2208, freeScratch) ∧ Readable c.mem q 5)
    (freeStack : FileHeap.Foreign (heapEnv l) (c.rsp - 2208) freeScratch)
    (next : ∀ {ds1 y1 K out},
      TokFclosePost l ds0 J (tokFcloseContext l c J) ds1 y1 K out →
      IndexedToCut l .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) ds1 y1.machine b) :
    IndexedToCut l .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) ds0 x.machine
      (b + tokFcloseCost l) := by
  let a := tokFcloseContext l c J
  let outer := Build.frames 21 0x4044db entryStack
  obtain ⟨roomLo, roomHi⟩ := roomSp
  have arm0 : armedCount x.machine.external ≤ armedCount l.initial.external := kern0.armedBound
  have liveSp0 : (4, 4) ∈ entryMap (Fn.fclose.live 0) := by decide +kernel
  have spX : reg x.machine .rsp = c.rsp :=
    (congrArg (Value.get 64) ((Composition.CallLegs.runningAt ag0 run0).2.at_knows 4 4 liveSp0).2).symm
  -- Budget decomposition across the 6 stages (7 sub-walks):
  let b6 := b + (6 + armedCount l.initial.external)
  let b5 := b6 + ((1 + (65275 + Free.mappedBudget)) + 1 + armedCount l.initial.external)
  let b4b := b5 + (2 + armedCount l.initial.external)
  let b4a := b4b + (4 + armedCount l.initial.external)
  let b3 := b4a + (46 + armedCount l.initial.external)
  let b2 := b3 + (29 + 1 + armedCount l.initial.external)
  -- Stage 1: fclose b0 → __stdio_close b0 (0x40ef09)
  have s1 := fcloseStartWalk (entry := entry) (b := b2) ready.start ex0 state0 memEq ag0 run0 only0 phys0 kern0
    (fun {ds1 y1 innerF cb u1 p1} hds1 out1 st1 ex1 ag1 run1 only1 phys1 kern1 wr1 noA1 times1 entC childF childC bp0 dfCb => by
      subst hds1
      have hpre1 : ds0 <+: ds0 ++ p1 := ⟨p1, rfl⟩
      have arm1 : armedCount y1.machine.external ≤ armedCount l.initial.external := kern1.armedBound
      -- Stage 2: __stdio_close b0 → fclose b3 (0x408451)
      let cb1 : Call := ⟨cb.args, y1.machine.external⟩
      have readyCb : Close.TimerReady (a.cb cb) := ready.close innerF cb childF childC
      have readyCb1 : Close.TimerReady (a.cb cb1) := closeTimerReady_timers readyCb times1
      have entC1 : Thread.enterFn image "__stdio_close" cb1.args y1.machine.external
          (Fclose.frame 3 Fclose.closePC :: outer) = some (u1.withStore y1.machine.external) := by
        have e0 : Thread.enterFn image "__stdio_close" cb.args cb.mem (Fclose.frame 3 Fclose.closePC :: outer) =
            some ⟨"__stdio_close", 0, 0, ⟨cb.args, Fn.__stdio_close.b0 place___stdio_close, cb.mem⟩,
              Fclose.frame 3 Fclose.closePC :: outer⟩ := by
          rw [Thread.enterFn_of_func Close.lookup]; rfl
        cases Option.some.inj (entC.symm.trans e0)
        rw [Thread.enterFn_of_func Close.lookup]; rfl
      have floor1 : 0x401000 + stdioCloseClosure.names.maxDepth + 8 ≤ (reg y1.machine .rsp).toNat := by
        have e0 : Thread.enterFn image "__stdio_close" cb.args cb.mem (Fclose.frame 3 Fclose.closePC :: outer) =
            some ⟨"__stdio_close", 0, 0, ⟨cb.args, Fn.__stdio_close.b0 place___stdio_close, cb.mem⟩,
              Fclose.frame 3 Fclose.closePC :: outer⟩ := by
          rw [Thread.enterFn_of_func Close.lookup]; rfl
        cases Option.some.inj (entC.symm.trans e0)
        have liveSp : (4, 4) ∈ entryMap (Fn.__stdio_close.live 0) := by decide +kernel
        have spY1 : reg y1.machine .rsp = cb.rsp :=
          (congrArg (Value.get 64) ((Composition.CallLegs.runningAt ag1 run1).2.at_knows 4 4 liveSp).2).symm
        have cbSp : cb.rsp = c.rsp - 32 := by
          rw [childC.sp]; unfold Fclose.childSlot Fflush.childSlot slot; dsimp [tokFcloseContext]; bv_omega
        have hsub32 : (c.rsp - 32).toNat = c.rsp.toNat - 32 := ProvableZdr.Llama2c.rsp_sub_toNat (k := 32) (by omega)
        rw [spY1, cbSp, hsub32, ← spX]
        change 0x401000 + 248 + 8 ≤ (reg x.machine .rsp).toNat - 32
        omega
      have s2 := stdioCloseToCut (stop := RowStop l .tokenizer (atPrefix l entry)) (b := b3)
        readyCb1 rfl rfl ⟨⟨rfl, rfl⟩, readyCb1⟩ entC1 ex1 st1 ag1 run1 only1 floor1 phys1 kern1
        (fun {p2 z2 rs2 u2 mid} inside2 hist2 ag2 run2 ret2 post2 => by
          have postCb : Close.timerSpec.post (a.cb cb) mid rs2 := closeTimerPost_of_timers times1 post2
          have ⟨startC, nominalC, el1C, core, el2C, eqMid⟩ := postCb
          have ⟨retNom, axNom, bf, an, ti, ar, kk, mm, hrs, hcu, hph1, _, _, _, _, _, _, _, _, _, _, _, hrc, dfNom⟩ := core
          have retCb : cb.Returns mid := by rw [eqMid]; exact ⟨retNom.1, retNom.2.1, retNom.2.2⟩
          have axMid : Llama2c.word mid.values 0 = 0 := by rw [eqMid]; exact axNom
          have dfMid : mid.values[22] = cb.args[22] := by rw [eqMid]; exact dfNom
          have hcurCb : (a.cb cb).caller.mem.current = some l.tid := by
            have frPre : KeptBytes c.mem cb.mem _ :=
              (((Fflush.pushFrame c).trans (by rw [childF.mem]; exact KeptBytes.store ..)).trans
                ((Fflush.pushFrame innerF).trans (Fflush.clearFrame _ _))).trans
              (by rw [childC.mem]; exact KeptBytes.store ..)
            obtain ⟨_, eqP⟩ := frPre.eq
            rw [show (a.cb cb).caller.mem = cb.mem from rfl, eqP, memEq]; exact run0.current
          have hti : ti = l.tid := by
            have frSp := Close.spillFrame cb; obtain ⟨_, eqSp⟩ := frSp.eq
            have h1 := hph1.current.symm.trans hcu
            have h2 := el1C.memory.2.2.1.symm.trans h1
            rw [eqSp] at h2
            exact Option.some.inj (h2.symm.trans hcurCb)
          subst hti
          have recMid : ∃ e, rs2 = [e] ∧ CallRecord.Completed l.tid 3 ((BitVec.ofNat 32 4).signExtend 64) 0 e :=
            ⟨_, hrs, hrc⟩
          have closed : Fclose.Timer.Closed a l.tid mid rs2 :=
            ⟨⟨innerF, cb, childF, childC, bp0, postCb⟩, recMid⟩
          have pop2 := childC.closeResume (ready.start.callback innerF childF).2.2 retCb outer
          refine ⟨_, pop2, fun i2 y2 go2 agY2 runY2 onlyY2 ex2 st2 midStore phys2 kern2 wr2 noEnt2 noA2q => ?_⟩
          let ds2 := ((ds0 ++ p1) ++ p2) ++ [.run i2]
          have hpre12 : ds0 ++ p1 <+: ds2 := (Walked.prefix_of_interior inside2).trans ⟨[.run i2], rfl⟩
          have noA2 : NoAlloc l (ds0 ++ p1) ds2 := by
            intro r hr1 hr2
            by_cases le : r.length ≤ ((ds0 ++ p1) ++ p2).length
            · exact noA2q r hr1 (List.prefix_of_prefix_length_le hr2 ⟨[.run i2], rfl⟩ le)
            · have eq : r = ds2 := hr2.eq_of_length_le (by
                change (((ds0 ++ p1) ++ p2) ++ [Decision.run i2]).length ≤ r.length
                simp only [List.length_append, List.length_singleton] at le ⊢; omega)
              have rip2 : y2.machine.RIP = Fclose.closePC := ripOfPc agY2 runY2 rfl
              rw [eq, st2, rip2]; exact ⟨by decide, by decide⟩
          have arm2 : armedCount y2.machine.external ≤ armedCount l.initial.external := kern2.armedBound
          -- Stage 3: fclose b3 → free(NULL) b0 (0x406127)
          obtain ⟨repMid, relRoom⟩ := ready.release l.tid mid rs2 closed
          have live2 : Fclose.Live c mid.values := childC.live retCb
          have bp2 : Llama2c.word mid.values 5 = 0 := retCb.2.2.2.1.trans bp0
          have s3 := fcloseUnlinkWalk (entry := entry) (b := b4a) live2 repMid (.inr rfl) axMid relRoom
            ex2 st2 agY2 runY2 onlyY2 phys2 kern2
            (fun {ds3 y3 w20 innerG u3 p3} hds3 out3 st3 ex3 ag3 run3 only3 phys3 kern3 wr3 noA3 times3 entG argsG live20 bp20 dfG => by
              subst hds3
              have hpre23 : ds2 <+: ds2 ++ p3 := ⟨p3, rfl⟩
              have arm3 : armedCount y3.machine.external ≤ armedCount l.initial.external := kern3.armedBound
              have bp20' : Llama2c.word w20 5 = 0 := by rw [bp20, bp2]; decide
              have innerGMem : innerG.mem = a.beforeFree mid := argsG.store
              -- Stage 4a: free(NULL) → fclose b21 (0x4084cd)
              let innerG1 : Call := ⟨innerG.args, y3.machine.external⟩
              have retG0 := argsG.returnable relRoom.buffer.read relRoom.buffer.write
              have guardG0 := argsG.guard relRoom.buffer.write
              have retG1 : innerG1.Returnable :=
                ⟨timers_readable retG0.1 times3, by unfold Call.ret; rw [timers_memLoad times3]; exact retG0.2⟩
              have guardG1 : innerG1.ret = Fclose.Hook.getln.pc :=
                (timers_memLoad times3 innerG.rsp 64).trans guardG0
              have nullG : Llama2c.word innerG1.args 7 = 0 :=
                (argsG.arg _ rfl).trans (relRoom.buffer.getln rfl).2
              have run3' : Running y3 l.tid ⟨"free", 0, 0, ⟨innerG1.args, Fn.free.b0 place_free, innerG1.mem⟩,
                  Fclose.frame 21 Fclose.Hook.getln.pc :: outer⟩ := by
                have eG : Thread.enterFn image "free" innerG.args innerG.mem
                    (Fclose.frame 21 Fclose.Hook.getln.pc :: outer) =
                    some ⟨"free", 0, 0, ⟨innerG.args, Fn.free.b0 place_free, innerG.mem⟩,
                      Fclose.frame 21 Fclose.Hook.getln.pc :: outer⟩ := by
                  rw [Thread.enterFn_of_func lookupFree]; rfl
                cases Option.some.inj (entG.symm.trans eG)
                exact run3
              -- Transport HeapAt l ds0 J → HeapAt l ds3 J via NoEntry (Stages 1-3) + ready.heap
              have noEnt03 : OrdinaryTravel.NoEntry l ds0 (ds2 ++ p3) :=
                noEntry_trans (hpre1.trans hpre12) hpre23
                  (noEntry_trans hpre1 hpre12 (noEntry_of_outside out1) noEnt2)
                  (noEntry_of_outside out3)
              have eqDs3 : ds2 ++ p3 = ds0 ++ (p1 ++ p2 ++ [.run i2] ++ p3) := by
                simp only [ds2, List.append_assoc]
              have noRet03 : NoReturn l ds0 (p1 ++ p2 ++ [.run i2] ++ p3) :=
                noReturn_of_noEntry closed0 (eqDs3 ▸ noEnt03)
              have invBeforeFree : HeapInv (heapEnv l) (a.beforeFree mid) J := by
                let dummyRegs : Regs :=
                  ((w20.set 4 ⟨64, Fclose.childSlot c⟩).set 7 ⟨64, Fclose.fp c⟩).set 22 c.args[22]
                let innerDummy : Call := ⟨dummyRegs, Fclose.called c (a.beforeFree mid) Fclose.Hook.file.pc⟩
                have argsDummy : Fclose.HookArgs .file c (a.beforeFree mid) w20 innerDummy := by
                  refine ⟨rfl, ?_, ?_, ?_⟩
                  · unfold Call.rsp Llama2c.word innerDummy dummyRegs
                    rw [Vector.getElem_set_ne _ _ (by decide), Vector.getElem_set_ne _ _ (by decide),
                        Vector.getElem_set_self]
                    rfl
                  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                    · unfold Llama2c.word innerDummy dummyRegs; dsimp only; simp [Vector.getElem_set_ne]
                    · unfold Llama2c.word innerDummy dummyRegs; dsimp only; simp [Vector.getElem_set_ne]
                    · unfold Llama2c.word innerDummy dummyRegs; dsimp only; simp [Vector.getElem_set_ne]
                    · unfold Llama2c.word innerDummy dummyRegs; dsimp only; simp [Vector.getElem_set_ne]
                    · unfold Llama2c.word innerDummy dummyRegs; dsimp only; simp [Vector.getElem_set_ne]
                    · unfold Llama2c.word innerDummy dummyRegs; dsimp only; simp [Vector.getElem_set_ne]
                    · unfold savedControls innerDummy dummyRegs; dsimp only; simp [Vector.getElem_set_ne]
                  · intro p hp
                    have hp' : Fclose.fp c = p := Option.some.inj hp
                    subst hp'
                    unfold Llama2c.word innerDummy dummyRegs
                    rw [Vector.getElem_set_ne _ _ (by decide), Vector.getElem_set_self]
                    rfl
                have dfDummy : innerDummy.args[22] = c.args[22] := by
                  simp [innerDummy, dummyRegs]
                obtain ⟨preDummy, _, _⟩ := ready.heap l.tid mid rs2 closed innerDummy w20 argsDummy live20 bp20' dfDummy
                exact heapInv_of_memStore_back preDummy.inv preDummy.inj offChild
              have inv3 : HeapInv (heapEnv l) y3.machine.external J :=
                heapInv_timers_ (innerGMem ▸ invBeforeFree) times3
              have heap3 : HeapAt l (ds2 ++ p3) J := by
                rw [eqDs3]
                exact Llama2c.Main.BuildTokenizerSampler.heapOnMain heap0 noRet03 (by rw [← eqDs3, st3]; exact inv3)
              have wr03 : WalkReceipts l (ds2 ++ p3) ds0 (ds2 ++ p3) :=
                walkReceipts_chain (walkReceipts_chain wr1 wr2) wr3
              have noA03 : NoAlloc l ds0 (ds2 ++ p3) :=
                noAlloc_trans (hpre1.trans hpre12) hpre23 (noAlloc_trans hpre1 hpre12 noA1 noA2) noA3
              have topG1 : innerG1.rsp.toNat + 8 ≤ AddressSpace.userAddressLimit := by
                have hspG : innerG1.rsp = c.rsp - 32 := by
                  change innerG.rsp = c.rsp - 32
                  rw [argsG.sp]; unfold Fclose.childSlot Fflush.childSlot slot; dsimp; bv_omega
                have hsub32 : (c.rsp - 32).toNat = c.rsp.toNat - 32 := ProvableZdr.Llama2c.rsp_sub_toNat (k := 32) (by omega)
                rw [hspG, hsub32]; omega
              have s4a := freeNullWalk (entry := entry) (b := b4b) retG1 guardG1 nullG rfl topG1
                ex3 st3 ag3 run3' only3 heap3 phys3 kern3
                (fun {ds4a y4a o4a} hpre34a ex4a st4a ag4a run4a only4a phys4a kern4a wr4a _ heap4a noA4a times4a ret4a df4a => by
                  have arm4a : armedCount y4a.machine.external ≤ armedCount l.initial.external := kern4a.armedBound
                  have times34a : TimersExpired (a.beforeFree mid) y4a.machine.external :=
                    timers_trans (innerGMem ▸ times3) times4a
                  have ret4aG : innerG.Returns o4a := by
                    have eqRet : innerG1.ret = innerG.ret := timers_memLoad times3 innerG.rsp 64
                    exact ⟨ret4a.1.trans (congrArg (fun p => some (⟨64, p⟩ : Value)) eqRet), ret4a.2.1, ret4a.2.2⟩
                  obtain ⟨live21, bp21_⟩ := argsG.back live20 ret4aG
                  have bp21 : Llama2c.word o4a.values 5 = 0 := bp21_.trans bp20'
                  have df4aC : o4a.values[22] = c.args[22] := df4a.trans (dfG.trans (dfMid.trans dfCb))
                  have wr04a : WalkReceipts l ds4a ds0 ds4a := walkReceipts_chain wr03 wr4a
                  have closed4a : heapCallsClosed l ds4a := wr04a.closed closed0
                  have noA04a : NoAlloc l ds0 ds4a := noAlloc_trans (hpre1.trans (hpre12.trans hpre23)) hpre34a noA03 noA4a
                  -- Stage 4b: fclose b21 → free(fp) b0 (0x406127)
                  have wrFile4a : Writable code y4a.machine.external (Fclose.childSlot c) 8 :=
                    timers_writable relRoom.free times34a
                  have s4b := dispatchFileWalk (entry := entry) (b := b5) live21 wrFile4a
                    ex4a st4a ag4a run4a only4a phys4a kern4a
                    (fun {ds4b y4b innerFileY u4b p4b} hds4b out4b st4b ex4b ag4b run4b only4b phys4b kern4b wr4b noA4b times4b entFile argsFileY dfFileY => by
                      subst hds4b
                      have hpre4a4b : ds4a <+: ds4a ++ p4b := ⟨p4b, rfl⟩
                      have arm4b : armedCount y4b.machine.external ≤ armedCount l.initial.external := kern4b.armedBound
                      let innerFile0 : Call := ⟨innerFileY.args, Fclose.called c (a.beforeFree mid) Fclose.Hook.file.pc⟩
                      have argsFile0 : Fclose.HookArgs .file c (a.beforeFree mid) o4a.values innerFile0 :=
                        ⟨rfl, argsFileY.sp, argsFileY.regs, argsFileY.arg⟩
                      have dfFile0 : innerFile0.args[22] = c.args[22] := dfFileY.trans df4aC
                      have timesFile : TimersExpired innerFile0.mem y4b.machine.external :=
                        timers_trans (argsFileY.store ▸ timers_memStore times34a (Fclose.childSlot c) Fclose.Hook.file.pc) times4b
                      obtain ⟨preFile0, freeRoom0, keepList0⟩ :=
                        ready.heap l.tid mid rs2 closed innerFile0 o4a.values argsFile0 live21 bp21 dfFile0
                      have inv4b : HeapInv (heapEnv l) y4b.machine.external J :=
                        heapInv_timers_ preFile0.inv timesFile
                      have noRet4b : NoReturn l ds4a p4b :=
                        noReturn_of_noEntry closed4a (noEntry_of_outside out4b)
                      have heap4b : HeapAt l (ds4a ++ p4b) J :=
                        Llama2c.Main.BuildTokenizerSampler.heapOnMain heap4a noRet4b (st4b ▸ inv4b)
                      have wr04b : WalkReceipts l (ds4a ++ p4b) ds0 (ds4a ++ p4b) := walkReceipts_chain wr04a wr4b
                      have noA04b : NoAlloc l ds0 (ds4a ++ p4b) :=
                        noAlloc_trans ((hpre1.trans (hpre12.trans hpre23)).trans hpre34a) hpre4a4b noA04a noA4b
                      -- Stage 5: free(fp) → fclose b22 (0x4084d5) via TableScope + FileFreePages
                      let hc0 : Mallocng.HeapCall := a.heap innerFile0
                      let hc4b : Mallocng.HeapCall := tableCallAt hc0 y4b.machine.external
                      have cur0 : innerFile0.mem.current = some l.tid :=
                        timesFile.memory.2.2.1.symm.trans run4b.current
                      have pre4b0 : (Free.fileFreePagesSpec (FileHeap.rule l.tid)).pre hc0 innerFile0.args innerFile0.mem := by
                        have hfp : Llama2c.word innerFile0.args 7 = Fclose.fp c := argsFile0.arg _ rfl
                        have hown : (Llama2c.word innerFile0.args 7, 1264) ∈ hc0.H.allocs := by
                          rw [hfp]; exact ready.owned
                        have hrule : HeapRuleAt hc0.call.mem.current (FileHeap.rule l.tid) :=
                          (FileHeap.free_pre preFile0 cur0 (.inr (hfp ▸ ready.owned))).2.2
                        exact ⟨preFile0, .inr hown, hrule⟩
                      have pre4b : (Free.fileFreePagesSpec (FileHeap.rule l.tid)).pre hc4b hc4b.call.args y4b.machine.external :=
                        freePre_timers pre4b0 timesFile
                      have retPC4b : hc4b.call.ret = Fclose.Hook.file.pc :=
                        (timers_memLoad timesFile innerFile0.rsp 64).trans (argsFile0.guard relRoom.free)
                      have entFile4b : Thread.enterFn image "free" hc4b.call.args y4b.machine.external
                          (Fclose.frame 22 Fclose.Hook.file.pc :: outer) = some (u4b.withStore y4b.machine.external) := by
                        have e0 : Thread.enterFn image "free" innerFileY.args innerFileY.mem
                            (Fclose.frame 22 Fclose.Hook.file.pc :: outer) =
                            some ⟨"free", 0, 0, ⟨innerFileY.args, Fn.free.b0 place_free, innerFileY.mem⟩,
                              Fclose.frame 22 Fclose.Hook.file.pc :: outer⟩ := by
                          rw [Thread.enterFn_of_func lookupFree]; rfl
                        cases Option.some.inj (entFile.symm.trans e0)
                        rw [Thread.enterFn_of_func lookupFree]; rfl
                      have spY4b : reg y4b.machine .rsp = c.rsp - 32 := by
                        have e0 : Thread.enterFn image "free" innerFileY.args innerFileY.mem
                            (Fclose.frame 22 Fclose.Hook.file.pc :: outer) =
                            some ⟨"free", 0, 0, ⟨innerFileY.args, Fn.free.b0 place_free, innerFileY.mem⟩,
                              Fclose.frame 22 Fclose.Hook.file.pc :: outer⟩ := by
                          rw [Thread.enterFn_of_func lookupFree]; rfl
                        cases Option.some.inj (entFile.symm.trans e0)
                        have liveSpF : (4, 4) ∈ entryMap (Fn.free.live 0) := by decide +kernel
                        have hsp : reg y4b.machine .rsp = innerFileY.rsp :=
                          (congrArg (Value.get 64) ((Composition.CallLegs.runningAt ag4b run4b).2.at_knows 4 4 liveSpF).2).symm
                        exact hsp.trans (by rw [argsFileY.sp]; unfold Fclose.childSlot Fflush.childSlot slot; dsimp; bv_omega)
                      have hsub32 : (c.rsp - 32).toNat = c.rsp.toNat - 32 := ProvableZdr.Llama2c.rsp_sub_toNat (k := 32) (by omega)
                      have floor4b : 0x401100 ≤ (reg y4b.machine .rsp).toNat := by
                        rw [spY4b, hsub32, ← spX]; omega
                      have top4b : hc4b.call.rsp.toNat + 8 ≤ AddressSpace.userAddressLimit := by
                        have hspF : hc4b.call.rsp = c.rsp - 32 := by
                          change innerFile0.rsp = c.rsp - 32
                          rw [argsFile0.sp]; unfold Fclose.childSlot Fflush.childSlot slot; dsimp; bv_omega
                        rw [hspF, hsub32]; omega
                      have roomSp4b : (reg y4b.machine .rsp).toNat + 8 < 2 ^ 64 := by
                        rw [spY4b, hsub32]
                        have hlim : AddressSpace.userAddressLimit < 2 ^ 64 := by decide
                        omega
                      have inv0 : HeapInv (heapEnv l) c.mem J := by rw [memEq, ← state0]; exact heap0.inv
                      have hlimUser : AddressSpace.userAddressLimit ≤ Memory.userLimit := by decide
                      obtain ⟨spPre, pipeBefore, descPre, fsPre, ftPre, bytesPre, allocsPre⟩ :=
                        preFreePhysical (l := l) (c := c) (J := J) (mFree := y4b.machine.external)
                          a rfl ready inv0 inj0 ⟨roomLo, by omega⟩ childF childC postCb argsFile0 timesFile
                      let p := modelBase c.mem (c.rsp + 88)
                      let q := memLoad c.mem ((c.rsp + 88) + 8) 64
                      let protectedCall := { hc4b with keep := (p, mappingLength) :: (q, 5) :: hc4b.keep }
                      have off {r : Range} (foreign : FileHeap.Foreign (heapEnv l) r.1 r.2) :
                          NumDisjoint (p, mappingLength) r := by
                        obtain ⟨area, mem, lo, hi⟩ := foreign
                        exact NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ ⟨lo, hi⟩
                          (model.2.2.1 area mem)
                      have freeSp : hc4b.call.rsp = c.rsp - 32 := by
                        change innerFile0.rsp = c.rsp - 32
                        rw [argsFile0.sp]; unfold Fclose.childSlot Fflush.childSlot slot; dsimp; bv_omega
                      have dataSeg : (0x416fa0, 0x1220) ∈ (heapEnv l).foreign :=
                        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
                      have protection : HeapPre protectedCall hc4b.call.args y4b.machine.external freeScratch none := by
                        refine { pre4b.1 with keepApartAtLeastOne := ?_, keepMappedAtLeastOne := ?_ }
                        · intro r member
                          rcases List.mem_cons.mp member with rfl | old
                          · refine ⟨model.2.2.2.1, off (r := (ctxAddr, ctxSize)) ⟨_, dataSeg, by decide, by decide⟩, ?_⟩
                            intro r hr
                            rcases List.mem_cons.mp hr with rfl | rest
                            · exact off (r := (errnoAddr 0x418078, 4)) ⟨_, dataSeg, by decide, by decide⟩
                            · obtain rfl := List.mem_singleton.mp rest
                              apply off
                              change FileHeap.Foreign (heapEnv l) (hc4b.call.rsp - BitVec.ofNat 64 freeScratch) freeScratch
                              rw [freeSp]
                              simpa only [show c.rsp - 32 - BitVec.ofNat 64 freeScratch = c.rsp - 2208 by
                                unfold freeScratch; bv_omega] using freeStack
                          · rcases List.mem_cons.mp old with rfl | rest
                            · refine ⟨argv.1, argv.2.1, ?_⟩
                              intro r hr
                              rcases List.mem_cons.mp hr with rfl | tail
                              · exact argv.2.2.1
                              · obtain rfl := List.mem_singleton.mp tail
                                change NumDisjoint (q, 5)
                                  (hc4b.call.rsp - BitVec.ofNat 64 freeScratch, freeScratch)
                                rw [freeSp, show c.rsp - 32 - BitVec.ofNat 64 freeScratch = c.rsp - 2208 by
                                  unfold freeScratch; bv_omega]
                                exact argv.2.2.2.1
                            · exact pre4b.1.keepApartAtLeastOne r rest
                        · intro r member
                          rcases List.mem_cons.mp member with rfl | old
                          · exact ⟨model.2.2.2.2.1, Accessible.of_space' spPre model.2.2.2.2.2⟩
                          · rcases List.mem_cons.mp old with rfl | rest
                            · exact ⟨argv.2.2.2.2.1, Accessible.of_space' spPre argv.2.2.2.2.2⟩
                            · exact pre4b.1.keepMappedAtLeastOne r rest
                      have protectedPre : (Free.fileFreePagesSpec (FileHeap.rule l.tid)).pre protectedCall
                          hc4b.call.args y4b.machine.external := ⟨protection, pre4b.2⟩
                      have s5 := tokFileFreeToCutOfBudget (stop := RowStop l .tokenizer (atPrefix l entry)) (b := b6)
                        budget protectedPre rfl retPC4b entFile4b ex4b st4b ag4b run4b only4b floor4b roomSp4b top4b
                        heap4b phys4b kern4b
                        (fun {ds5 y5 o5 rs5 K} hpre4b5 ex5 st5 ag5 run5 only5 store5 phys5 kern5 wr5 _ heap5 noA5 post5 protectedPost filt5 dp5 kept5 owns5 => by
                          -- The existing fclose footer consumes the original keep list.
                          -- Both contracts describe the same call, return store and heap.
                          have hp5 : HeapPost hc4b o5 K freeScratch none :=
                            { protectedPost with
                              frame := ⟨protectedPost.frame.mappings, protectedPost.frame.bytes,
                                protectedPost.frame.files, protectedPost.frame.kernel⟩
                              keep := fun r hr => protectedPost.keep r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
                              keepAfterAtLeastOne := fun r hr =>
                                protectedPost.keepAfterAtLeastOne r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)) }
                          have modelAfter := protectedPost.keepAfter (p, mappingLength) List.mem_cons_self
                          have argvAfter := protectedPost.keepAfter (q, 5) (List.mem_cons_of_mem _ List.mem_cons_self)
                          have arm5 : armedCount y5.machine.external ≤ armedCount l.initial.external := kern5.armedBound
                          have wr05 : WalkReceipts l ds5 ds0 ds5 := walkReceipts_chain wr04b wr5
                          have closed5 : heapCallsClosed l ds5 := wr05.closed closed0
                          have noA05 : NoAlloc l ds0 ds5 :=
                            noAlloc_trans (((hpre1.trans (hpre12.trans hpre23)).trans hpre34a).trans hpre4a4b) hpre4b5 noA04b noA5
                          have freeRoom4b : Fclose.FreeRoom c hc4b := freeRoom_timers freeRoom0 timesFile
                          have exitFrame5 : Fflush.ExitFrame c o5.store := freeRoom4b.after inv4b hp5
                          have ret5_0 : innerFile0.Returns o5 := by
                            have eqRet : hc4b.call.ret = innerFile0.ret := timers_memLoad timesFile innerFile0.rsp 64
                            exact ⟨hp5.returns.1.trans (congrArg (fun p => some (⟨64, p⟩ : Value)) eqRet),
                              hp5.returns.2.1, hp5.returns.2.2⟩
                          obtain ⟨live22, bp22_⟩ := argsFile0.back live21 ret5_0
                          -- Stage 6: fclose b22 → b5 → build_tokenizer b21 (0x4044db)
                          have s6 := fcloseFinishWalk (entry := entry) (b := b) live21
                            ⟨live22.sp, live22.r13, live22.r14, live22.r15, live22.ctrl⟩ bp22_
                            exitFrame5 retPC ex5 st5 ag5 run5 only5 phys5 kern5
                            (fun {ds6 y6 o6 p6} hds6 out6 st6 ex6 ag6 run6 only6 phys6 kern6 wr6 noA6 times6 ret6 ax6 df6 w3_6 => by
                              subst hds6
                              have hpre56 : ds5 <+: ds5 ++ p6 := ⟨p6, rfl⟩
                              have hpre05 : ds0 <+: ds5 :=
                                (((hpre1.trans (hpre12.trans hpre23)).trans hpre34a).trans hpre4a4b).trans hpre4b5
                              have hpre06 : ds0 <+: ds5 ++ p6 := hpre05.trans hpre56
                              have wr06 : WalkReceipts l (ds5 ++ p6) ds0 (ds5 ++ p6) := walkReceipts_chain wr05 wr6
                              have noA06 : NoAlloc l ds0 (ds5 ++ p6) := noAlloc_trans hpre05 hpre56 noA05 noA6
                              have noRet6 : NoReturn l ds5 p6 := noReturn_of_noEntry closed5 (noEntry_of_outside out6)
                              have inv6 : HeapInv (heapEnv l) y6.machine.external K :=
                                heapInv_timers_ hp5.inv (store5 ▸ times6)
                              have heap6 : HeapAt l (ds5 ++ p6) K := Llama2c.Main.BuildTokenizerSampler.heapOnMain heap5 noRet6 (st6 ▸ inv6)
                              have preQueues : ∀ id ∈ [l.ports.source, l.ports.sink],
                                  hc4b.call.mem.pipe? id = c.mem.pipe? id := by
                                intro id member
                                have present : ∃ q, y4b.machine.external.pipe? id = some q := by
                                  rcases List.mem_cons.mp member with rfl | last
                                  · exact phys4b.pipe.source
                                  · obtain rfl := List.mem_singleton.mp last
                                    obtain ⟨q, found, _⟩ := phys4b.pipe.sink
                                    exact ⟨q, found⟩
                                obtain ⟨q, found⟩ := present
                                exact found.trans (pipeBefore id q found).symm
                              have hfpArg : Llama2c.word hc4b.call.args 7 = Fclose.fp c := argsFile0.arg _ rfl
                              have allocsK : K.allocs = J.allocs.filter (·.1 != Fclose.fp c) := by
                                rw [← hfpArg]; exact filt5
                              have ownsK : ∀ p n, FileHeap.owns K y6.machine.external p n ↔
                                  FileHeap.owns J c.mem p n ∧ p ≠ Fclose.fp c := by
                                intro p n
                                change (p, n) ∈ K.allocs ↔ (p, n) ∈ J.allocs ∧ p ≠ Fclose.fp c
                                rw [allocsK, List.mem_filter, bne_iff_ne]
                              have headZero6 : memLoad y6.machine.external ListAdd.head 64 = 0 := by
                                have hlist := Fclose.repaired relRoom.links keepList0.neighbors
                                let kRem := Fclose.removed c mid.store 0 0 (Fclose.fp c)
                                have frRem : KeptBytes kRem innerFile0.mem
                                    [(Fclose.childSlot c, 8), (Fclose.childSlot c, 8), (Fclose.childSlot c, 8)] := by
                                  exact ((KeptBytes.store kRem _ Fclose.Hook.unlock.pc).trans
                                    (KeptBytes.store _ _ Fclose.Hook.getln.pc)).trans
                                    (KeptBytes.store _ _ Fclose.Hook.file.pc)
                                have h1 : memLoad innerFile0.mem ListAdd.head 64 = 0 := by
                                  have hLoad : memLoad innerFile0.mem ListAdd.head 64 = memLoad kRem ListAdd.head 64 := by
                                    apply frRem.load relRoom.links.list.1.1
                                    intro w hw
                                    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hw
                                    subst w; exact keepList0.headStack
                                  exact hLoad.trans (by simpa only [kRem, Fclose.removed, tokFcloseContext, ite_true] using hlist.head)
                                have h2 : memLoad hc4b.call.mem ListAdd.head 64 = 0 :=
                                  (timers_memLoad timesFile ListAdd.head 64).trans h1
                                have h3 : memLoad o5.store ListAdd.head 64 = memLoad hc4b.call.mem ListAdd.head 64 := by
                                  simpa [field] using FileHeap.fieldKept (off := 0) (bits := 64) hp5.keep keepList0.headKept (by decide)
                                exact (timers_memLoad times6 ListAdd.head 64).trans (h3.trans h2)
                              have closedFd6 : y6.machine.external.currentFileTable? = c.mem.currentFileTable?.map (·.erase 4) :=
                                (timers_currentFileTable times6).trans (hp5.frame.kernel.currentFileTable.trans ftPre)
                              have keptAllocs6 : BytesKept c.mem y6.machine.external K.allocs := by
                                intro r hr i hi
                                obtain ⟨hJ, hne⟩ := (List.mem_filter.mp (allocsK ▸ hr))
                                have hne' : r.1 ≠ Fclose.fp c := bne_iff_ne.mp hne
                                exact (timers_memByte times6 _).trans ((kept5 r hr i hi).trans
                                  (allocsPre r.1 r.2 hJ hne' forSp forHd i hi))
                              let out6 : Fclose.Out := { o6 with store := y6.machine.external }
                              have retOut6 : c.Returns out6 := ⟨ret6.1, ret6.2.1, ret6.2.2⟩
                              have dfOut6 : out6.values[22].get 1 = 0 := by
                                change o6.values[22].get 1 = 0; rw [df6]; exact hp5.df
                              have axOut6 : Llama2c.word out6.values 0 = 0 := by
                                change Llama2c.word o6.values 0 = 0; rw [ax6, bp21]; decide
                              exact next (out := out6) {
                                prefix_ := hpre06
                                exhausted := ex6
                                state := st6
                                agrees := ag6
                                running := run6
                                only := only6
                                store := rfl
                                physical := phys6
                                kernel := kern6
                                walk := wr06
                                noAlloc := noA06
                                heap := heap6
                                dataPages := dp5
                                returns := retOut6
                                df := dfOut6
                                result := axOut6
                                width3 := w3_6
                                allocs := allocsK
                                owns := ownsK
                                headZero := headZero6
                                closedFd := closedFd6
                                keptAllocs := keptAllocs6
                                freeCall := hc4b
                                freeOut := o5
                                freeEnv := rfl
                                freeHeap := rfl
                                freeTp := rfl
                                freeSp := freeSp
                                freeKeep := rfl
                                freePost := hp5
                                freeBytes := post5.2.1
                                retired := post5.2.2
                                timesAfterFree := times6
                                preFreeQueues := preQueues
                                queues := by
                                  intro id member
                                  have same := (timerPipeTable times6).trans hp5.frame.kernel.pipes
                                  exact (congrArg (fun ps => ps.get? id) same).trans (preQueues id member)
                                modelDescriptor := fun d => timers_descriptorIs
                                  (FileHeap.descriptors hp5.frame 3 (.inl ⟨_, rfl⟩) (descPre d)) times6
                                modelMapping := ⟨model.1, model.2.1, model.2.2.1, modelAfter.1,
                                  timers_readable modelAfter.2 times6⟩
                                argvAfter := ⟨argvAfter.1, timers_readable argvAfter.2 times6⟩
                                preFreeSpace := spPre
                                preFreeFiles := fsPre
                                preFreeBytes := bytesPre
                              })
                          exact ⟨s6.game.weaken (by omega), s6.sites⟩)
                      exact ⟨s5.game.weaken (by omega), s5.sites⟩)
                  exact ⟨s4b.game.weaken (by omega), s4b.sites⟩)
              exact ⟨s4a.game.weaken (by omega), s4a.sites⟩)
          exact ⟨s3.game.weaken (by omega), s3.sites⟩)
      exact ⟨s2.game.weaken (by omega), s2.sites⟩)
  exact ⟨s1.game.weaken (by unfold tokFcloseCost b2 b3 b4a b4b b5 b6; omega), s1.sites⟩

end ProvableZdr.Llama2c.BuildTokenizer.Machine
