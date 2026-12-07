import ProvableZdr.Llama2c.ChatLoop.PiecePrintf
import ProvableZdr.Llama2c.ChatLoop.LastPutchar
import ProvableZdr.Llama2c.ChatLoop.Loop.PipeOutput
import ProvableZdr.Llama2c.ChatLoop.Output.FirstFlush
import ProvableZdr.Llama2c.ChatLoop.Output.RegularFlush
import ProvableZdr.Llama2c.ChatLoop.Output.FirstPutchar
import ProvableZdr.Llama2c.ChatLoop.Output.RegularPutchar
import ProvableZdr.Llama2c.ChatLoop.Output.PureFileTimers
import ProvableZdr.Llama2c.ChatLoop.Output.PipeMemoryTimers
import ProvableZdr.Llama2c.ChatLoop.Activation.Scanner
import ProvableZdr.Llama2c.ChatLoop.HeapVisitFacts
import ProvableZdr.Llama2c.ChatLoop.Row
import ProvableZdr.Llama2c.ChatLoop.EncodeVisitReserve
import ProvableZdr.Llama2c.Musl.Stdio.FflushReset
import ProvableZdr.Llama2c.Musl.Stdio.TowriteFields

/-! pipe-native per-token loop position step (`ChatPositionLayouts`) for the
    chat part.

    Assembles the four output paths after forward/greedy sampling at any
    position `pos < 512`:
    1. EOS `putchar('\n')` (`pipeNewlineReady`, ≤ 157 steps across all 4 stdout paths);
    2. suppressed prompt token (`pending = true`, handled in `Loop.pipeOutputPosition`);
    3. decoded `sscanf` (`scannerInputPipe`, `afterScanPipe`, `Activation.scannerRuns`, ≤ 14200);
    4. optional `printf("%s", piece)` (`pipePrintReady`, ≤ `positionPrintBudget` via
       `PiecePrintf.piecePrintfReady` for both vocab strings and byte pieces)
       and `fflush(stdout)` (`pipeFlushReady`, ≤ `positionFlushBudget = 132` across
       empty, first-use `__stdout_write`, and regular `__stdio_write` paths).

    Exports `positionStep` and `chatPositionLayouts` matching
    `ChatField.ChatPositionLayouts` directly against `ChatPositionModelInput`. -/

namespace ProvableZdr.Llama2c.ChatLoop

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Composition.Concrete Mallocng Musl.Stdio Llama2c.Calls Public Output Musl.Fmt

/-- Uniform concrete `fflush(stdout)` budget dominating empty (`29`), regular
    (`108`), and first-use (`132`) flush paths. -/
def positionFlushBudget : Nat := 132

/-- Inline byte-piece C-string pairs in `Tokenizer.byte_pieces` (`tok + 32 .. tok + 544`). -/
def BytePiecesOk (m : KernelData) (tok : Ptr) : Prop :=
  ∀ x : UInt8, memLoad m (Decode.byteAddress tok x) 8 = x.toBitVec ∧
    memLoad m (Decode.byteAddress tok x + 1) 8 = 0

/-! ### Small bitvector, window, timer, and memory helpers -/

private theorem bv_sub_sub_ps (x : BitVec 64) (a b : Nat) :
    (x - BitVec.ofNat 64 a) - BitVec.ofNat 64 b = x - BitVec.ofNat 64 (a + b) := by
  rw [BitVec.ofNat_add]; bv_omega

private theorem bv_sub_add_ps (x : BitVec 64) (a b : Nat) (h : b ≤ a) :
    (x - BitVec.ofNat 64 a) + BitVec.ofNat 64 b = x - BitVec.ofNat 64 (a - b) := by
  have eq : BitVec.ofNat 64 a = BitVec.ofNat 64 (a - b) + BitVec.ofNat 64 b := by
    rw [← BitVec.ofNat_add]; congr 1; omega
  rw [eq]; bv_omega

private theorem sp_add_toNat_ps {l entry m} (p : ChatPersistent l entry m)
    (off : BitVec 64) (h : off.toNat ≤ 3352) :
    (Alloc.sp (chatCaller entry) + off).toNat = (mainBase entry + 968).toNat - (3352 - off.toNat) := by
  have hEq : Alloc.sp (chatCaller entry) + off = (mainBase entry + 968) - BitVec.ofNat 64 (3352 - off.toNat) := by
    rw [chatCaller_sp_eq, ← bv_sub_add_ps _ 3352 off.toNat h]; simp
  rw [hEq]; exact p.window.at_ (by omega)

private theorem sp_sub_toNat_ps {l entry m} (p : ChatPersistent l entry m)
    (off : BitVec 64) (h : 3352 + off.toNat ≤ 32712) :
    (Alloc.sp (chatCaller entry) - off).toNat = (mainBase entry + 968).toNat - (3352 + off.toNat) := by
  have hEq : Alloc.sp (chatCaller entry) - off = (mainBase entry + 968) - BitVec.ofNat 64 (3352 + off.toNat) := by
    rw [chatCaller_sp_eq, ← bv_sub_sub_ps]; simp
  rw [hEq]; exact p.window.at_ h

private theorem fs_eq_of_savedControls {v w : Regs} (h : savedControls v = savedControls w) :
    word v 53 = word w 53 :=
  congrArg Prod.fst h

private theorem subWindow_ps {m : KernelData} {rsp : Ptr} {below above k b a : Nat}
    (w : Llama2c.Calls.Window m rsp below above)
    (hk : k + b ≤ below) (ha : a ≤ k + above) :
    Llama2c.Calls.Window m (rsp - BitVec.ofNat 64 k) b a := by
  have hLow := w.low; have hHi := w.high
  have baseNat : (rsp - BitVec.ofNat 64 k).toNat = rsp.toNat - k := w.at_ (by omega)
  have loEq : (rsp - BitVec.ofNat 64 k) - BitVec.ofNat 64 b = rsp - BitVec.ofNat 64 (k + b) :=
    bv_sub_sub_ps rsp k b
  refine ⟨by omega, by omega, ?_, ?_, w.injective⟩
  · rw [loEq]; exact w.readAt hk (by omega)
  · rw [loEq]; exact w.writeAt hk (by omega)

private theorem memByte_afterTimers_ps {m k : KernelData} (el : TimersExpired m k) (x : Ptr) :
    memByte k x = memByte m x := by
  induction el with
  | refl => rfl
  | expire _ _ _ _ _ ih => exact ih

private theorem memLoad_afterTimers_ps {m k : KernelData} (el : TimersExpired m k) (a : Ptr) (bits : Nat) :
    memLoad k a bits = memLoad m a bits := by
  apply memLoad_congr; intro i _
  exact memByte_afterTimers_ps el _

private theorem fs_afterTimers_ps {m k : KernelData} (el : TimersExpired m k) :
    k.fileSystem = m.fileSystem := by
  induction el with
  | refl => rfl
  | expire _ _ _ _ _ ih => exact ih

private theorem fs_afterPhase_ps {m k tid} (ph : PhaseChanged m k tid) :
    k.fileSystem = m.fileSystem := by
  obtain ⟨_, _, _, _, _, rfl⟩ := ph; rfl

private theorem taskEntry_of_kept_ps {m k : KernelData} {W : List Range} {tid : Tid}
    (fr : KeptBytes m k W) (h : CallsTaskEntry m tid) : CallsTaskEntry k tid := by
  obtain ⟨_, eq⟩ := fr.eq
  exact h.of_tasks (by rw [eq]) (by rw [eq])

private theorem taskEntry_afterTimers_ps {m k : KernelData} {tid : Tid}
    (el : TimersExpired m k) (h : CallsTaskEntry m tid) : CallsTaskEntry k tid :=
  h.of_tasks el.memory.2.2.1 el.memory.2.2.2

private theorem pipeFrame_of_kept_ps {l m m' W} (fr : KeptBytes m m' W)
    (h : PipeFrame l { l.initial with external := m }) :
    PipeFrame l { l.initial with external := m' } := by
  obtain ⟨_, rfl⟩ := fr.eq
  exact ⟨h.stdin, h.stdout, h.stderr, h.identities, h.source, h.closed, h.sink, h.reader⟩

private theorem firstProbeRoom_withEpoch_ps {c l sp e1 e2}
    (h : FirstProbe.Room ⟨c, l, sp, e1⟩) (hTim : VisitTimers e2 c.mem) :
    FirstProbe.Room ⟨c, l, sp, e2⟩ :=
  ⟨h.file, h.access, h.kernel, hTim, h.ret, h.spill, h.apart,
    fun before m io inner ch => h.child before m ⟨io.current, io.entered, io.resumed⟩ inner ch⟩

private theorem memLoad_from_above_ps {m m' : KernelData} {lo : Nat}
    (hAbove : ∀ x : Ptr, lo ≤ x.toNat → x.toNat < Memory.userLimit → memByte m' x = memByte m x)
    {a : Ptr} {bits : Nat} (hFit : a.toNat + bits / 8 ≤ Memory.userLimit) (hLo : lo ≤ a.toNat) :
    memLoad m' a bits = memLoad m a bits := by
  apply memLoad_congr; intro i hi
  have addr := toNat_add_ofNat hFit hi
  exact hAbove _ (by rw [addr]; omega) (by rw [addr]; omega)

private theorem pipeSpent_eq_of_highWrites_ps {l m k W}
    (inj : AllInjective m) (fr : KeptBytes m k W)
    (hHigh : ∀ w ∈ W, 0x419000 ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ Memory.userLimit) :
    Loop.pipeSpent l k = Loop.pipeSpent l m := by
  obtain ⟨_, eq⟩ := fr.eq
  have hLoad {p : Ptr} {off : Nat} (hp : p.toNat + off + 8 ≤ 0x419000) (hA : (p + BitVec.ofNat 64 off).toNat = p.toNat + off) :
      field k p off 64 = field m p off 64 := by
    have hULim : 0x419000 ≤ Memory.userLimit := by decide
    apply fr.load (by change (p + BitVec.ofNat 64 off).toNat + 8 ≤ Memory.userLimit; omega)
    intro w hw
    have hHw := hHigh w hw
    exact inj.apart (by change (p + BitVec.ofNat 64 off).toNat + 8 ≤ Memory.userLimit; omega) hHw.2
      (.inl (by dsimp only; omega))
  have o40 : field k stdout 40 64 = field m stdout 40 64 := hLoad (by decide) (by decide)
  have o56 : field k stdout 56 64 = field m stdout 56 64 := hLoad (by decide) (by decide)
  have e40 : field k stderr 40 64 = field m stderr 40 64 := hLoad (by decide) (by decide)
  have e56 : field k stderr 56 64 = field m stderr 56 64 := hLoad (by decide) (by decide)
  change (Spec.Llama2c.pipeBytes { l.initial with external := k } l.ports.sink).length +
    Musl.Stdio.pending k stdout + Musl.Stdio.pending k stderr =
    (Spec.Llama2c.pipeBytes { l.initial with external := m } l.ports.sink).length +
    Musl.Stdio.pending m stdout + Musl.Stdio.pending m stderr
  have hPipes : k.pipes = m.pipes := by rw [eq]
  simp only [Spec.Llama2c.pipeBytes, KernelData.pipe?, hPipes, Musl.Stdio.pending, o40, o56, e40, e56]

private theorem taskAlone_afterPhase_ps {m k : KernelData} {tid : Tid}
    (hPh : PhaseChanged m k tid) (hAl : TaskAlone m tid) : TaskAlone k tid := by
  obtain ⟨_, _, _, _, _, hEq⟩ := hPh
  intro u' tk' hu'
  rw [hEq] at hu'
  by_cases he : u' = tid
  · exact he
  · rw [task?_setTask, ite_eq_right (Ne.symm he)] at hu'; exact hAl u' tk' hu'

private theorem pipeWrite_task_space_fs_ps {c : Call} {l : Launch} {sp : AddressSpace} {o rs}
    (task : CallsTaskEntry c.mem l.tid)
    (hPost : PipeWrite.pipeWriteSpec.post ⟨c, 1, l.ports.sink, sp, l.tid⟩ o rs) :
    CallsTaskEntry o.store l.tid ∧ o.store.currentSpace? = c.mem.currentSpace? ∧
    o.store.fileSystem = c.mem.fileSystem ∧
    o.store.currentProcess? = c.mem.currentProcess? := by
  obtain ⟨_, _, _, k, resumed, _, mid, _, wPost, _, _, elapsed, _⟩ := hPost
  obtain ⟨prior, hExpPre, hPhPre⟩ := wPost.entered
  have curPrior := hPhPre.current.symm.trans wPost.current
  have curKernel := wPost.effect.memory.1.trans wPost.current
  obtain ⟨_, eqP⟩ := (WriteRequest.frame c).eq
  obtain ⟨_, eqR⟩ := wPost.returned.frame.eq
  have taskPrep : CallsTaskEntry (WriteRequest.prepared c) l.tid := taskEntry_of_kept_ps (WriteRequest.frame c) task
  have taskPrior : CallsTaskEntry prior l.tid := taskEntry_afterTimers_ps hExpPre taskPrep
  have hAlBef := taskAlone_afterPhase_ps hPhPre taskPrior.alone
  have hAlK : TaskAlone k l.tid := fun u' tk' hu' => by
    change k.tasks.get? u' = some tk' at hu'; rw [wPost.effect.memory.2.1] at hu'; exact hAlBef u' tk' hu'
  have hAlRes : TaskAlone resumed l.tid := taskAlone_afterPhase_ps wPost.phase hAlK
  have hCurM : mid.store.current = some l.tid := by rw [eqR]; exact wPost.phase.current.trans curKernel
  have hAlM : TaskAlone mid.store l.tid := fun u' tk' hu' => by rw [eqR] at hu'; exact hAlRes u' tk' hu'
  have spMid : mid.store.currentSpace? = c.mem.currentSpace? := by
    have hs : resumed.currentSpace? = (WriteRequest.prepared c).currentSpace? :=
      (wPost.phase.memory curKernel).1.trans
        (wPost.effect.memory.2.2.2.2.2.2.trans ((hPhPre.memory curPrior).1.trans hExpPre.memory.1))
    have spPrep : (WriteRequest.prepared c).currentSpace? = c.mem.currentSpace? := by rw [eqP]; rfl
    have spM : mid.store.currentSpace? = resumed.currentSpace? := by rw [eqR]; rfl
    exact spM.trans (hs.trans spPrep)
  have fsMid : mid.store.fileSystem = c.mem.fileSystem := by
    have hEff : ∀ {k id bs rw n}, PipeWrite.Effect k id bs rw n → n.fileSystem = k.fileSystem := by
      intro _ _ _ _ _ e; cases e <;> rfl
    have h1 : mid.store.fileSystem = resumed.fileSystem := by rw [eqR]
    have h2 : resumed.fileSystem = (WriteRequest.prepared c).fileSystem :=
      (fs_afterPhase_ps wPost.phase).trans ((hEff wPost.effect).trans ((fs_afterPhase_ps hPhPre).trans (fs_afterTimers_ps hExpPre)))
    have h3 : (WriteRequest.prepared c).fileSystem = c.mem.fileSystem := by rw [eqP]
    exact h1.trans (h2.trans h3)
  have procMid : mid.store.currentProcess? = c.mem.currentProcess? :=
    (currentProcess_of_kept_pw wPost.returned.frame).trans
      ((currentProcess_afterPhase_pw wPost.phase).trans
        ((currentProcess_afterPipeWriteEffect_pw wPost.effect).trans
          ((currentProcess_afterPhase_pw hPhPre).trans
            ((currentProcess_afterTimers_pw hExpPre).trans (currentProcess_of_kept_pw (WriteRequest.frame c))))))
  exact ⟨taskEntry_afterTimers_ps elapsed ⟨hCurM, hAlM⟩,
    elapsed.memory.1.trans spMid, (fs_afterTimers_ps elapsed).trans fsMid,
    (currentProcess_afterTimers_pw elapsed).trans procMid⟩

private theorem firstProbe_task_space_fs_ps {a : FirstProbe.Context} {o rs}
    (task : CallsTaskEntry a.caller.mem a.launch.tid)
    (hPost : FirstProbe.spec.post a o rs) :
    CallsTaskEntry o.store a.launch.tid ∧ o.store.currentSpace? = a.caller.mem.currentSpace? ∧
    o.store.fileSystem = a.caller.mem.fileSystem ∧
    o.store.currentProcess? = a.caller.mem.currentProcess? := by
  obtain ⟨_, _, _, m, inner, mid, _, _, _, _, io, child, wPost, _, lastExp, _, _⟩ := hPost
  have instFr := StdoutWrite.installedFrame a.caller
  have chFr := StdoutWrite.childFrame a.caller LinuxUser.Syscalls.Errno.ENOTTY.result m
  obtain ⟨prior, hExp1, hPh1⟩ := io.entered
  have phMem := (hPh1.trans io.resumed).memory (hPh1.current.symm.trans io.current)
  have taskInst := taskEntry_of_kept_ps instFr task
  have taskPrior := taskEntry_afterTimers_ps hExp1 taskInst
  have taskM : CallsTaskEntry m a.launch.tid :=
    ⟨io.resumed.current.trans io.current, taskAlone_afterPhase_ps io.resumed (taskAlone_afterPhase_ps hPh1 taskPrior.alone)⟩
  have taskInner : CallsTaskEntry inner.mem a.launch.tid :=
    child.memory.symm ▸ taskEntry_of_kept_ps chFr taskM
  obtain ⟨tMid, spMid, fsMid, procMid⟩ := pipeWrite_task_space_fs_ps taskInner wPost
  have spInst : (StdoutWrite.installed a.caller).currentSpace? = a.caller.mem.currentSpace? := by
    obtain ⟨_, eq⟩ := instFr.eq; rw [eq]; rfl
  have spChild : (StdoutWrite.childStore a.caller LinuxUser.Syscalls.Errno.ENOTTY.result m).currentSpace? = m.currentSpace? := by
    obtain ⟨_, eq⟩ := chFr.eq; rw [eq]; rfl
  have spInner : inner.mem.currentSpace? = a.caller.mem.currentSpace? := by
    rw [child.memory]; exact spChild.trans (phMem.1.trans (hExp1.memory.1.trans spInst))
  have fsInner : inner.mem.fileSystem = a.caller.mem.fileSystem := by
    have fsI : (StdoutWrite.installed a.caller).fileSystem = a.caller.mem.fileSystem := by obtain ⟨_, eq⟩ := instFr.eq; rw [eq]
    have fsC : (StdoutWrite.childStore a.caller LinuxUser.Syscalls.Errno.ENOTTY.result m).fileSystem = m.fileSystem := by obtain ⟨_, eq⟩ := chFr.eq; rw [eq]
    rw [child.memory]; exact fsC.trans ((fs_afterPhase_ps io.resumed).trans ((fs_afterPhase_ps hPh1).trans ((fs_afterTimers_ps hExp1).trans fsI)))
  have procInner : inner.mem.currentProcess? = a.caller.mem.currentProcess? := by
    rw [child.memory]
    exact (currentProcess_of_kept_pw chFr).trans
      ((currentProcess_afterPhase_pw io.resumed).trans
        ((currentProcess_afterPhase_pw hPh1).trans
          ((currentProcess_afterTimers_pw hExp1).trans (currentProcess_of_kept_pw instFr))))
  exact ⟨taskEntry_afterTimers_ps lastExp tMid, lastExp.memory.1.trans (spMid.trans spInner),
    (fs_afterTimers_ps lastExp).trans (fsMid.trans fsInner),
    (currentProcess_afterTimers_pw lastExp).trans (procMid.trans procInner)⟩

private theorem stdoutWriteRange_of_bufByte_ps {m : KernelData}
    (rep : FileRep m stdout .stdout) (hNe : field m stdout 40 64 ≠ field m stdout 32 64) :
    Within (field m stdout 40 64, 1) (0x417c00, 1032) := by
  rcases rep.writeBounds with ⟨_, hp0, he0⟩ | ⟨wb1, wb2, wb3, wb4⟩
  · exact (hNe (hp0.trans he0.symm)).elim
  · have hBuf : (FileKind.buffer stdout .stdout).toNat = 0x417c08 := by unfold FileKind.buffer; decide
    have hCap : FileKind.stdout.capacity = 1024 := rfl
    rw [hBuf] at wb1; rw [hBuf, hCap] at wb4
    have hLt : (field m stdout 40 64).toNat < (field m stdout 32 64).toNat := by
      rcases Nat.eq_or_lt_of_le wb3 with hEq | hLt
      · exact (hNe (BitVec.eq_of_toNat_eq hEq)).elim
      · exact hLt
    unfold Within; dsimp only
    have : (0x417c00 : BitVec 64).toNat = 0x417c00 := rfl
    omega

private theorem stdout_pending_advance_spent_ps {l m m' W}
    (inj : AllInjective m) (fr : KeptBytes m m' W)
    (hW : ∀ w ∈ W, StdoutWriteRange w)
    (hPend : Musl.Stdio.pending m' stdout = Musl.Stdio.pending m stdout + 1) :
    Loop.pipeSpent l m' = Loop.pipeSpent l m + 1 := by
  obtain ⟨_, eq⟩ := fr.eq
  have errEq (off : Nat) (ho : off = 40 ∨ off = 56) : field m' stderr off 64 = field m stderr off 64 := by
    have hLo : (stderr + BitVec.ofNat 64 off).toNat + 8 ≤ 0x419000 := by rcases ho with rfl | rfl <;> decide
    have hSub : Within (stderr + BitVec.ofNat 64 off, 8) (stderr, Musl.Stdio.fileBytes) := by
      rcases ho with rfl | rfl <;> (unfold Within; decide)
    apply fr.load (Nat.le_trans hLo (by decide))
    intro w hw
    rcases hW w hw with hSt | hO | hB | hE
    · exact inj.apart (Nat.le_trans hLo (by decide)) hSt.2 (.inl (by dsimp only; omega))
    · exact inj.apart (Nat.le_trans hLo (by decide)) (Nat.le_trans hO.2 (by decide))
        (NumDisjoint.within hSub hO (by unfold NumDisjoint; decide))
    · exact inj.apart (Nat.le_trans hLo (by decide)) (Nat.le_trans hB.2 (by decide))
        (NumDisjoint.within hSub hB (by unfold NumDisjoint; decide))
    · exact inj.apart (Nat.le_trans hLo (by decide)) (Nat.le_trans hE.2 (by decide))
        (NumDisjoint.within hSub hE (by unfold NumDisjoint; decide))
  have hErr : Musl.Stdio.pending m' stderr = Musl.Stdio.pending m stderr := by
    unfold Musl.Stdio.pending; rw [errEq 40 (.inl rfl), errEq 56 (.inr rfl)]
  have hPipes : m'.pipes = m.pipes := by rw [eq]
  change (Spec.Llama2c.pipeBytes { l.initial with external := m' } l.ports.sink).length +
    Musl.Stdio.pending m' stdout + Musl.Stdio.pending m' stderr =
    (Spec.Llama2c.pipeBytes { l.initial with external := m } l.ports.sink).length +
    Musl.Stdio.pending m stdout + Musl.Stdio.pending m stderr + 1
  simp only [Spec.Llama2c.pipeBytes, KernelData.pipe?, hPipes, hPend, hErr]; omega

private theorem chatInput_of_stdoutWrites_ps {l entry m m' W phase}
    (p : ChatPersistent l entry m) (repIn : FileRep m stdin .stdin)
    (hIn : ChatInputAt l { l.initial with external := m } phase)
    (fr : KeptBytes m m' W) (hW : ∀ w ∈ W, StdoutWriteRange w) :
    ChatInputAt l { l.initial with external := m' } phase := by
  obtain ⟨_, eq⟩ := fr.eq
  exact pipeInputWindow_of_writes_pw p repIn hIn (by rw [eq]; rfl) (by simp only [KernelData.pipe?, eq]) hW fr.bytes

private theorem stdinWindow_of_stdoutWrites_ps {l entry m m' W}
    (p : ChatPersistent l entry m) (repIn : FileRep m stdin .stdin)
    (hIn : StdinWindow l { l.initial with external := m })
    (fr : KeptBytes m m' W) (hW : ∀ w ∈ W, StdoutWriteRange w) :
    StdinWindow l { l.initial with external := m' } := by
  obtain ⟨n, hn⟩ := hIn
  obtain ⟨_, eq⟩ := fr.eq
  exact ⟨n, pipeInputWindow_of_writes_pw p repIn hn (by rw [eq]; rfl) (by simp only [KernelData.pipe?, eq]) hW fr.bytes⟩

private theorem writeRequest_footprint_bound_ps {l entry} {c0 : Call} {d0 bound : Nat}
    (p0 : ChatPersistent l entry c0.mem)
    (hBound : bound ≤ d0) (hd0' : d0 + 144 ≤ 32712)
    (hRsp0 : c0.rsp = (mainBase entry + 968) - BitVec.ofNat 64 d0)
    (hFile0 : word c0.args 7 = stdout) (hFs0 : word c0.args 53 = 0x418078) :
    ∀ rr ∈ WriteRequest.footprint c0, rr.1.toNat + rr.2 ≤ (mainBase entry + 968).toNat - bound := by
  have hLow := p0.window.low; have hHi := p0.window.high; have hSb := p0.layout.stackBase
  have rsp0Nat : c0.rsp.toNat = (mainBase entry + 968).toNat - d0 := by
    rw [hRsp0]; exact p0.window.at_ (by omega)
  have w0 : Llama2c.Calls.Window c0.mem c0.rsp 144 8 :=
    hRsp0 ▸ subWindow_ps p0.window (k := d0) (b := 144) (a := 8) (by omega) (by omega)
  intro rr hrr
  unfold WriteRequest.footprint at hrr
  rcases List.mem_append.mp hrr with h1 | hFileR
  · rcases List.mem_append.mp h1 with hSpill | hErr
    · unfold WriteRequest.spills WriteRequest.saved WriteRequest.vectors StackWords.ranges at hSpill
      simp only [List.mem_map, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hSpill
      obtain ⟨⟨k, _⟩, hk, rfl⟩ := hSpill
      have hk1 : 1 ≤ k.val := by rcases hk with (h | h | h | h | h | h) | (h | h | h | h | h) <;> cases h <;> decide
      have ilt := k.isLt; have sNat : (StackWords.slot c0 k).toNat = c0.rsp.toNat - 8 * k.val := w0.at_ (by omega)
      dsimp only; omega
    · unfold WriteRequest.errnoRanges at hErr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hErr
      have a112 : (WriteRequest.linkSlot c0).toNat = c0.rsp.toNat - 112 := by
        have hEq : WriteRequest.linkSlot c0 = c0.rsp - BitVec.ofNat 64 112 := by unfold WriteRequest.linkSlot; bv_omega
        rw [hEq]; exact w0.at_ (k := 112) (by decide)
      have a128 : (WriteRequest.linkSlot c0 - 16).toNat = c0.rsp.toNat - 128 := by
        have hEq : WriteRequest.linkSlot c0 - 16 = c0.rsp - BitVec.ofNat 64 128 := by unfold WriteRequest.linkSlot; bv_omega
        rw [hEq]; exact w0.at_ (k := 128) (by decide)
      have a144 : (WriteRequest.linkSlot c0 - 32).toNat = c0.rsp.toNat - 144 := by
        have hEq : WriteRequest.linkSlot c0 - 32 = c0.rsp - BitVec.ofNat 64 144 := by unfold WriteRequest.linkSlot; bv_omega
        rw [hEq]; exact w0.at_ (k := 144) (by decide)
      rcases hErr with rfl | rfl | rfl | rfl
      · dsimp only; omega
      · dsimp only; omega
      · dsimp only; omega
      · have errnoEq : Musl.errnoSlot (WriteRequest.prepared c0) (word c0.args 53) = 0x4180ac := by
          have prepFr := WriteRequest.frame c0
          have selfEq : memLoad (WriteRequest.prepared c0) 0x418078 64 = 0x418078 := by
            have eqL : memLoad (WriteRequest.prepared c0) 0x418078 64 = memLoad c0.mem 0x418078 64 := by
              apply prepFr.load_disj p0.window.injective (by decide)
              intro u hu
              unfold WriteRequest.spills WriteRequest.saved WriteRequest.vectors StackWords.ranges at hu
              simp only [List.mem_map, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
              obtain ⟨⟨k, _⟩, hk, rfl⟩ := hu
              have hk1 : 1 ≤ k.val := by rcases hk with (h | h | h | h | h | h) | (h | h | h | h | h) <;> cases h <;> decide
              have ilt := k.isLt; have sNat : (StackWords.slot c0 k).toNat = c0.rsp.toNat - 8 * k.val := w0.at_ (by omega)
              have h8078 : (0x418078 : BitVec 64).toNat + 8 ≤ 0x419000 := by decide
              exact ⟨by dsimp only; omega, .inl (by dsimp only; omega)⟩
            exact eqL.trans p0.errno.2.1
          unfold Musl.errnoSlot; rw [hFs0, selfEq]; decide
        rw [errnoEq]
        have h80ac : (0x4180ac : BitVec 64).toNat + 4 ≤ 0x419000 := by decide
        dsimp only; omega
  · obtain rfl := List.mem_singleton.mp hFileR; rw [WriteRequest.file, hFile0]
    have hOut232 : stdout.toNat + 232 ≤ 0x419000 := by decide
    dsimp only; omega

private theorem writeRequest_precise_apart_readCursors_ps {l entry} {c0 : Call} {d0 : Nat}
    (p0 : ChatPersistent l entry c0.mem)
    (hd0' : d0 + 144 ≤ 32712)
    (hRsp0 : c0.rsp = (mainBase entry + 968) - BitVec.ofNat 64 d0)
    (hFile0 : word c0.args 7 = stdout) (hFs0 : word c0.args 53 = 0x418078)
    {off : Nat} (hoff : off ∈ ([8, 16] : List Nat)) :
    ∀ rr ∈ WriteRequest.preciseWrites c0, Apart c0.mem (stdout + BitVec.ofNat 64 off) 8 rr.1 rr.2 := by
  have hLow := p0.window.low; have hHi := p0.window.high; have hSb := p0.layout.stackBase
  have rsp0Nat : c0.rsp.toNat = (mainBase entry + 968).toNat - d0 := by
    rw [hRsp0]; exact p0.window.at_ (by omega)
  have w0 : Llama2c.Calls.Window c0.mem c0.rsp 144 8 :=
    hRsp0 ▸ subWindow_ps p0.window (k := d0) (b := 144) (a := 8) (by omega) (by omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
  have hCurLo : (stdout + BitVec.ofNat 64 off).toNat + 8 ≤ 0x419000 := by rcases hoff with rfl | rfl <;> decide
  have hCurULim : (stdout + BitVec.ofNat 64 off).toNat + 8 ≤ Memory.userLimit := Nat.le_trans hCurLo (by decide)
  intro rr hrr
  unfold WriteRequest.preciseWrites at hrr
  rcases List.mem_append.mp hrr with h1 | hFileW
  · rcases List.mem_append.mp h1 with hSpill | hErr
    · unfold WriteRequest.spills WriteRequest.saved WriteRequest.vectors StackWords.ranges at hSpill
      simp only [List.mem_map, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hSpill
      obtain ⟨⟨k, _⟩, hk, rfl⟩ := hSpill
      have hk1 : 1 ≤ k.val := by rcases hk with (h | h | h | h | h | h) | (h | h | h | h | h) <;> cases h <;> decide
      have ilt := k.isLt; have sNat : (StackWords.slot c0 k).toNat = c0.rsp.toNat - 8 * k.val := w0.at_ (by omega)
      exact p0.window.injective.apart hCurULim (by dsimp only; omega) (.inl (by dsimp only; omega))
    · unfold WriteRequest.errnoRanges at hErr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hErr
      have a112 : (WriteRequest.linkSlot c0).toNat = c0.rsp.toNat - 112 := by
        have hEq : WriteRequest.linkSlot c0 = c0.rsp - BitVec.ofNat 64 112 := by unfold WriteRequest.linkSlot; bv_omega
        rw [hEq]; exact w0.at_ (k := 112) (by decide)
      have a128 : (WriteRequest.linkSlot c0 - 16).toNat = c0.rsp.toNat - 128 := by
        have hEq : WriteRequest.linkSlot c0 - 16 = c0.rsp - BitVec.ofNat 64 128 := by unfold WriteRequest.linkSlot; bv_omega
        rw [hEq]; exact w0.at_ (k := 128) (by decide)
      have a144 : (WriteRequest.linkSlot c0 - 32).toNat = c0.rsp.toNat - 144 := by
        have hEq : WriteRequest.linkSlot c0 - 32 = c0.rsp - BitVec.ofNat 64 144 := by unfold WriteRequest.linkSlot; bv_omega
        rw [hEq]; exact w0.at_ (k := 144) (by decide)
      rcases hErr with rfl | rfl | rfl | rfl
      · exact p0.window.injective.apart hCurULim (by dsimp only; omega) (.inl (by dsimp only; omega))
      · exact p0.window.injective.apart hCurULim (by dsimp only; omega) (.inl (by dsimp only; omega))
      · exact p0.window.injective.apart hCurULim (by dsimp only; omega) (.inl (by dsimp only; omega))
      · have errnoEq : Musl.errnoSlot (WriteRequest.prepared c0) (word c0.args 53) = 0x4180ac := by
          have prepFr := WriteRequest.frame c0
          have selfEq : memLoad (WriteRequest.prepared c0) 0x418078 64 = 0x418078 := by
            have eqL : memLoad (WriteRequest.prepared c0) 0x418078 64 = memLoad c0.mem 0x418078 64 := by
              apply prepFr.load_disj p0.window.injective (by decide)
              intro u hu
              unfold WriteRequest.spills WriteRequest.saved WriteRequest.vectors StackWords.ranges at hu
              simp only [List.mem_map, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
              obtain ⟨⟨k, _⟩, hk, rfl⟩ := hu
              have hk1 : 1 ≤ k.val := by rcases hk with (h | h | h | h | h | h) | (h | h | h | h | h) <;> cases h <;> decide
              have ilt := k.isLt; have sNat : (StackWords.slot c0 k).toNat = c0.rsp.toNat - 8 * k.val := w0.at_ (by omega)
              have h8078 : (0x418078 : BitVec 64).toNat + 8 ≤ 0x419000 := by decide
              exact ⟨by dsimp only; omega, .inl (by dsimp only; omega)⟩
            exact eqL.trans p0.errno.2.1
          unfold Musl.errnoSlot; rw [hFs0, selfEq]; decide
        rw [errnoEq]
        exact p0.window.injective.apart hCurULim (by decide) (.inl (by rcases hoff with rfl | rfl <;> decide))
  · unfold WriteRequest.fileWrites at hFileW
    rw [WriteRequest.file, hFile0] at hFileW
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hFileW
    rcases hFileW with rfl | rfl | rfl
    · exact p0.window.injective.apart hCurULim (by decide) (.inr (by rcases hoff with rfl | rfl <;> decide))
    · exact p0.window.injective.apart hCurULim (by decide) (.inl (by rcases hoff with rfl | rfl <;> decide))
    · exact p0.window.injective.apart hCurULim (by decide) (.inl (by rcases hoff with rfl | rfl <;> decide))

/-- Transport `ChatVisitHeap` and `encodeReserve` across any same-heap, same-space,
    same-process transition that preserves `H.allocs`, main's 976-byte frame,
    and `Alloc.sp + 8`. -/
private theorem chatVisitHeap_reserve_of_kept_ps {l entry m m' H rpos}
    (hVisit : ChatVisitHeap l entry m H)
    (hRes : encodeReserve entry rpos m H)
    (mh' : MainHeapState l entry m' H)
    (keptAllocs : BytesKept m m' H.allocs)
    (hProc : m'.currentProcess? = m.currentProcess?)
    (mainLoad : ∀ {off bits : Nat}, 0 < bits / 8 → off + bits / 8 ≤ 976 →
      memLoad m' (mainBase entry + BitVec.ofNat 64 off) bits =
        memLoad m (mainBase entry + BitVec.ofNat 64 off) bits) :
    ChatVisitHeap l entry m' H ∧ encodeReserve entry rpos m' H := by
  have h := hVisit.mainHeap
  have vocEq := mainLoad (off := 368) (bits := 64) (by decide) (by decide)
  have idxEq := mainLoad (off := 384) (bits := 64) (by decide) (by decide)
  have sv' : SortedValid entry m' :=
    hVisit.sortedValid.afterFrame h mh' vocEq idxEq (fun r hr _ i hi => keptAllocs r hr i hi)
  exact ⟨⟨mh', sv'⟩, encodeReserve.transport hRes hProc idxEq⟩

private theorem chatVisitHeap_reserve_of_stackWrites_ps {l entry m m' H rpos W}
    (p : ChatPersistent l entry m)
    (hVisit : ChatVisitHeap l entry m H)
    (hRes : encodeReserve entry rpos m H)
    (inv' : HeapInv (heapEnv l) m' H)
    (fr : KeptBytes m m' W)
    (hWHi : ∀ w ∈ W, (mainBase entry + 968).toNat - 32712 ≤ w.1.toNat ∧
      w.1.toNat + w.2 ≤ (mainBase entry + 968).toNat - 3255)
    (hTokDisj : ∀ w ∈ W, NumDisjoint (Alloc.sp (chatCaller entry) + 8, 8) w) :
    ChatVisitHeap l entry m' H ∧ encodeReserve entry rpos m' H := by
  have hLow := p.window.low; have hHi := p.window.high
  have hMainEq : mainBase entry = (mainBase entry + 968) - BitVec.ofNat 64 968 := by bv_omega
  have hMainNat : (mainBase entry).toNat = (mainBase entry + 968).toNat - 968 :=
    (congrArg BitVec.toNat hMainEq).trans (p.window.at_ (by omega : 968 ≤ 32712))
  have hTokNat : (Alloc.sp (chatCaller entry) + 8).toNat = (mainBase entry + 968).toNat - 3344 :=
    sp_add_toNat_ps p 8 (by decide)
  obtain ⟨_, eq⟩ := fr.eq
  have keptAllocs : BytesKept m m' H.allocs := by
    intro a ha i hi
    obtain ⟨r, hr, _, hlo, hhi⟩ := hVisit.mainHeap.inv.1.allocsGroup a ha
    have aLim : a.1.toNat + a.2 ≤ Memory.userLimit :=
      Nat.le_trans hhi (hVisit.mainHeap.inv.1.regionsLow r hr)
    have hIdx := toNat_add_ofNat aLim hi
    apply fr.bytes (a.1 + BitVec.ofNat 64 i) (by rw [hIdx]; omega)
    intro w hw
    have b := hWHi w hw
    obtain ⟨fx, hfx, fxLo, fxHi⟩ := p.layout.stackForeign
    rw [p.window.base] at fxLo fxHi
    have hInFx : Within w fx := ⟨by omega, by omega⟩
    have hInR : Within (a.1 + BitVec.ofNat 64 i, 1) r.range := by
      change r.base.toNat ≤ (a.1 + BitVec.ofNat 64 i).toNat ∧
        (a.1 + BitVec.ofNat 64 i).toNat + 1 ≤ r.base.toNat + r.len
      rw [hIdx]; exact ⟨by omega, by omega⟩
    exact p.window.injective.apart (by rw [hIdx]; omega) (by omega)
      (NumDisjoint.within hInR hInFx (hVisit.mainHeap.inv.1.regionsForeign r hr fx hfx))
  have mainLoad : ∀ {off bits : Nat}, 0 < bits / 8 → off + bits / 8 ≤ 976 →
      memLoad m' (mainBase entry + BitVec.ofNat 64 off) bits =
        memLoad m (mainBase entry + BitVec.ofNat 64 off) bits := by
    intro off bits hpos hfit
    have hOff := toNat_add_ofNat (a := mainBase entry) (n := 976) (by omega) (by omega : off < 976)
    apply fr.load (by rw [hOff]; omega)
    intro w hw; have b := hWHi w hw
    exact p.window.injective.apart (by rw [hOff]; omega) (by omega) (.inr (by dsimp only; omega))
  have tokEq : memLoad m' (Alloc.sp (chatCaller entry) + 8) 64 =
      memLoad m (Alloc.sp (chatCaller entry) + 8) 64 := by
    apply fr.load (by change (Alloc.sp (chatCaller entry) + 8).toNat + 8 ≤ Memory.userLimit; omega)
    intro w hw; have b := hWHi w hw
    exact p.window.injective.apart (by change (Alloc.sp (chatCaller entry) + 8).toNat + 8 ≤ Memory.userLimit; omega)
      (by omega) (hTokDisj w hw)
  have gsEq : memLoad m' 0x417324 32 = memLoad m 0x417324 32 := by
    apply fr.load (by decide)
    intro w hw
    have b := hWHi w hw
    have floor := p.layout.stackBase
    exact p.window.injective.apart (by decide) (by omega)
      (.inl (by change 0x417324 + 4 ≤ w.1.toNat; omega))
  have mh := hVisit.mainHeap.afterFrame inv' fr.space keptAllocs gsEq mainLoad tokEq
  exact chatVisitHeap_reserve_of_kept_ps hVisit hRes mh keptAllocs
    (currentProcess_of_kept_pw fr) mainLoad

/-- Unified post-stdout transport for `PipeMemoryAt`, `Alloc.sp + 92`,
    `Alloc.sp + 64` (the `.subsequent` token spill slot), `ChatVisitHeap`,
    and `encodeReserve`. -/
private theorem afterStdoutStep_pipeMemory_ps {l entry} {lc : Loop.Context}
    {m m' H phase epoch epoch' user rpos}
    (hCal : lc.caller = chatCaller entry) (hFiles : lc.files = [])
    (hTid : lc.tid = l.tid) (hEnv : lc.env = heapEnv l)
    (p : ChatPersistent l entry m) (p' : ChatPersistent l entry m')
    (mem : Loop.PipeMemoryAt l lc m H phase epoch user)
    (hVisit : ChatVisitHeap l entry m H)
    (hRes : encodeReserve entry rpos m H)
    (stdio' : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := m' })
    (input' : ChatInputAt l { l.initial with external := m' } phase)
    (tim' : VisitTimers epoch' m') (task' : CallsTaskEntry m' l.tid)
    (hSp : m'.currentSpace? = m.currentSpace?) (hFs : m'.fileSystem = m.fileSystem)
    (hProc : m'.currentProcess? = m.currentProcess?)
    (hKept : StdoutBytesKept entry (Alloc.sp (chatCaller entry)) m m') :
    Loop.PipeMemoryAt l lc m' H phase epoch' user ∧
    memLoad m' (Alloc.sp lc.caller + 92) 32 = memLoad m (Alloc.sp lc.caller + 92) 32 ∧
    Readable m' (Alloc.sp lc.caller + 64) 4 ∧
    memLoad m' (Alloc.sp lc.caller + 64) 32 = memLoad m (Alloc.sp lc.caller + 64) 32 ∧
    ChatVisitHeap l entry m' H ∧
    encodeReserve entry rpos m' H := by
  have hLow := p.window.low; have hHi := p.window.high; have hSb := p.layout.stackBase
  have hSpEq : Alloc.sp (chatCaller entry) = (mainBase entry + 968) - BitVec.ofNat 64 3352 := chatCaller_sp_eq entry
  have hSpNat : (Alloc.sp (chatCaller entry)).toNat = (mainBase entry + 968).toNat - 3352 := by
    rw [hSpEq]; exact p.window.at_ (by decide : 3352 ≤ 32712)
  have hAbove := hKept.above p (by omega)
  have hPm' := pipeMemory_afterStdout hCal hFiles hTid hEnv p p' mem stdio' input' tim' task' hSp hFs hKept
  obtain ⟨inv', keptAllocs⟩ := hKept.heapInv p (hEnv ▸ mem.heap) hSp hFs (by omega)
  have hMainEq : mainBase entry = (mainBase entry + 968) - BitVec.ofNat 64 968 := by bv_omega
  have hMainNat : (mainBase entry).toNat = (mainBase entry + 968).toNat - 968 :=
    (congrArg BitVec.toNat hMainEq).trans (p.window.at_ (by omega : 968 ≤ 32712))
  have hTokNat : (Alloc.sp (chatCaller entry) + 8).toNat = (mainBase entry + 968).toNat - 3344 :=
    sp_add_toNat_ps p 8 (by decide)
  obtain ⟨hVisit', hRes'⟩ := chatVisitHeap_reserve_of_kept_ps hVisit hRes
    (mainHeapState_afterStdout p hVisit.mainHeap hSp hFs hKept) keptAllocs hProc
    (fun {off bits} _ hfit => by
      have hOff := toNat_add_ofNat (a := mainBase entry) (n := 976) (by omega) (by omega : off < 976)
      exact memLoad_from_above_ps hAbove (by rw [hOff]; omega) (by rw [hOff]; omega))
  have h92Eq : Alloc.sp (chatCaller entry) + 92 = (mainBase entry + 968) - BitVec.ofNat 64 3260 := by
    rw [hSpEq]; exact bv_sub_add_ps _ 3352 92 (by decide)
  have h64Eq : Alloc.sp (chatCaller entry) + 64 = (mainBase entry + 968) - BitVec.ofNat 64 3288 := by
    rw [hSpEq]; exact bv_sub_add_ps _ 3352 64 (by decide)
  have h92Nat : (Alloc.sp (chatCaller entry) + 92).toNat = (mainBase entry + 968).toNat - 3260 := by
    rw [h92Eq]; exact p.window.at_ (by decide : 3260 ≤ 32712)
  have h64Nat : (Alloc.sp (chatCaller entry) + 64).toNat = (mainBase entry + 968).toNat - 3288 := by
    rw [h64Eq]; exact p.window.at_ (by decide : 3288 ≤ 32712)
  refine ⟨hPm', ?_, ?_, ?_, hVisit', hRes'⟩
  · rw [hCal]; exact memLoad_from_above_ps hAbove (by omega) (by omega)
  · rw [hCal, h64Eq]; exact p'.window.readAt (k := 3288) (n := 4) (by decide) (by decide)
  · rw [hCal]; exact memLoad_from_above_ps hAbove (by omega) (by omega)

/-! ### Section 1: Scanner input construction and post-scan state transport -/

/-- Construct `Decode.Input` directly from `ChatPersistent`, `PipeMemoryAt`,
    and `BytePiecesOk` at a sampled chat position. -/
theorem scannerInputPipe {l entry} {lc : Loop.Context} {s : Compute.Greedy.Site}
    {out : Regs} {store : KernelData} {H : HeapState} {phase : ChatInputPhase}
    {epoch : KernelData} {user : List UInt8}
    (hCal : lc.caller = chatCaller entry)
    (p : ChatPersistent l entry store)
    (mem : Loop.PipeMemoryAt l lc store H phase epoch user)
    (hTokObj : word (chatCaller entry).args 6 = mainBase entry + 368)
    (hV4 : word out 4 = Alloc.sp (chatCaller entry))
    (hDf : (out[22]'(by decide)).get 1 = 0)
    (hSid : (s.index out).toNat < 32000)
    (hByte : BytePiecesOk store (word (chatCaller entry).args 6)) :
    Decode.Input s out store (word (chatCaller entry).args 6)
      (memLoad store (word (chatCaller entry).args 6) 64) := by
  have hLow := p.window.low; have hHi := p.window.high; have hSb := p.layout.stackBase
  have hSpEq : Alloc.sp (chatCaller entry) = (mainBase entry + 968) - BitVec.ofNat 64 3352 := chatCaller_sp_eq entry
  have hBotEq : Decode.Scan.bottom out = (mainBase entry + 968) - BitVec.ofNat 64 4472 := by
    unfold Decode.Scan.bottom; rw [hV4, hSpEq]; exact bv_sub_sub_ps _ 3352 1120
  have hBotNat : (Decode.Scan.bottom out).toNat = (mainBase entry + 968).toNat - 4472 := by
    rw [hBotEq]; exact p.window.at_ (by decide : 4472 ≤ 32712)
  have hRoom : Decode.Scan.Room out store := by
    unfold Decode.Scan.Room; rw [hBotEq]
    exact ⟨p.window.readAt (k := 4472) (n := 1224) (by decide) (by decide),
      p.window.writeAt (k := 4472) (n := 1224) (by decide) (by decide),
      fun x y _ _ => p.window.injective x y trivial trivial⟩
  have hTokEq : word (chatCaller entry).args 6 = (mainBase entry + 968) - BitVec.ofNat 64 600 := by
    rw [hTokObj]; generalize mainBase entry = mb; bv_omega
  have hTokNat : (word (chatCaller entry).args 6).toNat = (mainBase entry + 968).toNat - 600 := by
    rw [hTokEq]; exact p.window.at_ (by decide : 600 ≤ 32712)
  have hTokRd544 : Readable store (word (chatCaller entry).args 6) 544 := by
    rw [hTokEq]; exact p.window.readAt (k := 600) (n := 544) (by decide) (by decide)
  obtain ⟨H', hs'⟩ := p.heapState
  obtain ⟨t, sorted, hVoc, _, _, _, hRec, _, _, _⟩ := hs'.tokenizer
  have hBaseEq : memLoad store (word (chatCaller entry).args 6) 64 = t.vocab := by
    rw [hTokObj]; exact hVoc
  have hTableRd : Readable store t.vocab 256000 := (FileHeap.allocationAccess hs'.inv hRec.vocab).1
  have hEntry := hRec.entries (s.index out).toNat hSid
  have hSrcEq : Decode.source s out store t.vocab = t.ptr store (s.index out).toNat := rfl
  have hOwn := hEntry.owned
  have hStr := hEntry.string
  obtain ⟨r, hr, _, hLoR, _⟩ := hs'.inv.1.allocsGroup _ hOwn
  have hPos : 0 < (t.ptr store (s.index out).toNat).toNat :=
    Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (by decide : 0 < BackingStore.pageSize) (hs'.inv.1.regionsAboveZero r hr)) hLoR
  have hBotForeign : FileHeap.Foreign (heapEnv l) (Decode.Scan.bottom out) 1224 := by
    obtain ⟨fx, hfx, fxLo, fxHi⟩ := p.layout.stackForeign
    rw [p.window.base] at fxLo fxHi
    refine ⟨fx, hfx, ?_, ?_⟩
    · omega
    · omega
  have hSep : Apart store (t.ptr store (s.index out).toNat)
      ((Tokenizer.piece (s.index out).toNat).length + 1) (Decode.Scan.bottom out) 1224 :=
    alloc_apart hs'.inv p.window.injective hOwn hStr.2.1.1 hRoom.low hBotForeign
  obtain ⟨hLit, hTbl⟩ := Decode.Scan.constantsOfImage p.rodata
  have hStatApart {ptr : Ptr} {n : Nat} (hEnd : ptr.toNat + n ≤ 0x419000) :
      Apart store ptr n (Decode.Scan.bottom out) 1224 :=
    p.window.injective.apart (Nat.le_trans hEnd (by decide)) hRoom.low (.inl (by dsimp only; omega))
  have hBytes : ∀ x : UInt8, CString store (Decode.byteAddress (word (chatCaller entry).args 6) x) (Decode.single x) ∧
      Apart store (Decode.byteAddress (word (chatCaller entry).args 6) x) ((Decode.single x).length + 1)
        (Decode.Scan.bottom out) 1224 := by
    intro x
    have hx := x.toNat_lt
    have hBOff : Decode.byteAddress (word (chatCaller entry).args 6) x =
        word (chatCaller entry).args 6 + BitVec.ofNat 64 (2 * x.toNat + 32) := by
      unfold Decode.byteAddress; rw [BitVec.ofNat_add]; exact BitVec.add_assoc ..
    have hBAddr : (Decode.byteAddress (word (chatCaller entry).args 6) x).toNat =
        (word (chatCaller entry).args 6).toNat + (2 * x.toNat + 32) := by
      rw [hBOff]; exact toNat_add_ofNat hTokRd544.1 (by omega)
    have hSz : (Decode.single x).length ≤ 1 := by unfold Decode.single; split <;> simp
    have hRd2 : Readable store (Decode.byteAddress (word (chatCaller entry).args 6) x) 2 :=
      hTokRd544.sub (by omega) (by omega)
    exact ⟨Decode.byteString hRd2 (hByte x).1 (hByte x).2,
      p.window.injective.apart (by omega) hRoom.low (.inr (by dsimp only; omega))⟩
  have hFmt : memLoad store (word out 4 + 56) 64 = word out 4 + 96 := by
    rw [hV4]; exact hCal ▸ mem.format
  have hTokSlot : memLoad store (word out 4 + 32) 64 = word (chatCaller entry).args 6 := by
    rw [hV4]; exact hCal ▸ mem.tokenizer
  rw [hBaseEq]
  refine ⟨hRoom, hFmt, hTokSlot, hTokRd544.sub (Nat.le_refl _) (by omega), hBaseEq, hTableRd,
    hSrcEq ▸ hStr, hSrcEq ▸ hPos, hSrcEq ▸ hSep, hBytes,
    hLit, hStatApart (by decide +kernel), hTbl, hStatApart (by decide), hDf⟩

/-- Transport `ChatPersistent`, `ChatVisitHeap`, `encodeReserve`, `PipeMemoryAt`,
    `pipeSpent`, `Alloc.sp + 92`, and `BytePiecesOk` across `lookupWrites ++ Scan.writes`. -/
private theorem afterScanPipeV5 {l entry} {lc : Loop.Context} {s : Compute.Greedy.Site}
    {out : Regs} {store k : KernelData} {H : HeapState} {phase : ChatInputPhase}
    {epoch : KernelData} {user : List UInt8} {rpos : Nat}
    (hCal : lc.caller = chatCaller entry) (hFiles : lc.files = [])
    (_hTid : lc.tid = l.tid) (hEnv : lc.env = heapEnv l)
    (p : ChatPersistent l entry store)
    (mem : Loop.PipeMemoryAt l lc store H phase epoch user)
    (hVisit : ChatVisitHeap l entry store H)
    (hRes : encodeReserve entry rpos store H)
    (hTokObj : word (chatCaller entry).args 6 = mainBase entry + 368)
    (hV4 : word out 4 = Alloc.sp (chatCaller entry))
    (hByte : BytePiecesOk store (word (chatCaller entry).args 6))
    (fr : KeptBytes store k (Decode.lookupWrites s (Decode.Lookup.previous s out == 1) out ++
      Decode.Scan.writes s (Decode.Lookup.previous s out == 1) out)) :
    (memLoad k (Alloc.sp lc.caller + 92) 32 = memLoad store (Alloc.sp lc.caller + 92) 32 ∧
      ChatPersistent l entry k ∧ ChatVisitHeap l entry k H ∧ encodeReserve entry rpos k H) ∧
    (∃ phase' epoch' user', Loop.PipeMemoryAt l lc k H phase' epoch' user') ∧
    Loop.pipeSpent l k = Loop.pipeSpent l store ∧
    BytePiecesOk k (word (chatCaller entry).args 6) := by
  have hLow := p.window.low; have hHi := p.window.high; have hSb := p.layout.stackBase
  have hSpEq : Alloc.sp (chatCaller entry) = (mainBase entry + 968) - BitVec.ofNat 64 3352 := chatCaller_sp_eq entry
  have hSpNat : (Alloc.sp (chatCaller entry)).toNat = (mainBase entry + 968).toNat - 3352 := by
    rw [hSpEq]; exact p.window.at_ (by decide : 3352 ≤ 32712)
  have hWBounds : ∀ w ∈ Decode.lookupWrites s (Decode.Lookup.previous s out == 1) out ++
      Decode.Scan.writes s (Decode.Lookup.previous s out == 1) out,
      ((mainBase entry + 968).toNat - 4472 ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ (mainBase entry + 968).toNat - 3255) ∧
      (w.1.toNat + w.2 ≤ (Alloc.sp (chatCaller entry)).toNat ∨
        ((Alloc.sp (chatCaller entry)).toNat + 64 ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ (Alloc.sp (chatCaller entry)).toNat + 80) ∨
        ((Alloc.sp (chatCaller entry)).toNat + 96 ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ (Alloc.sp (chatCaller entry)).toNat + 97)) := by
    have h64 : (word out 4 + 64).toNat = (mainBase entry + 968).toNat - 3288 := by
      rw [hV4]; exact sp_add_toNat_ps p 64 (by decide)
    have h72 : (word out 4 + 72).toNat = (mainBase entry + 968).toNat - 3280 := by
      rw [hV4]; exact sp_add_toNat_ps p 72 (by decide)
    have h96 : (word out 4 + 96).toNat = (mainBase entry + 968).toNat - 3256 := by
      rw [hV4]; exact sp_add_toNat_ps p 96 (by decide)
    have hSub8 : (word out 4 - 8).toNat = (mainBase entry + 968).toNat - 3360 := by
      rw [hV4]; exact sp_sub_toNat_ps p 8 (by decide)
    have hBot : (Decode.Scan.bottom out).toNat = (mainBase entry + 968).toNat - 4472 := by
      unfold Decode.Scan.bottom; rw [hV4]; exact sp_sub_toNat_ps p 1120 (by decide)
    intro w hw
    rcases List.mem_append.mp hw with hLu | hSc
    · unfold Decode.lookupWrites at hLu
      split at hLu
      · cases s with
        | initial => cases hLu
        | subsequent =>
          simp only [Decode.Bos.writes, List.mem_singleton] at hLu; subst hLu
          exact ⟨⟨by dsimp only; omega, by dsimp only; omega⟩, .inr (.inl ⟨by dsimp only; omega, by dsimp only; omega⟩)⟩
      · cases hLu
    · unfold Decode.Scan.writes at hSc
      rcases List.mem_append.mp hSc with hPre | hPost
      · rcases List.mem_append.mp hPre with hSl | hPush
        · generalize (Decode.Lookup.previous s out == 1) = bos at hSl
          cases s with
          | initial =>
            cases bos with
            | false =>
              simp only [Decode.Scan.slots, List.mem_singleton] at hSl; subst hSl
              exact ⟨⟨by dsimp only; omega, by dsimp only; omega⟩, .inr (.inl ⟨by dsimp only; omega, by dsimp only; omega⟩)⟩
            | true =>
              simp only [Decode.Scan.slots, List.mem_singleton] at hSl; subst hSl
              exact ⟨⟨by dsimp only; omega, by dsimp only; omega⟩, .inr (.inl ⟨by dsimp only; omega, by dsimp only; omega⟩)⟩
          | subsequent =>
            cases bos with
            | true =>
              simp only [Decode.Scan.slots, List.mem_singleton] at hSl; subst hSl
              exact ⟨⟨by dsimp only; omega, by dsimp only; omega⟩, .inr (.inl ⟨by dsimp only; omega, by dsimp only; omega⟩)⟩
            | false =>
              simp only [Decode.Scan.slots, List.mem_cons, List.not_mem_nil, or_false] at hSl
              rcases hSl with rfl | rfl <;>
                exact ⟨⟨by dsimp only; omega, by dsimp only; omega⟩, .inr (.inl ⟨by dsimp only; omega, by dsimp only; omega⟩)⟩
        · obtain rfl := List.mem_singleton.mp hPush
          exact ⟨⟨by dsimp only; omega, by dsimp only; omega⟩, .inl (by dsimp only; omega)⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hPost
        rcases hPost with rfl | rfl
        · exact ⟨⟨by dsimp only; omega, by dsimp only; omega⟩, .inr (.inr ⟨by dsimp only; omega, by dsimp only; omega⟩)⟩
        · have hSf : Musl.Fmt.sscanfFrame = 1112 := rfl
          exact ⟨⟨by dsimp only; omega, by dsimp only; omega⟩, .inl (by dsimp only; omega)⟩
  have hHigh : ∀ w ∈ Decode.lookupWrites s (Decode.Lookup.previous s out == 1) out ++
      Decode.Scan.writes s (Decode.Lookup.previous s out == 1) out,
      0x419000 ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ Memory.userLimit := by
    intro w hw; have b := (hWBounds w hw).1; exact ⟨by omega, by omega⟩
  have hDisjSlot {off n : Nat} (h1 : off + n ≤ 2384)
      (hOut : off + n ≤ 64 ∨ (80 ≤ off ∧ off + n ≤ 96) ∨ 97 ≤ off) :
      ∀ w ∈ Decode.lookupWrites s (Decode.Lookup.previous s out == 1) out ++
        Decode.Scan.writes s (Decode.Lookup.previous s out == 1) out,
        NumDisjoint (Alloc.sp (chatCaller entry) + BitVec.ofNat 64 off, n) w := by
    have hA : (Alloc.sp (chatCaller entry) + BitVec.ofNat 64 off).toNat = (mainBase entry + 968).toNat - (3352 - off) := by
      rw [hSpEq, bv_sub_add_ps _ 3352 off (by omega)]; exact p.window.at_ (by omega)
    intro w hw
    rcases (hWBounds w hw).2 with hB | ⟨h64, h80⟩ | ⟨h96, h97⟩
    · exact .inr (by dsimp only; omega)
    · rcases hOut with hLo | ⟨hM1, hM2⟩ | hHiO
      · exact .inl (by dsimp only; omega)
      · exact .inr (by dsimp only; omega)
      · exact .inr (by dsimp only; omega)
    · rcases hOut with hLo | ⟨hM1, hM2⟩ | hHiO
      · exact .inl (by dsimp only; omega)
      · exact .inl (by dsimp only; omega)
      · exact .inr (by dsimp only; omega)
  have hLocal : ∀ w ∈ Decode.lookupWrites s (Decode.Lookup.previous s out == 1) out ++
      Decode.Scan.writes s (Decode.Lookup.previous s out == 1) out,
      ChatLocalWrite entry w ∧ NumDisjoint (stdin, Musl.Stdio.fileBytes) w ∧
      NumDisjoint (Alloc.sp (chatCaller entry) + 1167, 1) w := by
    intro w hw
    have b := (hWBounds w hw).1
    have hInEnd : stdin.toNat + Musl.Stdio.fileBytes ≤ 0x419000 := by decide
    exact ⟨.inl ⟨4472, 3255, by decide, by decide, b.1, b.2, (hDisjSlot (off := 8) (n := 8) (by decide) (.inl (by decide)) w hw).symm⟩,
      .inl (by dsimp only; omega),
      hDisjSlot (off := 1167) (n := 1) (by decide) (.inr (.inr (by decide))) w hw⟩
  have pK : ChatPersistent l entry k :=
    p.afterLocalWrites fr (fun w hw => (hLocal w hw).1) (fun w hw => (hLocal w hw).2.1) (fun w hw => (hLocal w hw).2.2)
  have hCountEq : memLoad k (Alloc.sp lc.caller + 92) 32 = memLoad store (Alloc.sp lc.caller + 92) 32 := by
    rw [hCal]
    have hA : (Alloc.sp (chatCaller entry) + 92).toNat = (mainBase entry + 968).toNat - 3260 :=
      sp_add_toNat_ps p 92 (by decide)
    apply fr.load (by change (Alloc.sp (chatCaller entry) + 92).toNat + 4 ≤ Memory.userLimit; omega)
    intro w hw
    exact p.window.injective.apart (by change (Alloc.sp (chatCaller entry) + 92).toNat + 4 ≤ Memory.userLimit; omega)
      (hHigh w hw).2 (hDisjSlot (off := 92) (n := 4) (by decide) (.inr (.inl ⟨by decide, by decide⟩)) w hw)
  have hSpentEq : Loop.pipeSpent l k = Loop.pipeSpent l store :=
    pipeSpent_eq_of_highWrites_ps p.window.injective fr hHigh
  have hHeapW : ∀ w ∈ Decode.lookupWrites s (Decode.Lookup.previous s out == 1) out ++
      Decode.Scan.writes s (Decode.Lookup.previous s out == 1) out,
      w.1.toNat + w.2 ≤ Memory.userLimit ∧
      ((0x419000 ≤ w.1.toNat ∧ ∀ r ∈ H.regions, NumDisjoint r.range w) ∨ ∃ a ∈ H.allocs, Within w a) := by
    intro w hw
    have b := (hWBounds w hw).1
    refine ⟨by omega, .inl ⟨by omega, fun r hr => ?_⟩⟩
    obtain ⟨fx, hfx, fxLo, fxHi⟩ := p.layout.stackForeign
    rw [p.window.base] at fxLo fxHi
    have hInFx : Within w fx := ⟨by omega, by omega⟩
    exact NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hInFx ((hEnv ▸ mem.heap).1.regionsForeign r hr fx hfx)
  have hSlots : ∀ off bits, Loop.liveSlot off bits →
      ∀ w ∈ Decode.lookupWrites s (Decode.Lookup.previous s out == 1) out ++
        Decode.Scan.writes s (Decode.Lookup.previous s out == 1) out,
        NumDisjoint (Alloc.sp lc.caller + BitVec.ofNat 64 off, bits / 8) w := by
    intro off bits hLive w hw
    rw [hCal]
    rcases hLive with hMem | ⟨rfl, hWat⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hMem
      rcases hMem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hDisjSlot (off := 16) (n := 8) (by decide) (.inl (by decide)) w hw
      · exact hDisjSlot (off := 24) (n := 8) (by decide) (.inl (by decide)) w hw
      · exact hDisjSlot (off := 32) (n := 8) (by decide) (.inl (by decide)) w hw
      · exact hDisjSlot (off := 44) (n := 4) (by decide) (.inl (by decide)) w hw
      · exact hDisjSlot (off := 48) (n := 8) (by decide) (.inl (by decide)) w hw
      · exact hDisjSlot (off := 56) (n := 8) (by decide) (.inl (by decide)) w hw
      · exact hDisjSlot (off := 92) (n := 4) (by decide) (.inr (.inl ⟨by decide, by decide⟩)) w hw
    · rcases hWat with rfl | rfl | ⟨i, rfl⟩
      · exact hDisjSlot (off := 8) (n := 8) (by decide) (.inl (by decide)) w hw
      · exact hDisjSlot (off := 2376) (n := 8) (by decide) (.inr (.inr (by decide))) w hw
      · exact hDisjSlot (off := 2328 + 8 * i.val) (n := 8) (by have := i.isLt; omega) (.inr (.inr (by omega))) w hw
  have hText : ∀ w ∈ Decode.lookupWrites s (Decode.Lookup.previous s out == 1) out ++
      Decode.Scan.writes s (Decode.Lookup.previous s out == 1) out,
      NumDisjoint (Alloc.sp lc.caller + 656, user.length + 1) w := by
    rw [hCal]; intro w hw
    exact hDisjSlot (off := 656) (n := user.length + 1) (by have := mem.userFit; omega) (.inr (.inr (by decide))) w hw
  have hTokens : ∀ w ∈ Decode.lookupWrites s (Decode.Lookup.previous s out == 1) out ++
      Decode.Scan.writes s (Decode.Lookup.previous s out == 1) out,
      NumDisjoint (lc.tokens, 4608) w := by
    intro w hw
    obtain ⟨r, hr, _, hLoR, hHiR⟩ := (hEnv ▸ mem.heap).1.allocsGroup _ mem.allocated
    obtain ⟨_, hReg⟩ := (hHeapW w hw).2.resolve_right (by
      rintro ⟨a, ha, hWa⟩
      obtain ⟨r', hr', _, hLoR', hHiR'⟩ := (hEnv ▸ mem.heap).1.allocsGroup a ha
      obtain ⟨fx, hfx, fxLo, fxHi⟩ := p.layout.stackForeign
      rw [p.window.base] at fxLo fxHi
      have b := (hWBounds w hw).1
      have hDisjFx := (hEnv ▸ mem.heap).1.regionsForeign r' hr' fx hfx
      have hW1 := hWa.1; have hW2 := hWa.2
      rcases hDisjFx with h1 | h2
      · change r'.base.toNat + r'.len ≤ fx.1.toNat at h1; omega
      · change fx.1.toNat + fx.2 ≤ r'.base.toNat at h2; omega)
    exact NumDisjoint.within ⟨hLoR, hHiR⟩ ⟨Nat.le_refl _, Nat.le_refl _⟩ (hReg r hr)
  have hStorageK := (mem.toStorage.afterWritesAt fr hHeapW hSlots hText hTokens (mem.quiet.afterWrites fr)).1
  have hKsK : { ({ l.initial with external := store }) with external := k } = { l.initial with external := k } := rfl
  have hStdioK : PipeStdioInv l (FileHeap.owns H) lc.files { l.initial with external := k } := by
    rw [hFiles]
    exact hKsK ▸ Prompt.stackWindow (s := { l.initial with external := store }) (hFiles ▸ mem.stdio) fr
      (p.stackApart hHigh)
      (fun i hi w hw => p.apartFromStatic (ChatPersistent.stdinLiveByteBound (hFiles ▸ mem.stdio).staticIn hi) (hHigh w hw))
  have hInputK : ChatInputAt l { l.initial with external := k } phase :=
    hKsK ▸ Prompt.inputAfterStack (s := { l.initial with external := store }) mem.input (hFiles ▸ mem.stdio).staticIn fr
      (p.stackApart hHigh)
      (fun i hi w hw => p.apartFromStatic (ChatPersistent.stdinLiveByteBound (hFiles ▸ mem.stdio).staticIn hi) (hHigh w hw))
  have hByteK : BytePiecesOk k (word (chatCaller entry).args 6) := by
    have hTokEq : word (chatCaller entry).args 6 = (mainBase entry + 968) - BitVec.ofNat 64 600 := by
      rw [hTokObj]; generalize mainBase entry = mb; bv_omega
    have hTokNat : (word (chatCaller entry).args 6).toNat = (mainBase entry + 968).toNat - 600 := by
      rw [hTokEq]; exact p.window.at_ (by decide : 600 ≤ 32712)
    have hTokRd544 : Readable store (word (chatCaller entry).args 6) 544 := by
      rw [hTokEq]; exact p.window.readAt (k := 600) (n := 544) (by decide) (by decide)
    intro x
    have hx := x.toNat_lt
    have hBOff : Decode.byteAddress (word (chatCaller entry).args 6) x =
        word (chatCaller entry).args 6 + BitVec.ofNat 64 (2 * x.toNat + 32) := by
      unfold Decode.byteAddress; rw [BitVec.ofNat_add]; exact BitVec.add_assoc ..
    have hBAddr : (Decode.byteAddress (word (chatCaller entry).args 6) x).toNat =
        (word (chatCaller entry).args 6).toNat + (2 * x.toNat + 32) := by
      rw [hBOff]; exact toNat_add_ofNat hTokRd544.1 (by omega)
    have hB1Addr : (Decode.byteAddress (word (chatCaller entry).args 6) x + 1).toNat =
        (Decode.byteAddress (word (chatCaller entry).args 6) x).toNat + 1 :=
      toNat_add_ofNat (by omega : (Decode.byteAddress (word (chatCaller entry).args 6) x).toNat + 2 ≤ Memory.userLimit) (by decide : 1 < 2)
    have hKeepByte {a : Ptr} (hLoA : (mainBase entry + 968).toNat - 600 ≤ a.toNat)
        (hHiA : a.toNat + 1 ≤ Memory.userLimit) : memLoad k a 8 = memLoad store a 8 := by
      apply fr.load (by change a.toNat + 1 ≤ Memory.userLimit; exact hHiA)
      intro w hw; have b := (hWBounds w hw).1
      exact p.window.injective.apart hHiA (by omega) (.inr (by dsimp only; omega))
    exact ⟨(hKeepByte (by omega) (by omega)).trans (hByte x).1,
      (hKeepByte (by omega) (by omega)).trans (hByte x).2⟩
  obtain ⟨hVisitK, hResK⟩ := chatVisitHeap_reserve_of_stackWrites_ps p hVisit hRes (hEnv ▸ hStorageK.heap) fr
    (fun w hw => ⟨Nat.le_trans (Nat.sub_le_sub_left (by omega : 4472 ≤ 32712) _) (hWBounds w hw).1.1,
      (hWBounds w hw).1.2⟩)
    (hDisjSlot (off := 8) (n := 8) (by decide) (.inl (by decide)))
  exact ⟨⟨hCountEq, pK, hVisitK, hResK⟩, ⟨phase, epoch, user, ⟨hStorageK, hStdioK, hInputK, mem.userFit, taskEntry_of_kept_ps fr mem.task⟩⟩,
    hSpentEq, hByteK⟩

/-! ### Section 2: EOS `putchar('\n')` (`pipeNewlineReady`) -/

private theorem eosOverflowEntry_ps {l entry H p c}
    (pP : ChatPersistent l entry p.mem)
    (stdioP : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := p.mem })
    (hPRsp : p.rsp = (mainBase entry + 968) - BitVec.ofNat 64 3360)
    (hPRet : p.Returnable) (tail : Putchar.Tail p c) :
    Overflow.Entry c := by
  have hLow := pP.window.low; have hHi := pP.window.high; have hSb := pP.layout.stackBase
  have hCRsp : c.rsp = (mainBase entry + 968) - BitVec.ofNat 64 3360 := tail.stack.trans hPRsp
  have hW : Llama2c.Calls.Window c.mem c.rsp 32 8 :=
    tail.memory.symm ▸ hCRsp ▸ subWindow_ps pP.window (k := 3360) (b := 32) (a := 8) (by decide) (by decide)
  refine ⟨by unfold Overflow.fp; rw [tail.file, tail.memory]; exact pP.stdoutAccess stdioP.staticOut,
    ⟨fun i => hW.readAt (k := 8 * i.val) (by have := i.isLt; omega) (by have := i.isLt; omega),
     fun i hi0 => hW.writeAt (k := 8 * i.val) (by have := i.isLt; omega)
       (by have := i.isLt; have : 1 ≤ i.val := Nat.pos_of_ne_zero (fun h => hi0 (Fin.ext h)); omega),
     fun i j hij => hW.apartAt (k := 8 * i.val) (k' := 8 * j.val) (by have := i.isLt; omega) (by have := j.isLt; omega)
       (by have := i.isLt; omega) (by have := j.isLt; omega) (by have : i.val ≠ j.val := fun h => hij (Fin.ext h); omega)⟩,
    fun i => ?_, by unfold Call.Returnable Call.ret; rw [tail.stack, tail.memory]; exact hPRet⟩
  unfold Overflow.fp; rw [tail.file, tail.memory]
  have hi := i.isLt
  have hSlotEq : StackWords.slot c i = (mainBase entry + 968) - BitVec.ofNat 64 (3360 + 8 * i.val) := by
    unfold StackWords.slot; rw [hCRsp, bv_sub_sub_ps]
  have hSNat : (StackWords.slot c i).toNat = (mainBase entry + 968).toNat - (3360 + 8 * i.val) := by
    rw [hSlotEq]; exact pP.window.at_ (by omega)
  have hOutHi : stdout.toNat + Musl.Stdio.fileBytes ≤ 0x419000 := by decide
  exact pP.window.injective.apart (by omega) (by decide) (.inr (by dsimp only; omega))

private theorem eosOverflowSetup_ps {l entry H p c phase}
    (pP : ChatPersistent l entry p.mem)
    (stdioP : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := p.mem })
    (inputP : ChatInputAt l { l.initial with external := p.mem } phase)
    (taskP : CallsTaskEntry p.mem l.tid)
    (hPRsp : p.rsp = (mainBase entry + 968) - BitVec.ofNat 64 3360)
    (tail : Putchar.Tail p c) :
    let mS := Overflow.setup c
    ChatPersistent l entry mS ∧
    PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := mS } ∧
    ChatInputAt l { l.initial with external := mS } phase ∧
    CallsTaskEntry mS l.tid ∧
    Loop.pipeSpent l mS = Loop.pipeSpent l p.mem ∧
    StdoutBytesKept entry (Alloc.sp (chatCaller entry)) p.mem mS ∧
    field mS stdout 72 64 = field p.mem stdout 72 64 ∧
    field mS stdout 144 32 = field p.mem stdout 144 32 ∧
    (Overflow.fresh c → field mS stdout 40 64 = 0x417c08 ∧ field mS stdout 32 64 = 0x417c08 + 1024) ∧
    (¬ Overflow.fresh c → field mS stdout 40 64 = field p.mem stdout 40 64 ∧
      field mS stdout 32 64 = field p.mem stdout 32 64) := by
  intro mS
  have hLow := pP.window.low; have hHi := pP.window.high; have hSb := pP.layout.stackBase
  have hCRsp : c.rsp = (mainBase entry + 968) - BitVec.ofNat 64 3360 := tail.stack.trans hPRsp
  have hSpEq : Alloc.sp (chatCaller entry) = (mainBase entry + 968) - BitVec.ofNat 64 3352 := chatCaller_sp_eq entry
  have hSpNat : (Alloc.sp (chatCaller entry)).toNat = (mainBase entry + 968).toNat - 3352 := by
    rw [hSpEq]; exact pP.window.at_ (by decide : 3352 ≤ 32712)
  have hSentNat : (Alloc.sp (chatCaller entry) + 1167).toNat = (mainBase entry + 968).toNat - 2185 := by
    change (Alloc.sp (chatCaller entry) + BitVec.ofNat 64 1167).toNat = _
    rw [hSpEq, bv_sub_add_ps _ 3352 1167 (by decide)]; exact pP.window.at_ (by decide : 2185 ≤ 32712)
  have hSlot1Eq : StackWords.slot c (1 : Overflow.Slot) = (mainBase entry + 968) - BitVec.ofNat 64 3368 := by
    unfold StackWords.slot; rw [hCRsp]; exact bv_sub_sub_ps _ 3360 8
  have hSlot2Eq : StackWords.slot c (2 : Overflow.Slot) = (mainBase entry + 968) - BitVec.ofNat 64 3376 := by
    unfold StackWords.slot; rw [hCRsp]; exact bv_sub_sub_ps _ 3360 16
  have hByteEq : Overflow.byteSlot c = (mainBase entry + 968) - BitVec.ofNat 64 3369 := by
    unfold Overflow.byteSlot; rw [hSlot2Eq]; change (_ + BitVec.ofNat 64 7) = _; exact bv_sub_add_ps _ 3376 7 (by decide)
  have hChildEq : Overflow.childSlot c = (mainBase entry + 968) - BitVec.ofNat 64 3392 := by
    unfold Overflow.childSlot StackWords.slot; rw [hCRsp]; exact bv_sub_sub_ps _ 3360 32
  have hSetupFr : KeptBytes p.mem mS (Overflow.setupWrites c) := tail.memory ▸ Overflow.setupFrame c
  have hFp : Overflow.fp c = stdout := tail.file
  have hSetupFacts : ∀ w ∈ Overflow.setupWrites c,
      ChatLocalWrite entry w ∧ StdoutWriteRange w ∧
      NumDisjoint (stdin, Musl.Stdio.fileBytes) w ∧
      NumDisjoint (Alloc.sp (chatCaller entry) + 1167, 1) w ∧
      (((mainBase entry + 968).toNat - 32712 ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ (Alloc.sp (chatCaller entry)).toNat) ∨
        Within w (stdout, Musl.Stdio.fileBytes)) := by
    intro w hw
    unfold Overflow.setupWrites Overflow.entryWrites Overflow.modeWrites at hw
    rw [hFp] at hw
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    have hOutBounds : (stdout + 136).toNat + 4 ≤ 0x419000 ∧ (stdout + 8).toNat + 16 ≤ 0x419000 ∧
        (stdout + 56).toNat + 8 ≤ 0x419000 ∧ (stdout + 32).toNat + 16 ≤ 0x419000 := by decide
    rcases hw with (rfl | rfl) | (rfl | rfl | rfl | rfl | rfl)
    · have sf := pP.belowChatSp_facts (w := (StackWords.slot c (1 : Overflow.Slot), 8)) (k := 3368)
        (by decide) (by decide) (by dsimp only; decide) hSlot1Eq
      have hN : (StackWords.slot c (1 : Overflow.Slot)).toNat = (mainBase entry + 968).toNat - 3368 := by
        rw [hSlot1Eq]; exact pP.window.at_ (by decide : 3368 ≤ 32712)
      exact ⟨sf.1, .inl sf.2.2.2, sf.2.1, sf.2.2.1, .inl ⟨by dsimp only; omega, by dsimp only; omega⟩⟩
    · have sf := pP.belowChatSp_facts (w := (Overflow.byteSlot c, 1)) (k := 3369)
        (by decide) (by decide) (by dsimp only; decide) hByteEq
      have hN : (Overflow.byteSlot c).toNat = (mainBase entry + 968).toNat - 3369 := by
        rw [hByteEq]; exact pP.window.at_ (by decide : 3369 ≤ 32712)
      exact ⟨sf.1, .inl sf.2.2.2, sf.2.1, sf.2.2.1, .inl ⟨by dsimp only; omega, by dsimp only; omega⟩⟩
    · have sf := pP.belowChatSp_facts (w := (Overflow.childSlot c, 8)) (k := 3392)
        (by decide) (by decide) (by dsimp only; decide) hChildEq
      have hN : (Overflow.childSlot c).toNat = (mainBase entry + 968).toNat - 3392 := by
        rw [hChildEq]; exact pP.window.at_ (by decide : 3392 ≤ 32712)
      exact ⟨sf.1, .inl sf.2.2.2, sf.2.1, sf.2.2.1, .inl ⟨by dsimp only; omega, by dsimp only; omega⟩⟩
    all_goals
      exact ⟨.inr (.inr (.inl (by unfold Within; decide))), .inr (.inl (by unfold Within; decide)),
        by unfold NumDisjoint; decide, .inr (by dsimp only; omega), .inr (by unfold Within; decide)⟩
  have pS := pP.afterLocalWrites hSetupFr (fun w hw => (hSetupFacts w hw).1)
    (fun w hw => (hSetupFacts w hw).2.2.1) (fun w hw => (hSetupFacts w hw).2.2.2.1)
  have hSbk : StdoutBytesKept entry (Alloc.sp (chatCaller entry)) p.mem mS :=
    StdoutBytesKept.of_bytes pP hSetupFr.bytes
      (fun w hw => by rcases (hSetupFacts w hw).2.2.2.2 with h1 | h2; exact .inl h1; exact .inr (.inl h2)) (by omega)
  have hInS := chatInput_of_stdoutWrites_ps pP stdioP.staticIn inputP hSetupFr (fun w hw => (hSetupFacts w hw).2.1)
  have hTaskS := taskEntry_of_kept_ps hSetupFr taskP
  have hStagedFr : KeptBytes p.mem (Overflow.staged c) (Overflow.entryWrites c) := tail.memory ▸ Overflow.stageFrame c
  have hStagedHigh : ∀ w ∈ Overflow.entryWrites c, 0x419000 ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ Memory.userLimit := by
    intro w hw; simp only [Overflow.entryWrites, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact (pP.belowChatSp_facts (w := (StackWords.slot c (1 : Overflow.Slot), 8)) (k := 3368) (by decide) (by decide) (by dsimp only; decide) hSlot1Eq).2.2.2
    · exact (pP.belowChatSp_facts (w := (Overflow.byteSlot c, 1)) (k := 3369) (by decide) (by decide) (by dsimp only; decide) hByteEq).2.2.2
  have hStagedLoad (off bits : Nat) (hlo : 0 < bits / 8) (hhi : off + bits / 8 ≤ Musl.Stdio.fileBytes) :
      field (Overflow.staged c) stdout off bits = field p.mem stdout off bits := by
    have hA := toNat_add_ofNat (a := stdout) (n := Musl.Stdio.fileBytes) (by decide) (show off < Musl.Stdio.fileBytes by omega)
    have hOutE : stdout.toNat + Musl.Stdio.fileBytes ≤ 0x419000 := by decide
    apply hStagedFr.load (by rw [hA]; omega)
    intro w hw; exact pP.apartFromStatic (by rw [hA]; omega) (hStagedHigh w hw)
  have hStagedRep : FileRep (Overflow.staged c) stdout .stdout := by
    have hOld := stdioP.staticOut
    apply hOld.words (hStagedFr.readable hOld.readable) (hStagedFr.writable hOld.writable)
      (hStagedFr.readable hOld.bufRead) (hStagedFr.writable hOld.bufWrite)
    intro off bits hMem; have hFit := repWordsFit _ hMem; exact hStagedLoad off bits hFit.1 hFit.2
  have hSetupFields :
      FileRep mS stdout .stdout ∧ Musl.Stdio.pending mS stdout = Musl.Stdio.pending p.mem stdout ∧
      field mS stdout 72 64 = field p.mem stdout 72 64 ∧ field mS stdout 144 32 = field p.mem stdout 144 32 ∧
      (Overflow.fresh c → field mS stdout 40 64 = 0x417c08 ∧ field mS stdout 32 64 = 0x417c08 + 1024) ∧
      (¬ Overflow.fresh c → field mS stdout 40 64 = field p.mem stdout 40 64 ∧
        field mS stdout 32 64 = field p.mem stdout 32 64) := by
    by_cases hFr : Overflow.fresh c
    · have hEqMS : mS = Overflow.opened c := by simp [mS, Overflow.setup, hFr]
      rw [hEqMS]
      have hLinkFr : KeptBytes (Overflow.staged c) (Overflow.modeLink c) [(Overflow.childSlot c, 8)] := KeptBytes.store _ _ _
      have hLinkHi := (pP.belowChatSp_facts (w := (Overflow.childSlot c, 8)) (k := 3392) (by decide) (by decide) (by dsimp only; decide) hChildEq).2.2.2
      have hLinkLoad (off bits : Nat) (hlo : 0 < bits / 8) (hhi : off + bits / 8 ≤ Musl.Stdio.fileBytes) :
          field (Overflow.modeLink c) stdout off bits = field p.mem stdout off bits := by
        have hA := toNat_add_ofNat (a := stdout) (n := Musl.Stdio.fileBytes) (by decide) (show off < Musl.Stdio.fileBytes by omega)
        have hOutE : stdout.toNat + Musl.Stdio.fileBytes ≤ 0x419000 := by decide
        exact (hLinkFr.load (by rw [hA]; omega) fun w hw => by
          obtain rfl := List.mem_singleton.mp hw
          exact Apart.of_space' hStagedFr.space (pP.apartFromStatic (by rw [hA]; omega) hLinkHi)).trans
          (hStagedLoad off bits hlo hhi)
      have hLinkRep : FileRep (Overflow.modeLink c) stdout .stdout := by
        apply hStagedRep.words (hLinkFr.readable hStagedRep.readable) (hLinkFr.writable hStagedRep.writable)
          (hLinkFr.readable hStagedRep.bufRead) (hLinkFr.writable hStagedRep.bufWrite)
        intro off bits hMem; have hFit := repWordsFit _ hMem
        exact (hLinkLoad off bits hFit.1 hFit.2).trans (hStagedLoad off bits hFit.1 hFit.2).symm
      have hLinkAcc : FileAccess (Overflow.modeLink c) stdout :=
        WriteRequest.fileAccessOfSpace (pP.stdoutAccess stdioP.staticOut) (hStagedFr.trans hLinkFr).space
      have hEn := Towrite.enabledRep hLinkAcc hLinkRep
      have hPend0 : Musl.Stdio.pending p.mem stdout = 0 := by
        have hF0 : field p.mem stdout 32 64 = 0 := by unfold Overflow.fresh at hFr; rwa [hFp, tail.memory] at hFr
        rcases stdioP.staticOut.writeBounds with ⟨hb, hp0, _⟩ | ⟨h1, h2, h3, _⟩
        · dsimp only at hb hp0; unfold Musl.Stdio.pending; rw [hb, hp0]; simp
        · dsimp only at h1 h2 h3; rw [hF0] at h3
          have hBuf : (FileKind.buffer stdout .stdout).toNat = 0x417c08 := by unfold FileKind.buffer; decide
          have hZ0 : (0 : BitVec 64).toNat = 0 := rfl
          rw [hBuf] at h1; omega
      have hTwFr : KeptBytes (Overflow.modeLink c) (Overflow.opened c) (Towrite.writes (Overflow.fp c)) := by
        unfold Overflow.opened Overflow.marked; exact Towrite.frame (Overflow.modeLink c) (Overflow.fp c)
      have hTwKeep (off bits : Nat) (hlo : 0 < bits / 8) (hhi : off + bits / 8 ≤ Musl.Stdio.fileBytes)
          (hd1 : off + bits / 8 ≤ 136 ∨ 140 ≤ off) (hd2 : off + bits / 8 ≤ 8 ∨ 24 ≤ off)
          (hd3 : off + bits / 8 ≤ 56 ∨ 64 ≤ off) (hd4 : off + bits / 8 ≤ 32 ∨ 48 ≤ off) :
          field (Overflow.opened c) stdout off bits = field (Overflow.modeLink c) stdout off bits := by
        apply hTwFr.load (hLinkAcc.readAt off _ hhi hlo).1
        intro w hw; rw [hFp] at hw
        simp only [Towrite.writes, Towrite.markedWrites, Towrite.windowWrites,
          List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl
        · exact hLinkAcc.apartAt off _ 136 4 hhi (by decide) hlo (by decide) hd1
        · exact hLinkAcc.apartAt off _ 8 16 hhi (by decide) hlo (by decide) hd2
        · exact hLinkAcc.apartAt off _ 56 8 hhi (by decide) hlo (by decide) hd3
        · exact hLinkAcc.apartAt off _ 32 16 hhi (by decide) hlo (by decide) hd4
      have hOpEq : Overflow.opened c = Towrite.win (Overflow.modeLink c) stdout := by
        unfold Overflow.opened Overflow.marked Towrite.win; rw [hFp]
      let mM := Towrite.markMode (Overflow.modeLink c) stdout
      have hMarkAcc : FileAccess mM stdout :=
        WriteRequest.fileAccessOfSpace hLinkAcc (Towrite.markFrame (Overflow.modeLink c) stdout).space
      have hMarkRep : FileRep mM stdout .stdout := Towrite.markedRep hLinkAcc hLinkRep
      have hClear := KeptBytes.store mM (stdout + 8) (0 : BitVec 128)
      have hTf : WriteRequest.Reset (Towrite.asWriter mM stdout) stdout
          (field mM stdout 88 64) (field mM stdout 96 64 + field mM stdout 88 64) :=
        WriteRequest.resetWindow (WriteRequest.fileAccessOfSpace hMarkAcc hClear.space) _ _
      refine ⟨hOpEq ▸ hEn.1, ?_,
        (hTwKeep 72 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hLinkLoad 72 64 (by decide) (by decide)),
        (hTwKeep 144 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hLinkLoad 144 32 (by decide) (by decide)),
        fun _ => ?_, fun h => (h hFr).elim⟩
      · rw [hPend0, hOpEq]; exact hEn.2
      · rw [hOpEq]; constructor
        · change field (Towrite.asWriter mM stdout) stdout 40 64 = 0x417c08
          rw [hTf.pos, hMarkRep.buf]; unfold FileKind.buffer; decide
        · change field (Towrite.asWriter mM stdout) stdout 32 64 = 0x417c08 + 1024
          rw [hTf.end_, hMarkRep.size, hMarkRep.buf]; unfold FileKind.buffer FileKind.capacity; decide
    · have hEqMS : mS = Overflow.staged c := by simp [mS, Overflow.setup, hFr]
      rw [hEqMS]
      exact ⟨hStagedRep, by unfold Musl.Stdio.pending; rw [hStagedLoad 40 64 (by decide) (by decide), hStagedLoad 56 64 (by decide) (by decide)],
        hStagedLoad 72 64 (by decide) (by decide), hStagedLoad 144 32 (by decide) (by decide),
        fun h => (hFr h).elim, fun _ => ⟨hStagedLoad 40 64 (by decide) (by decide), hStagedLoad 32 64 (by decide) (by decide)⟩⟩
  have hSpentS : Loop.pipeSpent l mS = Loop.pipeSpent l p.mem := by
    obtain ⟨_, eq⟩ := hSetupFr.eq
    have errEq (off : Nat) (ho : off = 40 ∨ off = 56) : field mS stderr off 64 = field p.mem stderr off 64 := by
      have hLo : (stderr + BitVec.ofNat 64 off).toNat + 8 ≤ 0x419000 := by rcases ho with rfl | rfl <;> decide
      have hSub : Within (stderr + BitVec.ofNat 64 off, 8) (stderr, Musl.Stdio.fileBytes) := by
        rcases ho with rfl | rfl <;> (unfold Within; decide)
      apply hSetupFr.load (Nat.le_trans hLo (by decide))
      intro w hw
      rcases (hSetupFacts w hw).2.1 with hSt | hO | hB | hE
      · exact pP.window.injective.apart (Nat.le_trans hLo (by decide)) hSt.2 (.inl (by dsimp only; omega))
      · exact pP.window.injective.apart (Nat.le_trans hLo (by decide)) (Nat.le_trans hO.2 (by decide))
          (NumDisjoint.within hSub hO (by unfold NumDisjoint; decide))
      · exact pP.window.injective.apart (Nat.le_trans hLo (by decide)) (Nat.le_trans hB.2 (by decide))
          (NumDisjoint.within hSub hB (by unfold NumDisjoint; decide))
      · exact pP.window.injective.apart (Nat.le_trans hLo (by decide)) (Nat.le_trans hE.2 (by decide))
          (NumDisjoint.within hSub hE (by unfold NumDisjoint; decide))
    have hErr : Musl.Stdio.pending mS stderr = Musl.Stdio.pending p.mem stderr := by
      unfold Musl.Stdio.pending; rw [errEq 40 (.inl rfl), errEq 56 (.inr rfl)]
    have hPipes : mS.pipes = p.mem.pipes := by rw [eq]
    change (Spec.Llama2c.pipeBytes { l.initial with external := mS } l.ports.sink).length +
      Musl.Stdio.pending mS stdout + Musl.Stdio.pending mS stderr =
      (Spec.Llama2c.pipeBytes { l.initial with external := p.mem } l.ports.sink).length +
      Musl.Stdio.pending p.mem stdout + Musl.Stdio.pending p.mem stderr
    simp only [Spec.Llama2c.pipeBytes, KernelData.pipe?, hPipes, hSetupFields.2.1, hErr]
  have hStdioS : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := mS } := by
    obtain ⟨_, eq⟩ := hSetupFr.eq
    exact stdioInv_of_stdout_update stdioP pP (by rw [eq]; rfl) (pipeFrame_of_kept_ps hSetupFr stdioP.pipes)
      hSetupFields.1 (stdinWindow_of_stdoutWrites_ps pP stdioP.staticIn stdioP.input hSetupFr (fun w hw => (hSetupFacts w hw).2.1))
      (by rw [hSpentS]; exact stdioP.budget) (fun w hw => (hSetupFacts w hw).2.1) hSetupFr.bytes
  exact ⟨pS, hStdioS, hInS, hTaskS, hSpentS, hSbk, hSetupFields.2.2.1, hSetupFields.2.2.2.1,
    hSetupFields.2.2.2.2.1, hSetupFields.2.2.2.2.2⟩

private theorem eosFirstPutcharBranch_ps {K : Knows} {α : Type}
    {obs : KernelState → Decision → List α} {Q : List α → Thread KernelData → Prop} {acc : List α}
    {l entry} {lc : Loop.Context} {s : Compute.Greedy.Site} {w : Regs}
    {m : KernelData} {H : HeapState} {phase : ChatInputPhase} {epoch : KernelData}
    {user : List UInt8} {p : Call} {countVal : BitVec 32} {rpos : Nat}
    (hCal : lc.caller = chatCaller entry) (hFiles : lc.files = [])
    (hTid : lc.tid = l.tid) (hEnv : lc.env = heapEnv l)
    (pM : ChatPersistent l entry m) (mem : Loop.PipeMemoryAt l lc m H phase epoch user)
    (hVisit : ChatVisitHeap l entry m H) (hRes : encodeReserve entry rpos m H)
    (hCountM : memLoad m (Alloc.sp lc.caller + 92) 32 = countVal)
    (args : Newline.Args (.eos s) w m p)
    (pP : ChatPersistent l entry p.mem)
    (stdioP : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := p.mem })
    (inputP : ChatInputAt l { l.initial with external := p.mem } phase)
    (taskP : CallsTaskEntry p.mem l.tid) (hTimP : VisitTimers epoch p.mem)
    (hSpentP : Loop.pipeSpent l p.mem = Loop.pipeSpent l m)
    (hSbkPush : StdoutBytesKept entry (Alloc.sp (chatCaller entry)) m p.mem)
    (hSpPush : p.mem.currentSpace? = m.currentSpace?) (hFsPush : p.mem.fileSystem = m.fileSystem)
    (hProcPush : p.mem.currentProcess? = m.currentProcess?)
    (hPRsp : p.rsp = (mainBase entry + 968) - BitVec.ofNat 64 3360)
    (hPFs : word p.args 53 = 0x418078)
    (hCap : Loop.pipeSpent l p.mem + 1 ≤ Spec.Llama2c.outMax)
    (hTrig : Putchar.line p ∨ Putchar.pos p = Putchar.last p)
    (hFlush : ∀ c, Putchar.Tail p c → Overflow.flush c)
    (hTarget : field p.mem stdout 72 64 = Img.link "__stdout_write") :
    ∃ (S : CallsSpec true) (key : S.Ctx) (inputLimit n : Nat),
      S.size key ≤ inputLimit ∧ n ≤ 157 ∧
      CallsBudgetAt Img.image "putchar" S inputLimit n ∧
      S.pre key p.args p.mem ∧
      (∀ o rs, S.post key o rs →
        Loop.PipeNewlineReturn l lc p m H o rs
          (fun k => memLoad k (Alloc.sp lc.caller + 92) 32 = countVal ∧
            ChatPersistent l entry k ∧ ChatVisitHeap l entry k H ∧ encodeReserve entry rpos k H)
          Public.history) ∧
      (∀ u rs, Stopped Img.image lc.tid u → S.exit key lc.tid u rs → Q (acc ++ callsObserved obs rs) u) ∧
      (∀ u rs, S.StoreFaultEvidence K Img.image lc.tid u → S.fault K key lc.tid u rs → Q (acc ++ callsObserved obs rs) u) := by
  have hLow := pM.window.low; have hHi := pM.window.high; have hSb := pM.layout.stackBase
  have hSpNat : (Alloc.sp (chatCaller entry)).toNat = (mainBase entry + 968).toNat - 3352 := by
    rw [chatCaller_sp_eq]; exact pM.window.at_ (by decide : 3352 ≤ 32712)
  obtain ⟨sp, hSpP, _⟩ := pP.sys.space
  let ctx : FirstProbe.Context := ⟨p, l, sp, epoch⟩
  have hInnerPack (c : Call) (tail : Putchar.Tail p c) (v0 : Regs) (inner : Call)
      (live : Overflow.Live c v0) (child : Overflow.WriterChild c v0 (Overflow.setup c) inner) :
      let hChildEq : Overflow.childSlot c = (mainBase entry + 968) - BitVec.ofNat 64 3392 := by
        unfold Overflow.childSlot StackWords.slot; rw [tail.stack, hPRsp]; exact bv_sub_sub_ps _ 3360 32
      ChatPersistent l entry inner.mem ∧
      PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := inner.mem } ∧
      ChatInputAt l { l.initial with external := inner.mem } phase ∧
      CallsTaskEntry inner.mem l.tid ∧
      Loop.pipeSpent l inner.mem = Loop.pipeSpent l p.mem ∧
      word inner.args 53 = 0x418078 ∧
      inner.mem.currentSpace? = some sp ∧
      inner.Returnable ∧
      VisitTimers epoch inner.mem ∧
      StdoutBytesKept entry (Alloc.sp (chatCaller entry)) p.mem inner.mem ∧
      inner.mem.currentSpace? = m.currentSpace? ∧
      inner.mem.fileSystem = m.fileSystem ∧
      inner.mem.currentProcess? = m.currentProcess? := by
    obtain ⟨pS, stdioS, inputS, taskS, spentS, sbkS, _, _, _, _⟩ :=
      eosOverflowSetup_ps pP stdioP inputP taskP hPRsp tail
    have hChildEq : Overflow.childSlot c = (mainBase entry + 968) - BitVec.ofNat 64 3392 := by
      unfold Overflow.childSlot StackWords.slot; rw [tail.stack, hPRsp]; exact bv_sub_sub_ps _ 3360 32
    have hLinkFr : KeptBytes (Overflow.setup c) inner.mem [(Overflow.childSlot c, 8)] :=
      child.memory ▸ KeptBytes.store _ _ Overflow.writePC
    have hChildF := pS.belowChatSp_facts (w := (Overflow.childSlot c, 8)) (k := 3392)
      (by decide) (by decide) (by dsimp only; decide) hChildEq
    have pIn := pS.afterLocalWrites hLinkFr (fun r hr => by obtain rfl := List.mem_singleton.mp hr; exact hChildF.1)
      (fun r hr => by obtain rfl := List.mem_singleton.mp hr; exact hChildF.2.1)
      (fun r hr => by obtain rfl := List.mem_singleton.mp hr; exact hChildF.2.2.1)
    have hLinkHi : ∀ r ∈ ([(Overflow.childSlot c, 8)] : List Range), 0x419000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ Memory.userLimit :=
      fun r hr => by obtain rfl := List.mem_singleton.mp hr; exact hChildF.2.2.2
    have hKsI : { ({ l.initial with external := Overflow.setup c }) with external := inner.mem } = { l.initial with external := inner.mem } := rfl
    have stdioIn := hKsI ▸ Prompt.stackWindow (s := { l.initial with external := Overflow.setup c }) stdioS hLinkFr
      (pS.stackApart hLinkHi)
      (fun i hi r hr => pS.apartFromStatic (ChatPersistent.stdinLiveByteBound stdioS.staticIn hi) (hLinkHi r hr))
    have inputIn := hKsI ▸ Prompt.inputAfterStack (s := { l.initial with external := Overflow.setup c }) inputS stdioS.staticIn hLinkFr
      (pS.stackApart hLinkHi)
      (fun i hi r hr => pS.apartFromStatic (ChatPersistent.stdinLiveByteBound stdioS.staticIn hi) (hLinkHi r hr))
    have hEnt := eosOverflowEntry_ps pP stdioP hPRsp args.canReturn tail
    have hWr4 := (Overflow.setupFrame c).writable (hEnt.room.write 4 (by decide))
    have hRetEq : inner.ret = Overflow.writePC := by
      unfold Call.ret; rw [child.memory, child.stack]; exact memLoad_memStore_kernel Img.code _ _ (by decide) (by decide) _ hWr4
    have hSpI : inner.mem.currentSpace? = p.mem.currentSpace? := by
      obtain ⟨_, eq1⟩ := (tail.memory ▸ Overflow.setupFrame c).eq
      obtain ⟨_, eq2⟩ := hLinkFr.eq; rw [eq2, eq1]; rfl
    have hFsI : inner.mem.fileSystem = p.mem.fileSystem := by
      obtain ⟨_, eq1⟩ := (tail.memory ▸ Overflow.setupFrame c).eq
      obtain ⟨_, eq2⟩ := hLinkFr.eq; rw [eq2, eq1]
    have hSbkLink : StdoutBytesKept entry (Alloc.sp (chatCaller entry)) (Overflow.setup c) inner.mem :=
      StdoutBytesKept.of_bytes pS hLinkFr.bytes (fun r hr => by
        obtain rfl := List.mem_singleton.mp hr
        have hCN : (Overflow.childSlot c).toNat = (mainBase entry + 968).toNat - 3392 := by
          rw [hChildEq]; exact pS.window.at_ (by decide : 3392 ≤ 32712)
        exact .inl ⟨by dsimp only; omega, by dsimp only; omega⟩) (by omega)
    exact ⟨pIn, stdioIn, inputIn, taskEntry_of_kept_ps hLinkFr taskS,
      (pipeSpent_eq_of_highWrites_ps pS.window.injective hLinkFr hLinkHi).trans spentS,
      (congrArg Prod.fst (child.saved.2.2.2.2.2.2.trans (live.ctrl.trans tail.saved.2.2.2.2.2.2))).trans hPFs,
      hSpI.trans hSpP,
      ⟨by rw [child.stack]; exact hLinkFr.readable ((Overflow.setupFrame c).readable (hEnt.room.read 4)),
        by rw [hRetEq]; decide⟩,
      (hTimP.afterWrites (tail.memory ▸ Overflow.setupFrame c)).afterWrites hLinkFr,
      sbkS.trans hSbkLink, hSpI.trans hSpPush, hFsI.trans hFsPush,
      (currentProcess_of_kept_pw hLinkFr).trans ((currentProcess_of_kept_pw (tail.memory ▸ Overflow.setupFrame c)).trans hProcPush)⟩
  refine ⟨FirstPutchar.spec, ctx, 0, 157, Nat.le_refl _, Nat.le_refl _, FirstPutchar.budget 0,
    ⟨⟨rfl, rfl⟩, ⟨⟨pP.stdoutAccess stdioP.staticOut, stdioP.staticOut, hTrig⟩, hTimP, fun c tail => ?_⟩⟩, ?_,
    fun _ _ _ h => h.elim, fun _ _ _ h => h.elim⟩
  · have hEnt := eosOverflowEntry_ps pP stdioP hPRsp args.canReturn tail
    obtain ⟨_, _, _, _, _, _, h72S, _, _, _⟩ := eosOverflowSetup_ps pP stdioP inputP taskP hPRsp tail
    have hChildEq : Overflow.childSlot c = (mainBase entry + 968) - BitVec.ofNat 64 3392 := by
      unfold Overflow.childSlot StackWords.slot; rw [tail.stack, hPRsp]; exact bv_sub_sub_ps _ 3360 32
    have hByteEq : Overflow.byteSlot c = (mainBase entry + 968) - BitVec.ofNat 64 3369 := by
      unfold Overflow.byteSlot StackWords.slot; rw [tail.stack, hPRsp]
      change (_ - BitVec.ofNat 64 3360) - BitVec.ofNat 64 16 + BitVec.ofNat 64 7 = _
      rw [bv_sub_sub_ps, bv_sub_add_ps _ 3376 7 (by decide)]
    have hByteNat : (Overflow.byteSlot c).toNat = (mainBase entry + 968).toNat - 3369 := by
      rw [hByteEq]; exact pP.window.at_ (by decide : 3369 ≤ 32712)
    refine {
      entry := hEnt
      allowed := by unfold Overflow.fp; rw [tail.file, tail.memory]; exact Fwritex.outputAllowed stdioP.staticOut (.inl rfl)
      send := hFlush c tail
      target := by unfold Overflow.fp; rw [tail.file, h72S]; exact hTarget
      callback := fun v0 inner live child => by
        obtain ⟨pIn, stdioIn, _, taskIn, hSpentI, hInFs, hSpIn, hInRet, hTimIn, _, _, _⟩ :=
          hInnerPack c tail v0 inner live child
        have hInRspNat : inner.rsp.toNat = (mainBase entry + 968).toNat - 3392 := by
          rw [child.stack, hChildEq]; exact pIn.window.at_ (by decide : 3392 ≤ 32712)
        have hSrcRd : Readable inner.mem (word inner.args 6) (word inner.args 2).toNat := by
          rw [child.source, child.count, hByteEq]; exact pIn.window.readAt (k := 3369) (n := 1) (by decide) (by decide)
        have hSrcAway : PieceSrcAway entry inner.rsp (word inner.args 6) (word inner.args 2).toNat := by
          rw [child.source, child.count]
          have h1 : (1 : BitVec 64).toNat = 1 := rfl
          exact PieceSrcAway.of_above pIn (by omega) (by omega) (by have := pIn.top; omega)
        exact firstProbeRoom_withEpoch_ps
          (pIn.firstProbeRoomAway stdioIn taskIn.current hSpIn (child.file.trans tail.file) hInFs
            (d := 3392) (by decide) (by decide) (child.stack.trans hChildEq) hInRet hSrcRd hSrcAway
            (by rw [child.count]; decide) (by rw [child.count, hSpentI]; exact hCap)) hTimIn
      saved := fun v0 inner live child probeBefore m0 deep io sub i hi r hr => by
        obtain ⟨pIn, stdioIn, _, _, _, hInFs, _, _, _, _, _, _⟩ := hInnerPack c tail v0 inner live child
        have hSlotEq : StackWords.slot c i = (mainBase entry + 968) - BitVec.ofNat 64 (3360 + 8 * i.val) := by
          unfold StackWords.slot; rw [tail.stack, hPRsp, bv_sub_sub_ps]
        have hSlotNat : (StackWords.slot c i).toNat = (mainBase entry + 968).toNat - (3360 + 8 * i.val) := by
          rw [hSlotEq]; exact pIn.window.at_ (by omega)
        have hInRspNat : inner.rsp.toNat = (mainBase entry + 968).toNat - 3392 := by
          rw [child.stack, hChildEq]; exact pIn.window.at_ (by decide : 3392 ≤ 32712)
        rcases List.mem_append.mp hr with hSw | hDeep
        · have wf := stdoutWrites_facts_pw pIn (child.file.trans tail.file) (d := 3392) (by decide) (by decide) (child.stack.trans hChildEq) r hSw
          apply pIn.window.injective.apart (by omega) wf.2.2
          rcases wf.2.1 with ⟨_, hHiR⟩ | hO
          · exact .inr (by dsimp only; omega)
          · have : stdout.toNat + Musl.Stdio.fileBytes ≤ 0x419000 := by decide
            have := hO.2; dsimp only at this; exact .inr (by dsimp only; omega)
        · obtain ⟨pDeep, _, _, _, _, rspDeep, deepFs, _, _, _, _, _, _⟩ :=
            firstProbePrefix_state (a := ctx.atCall inner) pIn stdioIn (child.file.trans tail.file) hInFs
              (d := 3392) (by decide) (by decide) (child.stack.trans hChildEq) io sub
          have hB := writeRequest_footprint_bound_ps pDeep (by decide : 3392 ≤ 3392 + 32) (by decide)
            rspDeep (sub.file.trans (child.file.trans tail.file)) deepFs r hDeep
          exact pIn.window.injective.apart (by omega) (by omega) (.inr (by dsimp only; omega))
      byte := fun v0 inner live child probeBefore m0 deep io sub r hr => by
        obtain ⟨pIn, stdioIn, _, _, _, hInFs, _, _, _, _, _, _⟩ := hInnerPack c tail v0 inner live child
        have hInRspNat : inner.rsp.toNat = (mainBase entry + 968).toNat - 3392 := by
          rw [child.stack, hChildEq]; exact pIn.window.at_ (by decide : 3392 ≤ 32712)
        rcases List.mem_append.mp hr with hSw | hDeep
        · have wf := stdoutWrites_facts_pw pIn (child.file.trans tail.file) (d := 3392) (by decide) (by decide) (child.stack.trans hChildEq) r hSw
          apply pIn.window.injective.apart (by omega) wf.2.2
          rcases wf.2.1 with ⟨_, hHiR⟩ | hO
          · exact .inr (by dsimp only; omega)
          · have : stdout.toNat + Musl.Stdio.fileBytes ≤ 0x419000 := by decide
            have := hO.2; dsimp only at this; exact .inr (by dsimp only; omega)
        · obtain ⟨pDeep, _, _, _, _, rspDeep, deepFs, _, _, _, _, _, _⟩ :=
            firstProbePrefix_state (a := ctx.atCall inner) pIn stdioIn (child.file.trans tail.file) hInFs
              (d := 3392) (by decide) (by decide) (child.stack.trans hChildEq) io sub
          have hB := writeRequest_footprint_bound_ps pDeep (by decide : 3392 ≤ 3392 + 32) (by decide)
            rspDeep (sub.file.trans (child.file.trans tail.file)) deepFs r hDeep
          exact pIn.window.injective.apart (by omega) (by omega) (.inr (by dsimp only; omega))
    }
  · intro o rs hPost
    have hHist : Public.history.holds rs := FirstPutchar.history hPost
    obtain ⟨hAbi, hDfO, c, v0, inner, mid, _, _, _, kernel, tail, live, child, hFP, _, _, _, hEl, hTimO⟩ := hPost
    obtain ⟨pIn, stdioIn, inputIn, taskIn, hSpentI, hInFs, _, _, _, hSbkIn, hSpIn, hFsIn, hProcIn⟩ :=
      hInnerPack c tail v0 inner live child
    have hChildEq : Overflow.childSlot c = (mainBase entry + 968) - BitVec.ofNat 64 3392 := by
      unfold Overflow.childSlot StackWords.slot; rw [tail.stack, hPRsp]; exact bv_sub_sub_ps _ 3360 32
    have hInRspNat : inner.rsp.toNat = (mainBase entry + 968).toNat - 3392 := by
      rw [child.stack, hChildEq]; exact pIn.window.at_ (by decide : 3392 ≤ 32712)
    have hByteEq : Overflow.byteSlot c = (mainBase entry + 968) - BitVec.ofNat 64 3369 := by
      unfold Overflow.byteSlot StackWords.slot; rw [tail.stack, hPRsp]
      change (_ - BitVec.ofNat 64 3360) - BitVec.ofNat 64 16 + BitVec.ofNat 64 7 = _
      rw [bv_sub_sub_ps, bv_sub_add_ps _ 3376 7 (by decide)]
    have hByteNat : (Overflow.byteSlot c).toNat = (mainBase entry + 968).toNat - 3369 := by
      rw [hByteEq]; exact pIn.window.at_ (by decide : 3369 ≤ 32712)
    have hSrcAway : PieceSrcAway entry inner.rsp (word inner.args 6) (word inner.args 2).toNat := by
      rw [child.source, child.count]
      have h1 : (1 : BitVec 64).toNat = 1 := rfl
      exact PieceSrcAway.of_above pIn (by omega) (by omega) (by have := pIn.top; omega)
    have hPendLe : Musl.Stdio.pending inner.mem stdout ≤ 1024 := by
      rcases stdioIn.staticOut.writeBounds with ⟨hb, hp0, _⟩ | ⟨wb1, wb2, wb3, wb4⟩
      · dsimp only at hb hp0; unfold Musl.Stdio.pending; rw [hb, hp0]; simp
      · dsimp only at wb1 wb2 wb3 wb4; unfold Musl.Stdio.pending; have : FileKind.stdout.capacity = 1024 := rfl; omega
    have hBufCnt : (WriteRequest.buffered inner).toNat = Musl.Stdio.pending inner.mem stdout := by
      have b := WriteRequest.bufferedCount (c := inner) ((child.file.trans tail.file).symm ▸ stdioIn.staticOut)
      unfold WriteRequest.file at b; rwa [child.file.trans tail.file] at b
    have hByteCnt : WriteRequest.byteCount inner = Musl.Stdio.pending inner.mem stdout + 1 := by
      unfold WriteRequest.byteCount WriteRequest.count; rw [hBufCnt, child.count]; rfl
    have hInScr : ∀ before0 m0, FirstProbe.Probed (ctx.atCall inner) before0 m0 →
        ∀ deep, StdoutWrite.Child inner LinuxUser.Syscalls.Errno.ENOTTY.result m0 deep → WriteRequest.Scratch deep := by
      intro before0 m0 io deep ch2
      obtain ⟨pD, _, _, _, _, rspD, dFs, _, _, _, _, _, _⟩ :=
        firstProbePrefix_state (a := ctx.atCall inner) pIn stdioIn (child.file.trans tail.file) hInFs
          (d := 3392) (by decide) (by decide) (child.stack.trans hChildEq) io ch2
      exact pD.writerScratch dFs (d := 3392 + 32) (by decide) (by decide) rspD
    obtain ⟨pMid, stdioMid, inputMid, spentMid, _, _, sbkMid⟩ :=
      stdoutFirstProbe_state_away (a := ctx.atCall inner) pIn stdioIn inputIn
        (child.file.trans tail.file) hInFs (d := 3392) (by decide) (by decide)
        (child.stack.trans hChildEq) hSrcAway
        (by dsimp only [FirstProbe.Context.atCall, ctx]; rw [hByteCnt]; omega)
        (by dsimp only [FirstProbe.Context.atCall, ctx]; rw [hByteCnt]; omega)
        (by dsimp only [FirstProbe.Context.atCall, ctx]; rw [child.count, hSpentI]; exact hCap) hInScr hFP
    obtain ⟨tMid, spMid, fsMid, procMid⟩ := firstProbe_task_space_fs_ps taskIn hFP
    have hSbkAll : StdoutBytesKept entry (Alloc.sp (chatCaller entry)) m o.store :=
      ((hSbkPush.trans hSbkIn).trans (sbkMid.mono (by dsimp only [FirstProbe.Context.atCall, ctx]; omega))).trans
        (fun x _ _ _ _ _ => memByte_afterTimers_ps hEl x)
    obtain ⟨pmO, hCntO, _, _, hVisitO, hResO⟩ := afterStdoutStep_pipeMemory_ps hCal hFiles hTid hEnv pM (pMid.afterTimers hEl) mem
      hVisit hRes (Loop.stdioAfterTimers stdioMid hEl) (Guide.windowAfterTimers hEl inputMid) hTimO
      (taskEntry_afterTimers_ps hEl tMid) (hEl.memory.1.trans (spMid.trans hSpIn))
      ((fs_afterTimers_ps hEl).trans (fsMid.trans hFsIn))
      ((currentProcess_afterTimers_pw hEl).trans (procMid.trans hProcIn)) hSbkAll
    refine ⟨hAbi, hDfO, hHist, ?_, ⟨phase, kernel, user, pmO⟩, ⟨hCntO.trans hCountM, pMid.afterTimers hEl, hVisitO, hResO⟩⟩
    rw [Guide.spentAfterTimers l hEl]
    dsimp only [FirstProbe.Context.atCall, ctx] at spentMid
    rw [child.count, hSpentI, hSpentP] at spentMid
    exact spentMid

private theorem eosRegularPutcharBranch_ps {K : Knows} {α : Type}
    {obs : KernelState → Decision → List α} {Q : List α → Thread KernelData → Prop} {acc : List α}
    {l entry} {lc : Loop.Context} {s : Compute.Greedy.Site} {w : Regs}
    {m : KernelData} {H : HeapState} {phase : ChatInputPhase} {epoch : KernelData}
    {user : List UInt8} {p : Call} {countVal : BitVec 32} {rpos : Nat}
    (hCal : lc.caller = chatCaller entry) (hFiles : lc.files = [])
    (hTid : lc.tid = l.tid) (hEnv : lc.env = heapEnv l)
    (pM : ChatPersistent l entry m) (mem : Loop.PipeMemoryAt l lc m H phase epoch user)
    (hVisit : ChatVisitHeap l entry m H) (hRes : encodeReserve entry rpos m H)
    (hCountM : memLoad m (Alloc.sp lc.caller + 92) 32 = countVal)
    (args : Newline.Args (.eos s) w m p)
    (pP : ChatPersistent l entry p.mem)
    (stdioP : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := p.mem })
    (inputP : ChatInputAt l { l.initial with external := p.mem } phase)
    (taskP : CallsTaskEntry p.mem l.tid) (hTimP : VisitTimers epoch p.mem)
    (hSpentP : Loop.pipeSpent l p.mem = Loop.pipeSpent l m)
    (hSbkPush : StdoutBytesKept entry (Alloc.sp (chatCaller entry)) m p.mem)
    (hSpPush : p.mem.currentSpace? = m.currentSpace?) (hFsPush : p.mem.fileSystem = m.fileSystem)
    (hProcPush : p.mem.currentProcess? = m.currentProcess?)
    (hPRsp : p.rsp = (mainBase entry + 968) - BitVec.ofNat 64 3360)
    (hPFs : word p.args 53 = 0x418078)
    (hCap : Loop.pipeSpent l p.mem + 1 ≤ Spec.Llama2c.outMax)
    (hTrig : Putchar.line p ∨ Putchar.pos p = Putchar.last p)
    (hFlush : ∀ c, Putchar.Tail p c → Overflow.flush c)
    (hTarget : field p.mem stdout 72 64 = Img.link "__stdio_write") :
    ∃ (S : CallsSpec true) (key : S.Ctx) (inputLimit n : Nat),
      S.size key ≤ inputLimit ∧ n ≤ 157 ∧
      CallsBudgetAt Img.image "putchar" S inputLimit n ∧
      S.pre key p.args p.mem ∧
      (∀ o rs, S.post key o rs →
        Loop.PipeNewlineReturn l lc p m H o rs
          (fun k => memLoad k (Alloc.sp lc.caller + 92) 32 = countVal ∧
            ChatPersistent l entry k ∧ ChatVisitHeap l entry k H ∧ encodeReserve entry rpos k H)
          Public.history) ∧
      (∀ u rs, Stopped Img.image lc.tid u → S.exit key lc.tid u rs → Q (acc ++ callsObserved obs rs) u) ∧
      (∀ u rs, S.StoreFaultEvidence K Img.image lc.tid u → S.fault K key lc.tid u rs → Q (acc ++ callsObserved obs rs) u) := by
  have hLow := pM.window.low; have hHi := pM.window.high; have hSb := pM.layout.stackBase
  have hSpNat : (Alloc.sp (chatCaller entry)).toNat = (mainBase entry + 968).toNat - 3352 := by
    rw [chatCaller_sp_eq]; exact pM.window.at_ (by decide : 3352 ≤ 32712)
  obtain ⟨sp, hSpP, _⟩ := pP.sys.space
  let fc : FileCall := ⟨⟨p, 1, l.ports.sink, sp, l.tid⟩, epoch⟩
  have hInnerPack (c : Call) (tail : Putchar.Tail p c) (v0 : Regs) (inner : Call)
      (live : Overflow.Live c v0) (child : Overflow.WriterChild c v0 (Overflow.setup c) inner) :
      ChatPersistent l entry inner.mem ∧
      PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := inner.mem } ∧
      ChatInputAt l { l.initial with external := inner.mem } phase ∧
      CallsTaskEntry inner.mem l.tid ∧
      Loop.pipeSpent l inner.mem = Loop.pipeSpent l p.mem ∧
      word inner.args 53 = 0x418078 ∧
      inner.mem.currentSpace? = some sp ∧
      inner.ret.toNat < Memory.userLimit ∧
      StdoutBytesKept entry (Alloc.sp (chatCaller entry)) p.mem inner.mem ∧
      inner.mem.currentSpace? = m.currentSpace? ∧
      inner.mem.fileSystem = m.fileSystem ∧
      inner.mem.currentProcess? = m.currentProcess? := by
    obtain ⟨pS, stdioS, inputS, taskS, spentS, sbkS, _, _, _, _⟩ :=
      eosOverflowSetup_ps pP stdioP inputP taskP hPRsp tail
    have hChildEq : Overflow.childSlot c = (mainBase entry + 968) - BitVec.ofNat 64 3392 := by
      unfold Overflow.childSlot StackWords.slot; rw [tail.stack, hPRsp]; exact bv_sub_sub_ps _ 3360 32
    have hLinkFr : KeptBytes (Overflow.setup c) inner.mem [(Overflow.childSlot c, 8)] :=
      child.memory ▸ KeptBytes.store _ _ Overflow.writePC
    have hChildF := pS.belowChatSp_facts (w := (Overflow.childSlot c, 8)) (k := 3392)
      (by decide) (by decide) (by dsimp only; decide) hChildEq
    have pIn := pS.afterLocalWrites hLinkFr (fun r hr => by obtain rfl := List.mem_singleton.mp hr; exact hChildF.1)
      (fun r hr => by obtain rfl := List.mem_singleton.mp hr; exact hChildF.2.1)
      (fun r hr => by obtain rfl := List.mem_singleton.mp hr; exact hChildF.2.2.1)
    have hLinkHi : ∀ r ∈ ([(Overflow.childSlot c, 8)] : List Range), 0x419000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ Memory.userLimit :=
      fun r hr => by obtain rfl := List.mem_singleton.mp hr; exact hChildF.2.2.2
    have hKsI : { ({ l.initial with external := Overflow.setup c }) with external := inner.mem } = { l.initial with external := inner.mem } := rfl
    have stdioIn := hKsI ▸ Prompt.stackWindow (s := { l.initial with external := Overflow.setup c }) stdioS hLinkFr
      (pS.stackApart hLinkHi)
      (fun i hi r hr => pS.apartFromStatic (ChatPersistent.stdinLiveByteBound stdioS.staticIn hi) (hLinkHi r hr))
    have inputIn := hKsI ▸ Prompt.inputAfterStack (s := { l.initial with external := Overflow.setup c }) inputS stdioS.staticIn hLinkFr
      (pS.stackApart hLinkHi)
      (fun i hi r hr => pS.apartFromStatic (ChatPersistent.stdinLiveByteBound stdioS.staticIn hi) (hLinkHi r hr))
    have hEnt := eosOverflowEntry_ps pP stdioP hPRsp args.canReturn tail
    have hWr4 := (Overflow.setupFrame c).writable (hEnt.room.write 4 (by decide))
    have hRetEq : inner.ret = Overflow.writePC := by
      unfold Call.ret; rw [child.memory, child.stack]; exact memLoad_memStore_kernel Img.code _ _ (by decide) (by decide) _ hWr4
    have hSpI : inner.mem.currentSpace? = p.mem.currentSpace? := by
      obtain ⟨_, eq1⟩ := (tail.memory ▸ Overflow.setupFrame c).eq
      obtain ⟨_, eq2⟩ := hLinkFr.eq; rw [eq2, eq1]; rfl
    have hFsI : inner.mem.fileSystem = p.mem.fileSystem := by
      obtain ⟨_, eq1⟩ := (tail.memory ▸ Overflow.setupFrame c).eq
      obtain ⟨_, eq2⟩ := hLinkFr.eq; rw [eq2, eq1]
    have hSbkLink : StdoutBytesKept entry (Alloc.sp (chatCaller entry)) (Overflow.setup c) inner.mem :=
      StdoutBytesKept.of_bytes pS hLinkFr.bytes (fun r hr => by
        obtain rfl := List.mem_singleton.mp hr
        have hCN : (Overflow.childSlot c).toNat = (mainBase entry + 968).toNat - 3392 := by
          rw [hChildEq]; exact pS.window.at_ (by decide : 3392 ≤ 32712)
        exact .inl ⟨by dsimp only; omega, by dsimp only; omega⟩) (by omega)
    exact ⟨pIn, stdioIn, inputIn, taskEntry_of_kept_ps hLinkFr taskS,
      (pipeSpent_eq_of_highWrites_ps pS.window.injective hLinkFr hLinkHi).trans spentS,
      (congrArg Prod.fst (child.saved.2.2.2.2.2.2.trans (live.ctrl.trans tail.saved.2.2.2.2.2.2))).trans hPFs,
      hSpI.trans hSpP, by rw [hRetEq]; decide, sbkS.trans hSbkLink, hSpI.trans hSpPush, hFsI.trans hFsPush,
      (currentProcess_of_kept_pw hLinkFr).trans ((currentProcess_of_kept_pw (tail.memory ▸ Overflow.setupFrame c)).trans hProcPush)⟩
  refine ⟨RegularPutchar.spec, fc, 0, 133, Nat.le_refl _, by decide, RegularPutchar.budget 0,
    ⟨⟨rfl, rfl⟩, ⟨⟨pP.stdoutAccess stdioP.staticOut, stdioP.staticOut, hTrig⟩, hTimP, fun c tail => ?_⟩⟩, ?_,
    fun _ _ _ h => h.elim, fun _ _ _ h => h.elim⟩
  · have hEnt := eosOverflowEntry_ps pP stdioP hPRsp args.canReturn tail
    obtain ⟨_, _, _, _, _, _, h72S, _, _, _⟩ := eosOverflowSetup_ps pP stdioP inputP taskP hPRsp tail
    have hChildEq : Overflow.childSlot c = (mainBase entry + 968) - BitVec.ofNat 64 3392 := by
      unfold Overflow.childSlot StackWords.slot; rw [tail.stack, hPRsp]; exact bv_sub_sub_ps _ 3360 32
    have hByteEq : Overflow.byteSlot c = (mainBase entry + 968) - BitVec.ofNat 64 3369 := by
      unfold Overflow.byteSlot StackWords.slot; rw [tail.stack, hPRsp]
      change (_ - BitVec.ofNat 64 3360) - BitVec.ofNat 64 16 + BitVec.ofNat 64 7 = _
      rw [bv_sub_sub_ps, bv_sub_add_ps _ 3376 7 (by decide)]
    have hByteNat : (Overflow.byteSlot c).toNat = (mainBase entry + 968).toNat - 3369 := by
      rw [hByteEq]; exact pP.window.at_ (by decide : 3369 ≤ 32712)
    refine {
      entry := hEnt
      allowed := by unfold Overflow.fp; rw [tail.file, tail.memory]; exact Fwritex.outputAllowed stdioP.staticOut (.inl rfl)
      send := hFlush c tail
      target := by unfold Overflow.fp; rw [tail.file, h72S]; exact hTarget
      callback := fun v0 inner live child => by
        obtain ⟨pIn, stdioIn, _, taskIn, hSpentI, hInFs, hSpIn, hInRet, _, _, _⟩ :=
          hInnerPack c tail v0 inner live child
        have hInRspNat : inner.rsp.toNat = (mainBase entry + 968).toNat - 3392 := by
          rw [child.stack, hChildEq]; exact pIn.window.at_ (by decide : 3392 ≤ 32712)
        have hSrcRd : Readable inner.mem (word inner.args 6) (word inner.args 2).toNat := by
          rw [child.source, child.count, hByteEq]; exact pIn.window.readAt (k := 3369) (n := 1) (by decide) (by decide)
        have hSrcAway : PieceSrcAway entry inner.rsp (word inner.args 6) (word inner.args 2).toNat := by
          rw [child.source, child.count]
          have h1 : (1 : BitVec 64).toNat = 1 := rfl
          exact PieceSrcAway.of_above pIn (by omega) (by omega) (by have := pIn.top; omega)
        exact pIn.writerEntryAway stdioIn taskIn.current hSpIn (child.file.trans tail.file) hInFs
          (d := 3392) (by decide) (by decide) (child.stack.trans hChildEq) hInRet hSrcRd hSrcAway
          (by rw [child.count]; decide) (by rw [child.count, hSpentI]; exact hCap)
      saved := fun v0 inner live child i hi r hr => by
        obtain ⟨pIn, _, _, _, _, hInFs, _, _, _, _, _⟩ := hInnerPack c tail v0 inner live child
        have hSlotEq : StackWords.slot c i = (mainBase entry + 968) - BitVec.ofNat 64 (3360 + 8 * i.val) := by
          unfold StackWords.slot; rw [tail.stack, hPRsp, bv_sub_sub_ps]
        have hSlotNat : (StackWords.slot c i).toNat = (mainBase entry + 968).toNat - (3360 + 8 * i.val) := by
          rw [hSlotEq]; exact pIn.window.at_ (by omega)
        have hB := writeRequest_footprint_bound_ps pIn (Nat.le_refl 3392) (by decide)
          (child.stack.trans hChildEq) (child.file.trans tail.file) hInFs r hr
        exact pIn.window.injective.apart (by omega) (by omega) (.inr (by dsimp only; omega))
      byte := fun v0 inner live child r hr => by
        obtain ⟨pIn, _, _, _, _, hInFs, _, _, _, _, _⟩ := hInnerPack c tail v0 inner live child
        have hB := writeRequest_footprint_bound_ps pIn (Nat.le_refl 3392) (by decide)
          (child.stack.trans hChildEq) (child.file.trans tail.file) hInFs r hr
        exact pIn.window.injective.apart (by omega) (by omega) (.inr (by dsimp only; omega))
    }
  · intro o rs hPost
    obtain ⟨hAbi, hDfO, c, v0, inner, mid, _, _, _, kernel, tail, live, child, hPW, _, _, _, hEl, hTimO⟩ := hPost
    have hPW' : PipeWrite.pipeWriteSpec.post ⟨inner, 1, l.ports.sink, sp, l.tid⟩ mid rs := hPW
    have hHist : Public.history.holds rs := Output.writerHistory hPW'
    obtain ⟨pIn, stdioIn, inputIn, taskIn, hSpentI, hInFs, _, _, hSbkIn, hSpIn, hFsIn, hProcIn⟩ :=
      hInnerPack c tail v0 inner live child
    have hChildEq : Overflow.childSlot c = (mainBase entry + 968) - BitVec.ofNat 64 3392 := by
      unfold Overflow.childSlot StackWords.slot; rw [tail.stack, hPRsp]; exact bv_sub_sub_ps _ 3360 32
    have hInRspNat : inner.rsp.toNat = (mainBase entry + 968).toNat - 3392 := by
      rw [child.stack, hChildEq]; exact pIn.window.at_ (by decide : 3392 ≤ 32712)
    have hPendLe : Musl.Stdio.pending inner.mem stdout ≤ 1024 := by
      rcases stdioIn.staticOut.writeBounds with ⟨hb, hp0, _⟩ | ⟨wb1, wb2, wb3, wb4⟩
      · dsimp only at hb hp0; unfold Musl.Stdio.pending; rw [hb, hp0]; simp
      · dsimp only at wb1 wb2 wb3 wb4; unfold Musl.Stdio.pending; have : FileKind.stdout.capacity = 1024 := rfl; omega
    have hBufCnt : (WriteRequest.buffered inner).toNat = Musl.Stdio.pending inner.mem stdout := by
      have b := WriteRequest.bufferedCount (c := inner) ((child.file.trans tail.file).symm ▸ stdioIn.staticOut)
      unfold WriteRequest.file at b; rwa [child.file.trans tail.file] at b
    have hByteCnt : WriteRequest.byteCount inner = Musl.Stdio.pending inner.mem stdout + 1 := by
      unfold WriteRequest.byteCount WriteRequest.count; rw [hBufCnt, child.count]; rfl
    have hScr := pIn.writerScratch hInFs (d := 3392) (by decide) (by decide) (child.stack.trans hChildEq)
    obtain ⟨pMid, stdioMid, inputMid, spentMid, _, _, sbkMid⟩ :=
      stdoutPipeWrite_state pIn stdioIn inputIn (child.file.trans tail.file) hInFs
        (d := 3392) (by decide) (by decide) (child.stack.trans hChildEq)
        (by omega) (by omega) (by unfold WriteRequest.count; rw [child.count, hSpentI]; exact hCap) hScr hPW'
    obtain ⟨tMid, spMid, fsMid, procMid⟩ := pipeWrite_task_space_fs_ps taskIn hPW'
    have hSbkAll : StdoutBytesKept entry (Alloc.sp (chatCaller entry)) m o.store :=
      ((hSbkPush.trans hSbkIn).trans (sbkMid.mono (by omega))).trans (fun x _ _ _ _ _ => memByte_afterTimers_ps hEl x)
    obtain ⟨pmO, hCntO, _, _, hVisitO, hResO⟩ := afterStdoutStep_pipeMemory_ps hCal hFiles hTid hEnv pM (pMid.afterTimers hEl) mem
      hVisit hRes (Loop.stdioAfterTimers stdioMid hEl) (Guide.windowAfterTimers hEl inputMid) hTimO
      (taskEntry_afterTimers_ps hEl tMid) (hEl.memory.1.trans (spMid.trans hSpIn))
      ((fs_afterTimers_ps hEl).trans (fsMid.trans hFsIn))
      ((currentProcess_afterTimers_pw hEl).trans (procMid.trans hProcIn)) hSbkAll
    refine ⟨hAbi, hDfO, hHist, ?_, ⟨phase, kernel, user, pmO⟩, ⟨hCntO.trans hCountM, pMid.afterTimers hEl, hVisitO, hResO⟩⟩
    rw [Guide.spentAfterTimers l hEl]
    unfold WriteRequest.count at spentMid
    rw [child.count, hSpentI, hSpentP] at spentMid
    exact spentMid

set_option maxHeartbeats 800000 in
/-- Discharge `Loop.PipeNewlineReady` (`≤ 157`) at any EOS position `pos < 512`. -/
theorem pipeNewlineReady {K : Knows} {α : Type}
    {obs : KernelState → Decision → List α} {Q : List α → Thread KernelData → Prop} {acc : List α}
    {l entry} {lc : Loop.Context} {s : Compute.Greedy.Site} {w : Regs}
    {m : KernelData} {H : HeapState} {phase : ChatInputPhase} {epoch : KernelData}
    {user : List UInt8} {countVal : BitVec 32} {rpos : Nat}
    (hCal : lc.caller = chatCaller entry) (hFiles : lc.files = [])
    (hTid : lc.tid = l.tid) (hEnv : lc.env = heapEnv l)
    (pM : ChatPersistent l entry m)
    (mem : Loop.PipeMemoryAt l lc m H phase epoch user)
    (hVisit : ChatVisitHeap l entry m H)
    (hRes : encodeReserve entry rpos m H)
    (hCountM : memLoad m (Alloc.sp lc.caller + 92) 32 = countVal)
    (hW4 : word w 4 = Alloc.sp (chatCaller entry))
    (hWFs : word w 53 = 0x418078)
    (hCap : Loop.pipeSpent l m + 1 ≤ Spec.Llama2c.outMax) :
    Loop.PipeNewlineReady (K := K) obs Q acc l lc s w m H
      (fun k => memLoad k (Alloc.sp lc.caller + 92) 32 = countVal ∧
        ChatPersistent l entry k ∧ ChatVisitHeap l entry k H ∧ encodeReserve entry rpos k H)
      Public.history := by
  intro p args
  have hLow := pM.window.low; have hHi := pM.window.high; have hSb := pM.layout.stackBase
  have hSpEq : Alloc.sp (chatCaller entry) = (mainBase entry + 968) - BitVec.ofNat 64 3352 := chatCaller_sp_eq entry
  have hSpNat : (Alloc.sp (chatCaller entry)).toNat = (mainBase entry + 968).toNat - 3352 := by
    rw [hSpEq]; exact pM.window.at_ (by decide : 3352 ≤ 32712)
  have hPRsp : p.rsp = (mainBase entry + 968) - BitVec.ofNat 64 3360 := by
    rw [args.rsp, hW4, hSpEq]; exact bv_sub_sub_ps _ 3352 8
  have hPRspNat : p.rsp.toNat = (mainBase entry + 968).toNat - 3360 := by
    rw [hPRsp]; exact pM.window.at_ (by decide : 3360 ≤ 32712)
  have hW4Sub8 : word w 4 - 8 = (mainBase entry + 968) - BitVec.ofNat 64 3360 := by
    rw [← args.rsp]; exact hPRsp
  have hPushFr : KeptBytes m p.mem [(word w 4 - 8, 8)] := args.mem ▸ KeptBytes.store m (word w 4 - 8) (Newline.pc (.eos s))
  have hPushF := pM.belowChatSp_facts (w := (word w 4 - 8, 8)) (k := 3360)
    (by decide) (by decide) (by dsimp only; decide) hW4Sub8
  have pP := pM.afterLocalWrites hPushFr (fun r hr => by obtain rfl := List.mem_singleton.mp hr; exact hPushF.1)
    (fun r hr => by obtain rfl := List.mem_singleton.mp hr; exact hPushF.2.1)
    (fun r hr => by obtain rfl := List.mem_singleton.mp hr; exact hPushF.2.2.1)
  have hPushHigh : ∀ r ∈ ([(word w 4 - 8, 8)] : List Range), 0x419000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ Memory.userLimit :=
    fun r hr => by obtain rfl := List.mem_singleton.mp hr; exact hPushF.2.2.2
  have hKsP : { ({ l.initial with external := m }) with external := p.mem } = { l.initial with external := p.mem } := rfl
  have stdioP : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := p.mem } :=
    hKsP ▸ Prompt.stackWindow (s := { l.initial with external := m }) (hFiles ▸ mem.stdio) hPushFr
      (pM.stackApart hPushHigh)
      (fun i hi r hr => pM.apartFromStatic (ChatPersistent.stdinLiveByteBound (hFiles ▸ mem.stdio).staticIn hi) (hPushHigh r hr))
  have inputP : ChatInputAt l { l.initial with external := p.mem } phase :=
    hKsP ▸ Prompt.inputAfterStack (s := { l.initial with external := m }) mem.input (hFiles ▸ mem.stdio).staticIn hPushFr
      (pM.stackApart hPushHigh)
      (fun i hi r hr => pM.apartFromStatic (ChatPersistent.stdinLiveByteBound (hFiles ▸ mem.stdio).staticIn hi) (hPushHigh r hr))
  have taskP : CallsTaskEntry p.mem l.tid := taskEntry_of_kept_ps hPushFr (hTid ▸ mem.task)
  have hTimP : VisitTimers epoch p.mem := mem.quiet.afterWrites hPushFr
  have hSpentP : Loop.pipeSpent l p.mem = Loop.pipeSpent l m := pipeSpent_eq_of_highWrites_ps pM.window.injective hPushFr hPushHigh
  have hSbkPush : StdoutBytesKept entry (Alloc.sp (chatCaller entry)) m p.mem :=
    StdoutBytesKept.of_bytes pM hPushFr.bytes (fun r hr => by
      obtain rfl := List.mem_singleton.mp hr
      have hW1 : (word w 4 - 8).toNat = (mainBase entry + 968).toNat - 3360 := by rw [← args.rsp]; exact hPRspNat
      exact .inl ⟨by dsimp only; omega, by dsimp only; omega⟩) (by omega)
  have hSpPush : p.mem.currentSpace? = m.currentSpace? := by obtain ⟨_, eq⟩ := hPushFr.eq; rw [eq]; rfl
  have hFsPush : p.mem.fileSystem = m.fileSystem := by obtain ⟨_, eq⟩ := hPushFr.eq; rw [eq]
  have hProcPush : p.mem.currentProcess? = m.currentProcess? := currentProcess_of_kept_pw hPushFr
  have hPFs : word p.args 53 = 0x418078 := (congrArg Prod.fst args.controls).trans hWFs
  have hCapP : Loop.pipeSpent l p.mem + 1 ≤ Spec.Llama2c.outMax := by rw [hSpentP]; exact hCap
  have hAccP := pP.stdoutAccess stdioP.staticOut
  by_cases hLine : Putchar.line p
  · have hFlushLine : ∀ c, Putchar.Tail p c → Overflow.flush c := by
      intro c tail
      obtain ⟨_, _, _, _, _, _, _, h144S, _, _⟩ := eosOverflowSetup_ps pP stdioP inputP taskP hPRsp tail
      right; unfold Overflow.special Overflow.byte Overflow.fp; rw [tail.file, h144S, tail.arg]
      have hB : ((Putchar.value p).setWidth 8).setWidth 32 = (Putchar.byte p).setWidth 32 := by
        unfold Putchar.value Putchar.byte; bv_omega
      rw [hB]; exact hLine
    rcases stdioP.staticOut.callbacks.2.2.2 with hFirstCb | hRegCb
    · exact eosFirstPutcharBranch_ps hCal hFiles hTid hEnv pM mem hVisit hRes hCountM args pP stdioP inputP taskP hTimP
        hSpentP hSbkPush hSpPush hFsPush hProcPush hPRsp hPFs hCapP (.inl hLine) hFlushLine (hFirstCb.trans (by decide))
    · exact eosRegularPutcharBranch_ps hCal hFiles hTid hEnv pM mem hVisit hRes hCountM args pP stdioP inputP taskP hTimP
        hSpentP hSbkPush hSpPush hFsPush hProcPush hPRsp hPFs hCapP (.inl hLine) hFlushLine (hRegCb.trans (by decide))
  · by_cases hPosEq : Putchar.pos p = Putchar.last p
    · by_cases hFresh : field p.mem stdout 32 64 = 0
      · refine ⟨Direction.pureFileWithTimers Putchar.slowBufferSpec Call.args (fun _ => 0), p, 0, 57,
          Nat.le_refl _, by decide, Direction.slowBufferedPutcharWithTimers 0, ⟨⟨rfl, rfl⟩, ?_⟩, ?_,
          fun _ _ _ h => h.elim, fun _ _ _ h => h.elim⟩
        · refine ⟨⟨hAccP, stdioP.staticOut, .inr hPosEq⟩, fun c tail => ?_⟩
          have hEnt := eosOverflowEntry_ps pP stdioP hPRsp args.canReturn tail
          obtain ⟨pS, stdioS, _, _, _, _, _, h144S, hFreshWin, _⟩ := eosOverflowSetup_ps pP stdioP inputP taskP hPRsp tail
          have hFreshC : Overflow.fresh c := by unfold Overflow.fresh Overflow.fp; rw [tail.file, tail.memory]; exact hFresh
          obtain ⟨hWpos, hWend⟩ := hFreshWin hFreshC
          have hPosC : Overflow.pos c = 0x417c08 := by unfold Overflow.pos Overflow.fp; rw [tail.file]; exact hWpos
          have hNotFlush : ¬ Overflow.flush c := by
            rintro (hFull | hSpec)
            · unfold Overflow.full Overflow.pos Overflow.fp at hFull; rw [tail.file, hWpos, hWend] at hFull; exact absurd hFull (by decide)
            · unfold Overflow.special Overflow.byte Overflow.fp at hSpec; rw [tail.file, h144S, tail.arg] at hSpec
              have hB : ((Putchar.value p).setWidth 8).setWidth 32 = (Putchar.byte p).setWidth 32 := by unfold Putchar.value Putchar.byte; bv_omega
              rw [hB] at hSpec; exact hLine hSpec
          refine {
            entry := hEnt
            allowed := by unfold Overflow.fp; rw [tail.file, tail.memory]; exact Fwritex.outputAllowed stdioP.staticOut (.inl rfl)
            buffer := hNotFlush
            write := by
              rw [hPosC]; have hBw := stdioS.staticOut.bufWrite
              have hEqB : FileKind.stdout.buffer stdout = 0x417c08 := by unfold FileKind.buffer; decide
              rw [hEqB] at hBw; exact hBw.sub (by decide) (by unfold FileKind.capacity; decide)
            file := by rw [hPosC]; unfold Overflow.fp; rw [tail.file]; exact pS.window.injective.apart (by decide) (by decide) (.inr (by decide))
            stack := fun i hi => by
              rw [hPosC]
              have hSlotEq : StackWords.slot c i = (mainBase entry + 968) - BitVec.ofNat 64 (3360 + 8 * i.val) := by
                unfold StackWords.slot; rw [tail.stack, hPRsp, bv_sub_sub_ps]
              have hSlotNat : (StackWords.slot c i).toNat = (mainBase entry + 968).toNat - (3360 + 8 * i.val) := by
                rw [hSlotEq]; exact pS.window.at_ (by omega)
              have hC08 : (0x417c08 : Ptr).toNat + 1 ≤ 0x419000 := by decide
              exact pS.window.injective.apart (by omega) (by decide) (.inr (by dsimp only; omega))
            byte := by
              rw [hPosC]
              have hByteEq : Overflow.byteSlot c = (mainBase entry + 968) - BitVec.ofNat 64 3369 := by
                unfold Overflow.byteSlot StackWords.slot; rw [tail.stack, hPRsp]
                change (_ - BitVec.ofNat 64 3360) - BitVec.ofNat 64 16 + BitVec.ofNat 64 7 = _
                rw [bv_sub_sub_ps, bv_sub_add_ps _ 3376 7 (by decide)]
              have hByteNat : (Overflow.byteSlot c).toNat = (mainBase entry + 968).toNat - 3369 := by
                rw [hByteEq]; exact pS.window.at_ (by decide : 3369 ≤ 32712)
              have hC08 : (0x417c08 : Ptr).toNat + 1 ≤ 0x419000 := by decide
              exact pS.window.injective.apart (by omega) (by decide) (.inr (by dsimp only; omega))
          }
        · rintro o rs ⟨rfl, hDfO, native, ⟨hAbiN, _, c, tail, hBP⟩, hEqO, hEl⟩
          have hAbi : p.Returns o := by rw [hEqO]; exact hAbiN
          obtain ⟨pS, stdioS, inputS, taskS, spentS, sbkS, _, _, hFreshWin, _⟩ := eosOverflowSetup_ps pP stdioP inputP taskP hPRsp tail
          have hFreshC : Overflow.fresh c := by unfold Overflow.fresh Overflow.fp; rw [tail.file, tail.memory]; exact hFresh
          obtain ⟨hWpos, hWend⟩ := hFreshWin hFreshC
          have hPosC : Overflow.pos c = 0x417c08 := by unfold Overflow.pos Overflow.fp; rw [tail.file]; exact hWpos
          have hPutFr : KeptBytes (Overflow.setup c) native.store (Overflow.putWrites c) := hBP.memory ▸ Overflow.putFrame c
          have hPutFacts : ∀ r ∈ Overflow.putWrites c,
              ChatLocalWrite entry r ∧ StdoutWriteRange r ∧ NumDisjoint (stdin, Musl.Stdio.fileBytes) r ∧
              NumDisjoint (Alloc.sp (chatCaller entry) + 1167, 1) r ∧
              (Within r (stdout, Musl.Stdio.fileBytes) ∨ Within r (0x417c00, 1032)) := by
            intro r hr; unfold Overflow.putWrites Overflow.fp at hr; rw [tail.file, hPosC] at hr
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            have hSN : (Alloc.sp (chatCaller entry) + 1167).toNat = (mainBase entry + 968).toNat - 2185 := by
              change (Alloc.sp (chatCaller entry) + BitVec.ofNat 64 1167).toNat = _
              rw [hSpEq, bv_sub_add_ps _ 3352 1167 (by decide)]; exact pS.window.at_ (by decide : 2185 ≤ 32712)
            rcases hr with rfl | rfl
            · have hW : Within (stdout + 40, 8) (stdout, Musl.Stdio.fileBytes) := by unfold Within; decide
              have hHiW : (stdout + 40).toNat + 8 ≤ 0x419000 := by decide
              exact ⟨.inr (.inr (.inl hW)), .inr (.inl hW), by unfold NumDisjoint; decide, .inr (by dsimp only; omega), .inl hW⟩
            · have hW : Within (0x417c08, 1) (0x417c00, 1032) := by unfold Within; decide
              have hHiW : (0x417c08 : Ptr).toNat + 1 ≤ 0x419000 := by decide
              exact ⟨.inr (.inr (.inr (.inr (.inr (.inl hW))))), .inr (.inr (.inl hW)), by unfold NumDisjoint; decide, .inr (by dsimp only; omega), .inr hW⟩
          have pN := pS.afterLocalWrites hPutFr (fun r hr => (hPutFacts r hr).1) (fun r hr => (hPutFacts r hr).2.2.1) (fun r hr => (hPutFacts r hr).2.2.2.1)
          have hAccS := pS.stdoutAccess stdioS.staticOut
          have hRepN : FileRep native.store stdout .stdout ∧ Musl.Stdio.pending native.store stdout = Musl.Stdio.pending (Overflow.setup c) stdout + 1 := by
            have hPosAfter : field native.store stdout 40 64 = field (Overflow.setup c) stdout 40 64 + 1 := by
              have hb := hBP.position; unfold Overflow.pos Overflow.fp at hb; rwa [tail.file] at hb
            apply stdioS.staticOut.advanceOutput (.inl rfl) hPutFr.space 1 (by rw [hWend]; decide) (by rw [hWpos, hWend]; decide) hPosAfter
            intro off bits lo hi outside
            apply hPutFr.load (hAccS.readAt off _ hi lo).1
            intro r hr; unfold Overflow.putWrites Overflow.fp at hr; rw [tail.file, hPosC] at hr
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl
            · exact hAccS.apartAt off _ 40 8 hi (by decide) lo (by decide) outside
            · exact (hAccS.apartFrame (pS.window.injective.apart (by decide) (by decide) (.inr (by decide))) off _ hi lo).symm
          have hSpentN : Loop.pipeSpent l native.store = Loop.pipeSpent l p.mem + 1 := by
            rw [← spentS]; exact stdout_pending_advance_spent_ps pS.window.injective hPutFr (fun r hr => (hPutFacts r hr).2.1) hRepN.2
          have hStdioN : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := native.store } := by
            obtain ⟨_, eq⟩ := hPutFr.eq
            exact stdioInv_of_stdout_update stdioS pS (by rw [eq]; rfl) (pipeFrame_of_kept_ps hPutFr stdioS.pipes)
              hRepN.1 (stdinWindow_of_stdoutWrites_ps pS stdioS.staticIn stdioS.input hPutFr (fun r hr => (hPutFacts r hr).2.1))
              (by rw [hSpentN]; exact hCapP) (fun r hr => (hPutFacts r hr).2.1) hPutFr.bytes
          have hInN := chatInput_of_stdoutWrites_ps pS stdioS.staticIn inputS hPutFr (fun r hr => (hPutFacts r hr).2.1)
          have hTimN := (hTimP.afterWrites (tail.memory ▸ Overflow.setupFrame c)).afterWrites hPutFr
          have hSbkPut : StdoutBytesKept entry (Alloc.sp (chatCaller entry)) (Overflow.setup c) native.store :=
            StdoutBytesKept.of_bytes pS hPutFr.bytes (fun r hr => by
              rcases (hPutFacts r hr).2.2.2.2 with h1 | h2; exact .inr (.inl h1); exact .inr (.inr (.inl h2))) (by omega)
          have hSpN : native.store.currentSpace? = m.currentSpace? := by
            obtain ⟨_, eq1⟩ := (tail.memory ▸ Overflow.setupFrame c).eq
            obtain ⟨_, eq2⟩ := hPutFr.eq; rw [eq2, eq1]; exact hSpPush
          have hFsN : native.store.fileSystem = m.fileSystem := by
            obtain ⟨_, eq1⟩ := (tail.memory ▸ Overflow.setupFrame c).eq
            obtain ⟨_, eq2⟩ := hPutFr.eq; rw [eq2, eq1]; exact hFsPush
          have hProcN : native.store.currentProcess? = m.currentProcess? :=
            (currentProcess_of_kept_pw hPutFr).trans
              ((currentProcess_of_kept_pw (tail.memory ▸ Overflow.setupFrame c)).trans hProcPush)
          have hSbkAll : StdoutBytesKept entry (Alloc.sp (chatCaller entry)) m o.store :=
            ((hSbkPush.trans (sbkS.trans hSbkPut)).trans (fun x _ _ _ _ _ => memByte_afterTimers_ps hEl x))
          obtain ⟨pmO, hCntO, _, _, hVisitO, hResO⟩ := afterStdoutStep_pipeMemory_ps hCal hFiles hTid hEnv pM (pN.afterTimers hEl) mem
            hVisit hRes (Loop.stdioAfterTimers hStdioN hEl) (Guide.windowAfterTimers hEl hInN) (hTimN.afterExpiry hEl)
            (taskEntry_afterTimers_ps hEl (taskEntry_of_kept_ps hPutFr taskS))
            (hEl.memory.1.trans hSpN) ((fs_afterTimers_ps hEl).trans hFsN)
            ((currentProcess_afterTimers_pw hEl).trans hProcN) hSbkAll
          exact ⟨hAbi, hDfO, by simp [Public.history],
            by rw [Guide.spentAfterTimers l hEl, hSpentN, hSpentP]; exact Nat.le_refl _,
            ⟨phase, epoch, user, pmO⟩, ⟨hCntO.trans hCountM, pN.afterTimers hEl, hVisitO, hResO⟩⟩
      · have hFlushFull : ∀ c, Putchar.Tail p c → Overflow.flush c := by
          intro c tail
          obtain ⟨_, _, _, _, _, _, _, _, _, hOldWin⟩ := eosOverflowSetup_ps pP stdioP inputP taskP hPRsp tail
          have hNotFr : ¬ Overflow.fresh c := fun hF => hFresh (by unfold Overflow.fresh Overflow.fp at hF; rwa [tail.file, tail.memory] at hF)
          obtain ⟨h40S, h32S⟩ := hOldWin hNotFr
          left; unfold Overflow.full Overflow.pos Overflow.fp; rw [tail.file, h40S, h32S]; exact hPosEq
        rcases stdioP.staticOut.callbacks.2.2.2 with hFirstCb | hRegCb
        · exact eosFirstPutcharBranch_ps hCal hFiles hTid hEnv pM mem hVisit hRes hCountM args pP stdioP inputP taskP hTimP
            hSpentP hSbkPush hSpPush hFsPush hProcPush hPRsp hPFs hCapP (.inr hPosEq) hFlushFull (hFirstCb.trans (by decide))
        · exact eosRegularPutcharBranch_ps hCal hFiles hTid hEnv pM mem hVisit hRes hCountM args pP stdioP inputP taskP hTimP
            hSpentP hSbkPush hSpPush hFsPush hProcPush hPRsp hPFs hCapP (.inr hPosEq) hFlushFull (hRegCb.trans (by decide))
    · have hBufWithin := stdoutWriteRange_of_bufByte_ps stdioP.staticOut hPosEq
      have hRoom : Putchar.BufferedRoom p := by
        have hPRet8 : p.rsp.toNat + 8 ≤ Memory.userLimit := by omega
        have hOutHi : stdout.toNat + Musl.Stdio.fileBytes ≤ 0x419000 := by decide
        have hBufHi : (Putchar.pos p).toNat + 1 ≤ 0x419000 := Nat.le_trans hBufWithin.2 (by decide)
        have hBufDisjOut : NumDisjoint (0x417c00, 1032) (stdout, Musl.Stdio.fileBytes) := by unfold NumDisjoint; decide
        exact {
          rep := stdioP.staticOut, file := hAccP, nonline := hLine, room := hPosEq, ret := args.canReturn
          retFile := pP.window.injective.apart hPRet8 (by decide) (.inr (by dsimp only; omega))
          retByte := pP.window.injective.apart hPRet8 (Nat.le_trans hBufHi (by decide)) (.inr (by dsimp only; omega))
          byteFile := pP.window.injective.apart (Nat.le_trans hBufHi (by decide)) (by decide)
            (NumDisjoint.within hBufWithin ⟨Nat.le_refl _, Nat.le_refl _⟩ hBufDisjOut)
        }
      refine ⟨Direction.pureFileWithTimers Putchar.spec Call.args (fun _ => 0), p, 0, 13,
        Nat.le_refl _, by decide, Direction.bufferedPutcharWithTimers 0, ⟨⟨rfl, rfl⟩, hRoom⟩, ?_,
        fun _ _ _ h => h.elim, fun _ _ _ h => h.elim⟩
      rintro o rs ⟨rfl, hDfO, native, hBP, hEqO, hEl⟩
      have hAbi : p.Returns o := by rw [hEqO]; exact hBP.abi
      have hFr : KeptBytes p.mem native.store (Putchar.writes p) := hBP.memory ▸ Putchar.frame p
      have hWts : ∀ r ∈ Putchar.writes p,
          ChatLocalWrite entry r ∧ StdoutWriteRange r ∧ NumDisjoint (stdin, Musl.Stdio.fileBytes) r ∧
          NumDisjoint (Alloc.sp (chatCaller entry) + 1167, 1) r ∧
          (Within r (stdout, Musl.Stdio.fileBytes) ∨ Within r (0x417c00, 1032)) := by
        intro r hr; unfold Putchar.writes at hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        have hSN : (Alloc.sp (chatCaller entry) + 1167).toNat = (mainBase entry + 968).toNat - 2185 := by
          change (Alloc.sp (chatCaller entry) + BitVec.ofNat 64 1167).toNat = _
          rw [hSpEq, bv_sub_add_ps _ 3352 1167 (by decide)]; exact pP.window.at_ (by decide : 2185 ≤ 32712)
        rcases hr with rfl | rfl
        · have hW : Within (stdout + 40, 8) (stdout, Musl.Stdio.fileBytes) := by unfold Within; decide
          have hHiW : (stdout + 40).toNat + 8 ≤ 0x419000 := by decide
          exact ⟨.inr (.inr (.inl hW)), .inr (.inl hW), by unfold NumDisjoint; decide, .inr (by dsimp only; omega), .inl hW⟩
        · have hHiW : (Putchar.pos p).toNat + 1 ≤ 0x419000 := Nat.le_trans hBufWithin.2 (by decide)
          have hDisjIn : NumDisjoint (stdin, Musl.Stdio.fileBytes) (0x417c00, 1032) := by unfold NumDisjoint; decide
          exact ⟨.inr (.inr (.inr (.inr (.inr (.inl hBufWithin))))), .inr (.inr (.inl hBufWithin)),
            NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hBufWithin hDisjIn,
            .inr (by dsimp only; omega), .inr hBufWithin⟩
      have pN := pP.afterLocalWrites hFr (fun r hr => (hWts r hr).1) (fun r hr => (hWts r hr).2.2.1) (fun r hr => (hWts r hr).2.2.2.1)
      have hRepN : FileRep native.store stdout .stdout ∧ Musl.Stdio.pending native.store stdout = Musl.Stdio.pending p.mem stdout + 1 := by
        apply stdioP.staticOut.advanceOutput (.inl rfl) hFr.space 1 hRoom.window.2.1 hRoom.window.2.2 hBP.position
        intro off bits lo hi outside
        apply hFr.load (hAccP.readAt off _ hi lo).1
        intro r hr; simp only [Putchar.writes, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact hAccP.apartAt off _ 40 8 hi (by decide) lo (by decide) outside
        · exact (hAccP.apartFrame hRoom.byteFile off _ hi lo).symm
      have hSpentN : Loop.pipeSpent l native.store = Loop.pipeSpent l p.mem + 1 :=
        stdout_pending_advance_spent_ps pP.window.injective hFr (fun r hr => (hWts r hr).2.1) hRepN.2
      have hStdioN : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := native.store } := by
        obtain ⟨_, eq⟩ := hFr.eq
        exact stdioInv_of_stdout_update stdioP pP (by rw [eq]; rfl) (pipeFrame_of_kept_ps hFr stdioP.pipes)
          hRepN.1 (stdinWindow_of_stdoutWrites_ps pP stdioP.staticIn stdioP.input hFr (fun r hr => (hWts r hr).2.1))
          (by rw [hSpentN]; exact hCapP) (fun r hr => (hWts r hr).2.1) hFr.bytes
      have hInN := chatInput_of_stdoutWrites_ps pP stdioP.staticIn inputP hFr (fun r hr => (hWts r hr).2.1)
      have hSbkN : StdoutBytesKept entry (Alloc.sp (chatCaller entry)) p.mem native.store :=
        StdoutBytesKept.of_bytes pP hFr.bytes (fun r hr => by
          rcases (hWts r hr).2.2.2.2 with h1 | h2; exact .inr (.inl h1); exact .inr (.inr (.inl h2))) (by omega)
      have hSpN : native.store.currentSpace? = m.currentSpace? := by obtain ⟨_, eq⟩ := hFr.eq; rw [eq]; exact hSpPush
      have hFsN : native.store.fileSystem = m.fileSystem := by obtain ⟨_, eq⟩ := hFr.eq; rw [eq]; exact hFsPush
      have hProcN : native.store.currentProcess? = m.currentProcess? :=
        (currentProcess_of_kept_pw hFr).trans hProcPush
      have hSbkAll : StdoutBytesKept entry (Alloc.sp (chatCaller entry)) m o.store :=
        (hSbkPush.trans hSbkN).trans (fun x _ _ _ _ _ => memByte_afterTimers_ps hEl x)
      obtain ⟨pmO, hCntO, _, _, hVisitO, hResO⟩ := afterStdoutStep_pipeMemory_ps hCal hFiles hTid hEnv pM (pN.afterTimers hEl) mem
        hVisit hRes (Loop.stdioAfterTimers hStdioN hEl) (Guide.windowAfterTimers hEl hInN) ((hTimP.afterWrites hFr).afterExpiry hEl)
        (taskEntry_afterTimers_ps hEl (taskEntry_of_kept_ps hFr taskP))
        (hEl.memory.1.trans hSpN) ((fs_afterTimers_ps hEl).trans hFsN)
        ((currentProcess_afterTimers_pw hEl).trans hProcN) hSbkAll
      exact ⟨hAbi, hDfO, by simp [Public.history],
        by rw [Guide.spentAfterTimers l hEl, hSpentN, hSpentP]; exact Nat.le_refl _,
        ⟨phase, epoch, user, pmO⟩, ⟨hCntO.trans hCountM, pN.afterTimers hEl, hVisitO, hResO⟩⟩

/-! ### Section 3: `fflush(stdout)` (`pipeFlushReady`) -/

private theorem afterClearedStdout_ps {l entry H m phase}
    (pM : ChatPersistent l entry m)
    (stdioM : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := m })
    (inputM : ChatInputAt l { l.initial with external := m } phase)
    (taskM : CallsTaskEntry m l.tid) :
    let k := Fflush.cleared m stdout
    ChatPersistent l entry k ∧
    PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := k } ∧
    ChatInputAt l { l.initial with external := k } phase ∧
    CallsTaskEntry k l.tid ∧
    Loop.pipeSpent l k ≤ Loop.pipeSpent l m ∧
    StdoutBytesKept entry (Alloc.sp (chatCaller entry)) m k ∧
    k.currentSpace? = m.currentSpace? ∧
    k.fileSystem = m.fileSystem ∧
    k.currentProcess? = m.currentProcess? := by
  intro k
  have hLow := pM.window.low; have hHi := pM.window.high; have hSb := pM.layout.stackBase
  have hSpEq : Alloc.sp (chatCaller entry) = (mainBase entry + 968) - BitVec.ofNat 64 3352 := chatCaller_sp_eq entry
  have hSpNat : (Alloc.sp (chatCaller entry)).toNat = (mainBase entry + 968).toNat - 3352 := by
    rw [hSpEq]; exact pM.window.at_ (by decide : 3352 ≤ 32712)
  have hSentNat : (Alloc.sp (chatCaller entry) + 1167).toNat = (mainBase entry + 968).toNat - 2185 := by
    change (Alloc.sp (chatCaller entry) + BitVec.ofNat 64 1167).toNat = _
    rw [hSpEq, bv_sub_add_ps _ 3352 1167 (by decide)]; exact pM.window.at_ (by decide : 2185 ≤ 32712)
  have hFr : KeptBytes m k (Fflush.clearWrites stdout) := Fflush.clearFrame m stdout
  have hW : ∀ r ∈ Fflush.clearWrites stdout, Within r (stdout, Musl.Stdio.fileBytes) := by
    intro r hr; simp only [Fflush.clearWrites, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> (unfold Within; decide)
  have hOutEnd : stdout.toNat + Musl.Stdio.fileBytes ≤ 0x419000 := by decide
  have pK := pM.afterLocalWrites hFr
    (fun r hr => .inr (.inr (.inl (hW r hr))))
    (fun r hr => NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ (hW r hr) (by unfold NumDisjoint; decide))
    (fun r hr => .inr (by have := (hW r hr).2; dsimp only at this ⊢; omega))
  have hAcc := pM.stdoutAccess stdioM.staticOut
  have hRepK : FileRep k stdout .stdout := Fflush.resetRep hAcc stdioM.staticOut
  have hReset := Fflush.reset hAcc
  have hPend0 : Musl.Stdio.pending k stdout = 0 := by unfold Musl.Stdio.pending; rw [hReset.wpos, hReset.wbase, Nat.sub_self]
  obtain ⟨_, eq⟩ := hFr.eq
  have errEq (off : Nat) (ho : off = 40 ∨ off = 56) : field k stderr off 64 = field m stderr off 64 := by
    have hLo : (stderr + BitVec.ofNat 64 off).toNat + 8 ≤ 0x419000 := by rcases ho with rfl | rfl <;> decide
    have hSub : Within (stderr + BitVec.ofNat 64 off, 8) (stderr, Musl.Stdio.fileBytes) := by
      rcases ho with rfl | rfl <;> (unfold Within; decide)
    apply hFr.load (Nat.le_trans hLo (by decide))
    intro r hr
    exact pM.window.injective.apart (Nat.le_trans hLo (by decide)) (Nat.le_trans (hW r hr).2 (by decide))
      (NumDisjoint.within hSub (hW r hr) (by unfold NumDisjoint; decide))
  have hErr : Musl.Stdio.pending k stderr = Musl.Stdio.pending m stderr := by
    unfold Musl.Stdio.pending; rw [errEq 40 (.inl rfl), errEq 56 (.inr rfl)]
  have hSpentLe : Loop.pipeSpent l k ≤ Loop.pipeSpent l m := by
    have hPipes : k.pipes = m.pipes := by rw [eq]
    change (Spec.Llama2c.pipeBytes { l.initial with external := k } l.ports.sink).length +
      Musl.Stdio.pending k stdout + Musl.Stdio.pending k stderr ≤
      (Spec.Llama2c.pipeBytes { l.initial with external := m } l.ports.sink).length +
      Musl.Stdio.pending m stdout + Musl.Stdio.pending m stderr
    simp only [Spec.Llama2c.pipeBytes, KernelData.pipe?, hPipes, hPend0, hErr]; omega
  have hStdioK : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := k } :=
    stdioInv_of_stdout_update stdioM pM (by rw [eq]; rfl) (pipeFrame_of_kept_ps hFr stdioM.pipes)
      hRepK (stdinWindow_of_stdoutWrites_ps pM stdioM.staticIn stdioM.input hFr (fun r hr => .inr (.inl (hW r hr))))
      (Nat.le_trans hSpentLe stdioM.budget) (fun r hr => .inr (.inl (hW r hr))) hFr.bytes
  have hInK := chatInput_of_stdoutWrites_ps pM stdioM.staticIn inputM hFr (fun r hr => .inr (.inl (hW r hr)))
  have hSbk : StdoutBytesKept entry (Alloc.sp (chatCaller entry)) m k :=
    StdoutBytesKept.of_bytes pM hFr.bytes (fun r hr => .inr (.inl (hW r hr))) (by omega)
  exact ⟨pK, hStdioK, hInK, taskEntry_of_kept_ps hFr taskM, hSpentLe, hSbk, by rw [eq]; rfl, by rw [eq],
    currentProcess_of_kept_pw hFr⟩

private theorem flushPushed_facts_ps {l entry H call phase}
    (pC : ChatPersistent l entry call.mem)
    (stdioC : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := call.mem })
    (inputC : ChatInputAt l { l.initial with external := call.mem } phase)
    (taskC : CallsTaskEntry call.mem l.tid)
    (hCRsp : call.rsp = (mainBase entry + 968) - BitVec.ofNat 64 3360)
    (hEntry : Fflush.Entry call) :
    ∀ {v0 inner}, Fflush.Registers call v0 → Fflush.WriterChild call v0 (Fflush.pushed call) inner →
      ChatPersistent l entry inner.mem ∧
      PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := inner.mem } ∧
      ChatInputAt l { l.initial with external := inner.mem } phase ∧
      CallsTaskEntry inner.mem l.tid ∧
      Loop.pipeSpent l inner.mem = Loop.pipeSpent l call.mem ∧
      StdoutBytesKept entry (Alloc.sp (chatCaller entry)) call.mem inner.mem ∧
      inner.rsp = (mainBase entry + 968) - BitVec.ofNat 64 3392 ∧
      inner.Returnable ∧
      inner.mem.currentSpace? = call.mem.currentSpace? ∧
      inner.mem.fileSystem = call.mem.fileSystem ∧
      KeptBytes call.mem inner.mem (StackWords.ranges call (Fflush.spills call) ++ [(Fflush.childSlot call, 8)]) ∧
      inner.mem.currentProcess? = call.mem.currentProcess? := by
  intro v0 inner _ child
  have hLow := pC.window.low; have hHi := pC.window.high; have hSb := pC.layout.stackBase
  have hSpNat : (Alloc.sp (chatCaller entry)).toNat = (mainBase entry + 968).toNat - 3352 := by
    rw [chatCaller_sp_eq]; exact pC.window.at_ (by decide : 3352 ≤ 32712)
  have hChildEq : Fflush.childSlot call = (mainBase entry + 968) - BitVec.ofNat 64 3392 := by
    unfold Fflush.childSlot StackWords.slot; rw [hCRsp]; exact bv_sub_sub_ps _ 3360 32
  have hFr : KeptBytes call.mem inner.mem (StackWords.ranges call (Fflush.spills call) ++ [(Fflush.childSlot call, 8)]) :=
    child.memory ▸ (Fflush.pushFrame call).trans (KeptBytes.store _ _ Fflush.writePC)
  have hW : ∀ r ∈ StackWords.ranges call (Fflush.spills call) ++ [(Fflush.childSlot call, 8)],
      ChatLocalWrite entry r ∧ NumDisjoint (stdin, Musl.Stdio.fileBytes) r ∧
      NumDisjoint (Alloc.sp (chatCaller entry) + 1167, 1) r ∧
      0x419000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ Memory.userLimit ∧
      ((mainBase entry + 968).toNat - 32712 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ (Alloc.sp (chatCaller entry)).toNat) := by
    intro r hr
    rcases List.mem_append.mp hr with hSp | hCh
    · unfold Fflush.spills StackWords.ranges at hSp
      simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hSp
      obtain ⟨⟨i, _⟩, hi, rfl⟩ := hSp
      have h1 : i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by rcases hi with h | h | h <;> cases h <;> decide
      have hEqI : StackWords.slot call i = (mainBase entry + 968) - BitVec.ofNat 64 (3360 + 8 * i.val) := by
        unfold StackWords.slot; rw [hCRsp]; exact bv_sub_sub_ps _ 3360 (8 * i.val)
      have bf := pC.belowChatSp_facts (w := (StackWords.slot call i, 8)) (k := 3360 + 8 * i.val)
        (by omega) (by omega) (by dsimp only; omega) hEqI
      have hN : (StackWords.slot call i).toNat = (mainBase entry + 968).toNat - (3360 + 8 * i.val) := by
        rw [hEqI]; exact pC.window.at_ (by omega)
      exact ⟨bf.1, bf.2.1, bf.2.2.1, bf.2.2.2.1, bf.2.2.2.2, by dsimp only; omega, by dsimp only; omega⟩
    · obtain rfl := List.mem_singleton.mp hCh
      have bf := pC.belowChatSp_facts (w := (Fflush.childSlot call, 8)) (k := 3392)
        (by decide) (by decide) (by dsimp only; decide) hChildEq
      have hN : (Fflush.childSlot call).toNat = (mainBase entry + 968).toNat - 3392 := by
        rw [hChildEq]; exact pC.window.at_ (by decide : 3392 ≤ 32712)
      exact ⟨bf.1, bf.2.1, bf.2.2.1, bf.2.2.2.1, bf.2.2.2.2, by dsimp only; omega, by dsimp only; omega⟩
  have hHigh : ∀ r ∈ StackWords.ranges call (Fflush.spills call) ++ [(Fflush.childSlot call, 8)],
      0x419000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ Memory.userLimit :=
    fun r hr => ⟨(hW r hr).2.2.2.1, (hW r hr).2.2.2.2.1⟩
  have pIn := pC.afterLocalWrites hFr (fun r hr => (hW r hr).1) (fun r hr => (hW r hr).2.1) (fun r hr => (hW r hr).2.2.1)
  have hKs : { ({ l.initial with external := call.mem }) with external := inner.mem } = { l.initial with external := inner.mem } := rfl
  have stdioIn := hKs ▸ Prompt.stackWindow (s := { l.initial with external := call.mem }) stdioC hFr
    (pC.stackApart hHigh)
    (fun i hi r hr => pC.apartFromStatic (ChatPersistent.stdinLiveByteBound stdioC.staticIn hi) (hHigh r hr))
  have inputIn := hKs ▸ Prompt.inputAfterStack (s := { l.initial with external := call.mem }) inputC stdioC.staticIn hFr
    (pC.stackApart hHigh)
    (fun i hi r hr => pC.apartFromStatic (ChatPersistent.stdinLiveByteBound stdioC.staticIn hi) (hHigh r hr))
  have hWr4 := (Fflush.pushFrame call).writable (hEntry.room.write 4 (by decide))
  have hRetEq : inner.ret = Fflush.writePC := by
    unfold Call.ret; rw [child.memory, child.stack]; exact memLoad_memStore_kernel Img.code _ _ (by decide) (by decide) _ hWr4
  obtain ⟨_, eq⟩ := hFr.eq
  exact ⟨pIn, stdioIn, inputIn, taskEntry_of_kept_ps hFr taskC,
    pipeSpent_eq_of_highWrites_ps pC.window.injective hFr hHigh,
    StdoutBytesKept.of_bytes pC hFr.bytes (fun r hr => .inl (hW r hr).2.2.2.2.2) (by omega),
    child.stack.trans hChildEq,
    ⟨by rw [child.stack]; exact hFr.readable (hEntry.room.read 4), by rw [hRetEq]; decide⟩,
    by rw [eq]; rfl, by rw [eq], hFr, currentProcess_of_kept_pw hFr⟩

set_option maxHeartbeats 900000 in
/-- Discharge `Loop.PipeFileReady ... .flush` (`≤ 132`) across empty, first-use
    `__stdout_write`, and regular `__stdio_write` flush paths. -/
theorem pipeFlushReady {K : Knows} {α : Type}
    {obs : KernelState → Decision → List α} {Q : List α → Thread KernelData → Prop} {acc : List α}
    {l entry} {lc : Loop.Context} {s : Compute.Greedy.Site} {w : Regs}
    {m : KernelData} {H : HeapState} {phase : ChatInputPhase} {epoch : KernelData}
    {user : List UInt8} {countVal : BitVec 32} {rpos : Nat}
    (hCal : lc.caller = chatCaller entry) (hFiles : lc.files = [])
    (hTid : lc.tid = l.tid) (hEnv : lc.env = heapEnv l)
    (pM : ChatPersistent l entry m)
    (mem : Loop.PipeMemoryAt l lc m H phase epoch user)
    (hVisit : ChatVisitHeap l entry m H)
    (hRes : encodeReserve entry rpos m H)
    (hCountM : memLoad m (Alloc.sp lc.caller + 92) 32 = countVal)
    (hW4 : word w 4 = Alloc.sp (chatCaller entry))
    (hWFs : word w 53 = 0x418078)
    (hCap : Loop.pipeSpent l m ≤ Spec.Llama2c.outMax) :
    Loop.PipeFileReady (K := K) obs Q acc l lc s .flush w m H 0 positionFlushBudget
      (fun k => memLoad k (Alloc.sp lc.caller + 92) 32 = countVal ∧
        ChatPersistent l entry k ∧ ChatVisitHeap l entry k H ∧ encodeReserve entry rpos k H)
      Public.history := by
  intro call args
  have hLow := pM.window.low; have hHi := pM.window.high; have hSb := pM.layout.stackBase
  have hSpEq : Alloc.sp (chatCaller entry) = (mainBase entry + 968) - BitVec.ofNat 64 3352 := chatCaller_sp_eq entry
  have hSpNat : (Alloc.sp (chatCaller entry)).toNat = (mainBase entry + 968).toNat - 3352 := by
    rw [hSpEq]; exact pM.window.at_ (by decide : 3352 ≤ 32712)
  have hCRsp : call.rsp = (mainBase entry + 968) - BitVec.ofNat 64 3360 := by
    rw [args.rsp, hW4, hSpEq]; exact bv_sub_sub_ps _ 3352 8
  have hCRspNat : call.rsp.toNat = (mainBase entry + 968).toNat - 3360 := by
    rw [hCRsp]; exact pM.window.at_ (by decide : 3360 ≤ 32712)
  have hFile : Fflush.fp call = stdout := args.stdout rfl
  have hCFs : word call.args 53 = 0x418078 := (congrArg Prod.fst args.saved.2.2.2.2.2.2).trans hWFs
  have hCallFr : KeptBytes m call.mem (Output.callWrites s (word w 4)) := args.frame
  have hCW : ∀ r ∈ Output.callWrites s (word w 4),
      ChatLocalWrite entry r ∧ NumDisjoint (stdin, Musl.Stdio.fileBytes) r ∧
      NumDisjoint (Alloc.sp (chatCaller entry) + 1167, 1) r ∧
      0x419000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ Memory.userLimit ∧
      (r.1.toNat + r.2 ≤ (Alloc.sp (chatCaller entry)).toNat ∨
        ((Alloc.sp (chatCaller entry)).toNat + 64 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ (Alloc.sp (chatCaller entry)).toNat + 68)) := by
    have h64Eq : word w 4 + 64 = (mainBase entry + 968) - BitVec.ofNat 64 3288 := by
      rw [hW4, hSpEq]; exact bv_sub_add_ps _ 3352 64 (by decide)
    have hSub8Eq : word w 4 - 8 = (mainBase entry + 968) - BitVec.ofNat 64 3360 := by
      rw [hW4, hSpEq]; exact bv_sub_sub_ps _ 3352 8
    have h64Nat : (word w 4 + 64).toNat = (mainBase entry + 968).toNat - 3288 := by
      rw [h64Eq]; exact pM.window.at_ (by decide : 3288 ≤ 32712)
    have hSub8Nat : (word w 4 - 8).toNat = (mainBase entry + 968).toNat - 3360 := by
      rw [hSub8Eq]; exact pM.window.at_ (by decide : 3360 ≤ 32712)
    have h8Nat : (Alloc.sp (chatCaller entry) + 8).toNat = (mainBase entry + 968).toNat - 3344 :=
      sp_add_toNat_ps pM 8 (by decide)
    have hSentNat : (Alloc.sp (chatCaller entry) + 1167).toNat = (mainBase entry + 968).toNat - 2185 :=
      sp_add_toNat_ps pM 1167 (by decide)
    have hInEnd : stdin.toNat + Musl.Stdio.fileBytes ≤ 0x419000 := by decide
    intro r hr
    unfold Output.callWrites Output.spillWrites at hr
    cases s with
    | initial =>
      simp only [List.nil_append, List.mem_singleton] at hr; subst hr
      have bf := pM.belowChatSp_facts (w := (word w 4 - 8, 8)) (k := 3360) (by decide) (by decide) (by dsimp only; decide) hSub8Eq
      exact ⟨bf.1, bf.2.1, bf.2.2.1, bf.2.2.2.1, bf.2.2.2.2, .inl (by dsimp only; omega)⟩
    | subsequent =>
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨ChatLocalWrite.inStack pM.window (k := 3288) (by decide) (by dsimp only; decide) h64Eq (.inr (by dsimp only; omega)),
          .inl (by dsimp only; omega), .inr (by dsimp only; omega), by dsimp only; omega, by dsimp only; omega,
          .inr ⟨by dsimp only; omega, by dsimp only; omega⟩⟩
      · have bf := pM.belowChatSp_facts (w := (word w 4 - 8, 8)) (k := 3360) (by decide) (by decide) (by dsimp only; decide) hSub8Eq
        exact ⟨bf.1, bf.2.1, bf.2.2.1, bf.2.2.2.1, bf.2.2.2.2, .inl (by dsimp only; omega)⟩
  have hCallHigh : ∀ r ∈ Output.callWrites s (word w 4), 0x419000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ Memory.userLimit :=
    fun r hr => ⟨(hCW r hr).2.2.2.1, (hCW r hr).2.2.2.2.1⟩
  have pC := pM.afterLocalWrites hCallFr (fun r hr => (hCW r hr).1) (fun r hr => (hCW r hr).2.1) (fun r hr => (hCW r hr).2.2.1)
  have hKsC : { ({ l.initial with external := m }) with external := call.mem } = { l.initial with external := call.mem } := rfl
  have stdioC : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := call.mem } :=
    hKsC ▸ Prompt.stackWindow (s := { l.initial with external := m }) (hFiles ▸ mem.stdio) hCallFr
      (pM.stackApart hCallHigh)
      (fun i hi r hr => pM.apartFromStatic (ChatPersistent.stdinLiveByteBound (hFiles ▸ mem.stdio).staticIn hi) (hCallHigh r hr))
  have inputC : ChatInputAt l { l.initial with external := call.mem } phase :=
    hKsC ▸ Prompt.inputAfterStack (s := { l.initial with external := m }) mem.input (hFiles ▸ mem.stdio).staticIn hCallFr
      (pM.stackApart hCallHigh)
      (fun i hi r hr => pM.apartFromStatic (ChatPersistent.stdinLiveByteBound (hFiles ▸ mem.stdio).staticIn hi) (hCallHigh r hr))
  have taskC : CallsTaskEntry call.mem l.tid := taskEntry_of_kept_ps hCallFr (hTid ▸ mem.task)
  have hTimC : VisitTimers epoch call.mem := mem.quiet.afterWrites hCallFr
  have hSpentC : Loop.pipeSpent l call.mem = Loop.pipeSpent l m := pipeSpent_eq_of_highWrites_ps pM.window.injective hCallFr hCallHigh
  have hCapC : Loop.pipeSpent l call.mem ≤ Spec.Llama2c.outMax := by rw [hSpentC]; exact hCap
  have hCountC : memLoad call.mem (Alloc.sp lc.caller + 92) 32 = countVal := by
    rw [hCal] at hCountM ⊢
    have h92Nat : (Alloc.sp (chatCaller entry) + 92).toNat = (mainBase entry + 968).toNat - 3260 :=
      sp_add_toNat_ps pM 92 (by decide)
    refine (hCallFr.load (by change (Alloc.sp (chatCaller entry) + 92).toNat + 4 ≤ Memory.userLimit; omega) ?_).trans hCountM
    intro r hr
    apply pM.window.injective.apart (by change (Alloc.sp (chatCaller entry) + 92).toNat + 4 ≤ Memory.userLimit; omega) (hCallHigh r hr).2
    rcases (hCW r hr).2.2.2.2.2 with h1 | ⟨_, h2⟩
    · exact .inr (by dsimp only; omega)
    · exact .inr (by dsimp only; omega)
  have hMemC : Loop.PipeMemoryAt l lc call.mem H phase epoch user := by
    -- Transport `mem` across `callWrites s (word w 4)` (only touches `sp - 8` and optionally `sp + 64`)
    have hHeapW : ∀ r ∈ Output.callWrites s (word w 4),
        r.1.toNat + r.2 ≤ Memory.userLimit ∧
        ((0x419000 ≤ r.1.toNat ∧ ∀ reg ∈ H.regions, NumDisjoint reg.range r) ∨ ∃ a ∈ H.allocs, Within r a) := by
      intro r hr; refine ⟨(hCallHigh r hr).2, .inl ⟨(hCallHigh r hr).1, fun reg hreg => ?_⟩⟩
      obtain ⟨fx, hfx, fxLo, fxHi⟩ := pM.layout.stackForeign
      rw [pM.window.base] at fxLo fxHi
      have hSub : Within r fx := by
        have h1 : (mainBase entry + 968).toNat - 3360 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ (mainBase entry + 968).toNat - 3284 := by
          unfold Output.callWrites Output.spillWrites at hr
          have h64Nat : (word w 4 + 64).toNat = (mainBase entry + 968).toNat - 3288 := by
            rw [hW4]; exact sp_add_toNat_ps pM 64 (by decide)
          have hSub8Nat : (word w 4 - 8).toNat = (mainBase entry + 968).toNat - 3360 := by
            rw [hW4]; exact sp_sub_toNat_ps pM 8 (by decide)
          cases s with
          | initial => simp only [List.nil_append, List.mem_singleton] at hr; subst hr; exact ⟨by dsimp only; omega, by dsimp only; omega⟩
          | subsequent =>
            simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl <;> exact ⟨by dsimp only; omega, by dsimp only; omega⟩
        exact ⟨by omega, by omega⟩
      exact NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hSub ((hEnv ▸ mem.heap).1.regionsForeign reg hreg fx hfx)
    have hDisjOff {off n : Nat} (hFit : off + n ≤ 2384) (hOut : off + n ≤ 64 ∨ 68 ≤ off) :
        ∀ r ∈ Output.callWrites s (word w 4), NumDisjoint (Alloc.sp (chatCaller entry) + BitVec.ofNat 64 off, n) r := by
      have hA : (Alloc.sp (chatCaller entry) + BitVec.ofNat 64 off).toNat = (mainBase entry + 968).toNat - (3352 - off) := by
        rw [hSpEq, bv_sub_add_ps _ 3352 off (by omega)]; exact pM.window.at_ (by omega)
      intro r hr
      rcases (hCW r hr).2.2.2.2.2 with h1 | ⟨h64, h68⟩
      · exact .inr (by dsimp only; omega)
      · rcases hOut with hLo | hHiO
        · exact .inl (by dsimp only; omega)
        · exact .inr (by dsimp only; omega)
    have hSlots : ∀ off bits, Loop.liveSlot off bits →
        ∀ r ∈ Output.callWrites s (word w 4), NumDisjoint (Alloc.sp lc.caller + BitVec.ofNat 64 off, bits / 8) r := by
      intro off bits hLive r hr; rw [hCal]
      rcases hLive with hMem | ⟨rfl, hWat⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hMem
        rcases hMem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hDisjOff (off := 16) (n := 8) (by decide) (.inl (by decide)) r hr
        · exact hDisjOff (off := 24) (n := 8) (by decide) (.inl (by decide)) r hr
        · exact hDisjOff (off := 32) (n := 8) (by decide) (.inl (by decide)) r hr
        · exact hDisjOff (off := 44) (n := 4) (by decide) (.inl (by decide)) r hr
        · exact hDisjOff (off := 48) (n := 8) (by decide) (.inl (by decide)) r hr
        · exact hDisjOff (off := 56) (n := 8) (by decide) (.inl (by decide)) r hr
        · exact hDisjOff (off := 92) (n := 4) (by decide) (.inr (by decide)) r hr
      · rcases hWat with rfl | rfl | ⟨i, rfl⟩
        · exact hDisjOff (off := 8) (n := 8) (by decide) (.inl (by decide)) r hr
        · exact hDisjOff (off := 2376) (n := 8) (by decide) (.inr (by decide)) r hr
        · exact hDisjOff (off := 2328 + 8 * i.val) (n := 8) (by have := i.isLt; omega) (.inr (by omega)) r hr
    have hText : ∀ r ∈ Output.callWrites s (word w 4), NumDisjoint (Alloc.sp lc.caller + 656, user.length + 1) r := by
      rw [hCal]; exact hDisjOff (off := 656) (n := user.length + 1) (by have := mem.userFit; omega) (.inr (by decide))
    have hTokens : ∀ r ∈ Output.callWrites s (word w 4), NumDisjoint (lc.tokens, 4608) r := by
      intro r hr
      obtain ⟨reg, hreg, _, hLoR, hHiR⟩ := (hEnv ▸ mem.heap).1.allocsGroup _ mem.allocated
      obtain ⟨_, hReg⟩ := (hHeapW r hr).2.resolve_right (by
        rintro ⟨a, ha, hWa⟩
        obtain ⟨r', hr', _, hLoR', hHiR'⟩ := (hEnv ▸ mem.heap).1.allocsGroup a ha
        obtain ⟨fx, hfx, fxLo, fxHi⟩ := pM.layout.stackForeign
        rw [pM.window.base] at fxLo fxHi
        have hDisjFx := (hEnv ▸ mem.heap).1.regionsForeign r' hr' fx hfx
        have h64Nat : (word w 4 + 64).toNat = (mainBase entry + 968).toNat - 3288 := by
          rw [hW4]; exact sp_add_toNat_ps pM 64 (by decide)
        have hSub8Nat : (word w 4 - 8).toNat = (mainBase entry + 968).toNat - 3360 := by
          rw [hW4]; exact sp_sub_toNat_ps pM 8 (by decide)
        have hRB : (mainBase entry + 968).toNat - 3360 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ (mainBase entry + 968).toNat - 3284 := by
          unfold Output.callWrites Output.spillWrites at hr
          cases s with
          | initial => simp only [List.nil_append, List.mem_singleton] at hr; subst hr; exact ⟨by dsimp only; omega, by dsimp only; omega⟩
          | subsequent =>
            simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl <;> exact ⟨by dsimp only; omega, by dsimp only; omega⟩
        have hW1 := hWa.1; have hW2 := hWa.2
        rcases hDisjFx with h1 | h2
        · change r'.base.toNat + r'.len ≤ fx.1.toNat at h1; omega
        · change fx.1.toNat + fx.2 ≤ r'.base.toNat at h2; omega)
      exact NumDisjoint.within ⟨hLoR, hHiR⟩ ⟨Nat.le_refl _, Nat.le_refl _⟩ (hReg reg hreg)
    exact ⟨(mem.toStorage.afterWritesAt hCallFr hHeapW hSlots hText hTokens hTimC).1,
      hFiles.symm ▸ stdioC, inputC, mem.userFit, hTid.symm ▸ taskC⟩
  obtain ⟨hVisitC, hResC⟩ := chatVisitHeap_reserve_of_stackWrites_ps pM hVisit hRes (hEnv ▸ hMemC.heap) hCallFr
    (fun r hr => by
      have h64Nat : (word w 4 + 64).toNat = (mainBase entry + 968).toNat - 3288 := by
        rw [hW4]; exact sp_add_toNat_ps pM 64 (by decide)
      have hSub8Nat : (word w 4 - 8).toNat = (mainBase entry + 968).toNat - 3360 := by
        rw [hW4]; exact sp_sub_toNat_ps pM 8 (by decide)
      unfold Output.callWrites Output.spillWrites at hr
      cases s with
      | initial => simp only [List.nil_append, List.mem_singleton] at hr; subst hr; exact ⟨by dsimp only; omega, by dsimp only; omega⟩
      | subsequent =>
        simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> exact ⟨by dsimp only; omega, by dsimp only; omega⟩)
    (fun r hr => by
      have h8Nat : (Alloc.sp (chatCaller entry) + 8).toNat = (mainBase entry + 968).toNat - 3344 :=
        sp_add_toNat_ps pM 8 (by decide)
      rcases (hCW r hr).2.2.2.2.2 with h1 | ⟨h64, _⟩
      · exact .inr (by dsimp only; omega)
      · exact .inl (by dsimp only; omega))
  -- Build `Fflush.Entry call`
  have hFEntry : Fflush.Entry call := by
    have hW := hCRsp ▸ subWindow_ps pC.window (k := 3360) (b := 32) (a := 8) (by decide) (by decide)
    refine ⟨hFile.symm ▸ pC.stdoutAccess stdioC.staticOut, by rw [hFile]; decide,
      by rw [hFile]; exact stdioC.staticOut.lock,
      ⟨fun i => hW.readAt (k := 8 * i.val) (by have := i.isLt; omega) (by have := i.isLt; omega),
       fun i hi0 => hW.writeAt (k := 8 * i.val) (by have := i.isLt; omega)
         (by have := i.isLt; have : 1 ≤ i.val := Nat.pos_of_ne_zero (fun h => hi0 (Fin.ext h)); omega),
       fun i j hij => hW.apartAt (k := 8 * i.val) (k' := 8 * j.val) (by have := i.isLt; omega) (by have := j.isLt; omega)
         (by have := i.isLt; omega) (by have := j.isLt; omega) (by have : i.val ≠ j.val := fun h => hij (Fin.ext h); omega)⟩,
      fun i => ?_⟩
    rw [hFile]
    have hSlotEq : StackWords.slot call i = (mainBase entry + 968) - BitVec.ofNat 64 (3360 + 8 * i.val) := by
      unfold StackWords.slot; rw [hCRsp, bv_sub_sub_ps]
    have hSNat : (StackWords.slot call i).toNat = (mainBase entry + 968).toNat - (3360 + 8 * i.val) := by
      rw [hSlotEq]; exact pC.window.at_ (by have := i.isLt; omega)
    have hOutHi : stdout.toNat + Musl.Stdio.fileBytes ≤ 0x419000 := by decide
    exact pC.window.injective.apart (by omega) (by decide) (.inr (by dsimp only; omega))
  have hConsumed : Fflush.consumed call.mem (Fflush.fp call) := by
    unfold Fflush.consumed; rw [hFile]; exact stdioC.staticOut.noPendingRead (.inl rfl)
  have hSlot72 : call.rsp + 72 = Alloc.sp lc.caller + 64 := by
    rw [args.rsp, hW4, hCal]; bv_omega
  have mkFlushRet {o : CFG.Output Value KernelData Reg.count} {rs epoch'}
      (hAbi : call.Returns o) (hDfO : o.values[22] = call.args[22]) (hHist : Public.history.holds rs)
      (pO : ChatPersistent l entry o.store)
      (stdioO : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := o.store })
      (inputO : ChatInputAt l { l.initial with external := o.store } phase)
      (timO : VisitTimers epoch' o.store) (taskO : CallsTaskEntry o.store l.tid)
      (hSpO : o.store.currentSpace? = call.mem.currentSpace?)
      (hFsO : o.store.fileSystem = call.mem.fileSystem)
      (hProcO : o.store.currentProcess? = call.mem.currentProcess?)
      (hCostO : Loop.pipeSpent l o.store ≤ Loop.pipeSpent l call.mem + 0)
      (hSbkO : StdoutBytesKept entry (Alloc.sp (chatCaller entry)) call.mem o.store) :
      Loop.PipeFileReturn l lc s call o H 0
        (fun k => memLoad k (Alloc.sp lc.caller + 92) 32 = countVal ∧
          ChatPersistent l entry k ∧ ChatVisitHeap l entry k H ∧ encodeReserve entry rpos k H) ∧
        Public.history.holds rs := by
    obtain ⟨pmO, hCntO, hRd64, hEq64, hVisitO, hResO⟩ := afterStdoutStep_pipeMemory_ps hCal hFiles hTid hEnv pC pO hMemC
      hVisitC hResC stdioO inputO timO taskO hSpO hFsO hProcO hSbkO
    refine ⟨⟨hAbi, by simp [Memory.space, hSpO], hDfO, ⟨phase, epoch', user, pmO⟩, hCostO,
      ⟨hCntO.trans hCountC, pO, hVisitO, hResO⟩, fun _ => by rw [hSlot72]; exact ⟨hRd64, hEq64⟩⟩, hHist⟩
  -- 3-way dispatch on `stdout` Musl.Stdio.pending state and write callback
  by_cases hDrained : Fflush.drained call.mem (Fflush.fp call)
  · -- Case 1: already drained (`emptyFlushWithTimers 0 ≤ 29 ≤ 132`)
    refine ⟨Direction.pureFileWithTimers Fflush.emptySpec Call.args (fun _ => 0), call, 0, 29,
      Nat.le_refl _, by decide, Direction.emptyFlushWithTimers 0,
      ⟨⟨rfl, rfl⟩, ⟨hFEntry, args.canReturn, hDrained, hConsumed⟩⟩, ?_,
      fun _ _ _ h => h.elim, fun _ _ _ h => h.elim⟩
    rintro o rs ⟨rfl, hDfO, native, ⟨hAbiN, _, hStoreN, _⟩, hEqO, hEl⟩
    have hAbi : call.Returns o := by rw [hEqO]; exact hAbiN
    have hPushFr : KeptBytes call.mem (Fflush.pushed call) (StackWords.ranges call (Fflush.spills call)) :=
      Fflush.pushFrame call
    have hPW : ∀ r ∈ StackWords.ranges call (Fflush.spills call),
        ChatLocalWrite entry r ∧ NumDisjoint (stdin, Musl.Stdio.fileBytes) r ∧
        NumDisjoint (Alloc.sp (chatCaller entry) + 1167, 1) r ∧
        0x419000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ Memory.userLimit ∧
        ((mainBase entry + 968).toNat - 32712 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ (Alloc.sp (chatCaller entry)).toNat) := by
      intro r hr; unfold Fflush.spills StackWords.ranges at hr
      simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hr
      obtain ⟨⟨i, _⟩, hi, rfl⟩ := hr
      have h1 : i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by rcases hi with h | h | h <;> cases h <;> decide
      have hEqI : StackWords.slot call i = (mainBase entry + 968) - BitVec.ofNat 64 (3360 + 8 * i.val) := by
        unfold StackWords.slot; rw [hCRsp]; exact bv_sub_sub_ps _ 3360 (8 * i.val)
      have bf := pC.belowChatSp_facts (w := (StackWords.slot call i, 8)) (k := 3360 + 8 * i.val)
        (by omega) (by omega) (by dsimp only; omega) hEqI
      have hN : (StackWords.slot call i).toNat = (mainBase entry + 968).toNat - (3360 + 8 * i.val) := by
        rw [hEqI]; exact pC.window.at_ (by omega)
      exact ⟨bf.1, bf.2.1, bf.2.2.1, bf.2.2.2.1, bf.2.2.2.2, by dsimp only; omega, by dsimp only; omega⟩
    have hPHigh : ∀ r ∈ StackWords.ranges call (Fflush.spills call), 0x419000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ Memory.userLimit :=
      fun r hr => ⟨(hPW r hr).2.2.2.1, (hPW r hr).2.2.2.2.1⟩
    have pPsh := pC.afterLocalWrites hPushFr (fun r hr => (hPW r hr).1) (fun r hr => (hPW r hr).2.1) (fun r hr => (hPW r hr).2.2.1)
    have hKsP : { ({ l.initial with external := call.mem }) with external := Fflush.pushed call } = { l.initial with external := Fflush.pushed call } := rfl
    have stdioPsh := hKsP ▸ Prompt.stackWindow (s := { l.initial with external := call.mem }) stdioC hPushFr
      (pC.stackApart hPHigh)
      (fun i hi r hr => pC.apartFromStatic (ChatPersistent.stdinLiveByteBound stdioC.staticIn hi) (hPHigh r hr))
    have inputPsh := hKsP ▸ Prompt.inputAfterStack (s := { l.initial with external := call.mem }) inputC stdioC.staticIn hPushFr
      (pC.stackApart hPHigh)
      (fun i hi r hr => pC.apartFromStatic (ChatPersistent.stdinLiveByteBound stdioC.staticIn hi) (hPHigh r hr))
    have hSpentPsh := pipeSpent_eq_of_highWrites_ps (l := l) pC.window.injective hPushFr hPHigh
    have hSbkPsh : StdoutBytesKept entry (Alloc.sp (chatCaller entry)) call.mem (Fflush.pushed call) :=
      StdoutBytesKept.of_bytes pC hPushFr.bytes (fun r hr => .inl (hPW r hr).2.2.2.2.2) (by omega)
    obtain ⟨_, eqPsh⟩ := hPushFr.eq
    obtain ⟨pClr, stdioClr, inputClr, taskClr, spentClr, sbkClr, spClr, fsClr, procClr⟩ :=
      afterClearedStdout_ps pPsh stdioPsh inputPsh (taskEntry_of_kept_ps hPushFr taskC)
    have hNatEq : native.store = Fflush.cleared (Fflush.pushed call) stdout := by rw [hStoreN, Fflush.emptyStore, hFile]
    rw [← hNatEq] at pClr stdioClr inputClr taskClr spentClr sbkClr spClr fsClr procClr
    have hTimN := (hTimC.afterWrites hPushFr).afterWrites (hNatEq ▸ Fflush.clearFrame (Fflush.pushed call) stdout)
    exact mkFlushRet hAbi hDfO (by simp [Public.history])
      (pClr.afterTimers hEl) (Loop.stdioAfterTimers stdioClr hEl) (Guide.windowAfterTimers hEl inputClr)
      (hTimN.afterExpiry hEl) (taskEntry_afterTimers_ps hEl taskClr)
      (hEl.memory.1.trans (spClr.trans (by rw [eqPsh]; rfl)))
      ((fs_afterTimers_ps hEl).trans (fsClr.trans (by rw [eqPsh])))
      ((currentProcess_afterTimers_pw hEl).trans (procClr.trans (currentProcess_of_kept_pw hPushFr)))
      (by rw [Guide.spentAfterTimers l hEl]; omega)
      ((hSbkPsh.trans sbkClr).trans (fun x _ _ _ _ _ => memByte_afterTimers_ps hEl x))
  · -- Pending output (`¬ drained`): dispatch on `__stdout_write` vs `__stdio_write`
    obtain ⟨sp, hSpC, _⟩ := pC.sys.space
    have hPendPos : 0 < Musl.Stdio.pending call.mem stdout := by
      unfold Fflush.drained at hDrained; rw [hFile] at hDrained
      rcases stdioC.staticOut.writeBounds with ⟨hb, hp0, _⟩ | ⟨_, wb2, _, _⟩
      · dsimp only at hb hp0; exact (hDrained (hp0.trans hb.symm)).elim
      · dsimp only at wb2
        rcases Nat.eq_or_lt_of_le wb2 with hEq | hLt
        · exact (hDrained (BitVec.eq_of_toNat_eq hEq.symm)).elim
        · unfold Musl.Stdio.pending; omega
    have hPendLe : Musl.Stdio.pending call.mem stdout ≤ 1024 := by
      rcases stdioC.staticOut.writeBounds with ⟨hb, hp0, _⟩ | ⟨wb1, wb2, wb3, wb4⟩
      · dsimp only at hb hp0; unfold Musl.Stdio.pending; rw [hb, hp0]; simp
      · dsimp only at wb1 wb2 wb3 wb4; unfold Musl.Stdio.pending; have : FileKind.stdout.capacity = 1024 := rfl; omega
    rcases stdioC.staticOut.callbacks.2.2.2 with hFirstCb | hRegCb
    · -- Case 2: First-use `__stdout_write` (`FirstFlush.budget 0 ≤ 132`)
      let ctx : FirstProbe.Context := ⟨call, l, sp, epoch⟩
      refine ⟨FirstFlush.spec, ctx, 0, 132, Nat.le_refl _, Nat.le_refl _, FirstFlush.budget 0,
        ⟨⟨rfl, rfl⟩, ?_⟩, ?_, fun _ _ _ h => h.elim, fun _ _ _ h => h.elim⟩
      · refine {
          entry := hFEntry, ret := args.canReturn, pending := hDrained, read := hConsumed
          target := by rw [hFile]; exact hFirstCb.trans (by decide)
          timers := hTimC
          callback := fun v0 inner r ch => by
            obtain ⟨pIn, stdioIn, _, taskIn, hSpentI, _, hInRsp, hInRet, hSpIn, _, hFrIn, _⟩ :=
              flushPushed_facts_ps pC stdioC inputC taskC hCRsp hFEntry r ch
            have hInFs : word inner.args 53 = 0x418078 := (congrArg Prod.fst (ch.saved.2.2.2.2.2.2.trans r.ctrl)).trans hCFs
            have hInRspNat : inner.rsp.toNat = (mainBase entry + 968).toNat - 3392 := by
              rw [hInRsp]; exact pIn.window.at_ (by decide : 3392 ≤ 32712)
            have hSrcRd : Readable inner.mem (word inner.args 6) (word inner.args 2).toNat := by
              rw [ch.source, ch.count]; exact ⟨by decide, fun _ h => by simp at h⟩
            have hSrcAway : PieceSrcAway entry inner.rsp (word inner.args 6) (word inner.args 2).toNat := by
              rw [ch.source, ch.count]
              exact ⟨by decide, .inl (by have : (0 : BitVec 64).toNat = 0 := rfl; omega),
                .inl (by decide), .inl (by decide), .inl (by decide)⟩
            exact firstProbeRoom_withEpoch_ps
              (pIn.firstProbeRoomAway stdioIn taskIn.current (hSpIn.trans hSpC) (ch.file.trans hFile) hInFs
                (d := 3392) (by decide) (by decide) hInRsp hInRet hSrcRd hSrcAway
                (by rw [ch.count]; decide) (by rw [ch.count, hSpentI]; simpa using hCapC))
              (hTimC.afterWrites hFrIn)
          saved := fun v0 inner r ch probeBefore m0 deep io sub i hi rr hrr => by
            obtain ⟨pIn, stdioIn, _, _, _, _, hInRsp, _, _, _, _⟩ :=
              flushPushed_facts_ps pC stdioC inputC taskC hCRsp hFEntry r ch
            have hInFs : word inner.args 53 = 0x418078 := (congrArg Prod.fst (ch.saved.2.2.2.2.2.2.trans r.ctrl)).trans hCFs
            have hSlotEq : StackWords.slot call i = (mainBase entry + 968) - BitVec.ofNat 64 (3360 + 8 * i.val) := by
              unfold StackWords.slot; rw [hCRsp, bv_sub_sub_ps]
            have hSlotNat : (StackWords.slot call i).toNat = (mainBase entry + 968).toNat - (3360 + 8 * i.val) := by
              rw [hSlotEq]; exact pIn.window.at_ (by omega)
            have hInRspNat : inner.rsp.toNat = (mainBase entry + 968).toNat - 3392 := by
              rw [hInRsp]; exact pIn.window.at_ (by decide : 3392 ≤ 32712)
            rcases List.mem_append.mp hrr with hSw | hDeep
            · have wf := stdoutWrites_facts_pw pIn (ch.file.trans hFile) (d := 3392) (by decide) (by decide) hInRsp rr hSw
              change Apart inner.mem (StackWords.slot call i) 8 rr.1 rr.2
              apply pIn.window.injective.apart (by omega) wf.2.2
              rcases wf.2.1 with ⟨_, hHiR⟩ | hO
              · exact .inr (by dsimp only; omega)
              · have : stdout.toNat + Musl.Stdio.fileBytes ≤ 0x419000 := by decide
                have := hO.2; dsimp only at this; exact .inr (by dsimp only; omega)
            · obtain ⟨pDeep, _, _, _, _, rspDeep, deepFs, _, _, _, _, _, _⟩ :=
                firstProbePrefix_state (a := ctx.atCall inner) pIn stdioIn (ch.file.trans hFile) hInFs
                  (d := 3392) (by decide) (by decide) hInRsp io sub
              have hB := writeRequest_footprint_bound_ps pDeep (by decide : 3392 ≤ 3392 + 32) (by decide)
                rspDeep (sub.file.trans (ch.file.trans hFile)) deepFs rr hDeep
              change Apart inner.mem (StackWords.slot call i) 8 rr.1 rr.2
              exact pIn.window.injective.apart (by omega) (by omega) (.inr (by dsimp only; omega))
          cursors := fun v0 inner r ch probeBefore m0 deep io sub off hoff rr hrr => by
            obtain ⟨pIn, stdioIn, _, _, _, _, hInRsp, _, _, _, _⟩ :=
              flushPushed_facts_ps pC stdioC inputC taskC hCRsp hFEntry r ch
            have hInFs : word inner.args 53 = 0x418078 := (congrArg Prod.fst (ch.saved.2.2.2.2.2.2.trans r.ctrl)).trans hCFs
            rw [hFile]
            rcases List.mem_append.mp hrr with hSw | hDeep
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
              have hCurLo : (stdout + BitVec.ofNat 64 off).toNat + 8 ≤ 0x419000 := by rcases hoff with rfl | rfl <;> decide
              unfold StdoutWrite.writes at hSw; rw [ch.file.trans hFile] at hSw
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hSw
              have hWIn := hInRsp ▸ subWindow_ps pIn.window (k := 3392) (b := 32) (a := 8) (by decide) (by decide)
              have hInRspNat : inner.rsp.toNat = (mainBase entry + 968).toNat - 3392 := by
                rw [hInRsp]; exact pIn.window.at_ (by decide : 3392 ≤ 32712)
              rcases hSw with rfl | rfl | rfl | rfl
              · exact pIn.window.injective.apart (Nat.le_trans hCurLo (by decide)) (by decide) (.inl (by rcases hoff with rfl | rfl <;> decide))
              · have a16 : (inner.rsp - 16).toNat = inner.rsp.toNat - 16 := hWIn.at_ (k := 16) (by decide)
                exact pIn.window.injective.apart (Nat.le_trans hCurLo (by decide)) (by dsimp only; omega) (.inl (by dsimp only; omega))
              · exact pIn.window.injective.apart (Nat.le_trans hCurLo (by decide)) (by decide) (.inl (by rcases hoff with rfl | rfl <;> decide))
              · have a32 : (inner.rsp - 32).toNat = inner.rsp.toNat - 32 := hWIn.at_ (k := 32) (by decide)
                exact pIn.window.injective.apart (Nat.le_trans hCurLo (by decide)) (by dsimp only; omega) (.inl (by dsimp only; omega))
            · obtain ⟨pDeep, _, _, _, hSpDeep, rspDeep, deepFs, _, _, _, _, _, _⟩ :=
                firstProbePrefix_state (a := ctx.atCall inner) pIn stdioIn (ch.file.trans hFile) hInFs
                  (d := 3392) (by decide) (by decide) hInRsp io sub
              have hApt := writeRequest_precise_apart_readCursors_ps pDeep (d0 := 3392 + 32) (by decide)
                rspDeep (sub.file.trans (ch.file.trans hFile)) deepFs hoff rr hDeep
              exact Apart.of_space' (by dsimp only [FirstProbe.Context.atCall, ctx] at hSpDeep; simp [Memory.space, hSpDeep.symm]) hApt
        }
      · intro o rs hPost
        have hHist : Public.history.holds rs := FirstFlush.history hPost
        obtain ⟨hAbi, hDfO, v0, inner, mid, native, _, _, _, kernel, r, ch, hFP, _, _, hRes, _, hEl, hTimO⟩ := hPost
        obtain ⟨pIn, stdioIn, inputIn, taskIn, hSpentI, hSbkIn, hInRsp, _, hSpIn, hFsIn, hFrIn, hProcIn⟩ :=
          flushPushed_facts_ps pC stdioC inputC taskC hCRsp hFEntry r ch
        have hInFs : word inner.args 53 = 0x418078 := (congrArg Prod.fst (ch.saved.2.2.2.2.2.2.trans r.ctrl)).trans hCFs
        have hInRspNat : inner.rsp.toNat = (mainBase entry + 968).toNat - 3392 := by
          rw [hInRsp]; exact pIn.window.at_ (by decide : 3392 ≤ 32712)
        have hSrcAway : PieceSrcAway entry inner.rsp (word inner.args 6) (word inner.args 2).toNat := by
          rw [ch.source, ch.count]
          exact ⟨by decide, .inl (by have : (0 : BitVec 64).toNat = 0 := rfl; omega), .inl (by decide), .inl (by decide), .inl (by decide)⟩
        have hPendIn : Musl.Stdio.pending inner.mem stdout = Musl.Stdio.pending call.mem stdout := by
          have hHigh : ∀ u ∈ StackWords.ranges call (Fflush.spills call) ++ [(Fflush.childSlot call, 8)],
              0x419000 ≤ u.1.toNat ∧ u.1.toNat + u.2 ≤ Memory.userLimit := by
            intro u hu
            rcases List.mem_append.mp hu with hSp | hCh
            · unfold Fflush.spills StackWords.ranges at hSp; simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hSp
              obtain ⟨⟨i, _⟩, hi, rfl⟩ := hSp
              have h1 : i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by rcases hi with h | h | h <;> cases h <;> decide
              exact (pC.belowChatSp_facts (w := (StackWords.slot call i, 8)) (k := 3360 + 8 * i.val) (by omega) (by omega) (by dsimp only; omega)
                (by unfold StackWords.slot; rw [hCRsp]; exact bv_sub_sub_ps _ 3360 (8 * i.val))).2.2.2
            · obtain rfl := List.mem_singleton.mp hCh
              exact (pC.belowChatSp_facts (w := (Fflush.childSlot call, 8)) (k := 3392) (by decide) (by decide) (by dsimp only; decide)
                (by unfold Fflush.childSlot StackWords.slot; rw [hCRsp]; exact bv_sub_sub_ps _ 3360 32)).2.2.2
          have hEqO (off : Nat) (h1 : off = 40 ∨ off = 56) : field inner.mem stdout off 64 = field call.mem stdout off 64 := by
            have hLo : (stdout + BitVec.ofNat 64 off).toNat + 8 ≤ 0x419000 := by rcases h1 with rfl | rfl <;> decide
            exact hFrIn.load (Nat.le_trans hLo (by decide)) fun u hu => pC.apartFromStatic hLo (hHigh u hu)
          unfold Musl.Stdio.pending; rw [hEqO 40 (.inl rfl), hEqO 56 (.inr rfl)]
        have hBufCnt : (WriteRequest.buffered inner).toNat = Musl.Stdio.pending inner.mem stdout := by
          have b := WriteRequest.bufferedCount (c := inner) ((ch.file.trans hFile).symm ▸ stdioIn.staticOut)
          unfold WriteRequest.file at b; rwa [ch.file.trans hFile] at b
        have hByteCnt : WriteRequest.byteCount inner = Musl.Stdio.pending call.mem stdout := by
          unfold WriteRequest.byteCount WriteRequest.count; rw [hBufCnt, hPendIn, ch.count]; simp
        have hInScr : ∀ before0 m0, FirstProbe.Probed (ctx.atCall inner) before0 m0 →
            ∀ deep, StdoutWrite.Child inner LinuxUser.Syscalls.Errno.ENOTTY.result m0 deep → WriteRequest.Scratch deep := by
          intro before0 m0 io deep ch2
          obtain ⟨pD, _, _, _, _, rspD, dFs, _, _, _, _, _, _⟩ :=
            firstProbePrefix_state (a := ctx.atCall inner) pIn stdioIn (ch.file.trans hFile) hInFs
              (d := 3392) (by decide) (by decide) hInRsp io ch2
          exact pD.writerScratch dFs (d := 3392 + 32) (by decide) (by decide) rspD
        obtain ⟨pMid, stdioMid, inputMid, spentMid, _, _, sbkMid⟩ :=
          stdoutFirstProbe_state_away (a := ctx.atCall inner) pIn stdioIn inputIn
            (ch.file.trans hFile) hInFs (d := 3392) (by decide) (by decide) hInRsp hSrcAway
            (by dsimp only [FirstProbe.Context.atCall, ctx]; rw [hByteCnt]; omega)
            (by dsimp only [FirstProbe.Context.atCall, ctx]; rw [hByteCnt]; omega)
            (by dsimp only [FirstProbe.Context.atCall, ctx]; rw [ch.count, hSpentI]; simpa using hCapC) hInScr hFP
        obtain ⟨tMid, spMid, fsMid, procMid⟩ := firstProbe_task_space_fs_ps taskIn hFP
        have hSpentMidLe : Loop.pipeSpent l mid.store ≤ Loop.pipeSpent l call.mem := by
          dsimp only [FirstProbe.Context.atCall, ctx] at spentMid
          rw [ch.count, hSpentI] at spentMid; simpa using spentMid
        have hSbkMidAll : StdoutBytesKept entry (Alloc.sp (chatCaller entry)) call.mem mid.store :=
          hSbkIn.trans (sbkMid.mono (by dsimp only [FirstProbe.Context.atCall, ctx]; omega))
        cases hRes with
        | error _ _ hStoreN =>
          exact mkFlushRet hAbi hDfO hHist
            ((hStoreN.symm ▸ pMid).afterTimers hEl) (Loop.stdioAfterTimers (hStoreN.symm ▸ stdioMid) hEl)
            (Guide.windowAfterTimers hEl (hStoreN.symm ▸ inputMid)) hTimO
            (taskEntry_afterTimers_ps hEl (hStoreN.symm ▸ tMid))
            (hEl.memory.1.trans ((hStoreN.symm ▸ spMid).trans hSpIn))
            ((fs_afterTimers_ps hEl).trans ((hStoreN.symm ▸ fsMid).trans hFsIn))
            ((currentProcess_afterTimers_pw hEl).trans ((hStoreN.symm ▸ procMid).trans hProcIn))
            (by rw [Guide.spentAfterTimers l hEl, hStoreN]; exact Nat.le_trans hSpentMidLe (Nat.le_add_right _ 0))
            ((hStoreN.symm ▸ hSbkMidAll).trans (fun x _ _ _ _ _ => memByte_afterTimers_ps hEl x))
        | success _ _ hStoreN _ =>
          obtain ⟨pClr, stdioClr, inputClr, taskClr, spentClr, sbkClr, spClr, fsClr, procClr⟩ :=
            afterClearedStdout_ps pMid stdioMid inputMid tMid
          have hNatEq : native.store = Fflush.cleared mid.store stdout := by rw [hStoreN, hFile]
          rw [← hNatEq] at pClr stdioClr inputClr taskClr spentClr sbkClr spClr fsClr procClr
          exact mkFlushRet hAbi hDfO hHist
            (pClr.afterTimers hEl) (Loop.stdioAfterTimers stdioClr hEl)
            (Guide.windowAfterTimers hEl inputClr) hTimO (taskEntry_afterTimers_ps hEl taskClr)
            (hEl.memory.1.trans (spClr.trans (spMid.trans hSpIn)))
            ((fs_afterTimers_ps hEl).trans (fsClr.trans (fsMid.trans hFsIn)))
            ((currentProcess_afterTimers_pw hEl).trans (procClr.trans (procMid.trans hProcIn)))
            (by rw [Guide.spentAfterTimers l hEl]; exact Nat.le_trans spentClr (Nat.le_trans hSpentMidLe (Nat.le_add_right _ 0)))
            ((hSbkMidAll.trans sbkClr).trans (fun x _ _ _ _ _ => memByte_afterTimers_ps hEl x))
    · -- Case 3: Regular `__stdio_write` (`RegularFlush.budget 0 ≤ 108 ≤ 132`)
      let fc : FileCall := ⟨⟨call, 1, l.ports.sink, sp, l.tid⟩, epoch⟩
      refine ⟨RegularFlush.spec, fc, 0, 108, Nat.le_refl _, by decide, RegularFlush.budget 0,
        ⟨⟨rfl, rfl⟩, ?_⟩, ?_, fun _ _ _ h => h.elim, fun _ _ _ h => h.elim⟩
      · refine {
          entry := hFEntry, ret := args.canReturn, pending := hDrained, read := hConsumed
          target := by rw [hFile]; exact hRegCb.trans (by decide)
          timers := hTimC
          callback := fun v0 inner r ch => by
            obtain ⟨pIn, stdioIn, _, taskIn, hSpentI, _, hInRsp, hInRet, hSpIn, _, _⟩ :=
              flushPushed_facts_ps pC stdioC inputC taskC hCRsp hFEntry r ch
            have hInFs : word inner.args 53 = 0x418078 := (congrArg Prod.fst (ch.saved.2.2.2.2.2.2.trans r.ctrl)).trans hCFs
            have hInRspNat : inner.rsp.toNat = (mainBase entry + 968).toNat - 3392 := by
              rw [hInRsp]; exact pIn.window.at_ (by decide : 3392 ≤ 32712)
            have hSrcRd : Readable inner.mem (word inner.args 6) (word inner.args 2).toNat := by
              rw [ch.source, ch.count]; exact ⟨by decide, fun _ h => by simp at h⟩
            have hSrcAway : PieceSrcAway entry inner.rsp (word inner.args 6) (word inner.args 2).toNat := by
              rw [ch.source, ch.count]
              exact ⟨by decide, .inl (by have : (0 : BitVec 64).toNat = 0 := rfl; omega),
                .inl (by decide), .inl (by decide), .inl (by decide)⟩
            exact pIn.writerEntryAway stdioIn taskIn.current (hSpIn.trans hSpC) (ch.file.trans hFile) hInFs
              (d := 3392) (by decide) (by decide) hInRsp hInRet.2 hSrcRd hSrcAway
              (by rw [ch.count]; decide) (by rw [ch.count, hSpentI]; simpa using hCapC)
          saved := fun v0 inner r ch i hi rr hrr => by
            obtain ⟨pIn, _, _, _, _, _, hInRsp, _, _, _, _⟩ :=
              flushPushed_facts_ps pC stdioC inputC taskC hCRsp hFEntry r ch
            have hInFs : word inner.args 53 = 0x418078 := (congrArg Prod.fst (ch.saved.2.2.2.2.2.2.trans r.ctrl)).trans hCFs
            have hSlotEq : StackWords.slot call i = (mainBase entry + 968) - BitVec.ofNat 64 (3360 + 8 * i.val) := by
              unfold StackWords.slot; rw [hCRsp, bv_sub_sub_ps]
            have hSlotNat : (StackWords.slot call i).toNat = (mainBase entry + 968).toNat - (3360 + 8 * i.val) := by
              rw [hSlotEq]; exact pIn.window.at_ (by omega)
            have hB := writeRequest_footprint_bound_ps pIn (Nat.le_refl 3392) (by decide)
              hInRsp (ch.file.trans hFile) hInFs rr hrr
            change Apart inner.mem (StackWords.slot call i) 8 rr.1 rr.2
            exact pIn.window.injective.apart (by omega) (by omega) (.inr (by dsimp only; omega))
          cursors := fun v0 inner r ch off hoff rr hrr => by
            obtain ⟨pIn, _, _, _, _, _, hInRsp, _, _, _, _⟩ :=
              flushPushed_facts_ps pC stdioC inputC taskC hCRsp hFEntry r ch
            have hInFs : word inner.args 53 = 0x418078 := (congrArg Prod.fst (ch.saved.2.2.2.2.2.2.trans r.ctrl)).trans hCFs
            rw [hFile]
            exact writeRequest_precise_apart_readCursors_ps pIn (d0 := 3392) (by decide)
              hInRsp (ch.file.trans hFile) hInFs hoff rr hrr
        }
      · intro o rs hPost
        obtain ⟨hAbi, hDfO, v0, inner, mid, native, _, _, _, kernel, r, ch, hPW, _, _, hRes, _, hEl, hTimO⟩ := hPost
        have hPW' : PipeWrite.pipeWriteSpec.post ⟨inner, 1, l.ports.sink, sp, l.tid⟩ mid rs := hPW
        have hHist : Public.history.holds rs := Output.writerHistory hPW'
        obtain ⟨pIn, stdioIn, inputIn, taskIn, hSpentI, hSbkIn, hInRsp, _, hSpIn, hFsIn, hFrIn, hProcIn⟩ :=
          flushPushed_facts_ps pC stdioC inputC taskC hCRsp hFEntry r ch
        have hInFs : word inner.args 53 = 0x418078 := (congrArg Prod.fst (ch.saved.2.2.2.2.2.2.trans r.ctrl)).trans hCFs
        have hInRspNat : inner.rsp.toNat = (mainBase entry + 968).toNat - 3392 := by
          rw [hInRsp]; exact pIn.window.at_ (by decide : 3392 ≤ 32712)
        have hPendIn : Musl.Stdio.pending inner.mem stdout = Musl.Stdio.pending call.mem stdout := by
          have hHigh : ∀ u ∈ StackWords.ranges call (Fflush.spills call) ++ [(Fflush.childSlot call, 8)],
              0x419000 ≤ u.1.toNat ∧ u.1.toNat + u.2 ≤ Memory.userLimit := by
            intro u hu
            rcases List.mem_append.mp hu with hSp | hCh
            · unfold Fflush.spills StackWords.ranges at hSp; simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hSp
              obtain ⟨⟨i, _⟩, hi, rfl⟩ := hSp
              have h1 : i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by rcases hi with h | h | h <;> cases h <;> decide
              exact (pC.belowChatSp_facts (w := (StackWords.slot call i, 8)) (k := 3360 + 8 * i.val) (by omega) (by omega) (by dsimp only; omega)
                (by unfold StackWords.slot; rw [hCRsp]; exact bv_sub_sub_ps _ 3360 (8 * i.val))).2.2.2
            · obtain rfl := List.mem_singleton.mp hCh
              exact (pC.belowChatSp_facts (w := (Fflush.childSlot call, 8)) (k := 3392) (by decide) (by decide) (by dsimp only; decide)
                (by unfold Fflush.childSlot StackWords.slot; rw [hCRsp]; exact bv_sub_sub_ps _ 3360 32)).2.2.2
          have hEqO (off : Nat) (h1 : off = 40 ∨ off = 56) : field inner.mem stdout off 64 = field call.mem stdout off 64 := by
            have hLo : (stdout + BitVec.ofNat 64 off).toNat + 8 ≤ 0x419000 := by rcases h1 with rfl | rfl <;> decide
            exact hFrIn.load (Nat.le_trans hLo (by decide)) fun u hu => pC.apartFromStatic hLo (hHigh u hu)
          unfold Musl.Stdio.pending; rw [hEqO 40 (.inl rfl), hEqO 56 (.inr rfl)]
        have hBufCnt : (WriteRequest.buffered inner).toNat = Musl.Stdio.pending inner.mem stdout := by
          have b := WriteRequest.bufferedCount (c := inner) ((ch.file.trans hFile).symm ▸ stdioIn.staticOut)
          unfold WriteRequest.file at b; rwa [ch.file.trans hFile] at b
        have hByteCnt : WriteRequest.byteCount inner = Musl.Stdio.pending call.mem stdout := by
          unfold WriteRequest.byteCount WriteRequest.count; rw [hBufCnt, hPendIn, ch.count]; simp
        have hScr := pIn.writerScratch hInFs (d := 3392) (by decide) (by decide) hInRsp
        obtain ⟨pMid, stdioMid, inputMid, spentMid, _, _, sbkMid⟩ :=
          stdoutPipeWrite_state pIn stdioIn inputIn (ch.file.trans hFile) hInFs
            (d := 3392) (by decide) (by decide) hInRsp
            (by rw [hByteCnt]; omega) (by rw [hByteCnt]; omega)
            (by unfold WriteRequest.count; rw [ch.count, hSpentI]; simpa using hCapC) hScr hPW'
        obtain ⟨tMid, spMid, fsMid, procMid⟩ := pipeWrite_task_space_fs_ps taskIn hPW'
        have hSpentMidLe : Loop.pipeSpent l mid.store ≤ Loop.pipeSpent l call.mem := by
          unfold WriteRequest.count at spentMid; rw [ch.count, hSpentI] at spentMid; simpa using spentMid
        have hSbkMidAll : StdoutBytesKept entry (Alloc.sp (chatCaller entry)) call.mem mid.store :=
          hSbkIn.trans (sbkMid.mono (by omega))
        cases hRes with
        | error _ _ hStoreN =>
          exact mkFlushRet hAbi hDfO hHist
            ((hStoreN.symm ▸ pMid).afterTimers hEl) (Loop.stdioAfterTimers (hStoreN.symm ▸ stdioMid) hEl)
            (Guide.windowAfterTimers hEl (hStoreN.symm ▸ inputMid)) hTimO
            (taskEntry_afterTimers_ps hEl (hStoreN.symm ▸ tMid))
            (hEl.memory.1.trans ((hStoreN.symm ▸ spMid).trans hSpIn))
            ((fs_afterTimers_ps hEl).trans ((hStoreN.symm ▸ fsMid).trans hFsIn))
            ((currentProcess_afterTimers_pw hEl).trans ((hStoreN.symm ▸ procMid).trans hProcIn))
            (by rw [Guide.spentAfterTimers l hEl, hStoreN]; exact Nat.le_trans hSpentMidLe (Nat.le_add_right _ 0))
            ((hStoreN.symm ▸ hSbkMidAll).trans (fun x _ _ _ _ _ => memByte_afterTimers_ps hEl x))
        | success _ _ hStoreN _ =>
          obtain ⟨pClr, stdioClr, inputClr, taskClr, spentClr, sbkClr, spClr, fsClr, procClr⟩ :=
            afterClearedStdout_ps pMid stdioMid inputMid tMid
          have hNatEq : native.store = Fflush.cleared mid.store stdout := by rw [hStoreN, hFile]
          rw [← hNatEq] at pClr stdioClr inputClr taskClr spentClr sbkClr spClr fsClr procClr
          exact mkFlushRet hAbi hDfO hHist
            (pClr.afterTimers hEl) (Loop.stdioAfterTimers stdioClr hEl)
            (Guide.windowAfterTimers hEl inputClr) hTimO (taskEntry_afterTimers_ps hEl taskClr)
            (hEl.memory.1.trans (spClr.trans (spMid.trans hSpIn)))
            ((fs_afterTimers_ps hEl).trans (fsClr.trans (fsMid.trans hFsIn)))
            ((currentProcess_afterTimers_pw hEl).trans (procClr.trans (procMid.trans hProcIn)))
            (by rw [Guide.spentAfterTimers l hEl]; exact Nat.le_trans spentClr (Nat.le_trans hSpentMidLe (Nat.le_add_right _ 0)))
            ((hSbkMidAll.trans sbkClr).trans (fun x _ _ _ _ _ => memByte_afterTimers_ps hEl x))

/-! ### Section 4: `printf("%s", piece)` (`pipePrintReady`) -/

set_option maxHeartbeats 800000 in
/-- Discharge `Loop.PipeFileReady ... .print` (`≤ positionPrintBudget`) for any
    decoded piece pointer (vocab heap string or inline `Tokenizer.byte_pieces` pair). -/
theorem pipePrintReady {K : Knows} {α : Type}
    {obs : KernelState → Decision → List α} {Q : List α → Thread KernelData → Prop} {acc : List α}
    {l entry} {lc : Loop.Context} {s : Compute.Greedy.Site} {out w : Regs}
    {store0 store : KernelData} {H : HeapState} {phase : ChatInputPhase} {epoch : KernelData}
    {user : List UInt8} {sc : Musl.Fmt.ScanCall} {countVal : BitVec 32} {rpos : Nat}
    (hCal : lc.caller = chatCaller entry) (hFiles : lc.files = [])
    (hTid : lc.tid = l.tid) (hEnv : lc.env = heapEnv l)
    (hTokObj : word (chatCaller entry).args 6 = mainBase entry + 368)
    (hSid : (s.index out).toNat < 32000)
    (p0 : ChatPersistent l entry store0)
    (pS : ChatPersistent l entry store)
    (mem : Loop.PipeMemoryAt l lc store H phase epoch user)
    (hVisit : ChatVisitHeap l entry store H)
    (hRes : encodeReserve entry rpos store H)
    (hCountS : memLoad store (Alloc.sp lc.caller + 92) 32 = countVal)
    (hW4 : word w 4 = Alloc.sp (chatCaller entry))
    (hWFs : word w 53 = 0x418078)
    (hWDf : (w[22]'(by decide)).get 1 = 0)
    (hPieceEq : sc.piece.bytes = Output.selectedBytes s out)
    (hPtrEq : Decode.Filter.pointer s w = Decode.Scan.outputPtr sc.piece (word (chatCaller entry).args 6)
      (if (Decode.Lookup.previous s out == 1) && ((Tokenizer.piece (s.index out).toNat).headD 0).toBitVec == 32
       then Decode.source s out store0 (memLoad store0 (word (chatCaller entry).args 6) 64) + 1
       else Decode.source s out store0 (memLoad store0 (word (chatCaller entry).args 6) 64)))
    (hScanFr : KeptBytes store0 store
      (Decode.lookupWrites s (Decode.Lookup.previous s out == 1) out ++
        Decode.Scan.writes s (Decode.Lookup.previous s out == 1) out))
    (hText : CString store (Decode.Filter.pointer s w) (Decode.Scan.outputBytes sc.piece))
    (hBudget : Loop.pipeSpent l store + (Decode.Scan.outputBytes sc.piece).length ≤ Spec.Llama2c.outMax) :
    Loop.PipeFileReady (K := K) obs Q acc l lc s .print w store H
      (Decode.Scan.outputBytes sc.piece).length positionPrintBudget
      (fun k => memLoad k (Alloc.sp lc.caller + 92) 32 = countVal ∧
        ChatPersistent l entry k ∧ ChatVisitHeap l entry k H ∧ encodeReserve entry rpos k H)
      Public.history := by
  intro call args
  have hLow := pS.window.low; have hHi := pS.window.high; have hSb := pS.layout.stackBase
  have hSpEq : Alloc.sp (chatCaller entry) = (mainBase entry + 968) - BitVec.ofNat 64 3352 := chatCaller_sp_eq entry
  have hSpNat : (Alloc.sp (chatCaller entry)).toNat = (mainBase entry + 968).toNat - 3352 := by
    rw [hSpEq]; exact pS.window.at_ (by decide : 3352 ≤ 32712)
  have hSp8Eq : Alloc.sp (chatCaller entry) - 8 = (mainBase entry + 968) - BitVec.ofNat 64 3360 := by
    rw [hSpEq]; exact bv_sub_sub_ps _ 3352 8
  have hSp8Nat : (Alloc.sp (chatCaller entry) - 8).toNat = (mainBase entry + 968).toNat - 3360 := by
    rw [hSp8Eq]; exact pS.window.at_ (by decide : 3360 ≤ 32712)
  have hCRsp : call.rsp = (mainBase entry + 968) - BitVec.ofNat 64 3360 := by
    rw [args.rsp, hW4, hSpEq]; exact bv_sub_sub_ps _ 3352 8
  obtain ⟨hFmtArg, hPieceArg, hAl0⟩ := args.format rfl
  have hCFs : word call.args 53 = 0x418078 := (congrArg Prod.fst args.saved.2.2.2.2.2.2).trans hWFs
  have hCDf : (call.args[22]'(by decide)).get 1 = 0 := by rw [args.df]; exact hWDf
  -- Transport `pS`, `stdio`, `input`, `mem`, `spent`, `count` across `callWrites s (word w 4)`
  have hCallFr : KeptBytes store call.mem (Output.callWrites s (word w 4)) := args.frame
  have hCW : ∀ r ∈ Output.callWrites s (word w 4),
      ChatLocalWrite entry r ∧ NumDisjoint (stdin, Musl.Stdio.fileBytes) r ∧
      NumDisjoint (Alloc.sp (chatCaller entry) + 1167, 1) r ∧
      0x419000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ Memory.userLimit ∧
      (mainBase entry + 968).toNat - 3360 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ (mainBase entry + 968).toNat - 3284 ∧
      (r.1.toNat + r.2 ≤ (Alloc.sp (chatCaller entry)).toNat ∨
        ((Alloc.sp (chatCaller entry)).toNat + 64 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ (Alloc.sp (chatCaller entry)).toNat + 68)) := by
    have h64Eq : word w 4 + 64 = (mainBase entry + 968) - BitVec.ofNat 64 3288 := by
      rw [hW4, hSpEq]; exact bv_sub_add_ps _ 3352 64 (by decide)
    have hSub8Eq : word w 4 - 8 = (mainBase entry + 968) - BitVec.ofNat 64 3360 := by
      rw [hW4, hSpEq]; exact bv_sub_sub_ps _ 3352 8
    have h64Nat : (word w 4 + 64).toNat = (mainBase entry + 968).toNat - 3288 := by
      rw [h64Eq]; exact pS.window.at_ (by decide : 3288 ≤ 32712)
    have hSub8Nat : (word w 4 - 8).toNat = (mainBase entry + 968).toNat - 3360 := by
      rw [hSub8Eq]; exact pS.window.at_ (by decide : 3360 ≤ 32712)
    have h8Nat : (Alloc.sp (chatCaller entry) + 8).toNat = (mainBase entry + 968).toNat - 3344 :=
      sp_add_toNat_ps pS 8 (by decide)
    have hSentNat : (Alloc.sp (chatCaller entry) + 1167).toNat = (mainBase entry + 968).toNat - 2185 :=
      sp_add_toNat_ps pS 1167 (by decide)
    have hInEnd : stdin.toNat + Musl.Stdio.fileBytes ≤ 0x419000 := by decide
    intro r hr; unfold Output.callWrites Output.spillWrites at hr
    cases s with
    | initial =>
      simp only [List.nil_append, List.mem_singleton] at hr; subst hr
      have bf := pS.belowChatSp_facts (w := (word w 4 - 8, 8)) (k := 3360) (by decide) (by decide) (by dsimp only; decide) hSub8Eq
      exact ⟨bf.1, bf.2.1, bf.2.2.1, bf.2.2.2.1, bf.2.2.2.2, by dsimp only; omega, by dsimp only; omega, .inl (by dsimp only; omega)⟩
    | subsequent =>
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨ChatLocalWrite.inStack pS.window (k := 3288) (by decide) (by dsimp only; decide) h64Eq (.inr (by dsimp only; omega)),
          .inl (by dsimp only; omega), .inr (by dsimp only; omega), by dsimp only; omega, by dsimp only; omega,
          by dsimp only; omega, by dsimp only; omega, .inr ⟨by dsimp only; omega, by dsimp only; omega⟩⟩
      · have bf := pS.belowChatSp_facts (w := (word w 4 - 8, 8)) (k := 3360) (by decide) (by decide) (by dsimp only; decide) hSub8Eq
        exact ⟨bf.1, bf.2.1, bf.2.2.1, bf.2.2.2.1, bf.2.2.2.2, by dsimp only; omega, by dsimp only; omega, .inl (by dsimp only; omega)⟩
  have hCallHigh : ∀ r ∈ Output.callWrites s (word w 4), 0x419000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ Memory.userLimit :=
    fun r hr => ⟨(hCW r hr).2.2.2.1, (hCW r hr).2.2.2.2.1⟩
  have pC := pS.afterLocalWrites hCallFr (fun r hr => (hCW r hr).1) (fun r hr => (hCW r hr).2.1) (fun r hr => (hCW r hr).2.2.1)
  have hKsC : { ({ l.initial with external := store }) with external := call.mem } = { l.initial with external := call.mem } := rfl
  have stdioC : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := call.mem } :=
    hKsC ▸ Prompt.stackWindow (s := { l.initial with external := store }) (hFiles ▸ mem.stdio) hCallFr
      (pS.stackApart hCallHigh)
      (fun i hi r hr => pS.apartFromStatic (ChatPersistent.stdinLiveByteBound (hFiles ▸ mem.stdio).staticIn hi) (hCallHigh r hr))
  have inputC : ChatInputAt l { l.initial with external := call.mem } phase :=
    hKsC ▸ Prompt.inputAfterStack (s := { l.initial with external := store }) mem.input (hFiles ▸ mem.stdio).staticIn hCallFr
      (pS.stackApart hCallHigh)
      (fun i hi r hr => pS.apartFromStatic (ChatPersistent.stdinLiveByteBound (hFiles ▸ mem.stdio).staticIn hi) (hCallHigh r hr))
  have taskC : CallsTaskEntry call.mem l.tid := taskEntry_of_kept_ps hCallFr (hTid ▸ mem.task)
  have hSpentC : Loop.pipeSpent l call.mem = Loop.pipeSpent l store := pipeSpent_eq_of_highWrites_ps pS.window.injective hCallFr hCallHigh
  have hCountC : memLoad call.mem (Alloc.sp lc.caller + 92) 32 = countVal := by
    rw [hCal] at hCountS ⊢
    have h92Nat : (Alloc.sp (chatCaller entry) + 92).toNat = (mainBase entry + 968).toNat - 3260 :=
      sp_add_toNat_ps pS 92 (by decide)
    refine (hCallFr.load (by change (Alloc.sp (chatCaller entry) + 92).toNat + 4 ≤ Memory.userLimit; omega) ?_).trans hCountS
    intro r hr
    apply pS.window.injective.apart (by change (Alloc.sp (chatCaller entry) + 92).toNat + 4 ≤ Memory.userLimit; omega) (hCallHigh r hr).2
    rcases (hCW r hr).2.2.2.2.2.2.2 with h1 | ⟨_, h2⟩ <;> exact .inr (by dsimp only; omega)
  have hMemC : Loop.PipeMemoryAt l lc call.mem H phase epoch user := by
    have hHeapW : ∀ r ∈ Output.callWrites s (word w 4),
        r.1.toNat + r.2 ≤ Memory.userLimit ∧
        ((0x419000 ≤ r.1.toNat ∧ ∀ reg ∈ H.regions, NumDisjoint reg.range r) ∨ ∃ a ∈ H.allocs, Within r a) := by
      intro r hr; refine ⟨(hCallHigh r hr).2, .inl ⟨(hCallHigh r hr).1, fun reg hreg => ?_⟩⟩
      obtain ⟨fx, hfx, fxLo, fxHi⟩ := pS.layout.stackForeign
      rw [pS.window.base] at fxLo fxHi
      have b1 := (hCW r hr).2.2.2.2.2.1; have b2 := (hCW r hr).2.2.2.2.2.2.1
      exact NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ ⟨by omega, by omega⟩
        ((hEnv ▸ mem.heap).1.regionsForeign reg hreg fx hfx)
    have hDisjOff {off n : Nat} (hFit : off + n ≤ 2384) (hOut : off + n ≤ 64 ∨ 68 ≤ off) :
        ∀ r ∈ Output.callWrites s (word w 4), NumDisjoint (Alloc.sp (chatCaller entry) + BitVec.ofNat 64 off, n) r := by
      have hA : (Alloc.sp (chatCaller entry) + BitVec.ofNat 64 off).toNat = (mainBase entry + 968).toNat - (3352 - off) := by
        rw [hSpEq, bv_sub_add_ps _ 3352 off (by omega)]; exact pS.window.at_ (by omega)
      intro r hr
      rcases (hCW r hr).2.2.2.2.2.2.2 with h1 | ⟨h64, h68⟩
      · exact .inr (by dsimp only; omega)
      · rcases hOut with hLo | hHiO
        · exact .inl (by dsimp only; omega)
        · exact .inr (by dsimp only; omega)
    have hSlots : ∀ off bits, Loop.liveSlot off bits →
        ∀ r ∈ Output.callWrites s (word w 4), NumDisjoint (Alloc.sp lc.caller + BitVec.ofNat 64 off, bits / 8) r := by
      intro off bits hLive r hr; rw [hCal]
      rcases hLive with hMem | ⟨rfl, hWat⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hMem
        rcases hMem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hDisjOff (off := 16) (n := 8) (by decide) (.inl (by decide)) r hr
        · exact hDisjOff (off := 24) (n := 8) (by decide) (.inl (by decide)) r hr
        · exact hDisjOff (off := 32) (n := 8) (by decide) (.inl (by decide)) r hr
        · exact hDisjOff (off := 44) (n := 4) (by decide) (.inl (by decide)) r hr
        · exact hDisjOff (off := 48) (n := 8) (by decide) (.inl (by decide)) r hr
        · exact hDisjOff (off := 56) (n := 8) (by decide) (.inl (by decide)) r hr
        · exact hDisjOff (off := 92) (n := 4) (by decide) (.inr (by decide)) r hr
      · rcases hWat with rfl | rfl | ⟨i, rfl⟩
        · exact hDisjOff (off := 8) (n := 8) (by decide) (.inl (by decide)) r hr
        · exact hDisjOff (off := 2376) (n := 8) (by decide) (.inr (by decide)) r hr
        · exact hDisjOff (off := 2328 + 8 * i.val) (n := 8) (by have := i.isLt; omega) (.inr (by omega)) r hr
    have hText : ∀ r ∈ Output.callWrites s (word w 4), NumDisjoint (Alloc.sp lc.caller + 656, user.length + 1) r := by
      rw [hCal]; exact hDisjOff (off := 656) (n := user.length + 1) (by have := mem.userFit; omega) (.inr (by decide))
    have hTokens : ∀ r ∈ Output.callWrites s (word w 4), NumDisjoint (lc.tokens, 4608) r := by
      intro r hr
      obtain ⟨reg, hreg, _, hLoR, hHiR⟩ := (hEnv ▸ mem.heap).1.allocsGroup _ mem.allocated
      obtain ⟨_, hReg⟩ := (hHeapW r hr).2.resolve_right (by
        rintro ⟨a, ha, hWa⟩
        obtain ⟨r', hr', _, hLoR', hHiR'⟩ := (hEnv ▸ mem.heap).1.allocsGroup a ha
        obtain ⟨fx, hfx, fxLo, fxHi⟩ := pS.layout.stackForeign
        rw [pS.window.base] at fxLo fxHi
        have hDisjFx := (hEnv ▸ mem.heap).1.regionsForeign r' hr' fx hfx
        have b1 := (hCW r hr).2.2.2.2.2.1; have b2 := (hCW r hr).2.2.2.2.2.2.1
        have hW1 := hWa.1; have hW2 := hWa.2
        rcases hDisjFx with h1 | h2
        · change r'.base.toNat + r'.len ≤ fx.1.toNat at h1; omega
        · change fx.1.toNat + fx.2 ≤ r'.base.toNat at h2; omega)
      exact NumDisjoint.within ⟨hLoR, hHiR⟩ ⟨Nat.le_refl _, Nat.le_refl _⟩ (hReg reg hreg)
    exact ⟨(mem.toStorage.afterWritesAt hCallFr hHeapW hSlots hText hTokens (mem.quiet.afterWrites hCallFr)).1,
      hFiles.symm ▸ stdioC, inputC, mem.userFit, hTid.symm ▸ taskC⟩
  obtain ⟨hVisitC, hResC⟩ := chatVisitHeap_reserve_of_stackWrites_ps pS hVisit hRes (hEnv ▸ hMemC.heap) hCallFr
    (fun r hr => ⟨Nat.le_trans (Nat.sub_le_sub_left (by omega : 3360 ≤ 32712) _) (hCW r hr).2.2.2.2.2.1,
      Nat.le_trans (hCW r hr).2.2.2.2.2.2.1 (Nat.sub_le_sub_left (by omega : 3255 ≤ 3284) _)⟩)
    (fun r hr => by
      have h8Nat : (Alloc.sp (chatCaller entry) + 8).toNat = (mainBase entry + 968).toNat - 3344 :=
        sp_add_toNat_ps pS 8 (by decide)
      rcases (hCW r hr).2.2.2.2.2.2.2 with h1 | ⟨h64, _⟩
      · exact .inr (by dsimp only; omega)
      · exact .inl (by dsimp only; omega))
  -- Prove `ptr ≠ 0`, `bs.length ≤ 32`, `PieceSrcAway`, and `CString call.mem ptr bs`
  let ptr := Decode.Filter.pointer s w
  let bs := Decode.Scan.outputBytes sc.piece
  have hPieceFacts : ptr ≠ 0 ∧ bs.length ≤ 32 ∧
      PieceSrcAway entry (Alloc.sp (chatCaller entry) - 8) ptr (bs.length + 1) ∧
      (∀ r ∈ Output.callWrites s (word w 4), Apart store ptr (bs.length + 1) r.1 r.2) := by
    have hTokEq : word (chatCaller entry).args 6 = (mainBase entry + 968) - BitVec.ofNat 64 600 := by
      rw [hTokObj]; generalize mainBase entry = mb; bv_omega
    have hTokNat : (word (chatCaller entry).args 6).toNat = (mainBase entry + 968).toNat - 600 := by
      rw [hTokEq]; exact pS.window.at_ (by decide : 600 ≤ 32712)
    have hTokRd544 : Readable store (word (chatCaller entry).args 6) 544 := by
      rw [hTokEq]; exact pS.window.readAt (k := 600) (n := 544) (by decide) (by decide)
    cases hRes : sc.piece.result.2 with
    | some x =>
      have hPtrX : ptr = Decode.byteAddress (word (chatCaller entry).args 6) x := by
        dsimp only [ptr]; rw [hPtrEq]; simp [Decode.Scan.outputPtr, hRes]
      have hBsX : bs = Decode.single x := by dsimp only [bs]; simp [Decode.Scan.outputBytes, hRes]
      have hx := x.toNat_lt
      have hBOff : Decode.byteAddress (word (chatCaller entry).args 6) x =
          word (chatCaller entry).args 6 + BitVec.ofNat 64 (2 * x.toNat + 32) := by
        unfold Decode.byteAddress; rw [BitVec.ofNat_add]; exact BitVec.add_assoc ..
      have hBAddr : ptr.toNat = (word (chatCaller entry).args 6).toNat + (2 * x.toNat + 32) := by
        rw [hPtrX, hBOff]; exact toNat_add_ofNat hTokRd544.1 (by omega)
      have hSz : bs.length ≤ 1 := by rw [hBsX]; unfold Decode.single; split <;> simp
      have hTop := pS.top
      refine ⟨fun hZ => by rw [hZ] at hBAddr; simp at hBAddr, by omega,
        PieceSrcAway.of_above pS (by omega) (by omega) (by omega), fun r hr => ?_⟩
      have b2 := (hCW r hr).2.2.2.2.2.2.1
      exact pS.window.injective.apart hText.2.1.1 (hCallHigh r hr).2 (.inr (by dsimp only; omega))
    | none =>
      have hBsLen : bs.length ≤ 32 := by
        have h1 : bs.length ≤ sc.piece.bytes.length := Decode.Scan.outputLength sc.piece
        have hTrim : ∀ xs : List UInt8, (Decode.strip xs).length ≤ xs.length := by
          intro xs; cases xs with | nil => decide | cons b tl => by_cases h : b = 32 <;> simp [Decode.strip, h]
        have h2 : (Tokenizer.piece (s.index out).toNat).length ≤ 32 :=
          Nat.le_trans (Tokenizer.pieceSize (s.index out).toNat hSid).2.1 (by decide : Spec.Llama2c.maxPiece ≤ 32)
        rw [hPieceEq] at h1
        unfold Output.selectedBytes at h1
        dsimp only at h1
        split at h1
        · exact Nat.le_trans h1 (Nat.le_trans (hTrim _) h2)
        · exact Nat.le_trans h1 h2
      obtain ⟨H0', hs0'⟩ := p0.heapState
      obtain ⟨t, sorted, hVoc0, _, _, _, hRec0, _, _, _⟩ := hs0'.tokenizer
      have hBase0 : memLoad store0 (word (chatCaller entry).args 6) 64 = t.vocab := by rw [hTokObj]; exact hVoc0
      have hEntry0 := hRec0.entries (s.index out).toNat hSid
      have hOwn0 : (t.ptr store0 (s.index out).toNat, (Tokenizer.piece (s.index out).toNat).length + 1) ∈ H0'.allocs := hEntry0.owned
      have hSrc0Eq : Decode.source s out store0 (memLoad store0 (word (chatCaller entry).args 6) 64) =
          t.ptr store0 (s.index out).toNat := by rw [hBase0]; rfl
      have hPtr0 : ptr =
          (if (Decode.Lookup.previous s out == 1) && ((Tokenizer.piece (s.index out).toNat).headD 0).toBitVec == 32
           then t.ptr store0 (s.index out).toNat + 1
           else t.ptr store0 (s.index out).toNat) := by
        dsimp only [ptr]; rw [hPtrEq, hSrc0Eq]; simp [Decode.Scan.outputPtr, hRes]
      have hInAlloc : Within (ptr, bs.length + 1) (t.ptr store0 (s.index out).toNat, (Tokenizer.piece (s.index out).toNat).length + 1) := by
        have hBsEq0 : bs = Output.selectedBytes s out := by dsimp only [bs]; simp [Decode.Scan.outputBytes, hRes, hPieceEq]
        rw [hPtr0, hBsEq0]
        unfold Output.selectedBytes
        cases hBos : (Decode.Lookup.previous s out == 1) with
        | false =>
          simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          exact ⟨Nat.le_refl _, Nat.le_refl _⟩
        | true =>
          cases hPc : Tokenizer.piece (s.index out).toNat with
          | nil =>
            simp only [Bool.true_and, List.headD_nil, Decode.strip]
            have : ((0 : UInt8).toBitVec == (32 : BitVec 8)) = false := by decide
            rw [this]; simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
          | cons hd tl =>
            by_cases h32 : hd = 32
            · subst h32
              have hEq32 : ((32 : UInt8).toBitVec == (32 : BitVec 8)) = true := by decide
              simp only [Bool.true_and, List.headD_cons, hEq32, ↓reduceIte, Decode.strip]
              have hStr0 := hEntry0.string; rw [hPc] at hStr0
              have hP1 : (t.ptr store0 (s.index out).toNat + 1).toNat = (t.ptr store0 (s.index out).toNat).toNat + 1 :=
                toNat_add_ofNat hStr0.2.1.1 (by simp : 1 < (32 :: tl).length + 1)
              unfold Within; dsimp only; rw [hP1]; simp; omega
            · have hNe32 : (hd.toBitVec == (32 : BitVec 8)) = false :=
                beq_eq_false_iff_ne.mpr (fun h => h32 (UInt8.toBitVec_inj.mp h))
              have hStrip : Decode.strip (hd :: tl) = hd :: tl := by
                unfold Decode.strip; split
                · rename_i xs hEq; cases hEq; exact (h32 rfl).elim
                · rfl
              simp only [Bool.true_and, List.headD_cons, hNe32, Bool.false_eq_true, ↓reduceIte, hStrip]
              exact ⟨Nat.le_refl _, Nat.le_refl _⟩
      obtain ⟨reg, hreg, _, hLoR, hHiR⟩ := hs0'.inv.1.allocsGroup _ hOwn0
      have hAbove0 := hs0'.inv.1.regionsAboveZero reg hreg
      have hSubReg : Within (ptr, bs.length + 1) reg.range := ⟨Nat.le_trans hLoR hInAlloc.1, Nat.le_trans hInAlloc.2 hHiR⟩
      have hPtrNe0 : ptr ≠ 0 := by
        intro hZ
        have h1 : reg.base.toNat ≤ ptr.toNat := hSubReg.1
        rw [hZ] at h1
        have : BackingStore.pageSize = 4096 := rfl
        have : (0 : BitVec 64).toNat = 0 := rfl
        omega
      have hAway : PieceSrcAway entry (Alloc.sp (chatCaller entry) - 8) ptr (bs.length + 1) :=
        PieceSrcAway.of_alloc p0 hs0'.inv hOwn0 hInAlloc (by rw [hSp8Nat]; omega)
      refine ⟨hPtrNe0, hBsLen, hAway, fun r hr => ?_⟩
      obtain ⟨fx, hfx, fxLo, fxHi⟩ := p0.layout.stackForeign
      rw [p0.window.base] at fxLo fxHi
      have b1 := (hCW r hr).2.2.2.2.2.1; have b2 := (hCW r hr).2.2.2.2.2.2.1
      have hInFx : Within r fx := ⟨by omega, by omega⟩
      have hDisj := NumDisjoint.within hSubReg hInFx (hs0'.inv.1.regionsForeign reg hreg fx hfx)
      exact pS.window.injective.apart hText.2.1.1 (hCallHigh r hr).2 hDisj
  obtain ⟨hPtrNe0, hBsLe32, hPtrAway, hPtrApart⟩ := hPieceFacts
  have hTextCall : CString call.mem ptr bs := Trinkle.unchangedString hText hCallFr hPtrApart
  have hPrintEntry : Print.Entry call := by
    have hReg : Musl.Fmt.Region call.mem (Alloc.sp (chatCaller entry) - 232) 232 := by
      have hEq : Alloc.sp (chatCaller entry) - 232 = (mainBase entry + 968) - BitVec.ofNat 64 3584 := by
        rw [hSpEq]; change _ - BitVec.ofNat 64 232 = _; exact bv_sub_sub_ps _ 3352 232
      rw [hEq]; exact ⟨pC.window.readAt (k := 3584) (n := 232) (by decide) (by decide),
        pC.window.writeAt (k := 3584) (n := 232) (by decide) (by decide),
        fun x y _ _ => pC.window.injective x y trivial trivial⟩
    exact Guide.printFrame hReg (args.rsp.trans (by rw [hW4])) hAl0 args.canReturn
  let first := decide (field call.mem stdout 32 64 = 0)
  obtain ⟨pKey, hPSize, hPPre, hPPost⟩ := piecePrintfReady (H := H) (remaining := phase.remaining l)
    hPrintEntry hFmtArg hPieceArg hCFs hCDf hCRsp pC stdioC inputC taskC.current taskC.alone
    hPtrNe0 hTextCall hPtrAway hBsLe32 (by rw [hSpentC]; exact hBudget)
  have hSlot72 : call.rsp + 72 = Alloc.sp lc.caller + 64 := by rw [args.rsp, hW4, hCal]; bv_omega
  refine ⟨piecePrintfSpec l first, pKey, 3100, positionPrintBudget, hPSize, Nat.le_refl _,
    piecePrintfBudget l first, hPPre, ?_,
    fun _ _ _ hEx => (piecePrintfSpec_exit_false hEx).elim,
    fun _ _ _ hFl => (piecePrintfSpec_fault_false hFl).elim⟩
  intro o rs hPost
  obtain ⟨hAbi, hDfO, hHist, pO, stdioO, inputO, spentO, sbkO, spO, fsO, curO, aloneO, procO⟩ := hPPost o rs hPost
  obtain ⟨epO, hTimO⟩ := pO.timers
  have hTaskO : CallsTaskEntry o.store l.tid := ⟨curO, aloneO⟩
  have hSbkSp : StdoutBytesKept entry (Alloc.sp (chatCaller entry)) call.mem o.store :=
    sbkO.mono (by rw [hSp8Nat, hSpNat]; omega)
  obtain ⟨pmO, hCntO, hRd64, hEq64, hVisitO, hResO⟩ := afterStdoutStep_pipeMemory_ps hCal hFiles hTid hEnv pC pO hMemC
    hVisitC hResC stdioO inputO hTimO hTaskO spO fsO procO hSbkSp
  exact ⟨⟨hAbi, by simp [Memory.space, spO], hDfO, ⟨phase, epO, user, pmO⟩, spentO,
    ⟨hCntO.trans hCountC, pO, hVisitO, hResO⟩, fun _ => by rw [hSlot72]; exact ⟨hRd64, hEq64⟩⟩, hHist⟩

/-! ### Section 5: Per-position assembly (`positionStep`, `chatPositionLayouts`) -/

private theorem pipeSpent_eos_cap_ps {pos : Nat} {fresh : Bool} {spent : Nat}
    (hPos : pos < 512) (hSpent : spent ≤ prefixLimit pos + guideBytes pos fresh) :
    spent + 1 ≤ Spec.Llama2c.outMax := by
  have hSz : systemGuide.length = 32 ∧ userGuide.length = 6 ∧ assistantGuide.length = 11 := by
    decide +kernel
  cases pos with
  | zero =>
    cases fresh <;>
      simp only [prefixLimit, guideBytes, Spec.Llama2c.outMax, Spec.Llama2c.maxPiece, Spec.Llama2c.nSteps,
        hSz.1, hSz.2.1, hSz.2.2, ↓reduceIte, Bool.false_eq_true] at hSpent ⊢ <;> omega
  | succ p =>
    cases fresh <;>
      simp only [prefixLimit, guideBytes, Spec.Llama2c.outMax, Spec.Llama2c.maxPiece, Spec.Llama2c.nSteps,
        hSz.2.1, hSz.2.2, Nat.succ_ne_zero, ↓reduceIte, Bool.false_eq_true] at hSpent ⊢ <;> omega

private theorem pipeSpent_piece_cap_ps {pos piece spent : Nat}
    (hPos : pos < 512) (hSpent : spent ≤ prefixLimit pos) (hPiece : piece ≤ Spec.Llama2c.maxPiece) :
    spent + piece ≤ Spec.Llama2c.outMax := by
  cases pos with
  | zero =>
    simp only [prefixLimit, Spec.Llama2c.outMax, Spec.Llama2c.maxPiece, Spec.Llama2c.nSteps] at hSpent hPiece ⊢
    omega
  | succ p =>
    simp only [prefixLimit, Spec.Llama2c.outMax, Spec.Llama2c.maxPiece, Spec.Llama2c.nSteps] at hSpent hPiece ⊢
    omega

/-- Recover `word (chatCaller (atPrefix l ds)).args 7 = mainBase (atPrefix l ds) + 80`
    (the `Transformer*` argument) from any reached `.chat` cut. -/
theorem chatTrObj_of_cut {l ds H} (cut : CutState l .chat ds H) :
    word (chatCaller (atPrefix l ds)).args 7 = mainBase (atPrefix l ds) + 80 := by
  have h7 : word (chatCaller (atPrefix l ds)).args 7 = reg (atPrefix l ds) .rdi := by
    simp only [chatCaller, word, argsOf_get]; rfl
  exact h7.trans (chatEntryRegs cut).1

/-- Recover `word (chatCaller (atPrefix l ds)).args 6 = mainBase (atPrefix l ds) + 368`
    from any reached `.chat` cut. -/
theorem chatTokObj_of_cut {l ds H} (cut : CutState l .chat ds H) :
    word (chatCaller (atPrefix l ds)).args 6 = mainBase (atPrefix l ds) + 368 := by
  have h6 : word (chatCaller (atPrefix l ds)).args 6 = reg (atPrefix l ds) .rsi := by
    simp only [chatCaller, word, argsOf_get]; rfl
  exact h6.trans (chatEntryRegs cut).2.1

/-- Recover `word (chatCaller (atPrefix l ds)).args 53 = 0x418078` from any reached `.chat` cut. -/
theorem chatFsBase_of_cut {l ds H} (cut : CutState l .chat ds H) :
    word (chatCaller (atPrefix l ds)).args 53 = 0x418078 :=
  cut.extra.locals.fs

/-- Non-null condition on the four unchecked `RunState` quantization buffers
    (`s->xq.q`, `s->xq.s`, `s->hq.q`, `s->hq.s`), stored at offsets `176, 184,
    192, 200` inside `Transformer` (`mainBase entry + 80`), matching
    `Main.Cleanup.transformerField k tr {15, 16, 17, 18}`. -/
def QuantBuffersNonNull (k : KernelData) (tr : BitVec 64) : Prop :=
  memLoad k (tr + 176) 64 ≠ 0 ∧
  memLoad k (tr + 184) 64 ≠ 0 ∧
  memLoad k (tr + 192) 64 ≠ 0 ∧
  memLoad k (tr + 200) 64 ≠ 0

theorem quantBuffersNonNull_iff_transformerFields (k : KernelData) (tr : BitVec 64) :
    QuantBuffersNonNull k tr ↔
      Main.Cleanup.transformerField k tr 15 ≠ 0 ∧
      Main.Cleanup.transformerField k tr 16 ≠ 0 ∧
      Main.Cleanup.transformerField k tr 17 ≠ 0 ∧
      Main.Cleanup.transformerField k tr 18 ≠ 0 := by
  rfl

/-- Per-token loop position step bundle for any `Public.Activation` and
    print/flush budgets; definitionally identical to
    `ChatField.ChatPositionLayouts` once instantiated with `chatCosts`. -/
def ChatPositionLayoutsAt (printBudget flushBudget laterPrompt finish : Nat)
    (a : Public.Activation) : Prop :=
  ∀ {K : Knows} (L : Lifting Img.image K) (st : Public.Frames)
    {α : Type} (obs : KernelState → Decision → List α) (base : List α)
    (tokens : BitVec 64),
    LoopPositionStep (K := K) (L := L) (obs := obs)
      (CallsEnd Img.image Public.outcomes a st a.tid obs base · · K)
      a.launch (a.loop tokens) st a.persistent (Public.Logged obs base)
      (Loop.modelBudget + max 167 (14200 + printBudget + flushBudget + 67))
      laterPrompt finish

/-- Remaining per-position forward/greedy model-site admission input required on
    the non-null quantization-buffer branch (`QuantBuffersNonNull k (mainBase entry + 80)`).
    All post-forward output paths (EOS `putchar`, suppressed prompt skip,
    `sscanf` decode, `printf("%s", piece)`, and `fflush(stdout)`) and
    `encodeReserve` transport across the model + output step are discharged
    below by `positionStep`. -/
structure ChatPositionModelInput (l : Launch) (entry : KernelState) : Prop where
  tokObj : word (chatCaller entry).args 6 = mainBase entry + 368
  fsBase : word (chatCaller entry).args 53 = 0x418078
  atPos : ∀ {tokens : BitVec 64} {s : Compute.Greedy.Site} {pos : Nat} {fresh : Bool}
      {regs : Regs} {k : KernelData} {H : HeapState} {phase : ChatInputPhase}
      {epoch : KernelData} {user : List UInt8},
      let c : Loop.Context := ⟨chatCaller entry, tokens, heapEnv l, chatSession l, [], l.tid, ChatVisitHeap l entry⟩
      Loop.Selected c s pos fresh regs k →
      Loop.ReservedPipeMemoryAt l c k H phase epoch user (pos + 1) →
      ChatPersistent l entry k → pos < 512 →
      QuantBuffersNonNull k (mainBase entry + 80) →
      ∃ (arrays : Compute.Forward.Run.Arrays) (writes : List Range),
        ForwardSite.Input s regs k arrays writes ∧
        Loop.WriteLayout c H ([(word regs 4 - 8, 8)] ++ writes) ∧
        (∀ w ∈ [(word regs 4 - 8, 8)] ++ writes,
          NumDisjoint (Alloc.sp (chatCaller entry) + 656, user.length + 1) w) ∧
        Musl.Stdio.StackApart k [] ([(word regs 4 - 8, 8)] ++ writes) ∧
        (∀ i, (field k stdin 8 64).toNat + i < (field k stdin 16 64).toNat →
          ∀ w ∈ [(word regs 4 - 8, 8)] ++ writes,
            Apart k (field k stdin 8 64 + BitVec.ofNat 64 i) 1 w.1 w.2) ∧
        (∀ store, KeptBytes k store ([(word regs 4 - 8, 8)] ++ writes) →
          ChatPersistent l entry store ∧
          BytePiecesOk store (word (chatCaller entry).args 6) ∧
          ChatVisitHeap l entry store H ∧
          memLoad store (mainBase entry + 384) 64 = memLoad k (mainBase entry + 384) 64)

/-- Fault-closure hook for the branch where at least one of the four unchecked
    `RunState` quantization buffers (`s->xq.q`, `s->xq.s`, `s->hq.q`, `s->hq.s`)
    is NULL (`¬ QuantBuffersNonNull k (mainBase entry + 80)`). It is discharged
    via the quantize NULL-store SIGSEGV fault certificate and matching
    `ChatFault` disjuncts within `Loop.modelBudget`. -/
def ChatPositionQuantNullFault (l : Launch) (entry : KernelState) (H0 : HeapState)
    (exit : Tid → Thread KernelData → Public.Replies → Prop)
    (fault : Knows → Tid → Thread KernelData → Public.Replies → Prop) : Prop :=
  let a := chatHeapActivation l entry H0 (ChatPersistent l entry) exit fault
  ∀ {K : Knows} (L : Lifting Img.image K) (st : Public.Frames)
    {α : Type} (obs : KernelState → Decision → List α) (base : List α)
    {tokens : BitVec 64} {s : Compute.Greedy.Site} {pos : Nat} {fresh : Bool}
    {acc : List α} {regs : Regs} {k : KernelData} {H : HeapState}
    {phase : ChatInputPhase} {epoch : KernelData} {user : List UInt8},
    let c : Loop.Context := ⟨chatCaller entry, tokens, heapEnv l, chatSession l, [], l.tid, ChatVisitHeap l entry⟩
    Loop.Selected c s pos fresh regs k →
    Loop.ReservedPipeMemoryAt l c k H phase epoch user (pos + 1) →
    ChatPersistent l entry k →
    Public.Logged obs base acc →
    pos < 512 →
    Loop.pipeSpent l k ≤ prefixLimit pos + guideBytes pos fresh →
    ¬ QuantBuffersNonNull k (mainBase entry + 80) →
    CallsSegment L l.tid obs
      (CallsEnd Img.image Public.outcomes a st l.tid obs base · · K)
      Loop.modelBudget acc ((ForwardSite.block s regs k).withStack st)

private theorem positionStepNonNullV5 {l entry} {printBudget flushBudget : Nat}
    (hPrint : positionPrintBudget ≤ printBudget)
    (hFlush : positionFlushBudget ≤ flushBudget)
    (hTokObj : word (chatCaller entry).args 6 = mainBase entry + 368)
    (hFsBase : word (chatCaller entry).args 53 = 0x418078)
    {K : Knows} {L : Lifting Img.image K} {st : Public.Frames}
    {α : Type} {obs : KernelState → Decision → List α} {base : List α}
    {Q : List α → Thread KernelData → Prop}
    {lc : Loop.Context}
    (hCal : lc.caller = chatCaller entry) (hFiles : lc.files = [])
    (hTid : lc.tid = l.tid) (hEnv : lc.env = heapEnv l)
    (hFacts : lc.heapFacts = ChatVisitHeap l entry)
    {s : Compute.Greedy.Site} {pos : Nat} {fresh : Bool} {acc : List α}
    {regs : Regs} {k : KernelData} {H : HeapState} {phase : ChatInputPhase}
    {epoch : KernelData} {user : List UInt8} {b : Nat}
    (selected : Loop.Selected lc s pos fresh regs k)
    (mem : Loop.ReservedPipeMemoryAt l lc k H phase epoch user (pos + 1))
    (hLog : Public.Logged obs base acc)
    (hPos : pos < 512)
    (hSpent : Loop.pipeSpent l k ≤ prefixLimit pos + guideBytes pos fresh)
    {arrays : Compute.Forward.Run.Arrays} {writes : List Range}
    (hAdmit : ForwardSite.Input s regs k arrays writes)
    (hWritesSafe : Loop.WriteLayout lc H ([(word regs 4 - 8, 8)] ++ writes))
    (hText : ∀ w ∈ [(word regs 4 - 8, 8)] ++ writes,
      NumDisjoint (Alloc.sp (chatCaller entry) + 656, user.length + 1) w)
    (hApart : Musl.Stdio.StackApart k [] ([(word regs 4 - 8, 8)] ++ writes))
    (hBuf : ∀ i, (field k stdin 8 64).toNat + i < (field k stdin 16 64).toNat →
      ∀ w ∈ [(word regs 4 - 8, 8)] ++ writes,
        Apart k (field k stdin 8 64 + BitVec.ofNat 64 i) 1 w.1 w.2)
    (hRetain : ∀ store, KeptBytes k store ([(word regs 4 - 8, 8)] ++ writes) →
      ChatPersistent l entry store ∧
      BytePiecesOk store (word (chatCaller entry).args 6) ∧
      ChatVisitHeap l entry store H ∧
      memLoad store (mainBase entry + 384) 64 = memLoad k (mainBase entry + 384) 64)
    (next : ∀ out w store rs,
      ForwardSite.Sampled s regs out k → Loop.AtLimit s out w →
      Loop.ReservedPipeState l lc (pos + 1) w store →
      (ChatPersistent l entry store ∧ Public.Logged obs base (acc ++ callsObserved obs rs)) →
      CallsSegment L lc.tid obs Q b (acc ++ callsObserved obs rs)
        (Output.atAction s Output.Action.next w store st)) :
    CallsSegment L lc.tid obs Q
      (Loop.modelBudget + max 167 (14200 + printBudget + flushBudget + 67) + b)
      acc ((ForwardSite.block s regs k).withStack st) := by
  have hSortedSlot : lc.sortedSlot = mainBase entry + 384 := by
    unfold Loop.Context.sortedSlot; rw [hCal, chatCaller_rsp]; rfl
  apply (Loop.pipeModelToLimitReserved (arrays := arrays) (writes := writes) st selected mem hFiles
    hAdmit hWritesSafe (hCal.symm ▸ hText) (hFiles.symm ▸ hApart) hBuf hSpent
    (ChatPersistent l entry)
    (fun store fr => by
      obtain ⟨pS, _, hVisitS, hSortedEq⟩ := hRetain store fr
      have hResK : encodeReserve entry (pos + 1) k H := by
        unfold encodeReserve; rw [← hSortedSlot]; exact mem.reserve
      have hResS : encodeReserve entry (pos + 1) store H :=
        encodeReserve.transport hResK (currentProcess_of_kept_pw fr) hSortedEq
      exact ⟨pS, hFacts.symm ▸ hVisitS, by rw [hSortedSlot]; exact hResS⟩)
    Public.history Activation.scannerRuns 14200 positionPrintBudget positionFlushBudget b ?_ ?_).mono (by omega)
  · intro out store sample fr resMemS countEq spentEq
    let memS := resMemS.toPipeMemoryAt
    have hVisitS : ChatVisitHeap l entry store H := hFacts ▸ resMemS.facts
    have hResS : encodeReserve entry (pos + 1) store H := by
      unfold encodeReserve; rw [← hSortedSlot]; exact resMemS.reserve
    have hKeepEq :
        (fun k => memLoad k (Alloc.sp lc.caller + 92) 32 = Assistant.length regs ∧
          ChatPersistent l entry k ∧ lc.heapFacts k H ∧ encodeReserveAt lc.sortedSlot (pos + 1) k H) =
        (fun k => memLoad k (Alloc.sp lc.caller + 92) 32 = Assistant.length regs ∧
          ChatPersistent l entry k ∧ ChatVisitHeap l entry k H ∧ encodeReserve entry (pos + 1) k H) := by
      rw [hFacts, hSortedSlot]
    rw [hKeepEq]
    obtain ⟨pS, hByteS, _, _⟩ := hRetain store fr
    have hOut4 : word out 4 = Alloc.sp (chatCaller entry) :=
      sample.stack.trans (selected.stack.trans (congrArg Alloc.sp hCal))
    have hOutFs : word out 53 = 0x418078 :=
      (fs_eq_of_savedControls (sample.controls.trans (selected.controls.trans (by rw [hCal])))).trans hFsBase
    have hOutDf : (out[22]'(by decide)).get 1 = 0 := by rw [sample.df]; exact selected.df
    have hCountS : memLoad store (Alloc.sp lc.caller + 92) 32 = Assistant.length regs :=
      countEq.trans selected.count.symm
    refine ⟨fun hEos hPend => ?_, fun hEos => ?_⟩
    · have hFreshFalse : fresh = false := by
        cases hFr : fresh with
        | false => rfl
        | true =>
          have hLt := selected.forced hFr
          have hIx : Assistant.index out = Assistant.index regs := congrArg (BitVec.setWidth 32) sample.rbx
          have hLen : Assistant.length out = Assistant.length regs := congrArg (BitVec.setWidth 32) sample.r12
          have hPTrue : Output.pending out = true := decide_eq_true (by rw [hIx, hLen]; exact hLt)
          rw [hPend] at hPTrue; cases hPTrue
      have hSpentPre : Loop.pipeSpent l store ≤ prefixLimit pos := by
        rw [spentEq]; simpa [hFreshFalse, guideBytes] using hSpent
      have hAway : Musl.Stdio.StackApart store [] (Output.callWrites s (word out 4)) := by
        apply pS.stackApart
        have hLow := pS.window.low; have hHi := pS.window.high; have hSb := pS.layout.stackBase
        have h64Nat : (word out 4 + 64).toNat = (mainBase entry + 968).toNat - 3288 := by
          rw [hOut4]; exact sp_add_toNat_ps pS 64 (by decide)
        have hSub8Nat : (word out 4 - 8).toNat = (mainBase entry + 968).toNat - 3360 := by
          rw [hOut4]; exact sp_sub_toNat_ps pS 8 (by decide)
        intro r hr; unfold Output.callWrites Output.spillWrites at hr
        cases s with
        | initial =>
          simp only [List.nil_append, List.mem_singleton] at hr; subst hr
          exact ⟨by dsimp only; omega, by dsimp only; omega⟩
        | subsequent =>
          simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl <;> exact ⟨by dsimp only; omega, by dsimp only; omega⟩
      refine {
        input := hCal.symm ▸ scannerInputPipe hCal pS memS hTokObj hOut4 hOutDf sample.token hByteS
        away := hAway
        afterScan := fun k1 fr1 => by
          obtain ⟨⟨hCnt1, p1, hV1, hR1⟩, mem1, spent1, _⟩ :=
            afterScanPipeV5 hCal hFiles hTid hEnv pS memS hVisitS hResS hTokObj hOut4 hByteS fr1
          exact ⟨⟨hCnt1.trans hCountS, p1, hV1, hR1⟩, mem1, spent1⟩
        price := fun _ _ _ => Nat.le_refl 14200
        print := fun sc w1 store1 _ _ hPieceEq hBef hPtrEq hScanFr hText _ => by
          obtain ⟨⟨hCnt1, p1, hV1, hR1⟩, ⟨ph1, ep1, u1, mem1⟩, hSpent1, _⟩ :=
            afterScanPipeV5 hCal hFiles hTid hEnv pS memS hVisitS hResS hTokObj hOut4 hByteS hScanFr
          have hW14 : word w1 4 = Alloc.sp (chatCaller entry) := hBef.stack.trans hOut4
          have hW1Fs : word w1 53 = 0x418078 := (fs_eq_of_savedControls hBef.bank.2.2.2.2.2.2).trans hOutFs
          have hW1Df : (w1[22]'(by decide)).get 1 = 0 := by rw [hBef.df]; exact hOutDf
          have hPieceLe : (Decode.Scan.outputBytes sc.piece).length ≤ Spec.Llama2c.maxPiece := by
            have h1 := Decode.Scan.outputLength sc.piece
            have h2 := (Tokenizer.pieceSize (s.index out).toNat sample.token).2.1
            have hTrim : ∀ xs : List UInt8, (Decode.strip xs).length ≤ xs.length := by
              intro xs; cases xs with | nil => decide | cons b tl => by_cases h : b = 32 <;> simp [Decode.strip, h]
            rw [hPieceEq] at h1; unfold Output.selectedBytes at h1; dsimp only at h1
            split at h1
            · exact Nat.le_trans h1 (Nat.le_trans (hTrim _) h2)
            · exact Nat.le_trans h1 h2
          exact pipePrintReady hCal hFiles hTid hEnv hTokObj sample.token pS p1 mem1 hV1 hR1
            (hCnt1.trans hCountS) hW14 hW1Fs hW1Df hPieceEq (hCal ▸ hPtrEq) hScanFr hText
            (pipeSpent_piece_cap_ps hPos (hSpent1.symm ▸ hSpentPre) hPieceLe)
        flush := fun sc w1 store1 rs _ _ _ ⟨hCnt1, p1, hV1, hR1⟩ hBef _ ⟨ph1, ep1, u1, mem1⟩ _ => by
          have hW14 : word w1 4 = Alloc.sp (chatCaller entry) := hBef.stack.trans hOut4
          have hW1Fs : word w1 53 = 0x418078 := (fs_eq_of_savedControls hBef.bank.2.2.2.2.2.2).trans hOutFs
          exact pipeFlushReady hCal hFiles hTid hEnv p1 mem1 hV1 hR1 hCnt1 hW14 hW1Fs mem1.stdio.budget
      }
    · have hSub8 : word out 4 - 8 = (mainBase entry + 968) - BitVec.ofNat 64 3360 := by
        rw [hOut4, chatCaller_sp_eq]; change _ - BitVec.ofNat 64 8 = _; exact bv_sub_sub_ps _ 3352 8
      refine ⟨by rw [hSub8]; exact ⟨pS.window.readAt (k := 3360) (n := 8) (by decide) (by decide),
        pS.window.writeAt (k := 3360) (n := 8) (by decide) (by decide),
        fun x y _ _ => pS.window.injective x y trivial trivial⟩, ?_⟩
      intro w1 passed
      have hW14 : word w1 4 = Alloc.sp (chatCaller entry) := (congrArg (Value.get 64) passed.kept.stack).trans hOut4
      have hW1Fs : word w1 53 = 0x418078 := (fs_eq_of_savedControls passed.kept.controls).trans hOutFs
      exact pipeNewlineReady hCal hFiles hTid hEnv pS memS hVisitS hResS hCountS hW14 hW1Fs
        (pipeSpent_eos_cap_ps hPos (spentEq ▸ hSpent))
  · intro out w1 store1 rs sample lim state p1 hHist
    exact next out w1 store1 rs sample lim state ⟨p1, hLog.append hHist⟩

/-- Complete pipe-native `LoopPositionStep` for `chatHeapActivation` under
    any print/flush budgets dominating `positionPrintBudget` and
    `positionFlushBudget`, case-splitting on
    `QuantBuffersNonNull k (mainBase entry + 80)`. -/
theorem positionStep {l entry H0}
    {exit : Tid → Thread KernelData → Public.Replies → Prop}
    {fault : Knows → Tid → Thread KernelData → Public.Replies → Prop}
    {printBudget flushBudget laterPrompt finish : Nat}
    (hPrint : positionPrintBudget ≤ printBudget)
    (hFlush : positionFlushBudget ≤ flushBudget)
    (model : ChatPositionModelInput l entry)
    (quantNull : ChatPositionQuantNullFault l entry H0 exit fault)
    {K : Knows} (L : Lifting Img.image K) (st : Public.Frames)
    {α : Type} (obs : KernelState → Decision → List α) (base : List α)
    (tokens : BitVec 64) :
    let a := chatHeapActivation l entry H0 (ChatPersistent l entry) exit fault
    LoopPositionStep (K := K) (L := L) (obs := obs)
      (CallsEnd Img.image Public.outcomes a st a.tid obs base · · K)
      a.launch (a.loop tokens) st a.persistent (Public.Logged obs base)
      (Loop.modelBudget + max 167 (14200 + printBudget + flushBudget + 67))
      laterPrompt finish := by
  intro a s pos fresh acc regs k H phase epoch user b selected mem pK hLog hPos hSpent next
  let c : Loop.Context := ⟨chatCaller entry, tokens, heapEnv l, chatSession l, [], l.tid, ChatVisitHeap l entry⟩
  have hLoop : a.loop tokens = c := rfl
  have hLaunch : a.launch = l := rfl
  have hPers : a.persistent = ChatPersistent l entry := rfl
  rw [hLoop] at selected mem next ⊢
  rw [hLaunch] at mem hSpent next
  rw [hPers] at pK next
  by_cases hQuant : QuantBuffersNonNull k (mainBase entry + 80)
  · obtain ⟨arrays, writes, hAdmit, hWritesSafe, hText, hApart, hBuf, hRetain⟩ :=
      model.atPos selected mem pK hPos hQuant
    exact positionStepNonNullV5 hPrint hFlush model.tokObj model.fsBase
      (Q := fun x1 x2 => CallsEnd Img.image Public.outcomes a st a.tid obs base x1 x2 K)
      (lc := c) rfl rfl rfl rfl rfl selected mem hLog hPos hSpent
      hAdmit hWritesSafe hText hApart hBuf hRetain next
  · exact (quantNull L st obs base selected mem pK hLog hPos hSpent hQuant).mono (by omega)

/-- Direct instantiation of `ChatPositionLayoutsAt` for `chatHeapActivation`
    from `ChatPositionModelInput`, `ChatPositionQuantNullFault`, and concrete
    print/flush lower bounds. -/
theorem chatPositionLayouts {l entry H0}
    {exit : Tid → Thread KernelData → Public.Replies → Prop}
    {fault : Knows → Tid → Thread KernelData → Public.Replies → Prop}
    {printBudget flushBudget laterPrompt finish : Nat}
    (hPrint : positionPrintBudget ≤ printBudget)
    (hFlush : positionFlushBudget ≤ flushBudget)
    (model : ChatPositionModelInput l entry)
    (quantNull : ChatPositionQuantNullFault l entry H0 exit fault) :
    ChatPositionLayoutsAt printBudget flushBudget laterPrompt finish
      (chatHeapActivation l entry H0 (ChatPersistent l entry) exit fault) :=
  fun {_} L st {_} obs base tokens =>
    positionStep (laterPrompt := laterPrompt) (finish := finish) hPrint hFlush model quantNull L st obs base tokens

/-- Per-position forward/greedy model-site admission callback at any `.chat` cut
    on the non-null quantization-buffer branch (`QuantBuffersNonNull k (mainBase entry + 80)`);
    `tokObj` and `fsBase` are discharged automatically from `CutState l .chat ds H0`. -/
def ChatPositionModelAtPos (l : Launch) (entry : KernelState) : Prop :=
  ∀ {tokens : BitVec 64} {s : Compute.Greedy.Site} {pos : Nat} {fresh : Bool}
    {regs : Regs} {k : KernelData} {H : HeapState} {phase : ChatInputPhase}
    {epoch : KernelData} {user : List UInt8},
    let c : Loop.Context := ⟨chatCaller entry, tokens, heapEnv l, chatSession l, [], l.tid, ChatVisitHeap l entry⟩
    Loop.Selected c s pos fresh regs k →
    Loop.ReservedPipeMemoryAt l c k H phase epoch user (pos + 1) →
    ChatPersistent l entry k → pos < 512 →
    QuantBuffersNonNull k (mainBase entry + 80) →
    ∃ (arrays : Compute.Forward.Run.Arrays) (writes : List Range),
      ForwardSite.Input s regs k arrays writes ∧
      Loop.WriteLayout c H ([(word regs 4 - 8, 8)] ++ writes) ∧
      (∀ w ∈ [(word regs 4 - 8, 8)] ++ writes,
        NumDisjoint (Alloc.sp (chatCaller entry) + 656, user.length + 1) w) ∧
      Musl.Stdio.StackApart k [] ([(word regs 4 - 8, 8)] ++ writes) ∧
      (∀ i, (field k stdin 8 64).toNat + i < (field k stdin 16 64).toNat →
        ∀ w ∈ [(word regs 4 - 8, 8)] ++ writes,
          Apart k (field k stdin 8 64 + BitVec.ofNat 64 i) 1 w.1 w.2) ∧
      (∀ store, KeptBytes k store ([(word regs 4 - 8, 8)] ++ writes) →
        ChatPersistent l entry store ∧
        BytePiecesOk store (word (chatCaller entry).args 6) ∧
        ChatVisitHeap l entry store H ∧
        memLoad store (mainBase entry + 384) 64 = memLoad k (mainBase entry + 384) 64)

/-- Concrete `ChatPositionLayoutsAt positionPrintBudget positionFlushBudget`
    for `chatHeapActivation` at any `.chat` cut (definitionally matching
    `ChatField.ChatPositionLayouts`), splitting on `QuantBuffersNonNull`
    between `ChatPositionModelAtPos` and `ChatPositionQuantNullFault`. -/
theorem chatPositionLayoutsAtCut {l ds H0}
    {exit : Tid → Thread KernelData → Public.Replies → Prop}
    {fault : Knows → Tid → Thread KernelData → Public.Replies → Prop}
    {laterPrompt finish : Nat}
    (cut : CutState l .chat ds H0)
    (atPos : ChatPositionModelAtPos l (atPrefix l ds))
    (quantNull : ChatPositionQuantNullFault l (atPrefix l ds) H0 exit fault) :
    ChatPositionLayoutsAt positionPrintBudget positionFlushBudget laterPrompt finish
      (chatHeapActivation l (atPrefix l ds) H0 (ChatPersistent l (atPrefix l ds)) exit fault) :=
  chatPositionLayouts (laterPrompt := laterPrompt) (finish := finish) (Nat.le_refl _) (Nat.le_refl _)
    ⟨chatTokObj_of_cut cut, chatFsBase_of_cut cut, atPos⟩ quantNull

end ProvableZdr.Llama2c.ChatLoop
