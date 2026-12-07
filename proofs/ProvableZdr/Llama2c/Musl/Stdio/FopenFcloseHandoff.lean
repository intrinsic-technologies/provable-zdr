import ProvableZdr.Llama2c.Certificates.FileReader.Registered
import ProvableZdr.Llama2c.Musl.Stdio.FopenTimerPublic
import ProvableZdr.Llama2c.Musl.Stdio.FcloseTimer
import ProvableZdr.Llama2c.Calls.OpenReply
import ProvableZdr.Mallocng.Free.Public
import ProvableZdr.Mallocng.Public.Contract
import ProvableZdr.Linux.Decode
import ProvableZdr.Llama2c.CallLegs.AnnotatedSites
import ProvableZdr.Llama2c.CallLegs.RowFrame
import ProvableZdr.Llama2c.Game.Carry

/-! Scoped interior handoffs (`ScopedFileCallHandoff`, `ScopedStdioInterior`,
`scopedFileCallHandoff_of_walk`, `scopedFileCallToCut`) and unconditional
generic closure walks (`fopenWalked`, `fcloseWalked`) for `fopen` and `fclose`
on top of the registered 52-function file-reader union closure
(`ProvableZdr.Llama2c.Certificates.FileReader.Registered.fileClosure`) and the generic closure walk
framework (`ProvableZdr.Llama2c.Musl.Stdio.Interior`).

This module:
1. Constructs the 52-function `ClosureCertificate` (`fileCertificate`) and
   packages `ProvableZdr.Llama2c.Certificates.FileReader.Registered.fileClosure` into
   `fileInteriorClosure : Interior.Closure`.
2. Supplies the linked timer-aware public contracts `fopenTimerContract` and
   `fcloseTimerContract`.
3. Discharges `Walked fileInteriorClosure` unconditionally for `fopen`
   (`fopenWalked`) and `fclose` (`fcloseWalked`) via the proved
   `stdio_admitted_walk_of_trace` / `stdio_admitted_walk_mayFault`, together with
   their `GenericRankedReturn` witnesses (`fopenRankedReturn`,
   `fcloseRankedReturn`).
4. Instantiates `Interior.ScopedFileCallHandoff`,
   `Interior.ScopedStdioInterior`, `scopedFileCallHandoff_of_walk`, and
   `scopedFileCallToCut` / `scopedToCutAndSites` for:
   - Row-polymorphic callers (`fopenScopedHandoff_of_obligations`,
     `fcloseScopedHandoff_of_obligations`, `fopenScopedHandoffOf`,
     `fcloseScopedHandoffOf`);
   - The checkpoint reader (`dest := .weights`,
     `stop := Here Concrete.carry l .weights`, `readCase := False`);
   - The tokenizer builder (`dest := .tokenizerBack`,
     `stop := RowStop l .tokenizer (atPrefix l entry)`, `readCase := False`).
-/

namespace ProvableZdr.Llama2c.Musl.Stdio.FopenFcloseHandoff

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUser.Syscalls.Memory
open LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Spec ProvableZdr.Spec.Llama2c ProvableZdr.Llama2c.Composition ProvableZdr.Llama2c.Composition.Concrete ProvableZdr.Llama2c.Composition.CallLegs
open ProvableZdr.Llama2c.Img
open ProvableZdr.Mallocng
open ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Musl.Stdio.Interior
open ProvableZdr.Llama2c.Certificates.FileReader.Closure
open ProvableZdr.Llama2c.Certificates.FileReader.Registered

set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

/-! ## 1. 52-function `ClosureCertificate` and `Interior.Closure` -/

/-- Every instruction PC inside the 52-function file-reader union closure avoids
    `calloc` (`0x406040`), `exit` (`0x401040`), the `.weights` and
    `.tokenizerBack` cut entries, and only enters `malloc` (`0x40639d`) /
    `free` (`0x406127`) inside those two wrapper functions themselves. -/
def fileUserPC (f : Sym) (pc : BitVec 64) : Prop :=
  pc ≠ 0x406040 ∧ pc ≠ 0x401040 ∧ pc ≠ Cut.weights.pc ∧ pc ≠ Cut.tokenizerBack.pc ∧
    (f ≠ "malloc" → pc ≠ 0x40639d) ∧ (f ≠ "free" → pc ≠ 0x406127)

private def filePcOK (f : Sym) (pc : BitVec 64) : Bool :=
  pc != 0x406040 && pc != 0x401040 && pc != Cut.weights.pc && pc != Cut.tokenizerBack.pc &&
    (f == "malloc" || pc != 0x40639d) && (f == "free" || pc != 0x406127)

private theorem fileUserPC_of_ok {f : Sym} {pc : BitVec 64} (h : filePcOK f pc = true) :
    fileUserPC f pc := by
  simp only [filePcOK, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  refine ⟨h1, h2, h3, h4, ?_, ?_⟩
  · intro hne
    rcases h5 with rfl | hne'
    · exact (hne rfl).elim
    · exact hne'
  · intro hne
    rcases h6 with rfl | hne'
    · exact (hne rfl).elim
    · exact hne'

private def fileOffsetsOK (e : Entry KernelData) : Bool :=
  (0 :: Linux.Decode.tableVals e.fn.code.offsets).all
    (fun k => filePcOK e.fn.name (e.place.base + BitVec.ofNat 64 k))

private theorem fileOffsetsChecked :
    entries.all (fun e => fileCount e.fn.name == 0 || fileOffsetsOK e) = true := by
  decide +kernel

theorem fileCount_pos_iff (f : Sym) : 0 < fileCount f ↔ fileMember f := by
  unfold fileCount
  split <;> simp_all [fileMember, fileClosureNames]

private theorem blocksOfChecked {f : Sym} {e₀ : Entry KernelData}
    (lookup : image.entry f = some e₀)
    (past : ∀ b, fileCount f ≤ b → e₀.func.blocks b = none)
    (checked : ∀ i : Fin (fileCount f),
      (e₀.func.blocks i.val).any (ClosureCertificate.targets fileCount f) = true) :
    ∀ {e}, image.entry f = some e →
      ∀ b body, e.func.blocks b = some body → ClosureCertificate.targets fileCount f body = true := by
  intro e found b body hb
  cases Option.some.inj (found.symm.trans lookup)
  have hlt : b < fileCount f := by
    apply Nat.lt_of_not_ge
    intro hge
    rw [past b hge] at hb
    contradiction
  simpa only [hb, Option.any_some] using checked ⟨b, hlt⟩

local macro "check_file_sym" sym:str fn:ident place:ident past:ident : tactic => `(tactic|
  exact blocksOfChecked
    (e₀ := ⟨$fn, $place⟩)
    (Image.ofList_entry (code := code) namesNodup (e := ⟨$fn, $place⟩)
      (i := entries.findIdx (fun (e : Entry KernelData) => e.fn.name == $sym)) rfl)
    ($past $place)
    (by decide +kernel))

private theorem fileBlocks_closed :
    ∀ {f e}, 0 < fileCount f → image.entry f = some e →
      ∀ b body, e.func.blocks b = some body → ClosureCertificate.targets fileCount f body = true := by
  intro f e hpos
  have hmem : f ∈ fileClosureNames := (fileCount_pos_iff f).mp hpos
  simp only [fileClosureNames, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl
  · check_file_sym "__aio_close" Fn.__aio_close.fn place___aio_close Fn.__aio_close.blocks_past
  · check_file_sym "__errno_location" Fn.__errno_location.fn place___errno_location Fn.__errno_location.blocks_past
  · check_file_sym "__fdopen" Fn.__fdopen.fn place___fdopen Fn.__fdopen.blocks_past
  · check_file_sym "__fmodeflags" Fn.__fmodeflags.fn place___fmodeflags Fn.__fmodeflags.blocks_past
  · check_file_sym "__fseeko_unlocked" Fn.__fseeko_unlocked.fn place___fseeko_unlocked Fn.__fseeko_unlocked.blocks_past
  · check_file_sym "__ftello_unlocked" Fn.__ftello_unlocked.fn place___ftello_unlocked Fn.__ftello_unlocked.blocks_past
  · check_file_sym "__libc_free" Fn.__libc_free.fn place___libc_free Fn.__libc_free.blocks_past
  · check_file_sym "__libc_malloc_impl" Fn.__libc_malloc_impl.fn place___libc_malloc_impl Fn.__libc_malloc_impl.blocks_past
  · check_file_sym "__lock" Fn.__lock.fn place___lock Fn.__lock.blocks_past
  · check_file_sym "__lockfile" Fn.__lockfile.fn place___lockfile Fn.__lockfile.blocks_past
  · check_file_sym "__lseek" Fn.__lseek.fn place___lseek Fn.__lseek.blocks_past
  · check_file_sym "__malloc_alloc_meta" Fn.__malloc_alloc_meta.fn place___malloc_alloc_meta Fn.__malloc_alloc_meta.blocks_past
  · check_file_sym "__mmap" Fn.__mmap.fn place___mmap Fn.__mmap.blocks_past
  · check_file_sym "__mprotect" Fn.__mprotect.fn place___mprotect Fn.__mprotect.blocks_past
  · check_file_sym "__munmap" Fn.__munmap.fn place___munmap Fn.__munmap.blocks_past
  · check_file_sym "__ofl_add" Fn.__ofl_add.fn place___ofl_add Fn.__ofl_add.blocks_past
  · check_file_sym "__ofl_lock" Fn.__ofl_lock.fn place___ofl_lock Fn.__ofl_lock.blocks_past
  · check_file_sym "__ofl_unlock" Fn.__ofl_unlock.fn place___ofl_unlock Fn.__ofl_unlock.blocks_past
  · check_file_sym "__stdio_close" Fn.__stdio_close.fn place___stdio_close Fn.__stdio_close.blocks_past
  · check_file_sym "__stdio_read" Fn.__stdio_read.fn place___stdio_read Fn.__stdio_read.blocks_past
  · check_file_sym "__stdio_seek" Fn.__stdio_seek.fn place___stdio_seek Fn.__stdio_seek.blocks_past
  · check_file_sym "__stdio_write" Fn.__stdio_write.fn place___stdio_write Fn.__stdio_write.blocks_past
  · check_file_sym "__stdout_write" Fn.__stdout_write.fn place___stdout_write Fn.__stdout_write.blocks_past
  · check_file_sym "__strchrnul" Fn.__strchrnul.fn place___strchrnul Fn.__strchrnul.blocks_past
  · check_file_sym "__syscall_cp" Fn.__syscall_cp.fn place___syscall_cp Fn.__syscall_cp.blocks_past
  · check_file_sym "__syscall_cp_c" Fn.__syscall_cp_c.fn place___syscall_cp_c Fn.__syscall_cp_c.blocks_past
  · check_file_sym "__syscall_ret" Fn.__syscall_ret.fn place___syscall_ret Fn.__syscall_ret.blocks_past
  · check_file_sym "__toread" Fn.__toread.fn place___toread Fn.__toread.blocks_past
  · check_file_sym "__unlist_locked_file" Fn.__unlist_locked_file.fn place___unlist_locked_file Fn.__unlist_locked_file.blocks_past
  · check_file_sym "__unlock" Fn.__unlock.fn place___unlock Fn.__unlock.blocks_past
  · check_file_sym "__unlockfile" Fn.__unlockfile.fn place___unlockfile Fn.__unlockfile.blocks_past
  · check_file_sym "__vm_wait" Fn.__vm_wait.fn place___vm_wait Fn.__vm_wait.blocks_past
  · check_file_sym "alloc_slot" Fn.alloc_slot.fn place_alloc_slot Fn.alloc_slot.blocks_past
  · check_file_sym "close" Fn.close.fn place_close Fn.close.blocks_past
  · check_file_sym "fclose" Fn.fclose.fn place_fclose Fn.fclose.blocks_past
  · check_file_sym "fflush" Fn.fflush.fn place_fflush Fn.fflush.blocks_past
  · check_file_sym "fopen" Fn.fopen.fn place_fopen Fn.fopen.blocks_past
  · check_file_sym "fread" Fn.fread.fn place_fread Fn.fread.blocks_past
  · check_file_sym "free" Fn.free.fn place_free Fn.free.blocks_past
  · check_file_sym "fseek" Fn.fseek.fn place_fseek Fn.fseek.blocks_past
  · check_file_sym "ftell" Fn.ftell.fn place_ftell Fn.ftell.blocks_past
  · check_file_sym "get_meta" Fn.get_meta.fn place_get_meta Fn.get_meta.blocks_past
  · check_file_sym "malloc" Fn.malloc.fn place_malloc Fn.malloc.blocks_past
  · check_file_sym "memchr" Fn.memchr.fn place_memchr Fn.memchr.blocks_past
  · check_file_sym "memcpy" Fn.memcpy.fn place_memcpy Fn.memcpy.blocks_past
  · check_file_sym "memset" Fn.memset.fn place_memset Fn.memset.blocks_past
  · check_file_sym "nontrivial_free" Fn.nontrivial_free.fn place_nontrivial_free Fn.nontrivial_free.blocks_past
  · check_file_sym "open" Fn.open_.fn place_open_ Fn.open_.blocks_past
  · check_file_sym "sn_write" Fn.sn_write.fn place_sn_write Fn.sn_write.blocks_past
  · check_file_sym "strchr" Fn.strchr.fn place_strchr Fn.strchr.blocks_past
  · check_file_sym "string_read" Fn.string_read.fn place_string_read Fn.string_read.blocks_past
  · check_file_sym "strlen" Fn.strlen.fn place_strlen Fn.strlen.blocks_past

/-- Complete `ClosureCertificate` for the 52-function file-reader union closure
    (`fopen`, `fclose`, `fread`, `fseek`, `ftell`, `open`, `close`, `__mmap`,
    `__munmap`, and all transitive callees). -/
def fileCertificate : ClosureCertificate where
  count := fileCount
  userPC := fileUserPC
  blocks := fileBlocks_closed
  addresses := by
    intro f e member found i
    obtain ⟨registered, name⟩ := Image.ofList_entry_eq_some found
    have ok := List.all_eq_true.mp fileOffsetsChecked _ registered
    simp only [Bool.or_eq_true, beq_iff_eq] at ok
    rcases ok with zero | yes
    · exfalso; rw [name] at zero; omega
    · have hok := List.all_eq_true.mp yes _ (List.mem_cons.mpr (Linux.Decode.get_mem_vals _ i))
      rw [name] at hok
      exact fileUserPC_of_ok hok

/-- Complete `Interior.Closure` pairing `ProvableZdr.Llama2c.Certificates.FileReader.Registered.fileClosure`
    with `fileCertificate`. -/
noncomputable def fileInteriorClosure : Interior.Closure where
  names := fileClosure
  certificate := fileCertificate
  certificateMember := fun f hf => (fileCount_pos_iff f).mpr hf

theorem fopen_mem_fileClosure : "fopen" ∈ fileInteriorClosure.names.names := by
  decide +kernel

theorem fclose_mem_fileClosure : "fclose" ∈ fileInteriorClosure.names.names := by
  decide +kernel

theorem fileClosure_noEp :
    ∀ f b fpOff fpDelta, ¬ fileInteriorClosure.names.isEpilogue f b fpOff fpDelta :=
  fun _ _ _ _ h => h.elim

/-! ## 2. Linked timer-aware public contracts for `fopen` and `fclose` -/

/-- Linked timer-aware public contract for `fopen`. -/
theorem fopenTimerContract (tid : Tid) :
    SatisfiesCalls image "fopen" (Fopen.timerSpec tid) :=
  Fopen.timerContract (public_malloc_of_impl (Malloc.Public.malloc_satisfies (FileHeap.rule tid)))

/-- Linked timer-aware public contract for `fclose`. -/
theorem fcloseTimerContract (tid : Tid) :
    SatisfiesCalls image "fclose" (Fclose.Timer.spec tid) := by
  obtain ⟨cost, free⟩ := Mallocng.public_free_satisfies (FileHeap.rule tid) 0
  intro _
  exact ⟨cost + 135, fun a v m _ pre s => Fclose.Timer.budget free a v m (Nat.le_refl 0) pre s⟩

/-! ## 3. Syscall-reply `CallFacts` preservation for `open` and `close` -/

private theorem completedSyscall_extract {tid f site cont stack regs answers call task e}
    {x : State image}
    (pend : PendingCall x tid f site cont stack regs)
    (quiet : CurrentQuiet x.machine.external)
    (found : x.machine.external.task? tid = some task)
    (phase : task.phase = .syscall e)
    (hcomp : Ladder.completedSyscall Spec.P x.machine answers = some call) :
    call.number = (e.context.get .rax &&& 0xffffffff).toNat ∧
      call.arguments = Engine.syscallArguments e.context := by
  have hfilt := (quiet.task pend.current found).filters
  unfold Ladder.completedSyscall at hcomp
  rw [pend.current] at hcomp
  simp only [Bind.bind, Option.bind, found, phase, hfilt, List.isEmpty_nil,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcomp
  cases hexec : Syscalls.execute x.machine.external
      (BitVec.ofNat 64 (e.context.get .rax &&& 0xffffffff).toNat)
      (Engine.syscallArguments e.context) answers with
  | error _ => rw [hexec] at hcomp; dsimp only at hcomp; cases hcomp
  | ok eff =>
    rw [hexec] at hcomp; dsimp only at hcomp
    cases hcs : Engine.completeSyscall Spec.P x.machine tid eff with
    | reject | gap _ | brokenInvariant _ => rw [hcs] at hcomp; dsimp only at hcomp; cases hcomp
    | next _ _ =>
      rw [hcs] at hcomp; dsimp only at hcomp
      cases hout : eff.outcome <;>
        simp only [hout, Option.pure_def, Option.some.injEq, reduceCtorEq] at hcomp
      all_goals (subst hcomp; exact ⟨rfl, rfl⟩)

private theorem openReady_changeMode {k : KernelData} {a a' : RawArguments}
    (h1 : a'.arg1 = a.arg1) (h2 : a.arg2 = Spec.Llama2c.openFlagsRO)
    (h2' : a'.arg2 = Spec.Llama2c.openFlagsRO)
    (ready : OpenLookup.Ready k a) : OpenLookup.Ready k a' := by
  obtain ⟨task, proc, lim, sp, tbl, ctx, h1_, h2_, h3_, h4_, h5_, h6_, acc, gap⟩ := ready
  have qEq : (Open.Arguments.decode a).toRequest = OpenLookup.readOnlyRequest a.arg1 a.arg3 := by
    simp only [Open.Arguments.decode, Open.Arguments.toRequest, h2, OpenLookup.readOnlyRequest]
  have qEq' : (Open.Arguments.decode a').toRequest = OpenLookup.readOnlyRequest a.arg1 a'.arg3 := by
    simp only [Open.Arguments.decode, Open.Arguments.toRequest, h1, h2', OpenLookup.readOnlyRequest]
  rw [qEq] at acc gap
  refine ⟨task, proc, lim, sp, tbl, ctx, h1_, h2_, h3_, h4_, h5_, h6_, ?_⟩
  change Musl.OpenPathAccess k sp _ ∧ Musl.OpenNoGap k _ _
  rw [qEq']
  exact ⟨acc, gap⟩

private theorem openRelease_changeMode {k : KernelData} {a a' : RawArguments} {file : FileId}
    (h1 : a'.arg1 = a.arg1) (h2 : a.arg2 = Spec.Llama2c.openFlagsRO)
    (h2' : a'.arg2 = Spec.Llama2c.openFlagsRO)
    (rel : OpenLookup.Release k a file) : OpenLookup.Release k a' file := by
  intro task proc lim sp tbl ctx h1_ h2_ h3_ h4_ h5_ h6_
  obtain ⟨f⟩ := rel task proc lim sp tbl ctx h1_ h2_ h3_ h4_ h5_ h6_
  have qEq : (Open.Arguments.decode a).toRequest = OpenLookup.readOnlyRequest a.arg1 a.arg3 := by
    simp only [Open.Arguments.decode, Open.Arguments.toRequest, h2, OpenLookup.readOnlyRequest]
  have qEq' : (Open.Arguments.decode a').toRequest = OpenLookup.readOnlyRequest a.arg1 a'.arg3 := by
    simp only [Open.Arguments.decode, Open.Arguments.toRequest, h1, h2', OpenLookup.readOnlyRequest]
  rw [qEq] at f
  rw [qEq']
  exact ⟨⟨f.path, f.inode, f.prepared, f.lookup, f.opened, f.ordinary, f.noTruncate⟩⟩

private theorem expiredKernelRoom {a b : KernelData} {ptr : BitVec 64} {token : Bool}
    (h : TimersExpired a b) (room : OpenEntry.KernelRoom a ptr token) :
    Nonempty (OpenEntry.KernelRoom b ptr token) := by
  induction h with
  | refl => exact ⟨room⟩
  | expire tm found target armed rest ih =>
    exact ih { room with noKvm := noKvm_expiredKernel room.noKvm _ _ _ _ }

private theorem openReply_preserves {a : Fopen.Context} {tid f site cont stack regs answers raw m}
    {x z : State image}
    (readyA : Fopen.TimerReady a)
    (pend : PendingCall x tid f site cont stack regs)
    (facts : CallFacts x.machine.external)
    (go : (linuxUserVM image instrs.knows).step x (.reply answers) = .next z [])
    (reply : Fopen.TimerReply a tid (x.machine, .reply answers) raw m) :
    rsp z.machine = rsp x.machine ∧ CallFacts z.machine.external := by
  obtain ⟨ans', call, heqAns, hcomp, hok, hnum2, harg1, _⟩ := reply.completed
  cases heqAns
  obtain ⟨_, _, vReq, _, _, _, reqV⟩ := OpenEntry.request readyA.layout []
  obtain ⟨start, expired, phBefore⟩ := reply.before
  obtain ⟨env⟩ := readyA.resources
  obtain ⟨rmExp⟩ := expiredKernelRoom expired env
  obtain ⟨rmX⟩ := Fopen.kernelPhase rmExp phBefore (phBefore.current.symm.trans reply.current)
  have fsX : x.machine.external.fileSystem = a.caller.mem.fileSystem := by
    obtain ⟨_, eqIn⟩ := (StackWords.save_kept a.caller (OpenEntry.requestSpills a.caller) a.caller.mem).eq
    have pfs : x.machine.external.fileSystem = start.fileSystem := by
      simpa using congrArg KernelData.fileSystem phBefore.eq_tasks
    rw [pfs, (expiredFileFrame expired).1]
    change (StackWords.save _ _ _).fileSystem = _
    rw [eqIn]
  obtain ⟨rV, relV⟩ := readyA.lookup x.machine.external vReq fsX reqV rmX
  have hflags : call.arguments.arg2 = Spec.Llama2c.openFlagsRO := by
    have ha := hok.2.1
    rw [hnum2] at ha
    simpa [Spec.Llama2c.ttyArgsOk, Spec.Llama2c.SYS_read, Spec.Llama2c.SYS_write,
      Spec.Llama2c.SYS_open] using ha
  have h1Eq : call.arguments.arg1 = (callArguments vReq).arg1 := harg1.trans reqV.path.symm
  have readyCall := openReady_changeMode h1Eq reqV.flags hflags rV
  have relCall := openRelease_changeMode h1Eq reqV.flags hflags relV
  apply reply_rsp_and_facts_of_keptTasks pend facts go
  intro task e found phase
  obtain ⟨hnum, hargs⟩ := completedSyscall_extract pend facts.quiet found phase hcomp
  have hOpenNum : (e.context.get .rax &&& 0xffffffff) = Open.number := by
    apply BitVec.eq_of_toNat_eq
    simpa [Open.number] using hnum.symm.trans hnum2
  obtain ⟨task0, e0, found0, phase0, hnum0, hargs0, _⟩ := pend.entry
  obtain rfl := Option.some.inj (found.symm.trans found0)
  cases phase.symm.trans phase0
  rcases OpenLookup.every readyCall relCall facts.kvm answers profileCpu with
    ⟨err, bad⟩ | ⟨val', dst', rep, ran'⟩
  · have hrej := pend.reply_input (K := instrs.knows) facts.quiet
      (by rw [← hnum0, hOpenNum, ← hargs0, ← hargs]; exact bad)
    rw [go] at hrej; contradiction
  · obtain ⟨_, _, _, _, _, hres⟩ := rep
    have hfields : dst'.current = x.machine.external.current ∧
        dst'.tasks = x.machine.external.tasks ∧ dst'.processes = x.machine.external.processes ∧
        NoKvm dst' ∧ ∀ id, dst'.socket? id = none := by
      rcases hres with ⟨_, _, rfl⟩ | ⟨fd', hlow, rfl, rfl⟩
      · exact ⟨rfl, rfl, rfl, facts.kvm, facts.socketAbsent⟩
      · exact ⟨rfl, rfl, rfl, OpenLookup.Result.noKvm (.inr ⟨fd', hlow, rfl, rfl⟩) facts.kvm,
          fun id => facts.socketAbsent id⟩
    exact ⟨val', dst', by rw [hOpenNum, ← hargs]; exact ran', hfields.1, hfields.2.1,
      hfields.2.2.1, hfields.2.2.2.1, hfields.2.2.2.2⟩

private theorem closeKernel_sockets {k : KernelData} (nk : NoKvm k) (task : Task)
    (fd : Nat) (id : OpenFileId) :
    (closeKernel k task fd id).sockets = k.sockets := by
  unfold closeKernel
  let closed := k.modifyFileTable task.fileTable (·.erase fd)
  have hk : NoKvm closed := ⟨nk.files, nk.vms⟩
  change (if closed.openFileHeld id then closed else releasedFileResources closed id).sockets = k.sockets
  split
  · rfl
  · simp only [releasedFileResources, releaseDriver_noKvm hk id]
    have hdrop : ∀ s : KernelData, s.dropUnopenedPipes.sockets = s.sockets := fun _ => rfl
    rw [hdrop]
    repeat' split
    all_goals rfl

private theorem closeOutcome_changeArgs {k dst : KernelData} {a a' : RawArguments}
    (h1 : a'.arg1 = a.arg1) (eff : CloseOutcome k a 0 dst) :
    CloseOutcome k a' 0 dst := by
  generalize hval : (0 : BitVec 64) = val at eff
  cases eff with
  | badf => contradiction
  | @closed task table entry htask htable hslot hfile hgap =>
    rw [← h1] at hslot hgap ⊢
    exact .closed htask htable hslot hfile hgap

private theorem closeReply_preserves {tid f site cont stack regs answers arg0 k0}
    {x z : State image}
    (pend : PendingCall x tid f site cont stack regs)
    (facts : CallFacts x.machine.external)
    (go : (linuxUserVM image instrs.knows).step x (.reply answers) = .next z [])
    (comp : CallRecord.Completed tid 3 arg0.arg1 0 (x.machine, .reply answers))
    (eff0 : CloseOutcome x.machine.external arg0 0 k0) :
    rsp z.machine = rsp x.machine ∧ CallFacts z.machine.external := by
  obtain ⟨ans', call, heqAns, hcomp, _, hnum3, harg1, _⟩ := comp
  cases heqAns
  apply reply_rsp_and_facts_of_keptTasks pend facts go
  intro task e found phase
  obtain ⟨hnum, hargs⟩ := completedSyscall_extract pend facts.quiet found phase hcomp
  have hCloseNum : (e.context.get .rax &&& 0xffffffff) = Close.number := by
    apply BitVec.eq_of_toNat_eq
    simpa [Close.number] using hnum.symm.trans hnum3
  have effCall : CloseOutcome x.machine.external (Engine.syscallArguments e.context) 0 k0 :=
    closeOutcome_changeArgs ((congrArg RawArguments.arg1 hargs).symm.trans harg1) eff0
  obtain ⟨task0, e0, found0, phase0, hnum0, hargs0, _⟩ := pend.entry
  obtain rfl := Option.some.inj (found.symm.trans found0)
  cases phase.symm.trans phase0
  have hpkt := Close.packet effCall facts.kvm answers profileCpu
  have hrun : Syscalls.execute x.machine.external Close.number (Engine.syscallArguments e.context)
      answers profileCpu = .ok ⟨.returns 0, k0, []⟩ := by
    cases answers with
    | nil =>
      have hrej := pend.reply_input (K := instrs.knows) facts.quiet
        (by rw [← hnum0, hCloseNum, ← hargs0]; exact hpkt)
      rw [go] at hrej; contradiction
    | cons item rest =>
      cases item with
      | value n =>
        cases n with
        | zero =>
          cases rest with
          | nil => simpa only [↓reduceIte] using hpkt
          | cons _ _ =>
            have hrej := pend.reply_input (K := instrs.knows) facts.quiet
              (by rw [← hnum0, hCloseNum, ← hargs0]; simpa only [List.cons_ne_nil, ↓reduceIte] using hpkt)
            rw [go] at hrej; contradiction
        | succ _ =>
          have hrej := pend.reply_input (K := instrs.knows) facts.quiet
            (by rw [← hnum0, hCloseNum, ← hargs0]; exact hpkt)
          rw [go] at hrej; contradiction
      | _ =>
        have hrej := pend.reply_input (K := instrs.knows) facts.quiet
          (by rw [← hnum0, hCloseNum, ← hargs0]; exact hpkt)
        rw [go] at hrej; contradiction
  generalize hv : (0 : BitVec 64) = val at effCall
  cases effCall with
  | badf => contradiction
  | @closed t_ tbl_ ent_ _ _ _ _ _ =>
    have rk := closeKernel_releaseKept facts.kvm t_
      ((Engine.syscallArguments e.context).arg1.setWidth 32).toNat ent_.openFileId
    have hsocks := closeKernel_sockets facts.kvm t_
      ((Engine.syscallArguments e.context).arg1.setWidth 32).toNat ent_.openFileId
    exact ⟨0, _, by rw [hCloseNum]; exact hrun, rk.current, rk.tasks, rk.processes, rk.noKvm,
      fun id => by simpa only [KernelData.socket?, hsocks] using facts.socketAbsent id⟩

/-! ## 4. Unconditional `ScratchDepth.Interior.Walked` and `GenericRankedReturnLogged` for `fopen` and `fclose` -/

private theorem fopenPost_expiryKeeps (tid : Tid) (a : Fopen.Context)
    (o : CFG.Output Value KernelData Reg.count) (rs : List (KernelState × Decision)) :
    ExpiryKeeps (fun k => (Fopen.timerSpec tid).post a { o with store := k } rs) := by
  intro k file opened st dl tm found target armed ⟨hret, hdf, hres⟩
  refine ⟨hret, hdf, ?_⟩
  cases hres with
  | denied rep err ax sav zero frame errno exp =>
    exact .denied rep err ax sav zero frame errno (exp.appendExpiry tm found target armed)
  | opened rep sav child fdPost nz eqAx exp =>
    exact .opened rep sav child fdPost nz eqAx (exp.appendExpiry tm found target armed)
  | failed rep sav child fdPost z closed zero exp =>
    exact .failed rep sav child fdPost z closed zero (exp.appendExpiry tm found target armed)

private theorem fclosePost_expiryKeeps (tid : Tid) (a : Fclose.Context)
    (o : CFG.Output Value KernelData Reg.count) (rs : List (KernelState × Decision)) :
    ExpiryKeeps (fun k => (Fclose.Timer.spec tid).post a { o with store := k } rs) := by
  intro k file opened st dl tm found target armed ⟨hret, hax, hrest, mid, recs, hc, w, inner, res, H',
    hrs, hcl, hhook, hpost, hexp, hrep, hkept, howns, hrule⟩
  have h1 : TimersExpired k (expiredKernel k file st dl tm) :=
    TimersExpired.expire tm found target armed (.refl _)
  have hmem := h1.memory
  have hload := Musl.memLoad_of_memory hmem.1 hmem.2.1
  refine ⟨hret, hax, hrest, mid, recs, hc, w, inner, res, H', hrs, hcl, hhook, hpost,
    hexp.appendExpiry tm found target armed, ?_, ?_, ?_, hrule⟩
  · exact ⟨(hload _ _).trans hrep.head, fun hp => (hload _ _).trans (hrep.previous hp),
      fun hn => (hload _ _).trans (hrep.next hn)⟩
  · intro range hmemR i hi
    rw [← hkept range hmemR i hi]
    unfold memByte
    simp only [PhysicalMemory.read, Machine.Platform.readByte, hmem.1, hmem.2.1]
  · exact howns

/-- Internal `fclose` spec retaining `HeapTrace` from `Mallocng.freeSpec` so
    `fcloseWalked` discharges every heap reply directly via `acceptedHeap`. -/
private def fcloseTraceSpec (tid : Tid) : CallsSpec where
  Ctx := Fclose.Context
  pre := (Fclose.Timer.spec tid).pre
  post a _ rs :=
    ∃ mid records heapCalls sel, rs = records ++ heapCalls ∧
      Fclose.Timer.Closed a tid mid records ∧ HeapTrace sel (FileHeap.rule tid) heapCalls

private theorem fcloseTraceCallback {a o rs tid} (h : Close.TimerReady a)
    (post : Close.timerSpec.post a o rs) (t : CallsTaskEntry a.caller.mem tid) :
    a.caller.Returns o ∧ word o.values 0 = 0 ∧ o.values[22] = a.caller.args[22] ∧
    CallsTaskEntry o.store tid ∧ ∃ e, rs = [e] ∧ CallRecord.Completed tid 3 (a.fd.signExtend 64) 0 e := by
  obtain ⟨start, nominal, before, nominalPost, after_, eq⟩ := post
  obtain ⟨abi, zero, site, ans, id, args, k, m, log, cur, phase, _, _, _, result, back, _, _, _, _, _, store, record, df⟩ := nominalPost
  have initial := Fclose.taskStore t (Close.spillFrame a.caller)
  have startTask := initial.of_tasks before.memory.2.2.1 before.memory.2.2.2
  have same := Option.some.inj (cur.symm.trans (phase.current.trans startTask.current)); subst id
  obtain ⟨_, saved⟩ := (Close.spillFrame a.caller).eq
  have nk := phase.noKvm (expiredNoKvm before (by rw [saved]; exact ⟨h.kvm.files, h.kvm.vms⟩))
  obtain ⟨current, tasks, _, _⟩ := result.kept nk
  have dst : CallsTaskEntry m tid := ⟨back.current.trans (current.trans cur),
    ((startTask.alone.phaseChanged phase).of_tasks tasks).phaseChanged back⟩
  have nominalTask : CallsTaskEntry nominal.store tid := by
    rw [store]; exact Fclose.taskStore dst (KeptBytes.store _ _ _)
  refine ⟨?_, ?_, ?_, nominalTask.of_tasks after_.memory.2.2.1 after_.memory.2.2.2, _, log, record⟩
  all_goals rw [eq]; assumption

private theorem fcloseTraceContract (tid : Tid) :
    SatisfiesCalls image "fclose" (fcloseTraceSpec tid) := by
  obtain ⟨cost, free⟩ := Mallocng.public_free_satisfies (FileHeap.rule tid) 0
  intro _
  refine ⟨cost + 135, fun a v m _ pre s => ?_⟩
  obtain ⟨⟨rfl, rfl⟩, current, h⟩ := pre
  obtain ⟨t, f, cb, u, ent, enter, path, flush, close, bp, dfCb⟩ := Fclose.startDF h.start s
  have ready := h.close f cb flush close
  have activation : Close.timerSpec.pre (a.cb cb) cb.args cb.mem := ⟨⟨rfl, rfl⟩, ready⟩
  obtain ⟨g, callee, run⟩ := Close.timerBudget 0 (a.cb cb) cb.args cb.mem (Nat.le_refl _) activation
    (Fclose.frame 3 Fclose.closePC :: s)
  have same := Option.some.inj (enter.symm.trans callee); subst g
  refine ⟨t, ent, ?_⟩
  intro K L id cur alone α obs base
  have eq := Option.some.inj (cur.symm.trans current); subst id
  have tasks := Fclose.startTask (show CallsTaskEntry a.caller.mem tid from ⟨cur, alone⟩) flush close
  have tail_ : CallsSegment L tid obs (CallsEnd (K := K) image (fcloseTraceSpec tid) a s tid obs base)
      (29 + (cost + 65)) base u := by
    apply (run K L tid tasks.current tasks.alone α obs base).thenNext (b := cost + 65)
    intro events state end_
    rcases end_ with ((⟨F, mid, rs, hf, last, stack, out_, post, rfl⟩ | ⟨_, _, stop, _⟩) | ⟨_, _, fault, _⟩)
    · have returned : ReturnThread image (Fclose.frame 3 Fclose.closePC :: s) mid state := ⟨F, hf, last, stack, out_⟩
      have wr := (h.start.callback f flush).2.2
      obtain ⟨ret, zero, df, tasksAfter, record⟩ := fcloseTraceCallback ready post tasks
      have res := close.closeResume wr ret s
      have reg := close.live ret
      have status := ret.2.2.2.1.trans bp
      have closed : Fclose.Timer.Closed a tid mid rs := ⟨⟨f, cb, flush, close, bp, post⟩, record⟩
      obtain ⟨rep, room⟩ := h.release tid mid rs closed
      obtain ⟨inner, w, t2, enter2, path2, args, r, bp2, flag⟩ :=
        Fclose.releasePathDF reg rep h.regular zero room s
      rw [status] at bp2
      obtain ⟨preFree, footer, keep⟩ := h.heap tid mid rs closed inner w args r bp2 (flag.trans (df.trans dfCb))
      have arg : word inner.args 7 = Fclose.fp a.caller := args.arg _ rfl
      have owned : FileHeap.owns a.H inner.mem (word inner.args 7) allocationBytes := by rw [arg]; exact h.owned
      have task2 := Fclose.freeTask tasksAfter args
      obtain ⟨g2, ent2, run2⟩ := free (a.heap inner) inner.args inner.mem (Nat.le_refl _)
        (FileHeap.free_pre preFree task2.current (.inr owned))
        (Fclose.frame 22 Fclose.Hook.file.pc :: s)
      have same2 := Option.some.inj (enter2.symm.trans ent2); subst g2
      have tail2 : CallsSegment L tid obs (CallsEnd (K := K) image (fcloseTraceSpec tid) a s tid obs base)
          (cost + 7) (base ++ callsObserved obs rs) t2 := by
        apply (run2 K L tid task2.current task2.alone α obs (base ++ callsObserved obs rs)).thenNext (b := 7)
        intro events2 state2 boundary
        rcases boundary.returnOrStop with ⟨out2, heapEvents, returned2, postFree, rfl⟩ | ⟨_, _, stop2, _⟩
        · obtain ⟨o, H', finish_, _, _, _, _, heap, _, _, _⟩ :=
            Fclose.afterFree footer preFree.inv args r postFree
          have pc := args.guard room.free
          have resume2 : Thread.ret image (Fclose.frame 22 Fclose.Hook.file.pc :: s) out2 =
              .next (Fclose.block 22 Fn.fclose.b22 out2.values out2.store s) := by
            have tag : out2.tag = some ⟨64, Fclose.Hook.file.pc⟩ :=
              heap.returns.1.trans (congrArg (fun p => some (⟨64, p⟩ : Value)) pc)
            rw [Thread.ret_call_of_accepts (guard := some ⟨64, Fclose.Hook.file.pc⟩)
              (by rw [tag]; decide), Thread.enter_of_func Fclose.lookup]; rfl
          apply CallsStep.step (returned2.step.trans resume2)
          apply CallReturn.segmentReturning finish_ rfl s (fun loc => loc "fclose" _ 22 _ Fclose.lookup rfl)
          intro z actual elapsed ending
          apply CallsEnd.of_returnThread (rs := rs ++ heapEvents) ending
          · exact ⟨mid, rs, heapEvents, _, rfl, closed, postFree.1⟩
          · simp [callsObserved, List.flatMap_append, List.append_assoc]
        · exact False.elim stop2
      obtain ⟨j2, cap2, steps2⟩ := path2
      have after_ : CallsSegment L tid obs (CallsEnd (K := K) image (fcloseTraceSpec tid) a s tid obs base)
          (cost + 64) (base ++ callsObserved obs rs)
          (Fclose.block 3 Fn.fclose.b3 mid.values mid.store s) :=
        (CallsInvariant.steps (fun loc => loc "fclose" _ 3 _ Fclose.lookup rfl) steps2 tail2).mono (by omega)
      exact CallsStep.step (returned.step.trans res) after_
    · exact False.elim stop
    · exact False.elim fault
  obtain ⟨j, cap, steps⟩ := path
  exact (CallsInvariant.steps (fun loc => loc.enterFn ent) steps tail_).mono (by omega)

/-- Unconditional generic closure walk for `fopen` on `fileInteriorClosure`,
    discharged directly from `stdio_admitted_walk_of_trace`. -/
theorem fopenWalked
    {l : Launch} {entry : List Decision} {start : State image}
    {stack : List (Frame KernelData)} {a : Fopen.Context}
    {args : Values Value Reg.count} {t : Thread KernelData}
    (pre : (Fopen.timerSpec l.tid).pre a args start.machine.external)
    (enter : Thread.enterFn image "fopen" args start.machine.external stack = some t)
    (ag : Agrees instrs.lifting start) (run : Running start l.tid t)
    (only : OnlyTask start.machine l.tid)
    (floor : 0x401000 + fileInteriorClosure.names.maxDepth + 8 ≤ (reg start.machine .rsp).toNat)
    (sockets : ∀ id, start.machine.external.socket? id = none)
    (zombies : NoExternalZombie start.machine.external) :
    Walked fileInteriorClosure l entry start stack := by
  let R (r : KernelState × Decision) : Prop :=
    (∃ raw m, Fopen.TimerReply a l.tid r raw m) ∨
    (∃ selected, HeapReply selected r) ∨
    (∃ m final_, Fopen.TimerClosed l.tid a.token r m final_)
  refine stdio_admitted_walk_of_trace fileInteriorClosure fileClosure_noEp (R := R)
    fopen_mem_fileClosure (fopenTimerContract l.tid)
    (fun _ _ _ hpre => ⟨hpre.1.2 ▸ hpre.2.2.quiet.quiet, hpre.1.2 ▸ hpre.2.2.quiet.kvm⟩)
    (fun o rs hpost r hr => by
      cases hpost.2.2 with
      | denied rep _ _ _ _ _ _ _ =>
        obtain rfl := List.mem_singleton.mp hr
        exact .inl ⟨_, _, rep⟩
      | opened rep _ _ fdPost _ _ _ =>
        rcases List.mem_cons.mp hr with rfl | hfd
        · exact .inl ⟨_, _, rep⟩
        · obtain ⟨_, actual, _, _⟩ := fdPost
          exact .inr (.inl ⟨_, actual.2.1.replies r hfd⟩)
      | failed rep _ _ fdPost _ closed _ _ =>
        rcases List.mem_cons.mp hr with rfl | hrest
        · exact .inl ⟨_, _, rep⟩
        · rcases List.mem_append.mp hrest with hfd | hcl
          · obtain ⟨_, actual, _, _⟩ := fdPost
            exact .inr (.inl ⟨_, actual.2.1.replies r hfd⟩)
          · obtain rfl := List.mem_singleton.mp hcl
            exact .inr (.inr ⟨_, _, closed⟩))
    (fun agX pend factsX go runZ hr => by
      rcases hr with ⟨raw, m, rep⟩ | ⟨sel, hrep⟩ | ⟨m, fin_, closed⟩
      · exact openReply_preserves pre.2.2 pend factsX go rep
      · exact (acceptedHeap agX pend go runZ factsX hrep).2
      · obtain ⟨arg0, k0, harg0, heff0, _⟩ := closed.effect
        exact closeReply_preserves pend factsX go (harg0.symm ▸ closed.completed) heff0)
    pre (fun _ _ _ h => h.elim) enter ag run only floor sockets zombies

/-- Unconditional `GenericRankedReturnLogged` for `fopen` from `fopenWalked`. -/
theorem fopenRankedReturn
    {l : Launch} {entry : List Decision} {start : State image}
    {stack : List (Frame KernelData)} {a : Fopen.Context}
    {args : Values Value Reg.count} {t : Thread KernelData}
    (pre : (Fopen.timerSpec l.tid).pre a args start.machine.external)
    (enter : Thread.enterFn image "fopen" args start.machine.external stack = some t)
    (ag : Agrees instrs.lifting start) (run : Running start l.tid t)
    (only : OnlyTask start.machine l.tid)
    (floor : 0x401000 + fileInteriorClosure.names.maxDepth + 8 ≤ (reg start.machine .rsp).toNat)
    (sockets : ∀ id, start.machine.external.socket? id = none)
    (zombies : NoExternalZombie start.machine.external) :
    GenericRankedReturnLogged l entry start stack (Fopen.timerSpec l.tid) a :=
  (fopenWalked pre enter ag run only floor sockets zombies).rankedReturnLogged
    (fopenTimerContract l.tid) pre enter run only (fun _ _ h => h.elim)
    (fopenPost_expiryKeeps l.tid a)

/-- Unconditional generic closure walk for `fclose` on `fileInteriorClosure`,
    discharged directly from `stdio_admitted_walk_mayFault`. -/
theorem fcloseWalked
    {l : Launch} {entry : List Decision} {start : State image}
    {stack : List (Frame KernelData)} {a : Fclose.Context}
    {args : Values Value Reg.count} {t : Thread KernelData}
    (pre : (Fclose.Timer.spec l.tid).pre a args start.machine.external)
    (quiet : CurrentQuiet start.machine.external) (kvm : NoKvm start.machine.external)
    (enter : Thread.enterFn image "fclose" args start.machine.external stack = some t)
    (ag : Agrees instrs.lifting start) (run : Running start l.tid t)
    (only : OnlyTask start.machine l.tid)
    (floor : 0x401000 + fileInteriorClosure.names.maxDepth + 8 ≤ (reg start.machine .rsp).toNat)
    (sockets : ∀ id, start.machine.external.socket? id = none)
    (zombies : NoExternalZombie start.machine.external) :
    Walked fileInteriorClosure l entry start stack := by
  let R (r : KernelState × Decision) : Prop :=
    (∃ arg0 k0, CallRecord.Completed l.tid 3 arg0.arg1 0 r ∧ CloseOutcome r.1.external arg0 0 k0) ∨
    (∃ sel, HeapReply sel r)
  refine stdio_admitted_walk_mayFault fileInteriorClosure fclose_mem_fileClosure
    (fcloseTraceContract l.tid) pre quiet kvm (fun _ _ h => h.elim) (fun h => by cases h)
    (fun _ _ _ _ => EpilogueFpAt.vacuous fileClosure_noEp)
    (replyOk_of_trace (S := fcloseTraceSpec l.tid) (c := a) (R := R)
      (fun o rs hpost r hr => by
        obtain ⟨mid, records, heapCalls, sel, rfl, closed, htrace⟩ := hpost
        rcases List.mem_append.mp hr with hrec | hheap
        · obtain ⟨e0, rfl, hcomp⟩ := closed.record
          obtain rfl := List.mem_singleton.mp hrec
          obtain ⟨_, cb, _, _, _, hclosePost⟩ := closed.calls
          obtain ⟨_, _, _, hnom, _, _⟩ := hclosePost
          obtain ⟨_, _, _, _, _, arg0, k0, _, logEq, _, _, _, hargEq, _, heff0, _, _, _, _, _, _, _, _, _⟩ := hnom
          cases logEq
          exact .inl ⟨arg0, k0, hargEq.symm ▸ hcomp, heff0⟩
        · exact .inr ⟨sel, htrace.replies r hheap⟩)
      (fun _ _ h => False.elim h) (fun h => by cases h)
      (fun agX pend factsX go runZ hr => by
        rcases hr with ⟨arg0, k0, hcomp, heff0⟩ | ⟨sel, hrep⟩
        · exact closeReply_preserves pend factsX go hcomp heff0
        · exact (acceptedHeap agX pend go runZ factsX hrep).2))
    enter ag run only floor sockets zombies

/-- Unconditional `GenericRankedReturnLogged` for `fclose` from `fcloseWalked`. -/
theorem fcloseRankedReturn
    {l : Launch} {entry : List Decision} {start : State image}
    {stack : List (Frame KernelData)} {a : Fclose.Context}
    {args : Values Value Reg.count} {t : Thread KernelData}
    (pre : (Fclose.Timer.spec l.tid).pre a args start.machine.external)
    (quiet : CurrentQuiet start.machine.external) (kvm : NoKvm start.machine.external)
    (enter : Thread.enterFn image "fclose" args start.machine.external stack = some t)
    (ag : Agrees instrs.lifting start) (run : Running start l.tid t)
    (only : OnlyTask start.machine l.tid)
    (floor : 0x401000 + fileInteriorClosure.names.maxDepth + 8 ≤ (reg start.machine .rsp).toNat)
    (sockets : ∀ id, start.machine.external.socket? id = none)
    (zombies : NoExternalZombie start.machine.external) :
    GenericRankedReturnLogged l entry start stack (Fclose.Timer.spec l.tid) a :=
  (fcloseWalked pre quiet kvm enter ag run only floor sockets zombies).rankedReturnLogged
    (fcloseTimerContract l.tid) pre enter run only (fun _ _ h => h.elim)
    (fclosePost_expiryKeeps l.tid a)

/-! ## 5. Row-polymorphic `ScopedFileCallHandoff` builders -/

/-- Build `ScopedFileCallHandoff` for `fopen` (`readCase := False`) directly
    via `scopedFileCallHandoff_of_walk`, `fopenWalked`, and `fopenRankedReturn`. -/
theorem fopenScopedHandoff_of_obligations
    {physical : KernelState → Prop} {l : Launch} {dest : Cut} {stop : KernelState → Prop}
    {budget : Nat} {a : Fopen.Context} {v : Regs} {ds : List Decision}
    {x : State image} {t : Thread KernelData} {outer : List (Frame KernelData)}
    (pre : (Fopen.timerSpec l.tid).pre a v x.machine.external)
    (enter : Thread.enterFn image "fopen" v x.machine.external outer = some t)
    (ex0 : (Ladder.trace P l.initial ds).ending = .exhausted)
    (at0 : atPrefix l ds = x.machine)
    (ag : Agrees instrs.lifting x) (run : Running x l.tid t) (only : OnlyTask x.machine l.tid)
    (floor : 0x401000 + fileInteriorClosure.names.maxDepth + 8 ≤ (reg x.machine .rsp).toNat)
    (sockets : ∀ id, x.machine.external.socket? id = none)
    (zombies : NoExternalZombie x.machine.external)
    (Inv : List Decision → State image → Prop)
    (initInv : Inv [] x)
    (stepInv : ∀ {p y z d}, AllocatorInterior l instrs ds x outer (ds ++ p) y →
      Inv p y → ¬ stop y.machine →
      (linuxUserVM image instrs.knows).step y d = .next z [] → Inv (p ++ [d]) z)
    (invPhysical : ∀ {p y}, Inv p y → physical y.machine)
    (invKernel : ∀ {p y}, Inv p y → KernelFacts l y.machine)
    (safe : ∀ {p y}, AllocatorInterior l instrs ds x outer (ds ++ p) y → Inv p y →
      Safe l.initial y.machine l.tid l.ports)
    (pipes : ∀ {p y}, AllocatorInterior l instrs ds x outer (ds ++ p) y → Inv p y →
      ¬ stop y.machine → PipeRow l y.machine)
    (observeOther : ∀ {p y z d}, AllocatorInterior l instrs ds x outer (ds ++ p) y →
      Inv p y → ¬ stop y.machine → ¬ PipeReplyAt l y.machine d →
      (linuxUserVM image instrs.knows).step y d = .next z [] → Observed l y.machine d)
    (interior : ∀ {p y}, AllocatorInterior l instrs ds x outer (ds ++ p) y → Inv p y →
      ¬ stop y.machine → SiteFacts l (ds ++ p))
    (boundary : ∀ {p y}, AllocatorInterior l instrs ds x outer (ds ++ p) y → Inv p y →
      stop y.machine → SitesFrom l dest (ds ++ p))
    (quiet : ∀ {p y d}, AllocatorInterior l instrs ds x outer (ds ++ p) y → Inv p y →
      External d → Engine.step P y.machine d = .reject ∨
      ∃ file answers z, d = .trigger file answers ∧
        (linuxUserVM image instrs.knows).step y d = .next z [] ∧
        ExpiryContinuation l stop z.machine budget)
    (receipts : ∀ {p y}, Inv p y → CallLegs.WalkReceipts l (ds ++ p) ds (ds ++ p))
    (reads : ∀ {p y}, AllocatorInterior l instrs ds x outer (ds ++ p) y → Inv p y →
      ¬ stop y.machine → PendingReadOpen y.machine l.tid)
    (calls : ∀ {p y}, AllocatorInterior l instrs ds x outer (ds ++ p) y → Inv p y →
      ¬ stop y.machine → PendingCallAllowed y.machine l.tid) :
    ScopedFileCallHandoff physical False l dest stop budget (Fopen.timerSpec l.tid) a ds x outer :=
  scopedFileCallHandoff_of_walk
    (fopenWalked pre enter ag run only floor sockets zombies)
    (fopenRankedReturn pre enter ag run only floor sockets zombies)
    Inv initInv ex0 at0 stepInv invPhysical invKernel (fun h => h.elim)
    safe pipes observeOther interior boundary quiet (fun _ h => receipts h) reads calls

/-- Build `ScopedFileCallHandoff` for `fclose` (`readCase := False`) directly
    via `scopedFileCallHandoff_of_walk`, `fcloseWalked`, and `fcloseRankedReturn`. -/
theorem fcloseScopedHandoff_of_obligations
    {physical : KernelState → Prop} {l : Launch} {dest : Cut} {stop : KernelState → Prop}
    {budget : Nat} {a : Fclose.Context} {v : Regs} {ds : List Decision}
    {x : State image} {t : Thread KernelData} {outer : List (Frame KernelData)}
    (pre : (Fclose.Timer.spec l.tid).pre a v x.machine.external)
    (quiet0 : CurrentQuiet x.machine.external) (kvm0 : NoKvm x.machine.external)
    (enter : Thread.enterFn image "fclose" v x.machine.external outer = some t)
    (ex0 : (Ladder.trace P l.initial ds).ending = .exhausted)
    (at0 : atPrefix l ds = x.machine)
    (ag : Agrees instrs.lifting x) (run : Running x l.tid t) (only : OnlyTask x.machine l.tid)
    (floor : 0x401000 + fileInteriorClosure.names.maxDepth + 8 ≤ (reg x.machine .rsp).toNat)
    (sockets : ∀ id, x.machine.external.socket? id = none)
    (zombies : NoExternalZombie x.machine.external)
    (Inv : List Decision → State image → Prop)
    (initInv : Inv [] x)
    (stepInv : ∀ {p y z d}, AllocatorInterior l instrs ds x outer (ds ++ p) y →
      Inv p y → ¬ stop y.machine →
      (linuxUserVM image instrs.knows).step y d = .next z [] → Inv (p ++ [d]) z)
    (invPhysical : ∀ {p y}, Inv p y → physical y.machine)
    (invKernel : ∀ {p y}, Inv p y → KernelFacts l y.machine)
    (safe : ∀ {p y}, AllocatorInterior l instrs ds x outer (ds ++ p) y → Inv p y →
      Safe l.initial y.machine l.tid l.ports)
    (pipes : ∀ {p y}, AllocatorInterior l instrs ds x outer (ds ++ p) y → Inv p y →
      ¬ stop y.machine → PipeRow l y.machine)
    (observeOther : ∀ {p y z d}, AllocatorInterior l instrs ds x outer (ds ++ p) y →
      Inv p y → ¬ stop y.machine → ¬ PipeReplyAt l y.machine d →
      (linuxUserVM image instrs.knows).step y d = .next z [] → Observed l y.machine d)
    (interior : ∀ {p y}, AllocatorInterior l instrs ds x outer (ds ++ p) y → Inv p y →
      ¬ stop y.machine → SiteFacts l (ds ++ p))
    (boundary : ∀ {p y}, AllocatorInterior l instrs ds x outer (ds ++ p) y → Inv p y →
      stop y.machine → SitesFrom l dest (ds ++ p))
    (quiet : ∀ {p y d}, AllocatorInterior l instrs ds x outer (ds ++ p) y → Inv p y →
      External d → Engine.step P y.machine d = .reject ∨
      ∃ file answers z, d = .trigger file answers ∧
        (linuxUserVM image instrs.knows).step y d = .next z [] ∧
        ExpiryContinuation l stop z.machine budget)
    (receipts : ∀ {p y}, Inv p y → CallLegs.WalkReceipts l (ds ++ p) ds (ds ++ p))
    (reads : ∀ {p y}, AllocatorInterior l instrs ds x outer (ds ++ p) y → Inv p y →
      ¬ stop y.machine → PendingReadOpen y.machine l.tid)
    (calls : ∀ {p y}, AllocatorInterior l instrs ds x outer (ds ++ p) y → Inv p y →
      ¬ stop y.machine → PendingCallAllowed y.machine l.tid) :
    ScopedFileCallHandoff physical False l dest stop budget (Fclose.Timer.spec l.tid) a ds x outer :=
  scopedFileCallHandoff_of_walk
    (fcloseWalked pre quiet0 kvm0 enter ag run only floor sockets zombies)
    (fcloseRankedReturn pre quiet0 kvm0 enter ag run only floor sockets zombies)
    Inv initInv ex0 at0 stepInv invPhysical invKernel (fun h => h.elim)
    safe pipes observeOther interior boundary quiet (fun _ h => receipts h) reads calls

/-- Row-polymorphic `ScopedFileCallHandoff` for `fopen` (`readCase := False`),
    discharged from `ScopedStdioInterior fileInteriorClosure`. -/
theorem fopenScopedHandoffOf
    {physical : KernelState → Prop} {l : Launch} {entry : List Decision} {H₀ : HeapState}
    {dest : Cut} {stop : KernelState → Prop} {budget : Nat}
    {frameAt : List Decision → HeapState → List Decision → State image → Prop}
    (interior : ScopedStdioInterior fileInteriorClosure physical False l entry H₀ dest stop budget frameAt)
    {a : Fopen.Context} {v : Regs} {ds : List Decision} {J : HeapState}
    {x : State image} {t : Thread KernelData} {outer : List (Frame KernelData)}
    (pre : (Fopen.timerSpec l.tid).pre a v x.machine.external)
    (enter : Thread.enterFn image "fopen" v x.machine.external outer = some t)
    (ex : (Ladder.trace P l.initial ds).ending = .exhausted)
    (atX : atPrefix l ds = x.machine) (ag : Agrees instrs.lifting x)
    (run : Running x l.tid t) (only : OnlyTask x.machine l.tid)
    (frame : frameAt entry H₀ ds x) (heap : HeapAt l ds J)
    (phys : physical x.machine) :
    ScopedFileCallHandoff physical False l dest stop budget (Fopen.timerSpec l.tid) a ds x outer :=
  interior fopen_mem_fileClosure (fopenTimerContract l.tid) pre (fun _ _ h => h.elim)
    enter ex atX ag run only frame heap phys

/-- Row-polymorphic `ScopedFileCallHandoff` for `fclose` (`readCase := False`),
    discharged from `ScopedStdioInterior fileInteriorClosure`. -/
theorem fcloseScopedHandoffOf
    {physical : KernelState → Prop} {l : Launch} {entry : List Decision} {H₀ : HeapState}
    {dest : Cut} {stop : KernelState → Prop} {budget : Nat}
    {frameAt : List Decision → HeapState → List Decision → State image → Prop}
    (interior : ScopedStdioInterior fileInteriorClosure physical False l entry H₀ dest stop budget frameAt)
    {a : Fclose.Context} {v : Regs} {ds : List Decision} {J : HeapState}
    {x : State image} {t : Thread KernelData} {outer : List (Frame KernelData)}
    (pre : (Fclose.Timer.spec l.tid).pre a v x.machine.external)
    (enter : Thread.enterFn image "fclose" v x.machine.external outer = some t)
    (ex : (Ladder.trace P l.initial ds).ending = .exhausted)
    (atX : atPrefix l ds = x.machine) (ag : Agrees instrs.lifting x)
    (run : Running x l.tid t) (only : OnlyTask x.machine l.tid)
    (frame : frameAt entry H₀ ds x) (heap : HeapAt l ds J)
    (phys : physical x.machine) :
    ScopedFileCallHandoff physical False l dest stop budget (Fclose.Timer.spec l.tid) a ds x outer :=
  interior fclose_mem_fileClosure (fcloseTimerContract l.tid) pre (fun _ _ h => h.elim)
    enter ex atX ag run only frame heap phys

/-! ## 6. Checkpoint-row (`dest := .weights`, `stop := Here Concrete.carry l .weights`) scoped handoffs -/

/-- The checkpoint row's `ScopedStdioInterior` over `fileInteriorClosure` with
    `dest := .weights`, `stop := Here Concrete.carry l .weights`, and
    `readCase := False`. -/
abbrev CheckpointScopedStdioInterior (physical : KernelState → Prop)
    (l : Launch) (entry : List Decision) (H₀ : HeapState) (budget : Nat)
    (frameAt : List Decision → HeapState → List Decision → State image → Prop) : Prop :=
  ScopedStdioInterior fileInteriorClosure physical False l entry H₀ .weights
    (Here carry l .weights) budget frameAt

/-- The checkpoint row's `ScopedFileCallHandoff` for `fopen`. -/
abbrev CheckpointScopedFopenHandoff (physical : KernelState → Prop)
    (l : Launch) (budget : Nat) (a : Fopen.Context)
    (ds : List Decision) (x : State image) (outer : List (Frame KernelData)) : Prop :=
  ScopedFileCallHandoff physical False l .weights (Here carry l .weights) budget
    (Fopen.timerSpec l.tid) a ds x outer

/-- The checkpoint row's `ScopedFileCallHandoff` for `fclose`. -/
abbrev CheckpointScopedFcloseHandoff (physical : KernelState → Prop)
    (l : Launch) (budget : Nat) (a : Fclose.Context)
    (ds : List Decision) (x : State image) (outer : List (Frame KernelData)) : Prop :=
  ScopedFileCallHandoff physical False l .weights (Here carry l .weights) budget
    (Fclose.Timer.spec l.tid) a ds x outer

/-- Facts delivered by `CheckpointScopedFopenHandoff` /
    `CheckpointScopedFcloseHandoff` at every interior prefix and at the
    successor of the first `RET`. -/
abbrev CheckpointInteriorFacts (physical : KernelState → Prop) (l : Launch)
    (ds : List Decision) (I : List Decision → State image → Prop) : Prop :=
  ∀ {p y}, I p y →
    physical y.machine ∧ KernelFacts l y.machine ∧ Agrees instrs.lifting y ∧
    CallLegs.WalkReceipts l (ds ++ p) ds (ds ++ p)

/-- Instantiate `CheckpointScopedFopenHandoff` from `CheckpointScopedStdioInterior`. -/
theorem checkpointScopedFopenHandoff
    {physical : KernelState → Prop} {l : Launch} {entry : List Decision} {H₀ : HeapState}
    {budget : Nat} {frameAt : List Decision → HeapState → List Decision → State image → Prop}
    (interior : CheckpointScopedStdioInterior physical l entry H₀ budget frameAt)
    {a : Fopen.Context} {v : Regs} {ds : List Decision} {J : HeapState}
    {x : State image} {t : Thread KernelData} {outer : List (Frame KernelData)}
    (pre : (Fopen.timerSpec l.tid).pre a v x.machine.external)
    (enter : Thread.enterFn image "fopen" v x.machine.external outer = some t)
    (ex : (Ladder.trace P l.initial ds).ending = .exhausted)
    (atX : atPrefix l ds = x.machine) (ag : Agrees instrs.lifting x)
    (run : Running x l.tid t) (only : OnlyTask x.machine l.tid)
    (frame : frameAt entry H₀ ds x) (heap : HeapAt l ds J)
    (phys : physical x.machine) :
    CheckpointScopedFopenHandoff physical l budget a ds x outer :=
  fopenScopedHandoffOf interior pre enter ex atX ag run only frame heap phys

/-- Instantiate `CheckpointScopedFcloseHandoff` from `CheckpointScopedStdioInterior`. -/
theorem checkpointScopedFcloseHandoff
    {physical : KernelState → Prop} {l : Launch} {entry : List Decision} {H₀ : HeapState}
    {budget : Nat} {frameAt : List Decision → HeapState → List Decision → State image → Prop}
    (interior : CheckpointScopedStdioInterior physical l entry H₀ budget frameAt)
    {a : Fclose.Context} {v : Regs} {ds : List Decision} {J : HeapState}
    {x : State image} {t : Thread KernelData} {outer : List (Frame KernelData)}
    (pre : (Fclose.Timer.spec l.tid).pre a v x.machine.external)
    (enter : Thread.enterFn image "fclose" v x.machine.external outer = some t)
    (ex : (Ladder.trace P l.initial ds).ending = .exhausted)
    (atX : atPrefix l ds = x.machine) (ag : Agrees instrs.lifting x)
    (run : Running x l.tid t) (only : OnlyTask x.machine l.tid)
    (frame : frameAt entry H₀ ds x) (heap : HeapAt l ds J)
    (phys : physical x.machine) :
    CheckpointScopedFcloseHandoff physical l budget a ds x outer :=
  fcloseScopedHandoffOf interior pre enter ex atX ag run only frame heap phys

/-- Play `fopen` in the checkpoint row to `.weights` using
    `CheckpointScopedFopenHandoff` (`scopedToCutAndSites`). -/
theorem checkpointScopedFopenToCut
    {physical : KernelState → Prop} {l : Launch} {budget : Nat}
    {a : Fopen.Context} {v : Regs} {ds : List Decision} {x : State image}
    {t : Thread KernelData} {outer : List (Frame KernelData)} {suffix : Nat}
    (handoff : CheckpointScopedFopenHandoff physical l budget a ds x outer)
    (pre : (Fopen.timerSpec l.tid).pre a v x.machine.external)
    (enter : Thread.enterFn image "fopen" v x.machine.external outer = some t)
    (ex : (Ladder.trace P l.initial ds).ending = .exhausted)
    (atX : atPrefix l ds = x.machine) (ag : Agrees instrs.lifting x)
    (run : Running x l.tid t) (only : OnlyTask x.machine l.tid)
    (room : budget ≤ suffix)
    (resume : ∀ I : List Decision → State image → Prop,
      CheckpointInteriorFacts physical l ds I →
      IndexedResume l instrs .weights (Here carry l .weights) ds ds I
        (Fopen.timerSpec l.tid) a outer suffix) :
    IndexedToCut l .weights (Here carry l .weights) ds x.machine
      (suffix + 1 + callsBudget image "fopen" (Fopen.timerSpec l.tid) 0) := by
  obtain ⟨I, h, startInv, hbudget, facts⟩ := handoff
  obtain ⟨t', en, game⟩ := (fopenTimerContract l.tid).budget 0 a v x.machine.external (Nat.le_refl _) pre outer
  cases Option.some.inj (en.symm.trans enter)
  have body := game _ instrs.lifting l.tid run.current only _ ReplyHistory []
  exact scopedToCutAndSites h body ex atX startInv ag run only
    (Nat.le_trans hbudget room) (fun _ _ h => h.elim)
    (resume I (fun hi => by obtain ⟨h1, h2, h3, h4, _⟩ := facts hi; exact ⟨h1, h2, h3, h4⟩))

/-- Play `fclose` in the checkpoint row to `.weights` using
    `CheckpointScopedFcloseHandoff` (`scopedToCutAndSites`). -/
theorem checkpointScopedFcloseToCut
    {physical : KernelState → Prop} {l : Launch} {budget : Nat}
    {a : Fclose.Context} {v : Regs} {ds : List Decision} {x : State image}
    {t : Thread KernelData} {outer : List (Frame KernelData)} {suffix : Nat}
    (handoff : CheckpointScopedFcloseHandoff physical l budget a ds x outer)
    (pre : (Fclose.Timer.spec l.tid).pre a v x.machine.external)
    (enter : Thread.enterFn image "fclose" v x.machine.external outer = some t)
    (ex : (Ladder.trace P l.initial ds).ending = .exhausted)
    (atX : atPrefix l ds = x.machine) (ag : Agrees instrs.lifting x)
    (run : Running x l.tid t) (only : OnlyTask x.machine l.tid)
    (room : budget ≤ suffix)
    (resume : ∀ I : List Decision → State image → Prop,
      CheckpointInteriorFacts physical l ds I →
      IndexedResume l instrs .weights (Here carry l .weights) ds ds I
        (Fclose.Timer.spec l.tid) a outer suffix) :
    IndexedToCut l .weights (Here carry l .weights) ds x.machine
      (suffix + 1 + callsBudget image "fclose" (Fclose.Timer.spec l.tid) 0) := by
  obtain ⟨I, h, startInv, hbudget, facts⟩ := handoff
  obtain ⟨t', en, game⟩ := (fcloseTimerContract l.tid).budget 0 a v x.machine.external (Nat.le_refl _) pre outer
  cases Option.some.inj (en.symm.trans enter)
  have body := game _ instrs.lifting l.tid run.current only _ ReplyHistory []
  exact scopedToCutAndSites h body ex atX startInv ag run only
    (Nat.le_trans hbudget room) (fun _ _ h => h.elim)
    (resume I (fun hi => by obtain ⟨h1, h2, h3, h4, _⟩ := facts hi; exact ⟨h1, h2, h3, h4⟩))

/-- Play `fopen` in the checkpoint row directly from `CheckpointScopedStdioInterior`
    via `scopedFileCallToCut`. -/
theorem checkpointScopedFopenCallToCut
    {physical : KernelState → Prop} {l : Launch} {entry : List Decision} {H₀ : HeapState}
    {budget : Nat} {frameAt : List Decision → HeapState → List Decision → State image → Prop}
    (interior : CheckpointScopedStdioInterior physical l entry H₀ budget frameAt)
    {a : Fopen.Context} {v : Regs} {ds : List Decision} {J : HeapState}
    {x : State image} {t : Thread KernelData} {outer : List (Frame KernelData)} {suffix : Nat}
    (pre : (Fopen.timerSpec l.tid).pre a v x.machine.external)
    (enter : Thread.enterFn image "fopen" v x.machine.external outer = some t)
    (ex : (Ladder.trace P l.initial ds).ending = .exhausted)
    (atX : atPrefix l ds = x.machine) (ag : Agrees instrs.lifting x)
    (run : Running x l.tid t) (only : OnlyTask x.machine l.tid)
    (frame : frameAt entry H₀ ds x) (heap : HeapAt l ds J) (phys : physical x.machine)
    (room : budget ≤ suffix)
    (resume : ∀ I : List Decision → State image → Prop,
      CheckpointInteriorFacts physical l ds I →
      IndexedResume l instrs .weights (Here carry l .weights) ds ds I
        (Fopen.timerSpec l.tid) a outer suffix) :
    IndexedToCut l .weights (Here carry l .weights) ds x.machine
      (suffix + 1 + callsBudget image "fopen" (Fopen.timerSpec l.tid) 0) :=
  scopedFileCallToCut interior fopen_mem_fileClosure (fopenTimerContract l.tid) pre
    (fun _ _ h => h.elim) enter ex atX ag run only frame heap phys room
    (fun I facts => resume I (fun hi => by obtain ⟨h1, h2, h3, h4, _⟩ := facts hi; exact ⟨h1, h2, h3, h4⟩))

/-- Play `fclose` in the checkpoint row directly from `CheckpointScopedStdioInterior`
    via `scopedFileCallToCut`. -/
theorem checkpointScopedFcloseCallToCut
    {physical : KernelState → Prop} {l : Launch} {entry : List Decision} {H₀ : HeapState}
    {budget : Nat} {frameAt : List Decision → HeapState → List Decision → State image → Prop}
    (interior : CheckpointScopedStdioInterior physical l entry H₀ budget frameAt)
    {a : Fclose.Context} {v : Regs} {ds : List Decision} {J : HeapState}
    {x : State image} {t : Thread KernelData} {outer : List (Frame KernelData)} {suffix : Nat}
    (pre : (Fclose.Timer.spec l.tid).pre a v x.machine.external)
    (enter : Thread.enterFn image "fclose" v x.machine.external outer = some t)
    (ex : (Ladder.trace P l.initial ds).ending = .exhausted)
    (atX : atPrefix l ds = x.machine) (ag : Agrees instrs.lifting x)
    (run : Running x l.tid t) (only : OnlyTask x.machine l.tid)
    (frame : frameAt entry H₀ ds x) (heap : HeapAt l ds J) (phys : physical x.machine)
    (room : budget ≤ suffix)
    (resume : ∀ I : List Decision → State image → Prop,
      CheckpointInteriorFacts physical l ds I →
      IndexedResume l instrs .weights (Here carry l .weights) ds ds I
        (Fclose.Timer.spec l.tid) a outer suffix) :
    IndexedToCut l .weights (Here carry l .weights) ds x.machine
      (suffix + 1 + callsBudget image "fclose" (Fclose.Timer.spec l.tid) 0) :=
  scopedFileCallToCut interior fclose_mem_fileClosure (fcloseTimerContract l.tid) pre
    (fun _ _ h => h.elim) enter ex atX ag run only frame heap phys room
    (fun I facts => resume I (fun hi => by obtain ⟨h1, h2, h3, h4, _⟩ := facts hi; exact ⟨h1, h2, h3, h4⟩))

/-! ## 7. Tokenizer-row (`dest := .tokenizerBack`, `stop := RowStop l .tokenizer (atPrefix l entry)`) scoped handoffs -/

/-- The tokenizer row's `ScopedStdioInterior` over `fileInteriorClosure` with
    `dest := .tokenizerBack`, `stop := RowStop l .tokenizer (atPrefix l entry)`,
    and `readCase := False`. -/
abbrev TokenizerScopedStdioInterior (physical : KernelState → Prop)
    (l : Launch) (entry : List Decision) (H₀ : HeapState) (budget : Nat)
    (frameAt : List Decision → HeapState → List Decision → State image → Prop) : Prop :=
  ScopedStdioInterior fileInteriorClosure physical False l entry H₀ .tokenizerBack
    (RowStop l .tokenizer (atPrefix l entry)) budget frameAt

/-- The tokenizer row's `ScopedFileCallHandoff` for `fopen`. -/
abbrev TokenizerScopedFopenHandoff (physical : KernelState → Prop)
    (l : Launch) (entry : List Decision) (budget : Nat) (a : Fopen.Context)
    (ds : List Decision) (x : State image) (outer : List (Frame KernelData)) : Prop :=
  ScopedFileCallHandoff physical False l .tokenizerBack (RowStop l .tokenizer (atPrefix l entry))
    budget (Fopen.timerSpec l.tid) a ds x outer

/-- The tokenizer row's `ScopedFileCallHandoff` for `fclose`. -/
abbrev TokenizerScopedFcloseHandoff (physical : KernelState → Prop)
    (l : Launch) (entry : List Decision) (budget : Nat) (a : Fclose.Context)
    (ds : List Decision) (x : State image) (outer : List (Frame KernelData)) : Prop :=
  ScopedFileCallHandoff physical False l .tokenizerBack (RowStop l .tokenizer (atPrefix l entry))
    budget (Fclose.Timer.spec l.tid) a ds x outer

theorem tokenizerScopedFopenHandoff
    {physical : KernelState → Prop} {l : Launch} {entry : List Decision} {H₀ : HeapState}
    {budget : Nat} {frameAt : List Decision → HeapState → List Decision → State image → Prop}
    (interior : TokenizerScopedStdioInterior physical l entry H₀ budget frameAt)
    {a : Fopen.Context} {v : Regs} {ds : List Decision} {J : HeapState}
    {x : State image} {t : Thread KernelData} {outer : List (Frame KernelData)}
    (pre : (Fopen.timerSpec l.tid).pre a v x.machine.external)
    (enter : Thread.enterFn image "fopen" v x.machine.external outer = some t)
    (ex : (Ladder.trace P l.initial ds).ending = .exhausted)
    (atX : atPrefix l ds = x.machine) (ag : Agrees instrs.lifting x)
    (run : Running x l.tid t) (only : OnlyTask x.machine l.tid)
    (frame : frameAt entry H₀ ds x) (heap : HeapAt l ds J)
    (phys : physical x.machine) :
    TokenizerScopedFopenHandoff physical l entry budget a ds x outer :=
  fopenScopedHandoffOf interior pre enter ex atX ag run only frame heap phys

theorem tokenizerScopedFcloseHandoff
    {physical : KernelState → Prop} {l : Launch} {entry : List Decision} {H₀ : HeapState}
    {budget : Nat} {frameAt : List Decision → HeapState → List Decision → State image → Prop}
    (interior : TokenizerScopedStdioInterior physical l entry H₀ budget frameAt)
    {a : Fclose.Context} {v : Regs} {ds : List Decision} {J : HeapState}
    {x : State image} {t : Thread KernelData} {outer : List (Frame KernelData)}
    (pre : (Fclose.Timer.spec l.tid).pre a v x.machine.external)
    (enter : Thread.enterFn image "fclose" v x.machine.external outer = some t)
    (ex : (Ladder.trace P l.initial ds).ending = .exhausted)
    (atX : atPrefix l ds = x.machine) (ag : Agrees instrs.lifting x)
    (run : Running x l.tid t) (only : OnlyTask x.machine l.tid)
    (frame : frameAt entry H₀ ds x) (heap : HeapAt l ds J)
    (phys : physical x.machine) :
    TokenizerScopedFcloseHandoff physical l entry budget a ds x outer :=
  fcloseScopedHandoffOf interior pre enter ex atX ag run only frame heap phys

theorem tokenizerScopedFopenCallToCut
    {physical : KernelState → Prop} {l : Launch} {entry : List Decision} {H₀ : HeapState}
    {budget : Nat} {frameAt : List Decision → HeapState → List Decision → State image → Prop}
    (interior : TokenizerScopedStdioInterior physical l entry H₀ budget frameAt)
    {a : Fopen.Context} {v : Regs} {ds : List Decision} {J : HeapState}
    {x : State image} {t : Thread KernelData} {outer : List (Frame KernelData)} {suffix : Nat}
    (pre : (Fopen.timerSpec l.tid).pre a v x.machine.external)
    (enter : Thread.enterFn image "fopen" v x.machine.external outer = some t)
    (ex : (Ladder.trace P l.initial ds).ending = .exhausted)
    (atX : atPrefix l ds = x.machine) (ag : Agrees instrs.lifting x)
    (run : Running x l.tid t) (only : OnlyTask x.machine l.tid)
    (frame : frameAt entry H₀ ds x) (heap : HeapAt l ds J) (phys : physical x.machine)
    (room : budget ≤ suffix)
    (resume : ∀ I : List Decision → State image → Prop,
      CheckpointInteriorFacts physical l ds I →
      IndexedResume l instrs .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) ds ds I
        (Fopen.timerSpec l.tid) a outer suffix) :
    IndexedToCut l .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) ds x.machine
      (suffix + 1 + callsBudget image "fopen" (Fopen.timerSpec l.tid) 0) :=
  scopedFileCallToCut interior fopen_mem_fileClosure (fopenTimerContract l.tid) pre
    (fun _ _ h => h.elim) enter ex atX ag run only frame heap phys room
    (fun I facts => resume I (fun hi => by obtain ⟨h1, h2, h3, h4, _⟩ := facts hi; exact ⟨h1, h2, h3, h4⟩))

theorem tokenizerScopedFcloseCallToCut
    {physical : KernelState → Prop} {l : Launch} {entry : List Decision} {H₀ : HeapState}
    {budget : Nat} {frameAt : List Decision → HeapState → List Decision → State image → Prop}
    (interior : TokenizerScopedStdioInterior physical l entry H₀ budget frameAt)
    {a : Fclose.Context} {v : Regs} {ds : List Decision} {J : HeapState}
    {x : State image} {t : Thread KernelData} {outer : List (Frame KernelData)} {suffix : Nat}
    (pre : (Fclose.Timer.spec l.tid).pre a v x.machine.external)
    (enter : Thread.enterFn image "fclose" v x.machine.external outer = some t)
    (ex : (Ladder.trace P l.initial ds).ending = .exhausted)
    (atX : atPrefix l ds = x.machine) (ag : Agrees instrs.lifting x)
    (run : Running x l.tid t) (only : OnlyTask x.machine l.tid)
    (frame : frameAt entry H₀ ds x) (heap : HeapAt l ds J) (phys : physical x.machine)
    (room : budget ≤ suffix)
    (resume : ∀ I : List Decision → State image → Prop,
      CheckpointInteriorFacts physical l ds I →
      IndexedResume l instrs .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) ds ds I
        (Fclose.Timer.spec l.tid) a outer suffix) :
    IndexedToCut l .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) ds x.machine
      (suffix + 1 + callsBudget image "fclose" (Fclose.Timer.spec l.tid) 0) :=
  scopedFileCallToCut interior fclose_mem_fileClosure (fcloseTimerContract l.tid) pre
    (fun _ _ h => h.elim) enter ex atX ag run only frame heap phys room
    (fun I facts => resume I (fun hi => by obtain ⟨h1, h2, h3, h4, _⟩ := facts hi; exact ⟨h1, h2, h3, h4⟩))

/-! ## 7. Pending calls from completed-call records

A library call's post records each reply it consumed with the completed call the kernel made
from it (`CallRecord.Completed`), which meets the tty rules (`Spec.Llama2c.TtyCallOk`). The
completed call has the pending call's number and registers, so the pending call meets the rules
too (`PendingCallAllowed`). -/

/-- The kernel completes the task's pending call, with `answers`, into a call `c` that meets
    the tty rules: the pending call meets the engine's rules. -/
theorem pendingCallAllowed_of_completed {s : KernelState} {tid : Tid}
    {answers : List Syscalls.Answer} {c : Ladder.Syscall} (quiet : CurrentQuiet s.external)
    (hcomp : Ladder.completedSyscall Spec.P s answers = some c)
    (ok : Spec.Llama2c.TtyCallOk tid s c) : PendingCallAllowed s tid := by
  intro caller
  obtain ⟨cur, task, found, phase⟩ := pendingSyscall_phase caller
  have hfilt := (quiet.task cur found).filters
  have key : c.number = (caller.entry.context.get .rax &&& 0xffffffff).toNat ∧
      c.arguments = Engine.syscallArguments caller.entry.context := by
    unfold Ladder.completedSyscall at hcomp
    rw [cur] at hcomp
    simp only [Bind.bind, Option.bind, found, phase, hfilt, List.isEmpty_nil,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcomp
    cases hexec : Syscalls.execute s.external
        (BitVec.ofNat 64 (caller.entry.context.get .rax &&& 0xffffffff).toNat)
        (Engine.syscallArguments caller.entry.context) answers with
    | error _ => rw [hexec] at hcomp; dsimp only at hcomp; cases hcomp
    | ok eff =>
      rw [hexec] at hcomp; dsimp only at hcomp
      cases hcs : Engine.completeSyscall Spec.P s tid eff with
      | reject | gap _ | brokenInvariant _ => rw [hcs] at hcomp; dsimp only at hcomp; cases hcomp
      | next _ _ =>
        rw [hcs] at hcomp; dsimp only at hcomp
        cases hout : eff.outcome <;>
          simp only [hout, Option.pure_def, Option.some.injEq, reduceCtorEq] at hcomp
        all_goals (subst hcomp; exact ⟨rfl, rfl⟩)
  rw [syscallNumber_toNat_eq, ← key.1, ← key.2]
  exact ⟨argsOk_of_ttyArgsOk ok.2.1, ok.2.2⟩

/-- A reply a library call recorded as completed (`CallRecord.Completed`) at the pending state:
    the pending call meets the rules. -/
theorem pendingCallAllowed_of_record {s : KernelState} {tid : Tid} {answers : List Syscalls.Answer}
    {number : Nat} {arg raw : Ptr} (quiet : CurrentQuiet s.external)
    (h : CallRecord.Completed tid number arg raw (s, .reply answers)) : PendingCallAllowed s tid := by
  obtain ⟨_, c, heq, hcomp, ok, _⟩ := h
  cases heq
  exact pendingCallAllowed_of_completed quiet hcomp ok

end ProvableZdr.Llama2c.Musl.Stdio.FopenFcloseHandoff
